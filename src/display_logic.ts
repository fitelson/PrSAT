import { AsyncEditable, AsyncWatcher, Editable, EditableDLL, Watcher, WatchGroup } from "./editable"
import { TruthTable } from "./pr_sat"
import { PrSat } from "./types"
import { assert_exists, Res } from "./utils"
import { ModelAssignmentOutput } from "./z3_integration"

type Constraint = PrSat['Constraint']

type ModelState =
  | { tag: 'no-model' }
  | { tag: 'searching' }
  | { tag: 'result', truth_table: TruthTable, result: ModelResult }

type ModelResult =
  | { tag: 'sat', output: Record<number, ModelAssignmentOutput>, values: Record<number, number> }
  | { tag: 'unsat' }
  | { tag: 'unknown' }

type SingleInputState<ParseOutput extends {}> =
  | { tag: 'nothing' }
  | { tag: 'pending' }
  | { tag: 'parsed', output: ParseOutput }
  | { tag: 'error', message: string }

export class SingleInputLogic<ParseOutput extends {}, Associate = undefined> {
  readonly text = new AsyncEditable<string>('')
  private readonly output = new AsyncEditable<SingleInputState<ParseOutput>>({ tag: 'nothing' })
  private readonly watch_group = new WatchGroup([])  // To be used externally ONLY!
  public readonly associate: Associate
  public readonly has_siblings: Editable<boolean>
  public readonly is_focused = new Editable<boolean>(false)  // To be used by the parent block ONLY!

  constructor(
    private readonly parent_block: InputBlockLogic<ParseOutput, Associate>,
  ) {
    this.text.watch(async (text) => {
      if (text === '') {
        await this.output.set({ tag: 'nothing' })
      } else {
        const [status, parsed] = this.parent_block.parser(text)
        if (status) {
          await this.output.set({ tag: 'parsed', output: parsed })
        } else {
          await this.output.set({ tag: 'error', message: parsed })
        }
      }
    })
    this.has_siblings = new Editable(false)
    this.associate = this.parent_block?.associate_init(this)
  }

  remove(): SingleInputLogic<ParseOutput, Associate> | undefined {
    return assert_exists(this.parent_block, 'Can\'t remove if we don\'t have a parent!').remove_input(this)
  }

  previous(): SingleInputLogic<ParseOutput, Associate> | undefined {
    return this.parent_block.previous_input(this)
  }

  then_insert(take_focus: boolean = true): SingleInputLogic<ParseOutput, Associate> {
    const next = assert_exists(this.parent_block, 'Can\'t remove if we don\'t have a parent!').insert_input_after(this, take_focus)
    return next
  }

  on_state_change(f: (state: SingleInputState<ParseOutput>, last_state?: SingleInputState<ParseOutput>) => Promise<undefined>): AsyncWatcher<unknown> {
    return this.output.watch(f)
  }

  get_output(): SingleInputState<ParseOutput> {
    return this.output.get()
  }

  // The DOM textbox is debounced, so its visible value can be newer than
  // `text`. Invalidate the parsed output immediately on the leading edge to
  // prevent callers from solving a stale constraint set during that window.
  async mark_pending(): Promise<void> {
    await this.output.set({ tag: 'pending' })
  }

  on_focus(f: (is_focused: boolean) => undefined): Watcher<unknown> {
    // this.parent_block
    return this.is_focused.watch(f)
  }

  set_focused(): void {
    this.parent_block?.set_focus(this)
  }

  focus_previous(): SingleInputLogic<ParseOutput, Associate> | undefined {
    return this.parent_block?.focus_previous()
  }

  focus_next(): SingleInputLogic<ParseOutput, Associate> | undefined {
    return this.parent_block?.focus_next()
  }

  // on_line_length(f: (new_line_length: number) => void): Watcher<unknown> {
  //   return this.parent_block.on_line_length(f)
  // }

  destroy(): void {
    this.text.cleanup()
    this.output.cleanup()
    this.watch_group.unwatch()
    this.is_focused.cleanup()
  }

  add_watcher(watcher: Watcher<unknown>): void {
    this.watch_group.add(watcher)
  }
}

export class InputBlockLogic<ParseOutput extends {}, Associate = undefined> {
  private readonly inputs = new EditableDLL<SingleInputLogic<ParseOutput, Associate>>([])
  private readonly longest_line_length = new Editable<number>(0)
  private readonly outputs = new Editable<ParseOutput[] | undefined>(undefined)
  private readonly focused = new Editable<SingleInputLogic<ParseOutput, Associate> | undefined>(undefined)

  constructor(
    readonly parser: (text: string) => Res<ParseOutput, string>,
    readonly associate_init: (logic: SingleInputLogic<ParseOutput, Associate>) => Associate,
  ) {
    this.inputs.watch_insert((input) => {
      // nothing -> nothing,
      // error -> error, or
      // should NOT update outputs.
      // parsed -> parsed updates because it might have updated to something else!
      
      // nothing -> error: Constraint[] --> undefined.
      // error -> nothing: undefined --> Constraint[].
      // parsed -> nothing: Constraint[] --> Constraint[] (smaller).
      // parsed -> error:   Constraint[] --> undefined.
      // nothing -> parsed: Constraint[] --> Constraint[] (bigger).
      // error -> parsed:   undefined    --> Constraint[].
      input.on_state_change(async (input_state, last_state) => {
        if (last_state === undefined) {
          throw new Error('SingleInputLogic updates from undefined!')
        }

        // Preserve the original notification semantics (in particular,
        // nothing -> error emits an undefined output) while treating pending
        // as an immediate invalidation state for debounced DOM edits.
        switch (last_state.tag) {
          case 'nothing':
            if (input_state.tag === 'error' || input_state.tag === 'pending') {
              this.outputs.set(undefined)
            } else if (input_state.tag === 'parsed') {
              this.update_outputs()
            }
            break
          case 'error':
            if (input_state.tag === 'nothing' || input_state.tag === 'parsed') {
              this.update_outputs()
            }
            break
          case 'parsed':
            if (input_state.tag === 'error' || input_state.tag === 'pending') {
              this.outputs.set(undefined)
            } else {
              this.update_outputs()
            }
            break
          case 'pending':
            if (input_state.tag === 'nothing' || input_state.tag === 'parsed') {
              this.update_outputs()
            }
            break
        }
      })

      // input.text.watch((text) => {
      // })

      if (this.inputs.size() === 1) {
        input.has_siblings.set(false)
      } else {
        this.inputs.at(0)?.has_siblings.set(true)
      }
    })
    this.inputs.watch_remove((input) => {
      if (this.inputs.size() === 2) {
        const p = this.inputs.get_previous(input)
        if (p !== undefined) {
          p.has_siblings.set(false)
        } else {
          const n = this.inputs.get_next(input)
          n?.has_siblings.set(false)
        }
      }
    })
  }

  get_inputs() {
    return this.inputs[Symbol.iterator]()
  }

  private set_outputs(new_outputs: ParseOutput[] | undefined): void {
    const old_outputs = this.get_output()
    if (old_outputs === undefined && new_outputs === undefined) {
      return
    } else {
      this.outputs.set(new_outputs)
    }
  }

  private update_outputs(): void {
    // BOOO I'm going through everything again but it's FINE.
    const all_outputs: ParseOutput[] = []
    for (const input of this.inputs) {
      const output = input.get_output()
      // assert(output.tag !== 'error', 'Trying to update outputs to list even though there\'s an error!')
      if (output.tag === 'error' || output.tag === 'pending') {
        this.set_outputs(undefined)
        return
      } else if (output.tag === 'parsed') {
        all_outputs.push(output.output)
      }
    }
    this.set_outputs(all_outputs)
  }

  on_insert(f: (inserted: SingleInputLogic<ParseOutput, Associate>, lead?: SingleInputLogic<ParseOutput, Associate>) => void): void {
    this.inputs.watch_insert(f)
  }

  on_remove(f: (to_remove: SingleInputLogic<ParseOutput, Associate>) => void): void {
    this.inputs.watch_remove(f)
  }

  // The new row takes the focus when it has no lead or its lead is focused,
  // unless take_focus is false (rows added by set_fields).
  insert_input_after(
    lead_input?: SingleInputLogic<ParseOutput, Associate>,
    take_focus: boolean = true,
  ): SingleInputLogic<ParseOutput, Associate> {
    const new_input = new SingleInputLogic(this)
    const should_focus = take_focus && (lead_input === undefined || lead_input.is_focused.get())
    // Insert first: the insert watchers put the row's element on the page, and
    // an element that is not on the page cannot take the keyboard focus.
    this.inputs.insert_after(lead_input, new_input)
    if (should_focus) {
      new_input.set_focused()
    }
    return new_input
  }

  previous_input(input: SingleInputLogic<ParseOutput, Associate>): SingleInputLogic<ParseOutput, Associate> | undefined {
    return this.inputs.get_previous(input)
  }

  // Returns the 'replacement' in case we want to focus it.
  remove_input(to_remove: SingleInputLogic<ParseOutput, Associate>): SingleInputLogic<ParseOutput, Associate> | undefined {
    const replacement = this.inputs.get_previous(to_remove) ?? this.inputs.get_next(to_remove)
    if (replacement === undefined) {
      return undefined
    }

    if (this.focused.get() === to_remove) {
      this.set_focus(replacement)
    }
    this.inputs.remove(to_remove)
    to_remove.destroy()
    this.update_outputs()

    return replacement
  }

  // on_line_length(f: (new_line_length: number) => void): Watcher<unknown> {
  //   return this.longest_line_length.watch(f)
  // }

  // undefined when cleared.
  on_ready(f: (outputs: ParseOutput[] | undefined) => undefined): Watcher<unknown> {
    return this.outputs.watch(f)
  }

  get_output(): ParseOutput[] | undefined {
    return this.outputs.get()
  }

  set_focus(input: SingleInputLogic<ParseOutput, Associate> | undefined): void {
    if (input !== undefined && !this.inputs.has(input)) {
      // A removed row must never become the focused one.
      return
    }
    const prev_focused = this.focused.get()
    if (prev_focused === input) {
      return
    }
    if (prev_focused !== undefined) {
      prev_focused.is_focused.set(false)
    }
    this.focused.set(input)
    input?.is_focused.set(true)
  }

  // The focused row, or undefined when there is none or it has been removed.
  private focused_in_list(): SingleInputLogic<ParseOutput, Associate> | undefined {
    const focused = this.focused.get()
    if (focused !== undefined && !this.inputs.has(focused)) {
      this.focused.set(undefined)
      return undefined
    }
    return focused
  }

  focus_previous(): SingleInputLogic<ParseOutput, Associate> | undefined {
    if (this.inputs.size() === 0) {
      return undefined
    }

    const focused = this.focused_in_list()
    if (focused === undefined) {
      const last = this.inputs.at(this.inputs.size() - 1)
      this.set_focus(last)
      return last
    } else {
      const p = this.inputs.get_previous(focused)
      if (p !== undefined) {
        this.set_focus(p)
      }
      return p
    }
  }

  focus_next(): SingleInputLogic<ParseOutput, Associate> | undefined {
    if (this.inputs.size() === 0) {
      return undefined
    }

    const focused = this.focused_in_list()
    if (focused === undefined) {
      const first = this.inputs.at(0)
      this.set_focus(first)
      return first
    } else {
      const n = this.inputs.get_next(focused)
      if (n !== undefined) {
        this.set_focus(n)
      }
      return n
    }
  }

  n_inputs(): number {
    return this.inputs.size()
  }

  // Calls are run one after another. A row's text.set can await its display
  // (the Evaluate rows evaluate the model), so without the queue a second call
  // (Clear, Parse, another file) could interleave with one still running.
  private set_fields_queue: Promise<void> = Promise.resolve()

  set_fields(fields: string[]): Promise<void> {
    const run = this.set_fields_queue.then(() => this.set_fields_now(fields))
    this.set_fields_queue = run.catch(() => {})
    return run
  }

  private async set_fields_now(fields: string[]): Promise<void> {
    const trimmed_fields = (fields.length === 0 ? [''] : fields).map((f) => f.trim())
    const existing_inputs = [...this.inputs]

    for (let index = 0; index < Math.min(existing_inputs.length, trimmed_fields.length); index++) {
      const input = assert_exists(existing_inputs[index])
      const f = assert_exists(trimmed_fields[index], `Field at index ${index} doesn\'t exist so you probably messed up near this assertion!`)
      await input.text.set(f)
    }

    while (this.inputs.size() > trimmed_fields.length && this.inputs.size() > 1) {
      this.inputs.at(this.inputs.size() - 1)?.remove()
    }

    if (this.inputs.size() < trimmed_fields.length) {
      // add there's not enough!
      let last_input = this.inputs.at(this.inputs.size() - 1)
      for (const f of trimmed_fields.slice(this.inputs.size())) {
        if (last_input !== undefined && !this.inputs.has(last_input)) {
          // The row was removed while its text was being set.
          last_input = this.inputs.at(this.inputs.size() - 1)
        }
        last_input = this.insert_input_after(last_input, false)
        await last_input.text.set(f)
      }
    }

    this.update_outputs()
  }

  get_fields(): string[] {
    const fields: string[] = []
    for (const input of this.inputs) {
      fields.push(input.text.get())
    }
    return fields
  }

  // Probably won't be called a lot.
  destroy(): void {
    for (const input of this.inputs) {
      input.destroy()
    }

    this.inputs.cleanup()
    this.longest_line_length.cleanup()
    this.outputs.cleanup()
  }
}

export class GlobalLogic {
  readonly constraint_input = new EditableDLL<SingleInputLogic<Constraint>>([])
  readonly model_state = new Editable<ModelState>({ tag: 'no-model' })
}

export class BatchInputLogic<ParseOutput extends {}, Associate = undefined> {
  readonly text = new Editable('')
  private readonly is_synced = new Editable(false)

  constructor(private readonly parent_block: InputBlockLogic<ParseOutput, Associate>) {
    this.parent_block.on_insert((inserted) => {
      this.desync()
      inserted.text.watch(async () => {
        this.desync()
      })
    })

    this.parent_block.on_remove(() => {
      this.desync()
    })

    this.text.watch(() => {
      this.desync()
    })
  }

  private desync(): void {
    if (this.is_synced.get()) {
      this.is_synced.set(false)
    }
  }

  on_sync(f: (synced: boolean) => undefined): void {
    this.is_synced.watch(f)
  }

  synced(): boolean {
    return this.is_synced.get()
  }

  async send(): Promise<void> {
    // One row per line, whatever the line ending (LF, CRLF or a lone CR).
    const fields = this.text.get().split(/\r\n|\r|\n/)
    await this.parent_block.set_fields(fields)
    this.is_synced.set(true)
  }
}
