import { CONSTRAINT_INPUT_INSTRUCTIONS, DEFAULT_DEBOUNCE_MS, INFO_MESSAGE_EMPTY, INFO_MESSAGE_OKAY } from "./constants";
import { debounce } from "./debounce";
import { BatchInputLogic, InputBlockLogic, SingleInputLogic } from "./display_logic";
import { el, tel } from "./el";
import { assert, assert_exists, fallthrough } from "./utils";
import { Editable } from "./editable";
import { download } from "./download";
import * as TestId from '../tests/test_ids'

import './style.css'

// const root = assert_exists(document.getElementById('app'))

export type InputBlock = {
  element: HTMLElement
  set_fields: (fields: string[]) => Promise<void>
  set_disabled: (disabled: boolean) => void
}

export type SplitInput = {
  element: HTMLElement
  set_cursor: (position: number) => void
  // The text the row's box shows now. The row's logic text lags it by the
  // debounce delay while the user types.
  get_text: () => string
  // Makes the row's logic text equal to what its box shows, for text that
  // arrived without an 'input' event (a value restored by the browser).
  sync: () => Promise<void>
}

const LINE_BREAK = /\r\n|\r|\n/

// What the row's help panel says about a parse error, or '' for nothing.
// The parser's specific messages (a bad exponent, input too deep) are shown.
// Its generic "expected ..." token list is not: that detail was taken out of
// the panel on purpose (CHANGELOG, "Simplified: Syntax Error Message"), and
// the button already says "Syntax error". The parser's column is left out
// too: it is the place the parser had reached when it gave up, which for a
// specific message is past the exponent or subscript at fault.
export const describe_parse_error = (message: string): string => {
  const match = /^At column \d+\n([\s\S]*)$/.exec(message)
  if (match === null) {
    return message
  }
  const detail = assert_exists(match[1])
  if (detail === '' || detail.startsWith('expected ')) {
    return ''
  }
  return `${detail.charAt(0).toUpperCase()}${detail.slice(1)}.`
}

const make_hideable = (view: HTMLElement, hidden: Editable<boolean>): void => {
  const original_display = view.style.display
  hidden.watch((is_hidden) => {
    if (is_hidden) {
      view.style.display = 'none'
    } else {
      view.style.display = original_display
    }
  }).call()
}

export const split_input = <ParseOutput extends {}>(
  logic: SingleInputLogic<ParseOutput, SplitInput>,
  display: (output: ParseOutput) => Promise<Element>,
  placeholder_text: string,
  // test_id_gen: TestIdGenerator,
  test_ids: TestId.GenericMultiInputTestIds['split'],
  // The help text behind the row's ⓘ button.
  instructions: string = CONSTRAINT_INPUT_INSTRUCTIONS,
): SplitInput => {
  const delete_button = tel(test_ids.close, 'input', { type: 'button', value: '⌫', class: 'close', 'aria-label': 'Delete this row' }) as HTMLButtonElement
  const newline_button = tel(test_ids.newline, 'input', { type: 'button', value: '⏎', class: 'newline', 'aria-label': 'Add a row below' }) as HTMLButtonElement
  const info_button = el('input', { type: 'button' }) as HTMLButtonElement
  // autocomplete="off" keeps the browser from saving and restoring the box's
  // text on history navigation: a restored value arrives without an 'input'
  // event, so the row would show text its logic does not have.
  const textbox = tel(test_ids.input, 'input', { type: 'input', style: `width: ${placeholder_text.length}ch`, placeholder: placeholder_text, class: 'text', autocomplete: 'off' }) as HTMLInputElement
  const output_container = tel(test_ids.output, 'span', {})
  const error_info_container = el('div', { class: 'error', style: 'margin-bottom: 0.4em;' }, 'error!')
  const info_container = el('div', { class: 'input-instructions' }, error_info_container, instructions)
  const element = tel(test_ids.single.gen(), 'div', { class: 'single-input' },
    delete_button,
    textbox,
    newline_button,
    info_button,
    output_container,
    info_container)

  // Backspace at the start of a row joins it onto the end of the row above.
  const remove = async (): Promise<boolean> => {
    const start_pos = textbox.selectionStart
    const end_pos = textbox.selectionEnd
    if (start_pos === 0 && end_pos === 0) {
      const previous = logic.previous()
      if (previous === undefined) {
        // First row: there is no row above to join. Only an empty first row
        // is removed; a row with text must not be appended to the row below.
        if (textbox.value !== '') {
          return false
        }
        const next = logic.remove()
        if (next === undefined) {
          return false
        }
        next.set_focused()
        next.associate.set_cursor(0)
        return true
      }
      // using textbox.value and not logic.text.get() because the latter might be out of date.
      // The same holds for the row above: its box can show text typed within
      // the debounce delay that its logic text does not have yet.
      const text_to_join = textbox.value
      const previous_text = previous.associate.get_text()
      logic.remove()
      await previous.text.set(`${previous_text}${text_to_join}`)
      previous.set_focused()
      previous.associate.set_cursor(previous_text.length)
      return true
    } else {
      return false
    }
  }

  const split_at_position = (text: string, position: number): [string, string] => {
    return [
      text.substring(0, position),
      text.substring(position),
    ]
  }

  const hide_info = new Editable(true)
  make_hideable(info_container, hide_info)
  info_button.onclick = (event) => {
    hide_info.set(!hide_info.get())
    event.stopPropagation()
  }

  textbox.onkeydown = async (event) => {
    if (event.key === 'Enter') {
      event.preventDefault()
      const cursor_position = assert_exists(textbox.selectionEnd, 'While trying to get cursor position, ArrowUp event called when textbox not focused')
      const [first_part, second_part] = split_at_position(textbox.value, cursor_position)  // using textbox value because text might be out of date because of debouncing!
      const next = logic.then_insert()
      // text.set puts the text into the new row's box before it first awaits,
      // so the focus and the cursor are moved now: keys typed straight after
      // Enter must land at the start of the new row.
      const next_text_set = next.text.set(second_part)
      next.set_focused()
      next.associate.set_cursor(0)
      await next_text_set
      await logic.text.set(first_part)
    } else if (event.key === 'ArrowUp') {
      const cursor_position = assert_exists(textbox.selectionEnd, 'While trying to get cursor position, ArrowUp event called when textbox not focused')
      const p = logic.focus_previous()
      p?.associate.set_cursor(cursor_position)
      event.preventDefault()
    } else if (event.key === 'ArrowDown') {
      const cursor_position = assert_exists(textbox.selectionEnd, 'While trying to get cursor position, ArrowDown event called when textbox not focused')
      const n = logic.focus_next()
      n?.associate.set_cursor(cursor_position)
      event.preventDefault()
    } else if (event.key === 'Backspace') {
      if (await remove()) {
        event.preventDefault()
      }
    }
  }

  // Neither button's click may reach the row's own click handler below: it
  // would focus the clicked row again, and after a delete that row is gone.
  delete_button.onclick = (event) => {
    event.stopPropagation()
    logic.remove()
  }

  newline_button.onclick = (event) => {
    event.stopPropagation()
    logic.then_insert().set_focused()
  }

  logic.has_siblings.watch((has_siblings) => {
    delete_button.disabled = !has_siblings
  })

  const call_display_func = async (f: (output: ParseOutput) => Promise<Element>, output: ParseOutput): Promise<Element> => {
    try {
      return await f(output)
    } catch (e: any) {
      console.error(e)
      return el('span', { class: 'error' }, `Exception! ${e.message}`)
    }
  }

  logic.on_state_change(async (state) => {
    if (state.tag === 'pending') {
      // Keep the previous output on screen (dimmed by the 'updating' class)
      // while the debounced parse is pending. The parent block has already
      // been invalidated.
      return
    }
    const state_at_start = logic.get_output()
    output_container.innerHTML = ''
    output_container.style.display = 'none'
    error_info_container.innerHTML = ''

    if (state.tag === 'parsed') {
      // The following call is resulting in an exception and I think I know why.
      // It looks as if z3 is getting angry because we're trying to evaluate multiple expressions simultaneously.
      // Javascript code is single-threaded, but webassembly is not, and Z3 doesn't like running multiple promises at the same time.
      // Some kind of queuing system to wrap z3 is necessary.
      // LAME.
      const output_element = await call_display_func(display, state.output)
      if (logic.get_output() !== state_at_start) {
        return
      }
      output_container.appendChild(output_element)
      output_container.style.display = 'inline'
      info_button.value = INFO_MESSAGE_OKAY
      info_button.classList.remove('error')
    } else if (state.tag === 'error') {
      info_button.value = 'Syntax error (not a wff).'
      info_button.classList.add('error')
      // Shown at the top of the help panel that this button opens.
      error_info_container.textContent = describe_parse_error(state.message)
    } else if (state.tag === 'nothing') {
      info_button.value = INFO_MESSAGE_EMPTY
      info_button.classList.remove('error')
    } else {
      fallthrough('split_input.logic.on_state_change', state)
    }
  }).call().catch(() => {
    throw new Error('Shouldn\'t have an error!')
  })

  const mark_row_pending = (): void => {
    output_container.classList.add('updating')
    logic.mark_pending().catch((e) => {
      throw new Error(`Unable to invalidate pending input! ${e.message}`)
    })
  }

  textbox.addEventListener('input', debounce(DEFAULT_DEBOUNCE_MS, {
    lead: mark_row_pending,
    trail: () => {
      output_container.classList.remove('updating')
      // Enter, a join or a paste may have set the row's text since the
      // leading edge. When the row is not pending and already holds what the
      // box shows there is nothing to do, and setting the same text again
      // would count as a change and discard a model found in the meantime.
      if (logic.get_output().tag !== 'pending' && textbox.value === logic.text.get()) {
        return
      }
      logic.text.set(textbox.value)
        .catch((e) => {
          throw new Error(`Should not throw! ${e.message}`)
        })
    },
  }))

  // The leading edge above marks the row pending once per burst of typing.
  // If the row's text is set in the middle of a burst (Enter, a join, a
  // paste), that ends the pending state while the box can go on changing, so
  // every later keystroke of the burst marks the row pending again: the row
  // must never count as parsed while its box shows something else.
  textbox.addEventListener('input', () => {
    if (logic.get_output().tag !== 'pending') {
      mark_row_pending()
    }
  })

  textbox.addEventListener('input', () => {
    if (textbox.value.length < placeholder_text.length) {
      textbox.style.width = `${placeholder_text.length}ch`
    } else {
      textbox.style.width = `${textbox.value.length}ch`
    }
  })

  logic.text.watch(async (text) => {
    textbox.value = text
    if (textbox.value.length < placeholder_text.length) {
      textbox.style.width = `${placeholder_text.length}ch`
    } else {
      textbox.style.width = `${textbox.value.length}ch`
    }
  })

  const get_text = (): string => textbox.value

  const sync = async (): Promise<void> => {
    // While a keystroke's debounce is pending, its trailing edge does this.
    if (logic.get_output().tag !== 'pending' && textbox.value !== logic.text.get()) {
      await logic.text.set(textbox.value)
    }
  }

  // Pasted text with several lines becomes one row per line; the browser
  // would join the lines with spaces into this one row.
  const paste_lines = async (lines: string[]): Promise<void> => {
    const start_pos = textbox.selectionStart ?? textbox.value.length
    const end_pos = textbox.selectionEnd ?? start_pos
    const before = textbox.value.substring(0, start_pos)
    const after = textbox.value.substring(end_pos)
    const pasted_rows = [logic]
    for (let index = 1; index < lines.length; index++) {
      pasted_rows.push(assert_exists(pasted_rows[index - 1]).then_insert(false))
    }
    const last_row = assert_exists(pasted_rows[pasted_rows.length - 1])
    // As in a file load, a pasted line loses the white space at the edges of
    // its row, and a row left with white space only is empty: it would be a
    // syntax error that keeps Find Model disabled.
    const row_text = (text: string): string => text.trim() === '' ? '' : text
    const first_line = assert_exists(lines[0])
    const first_pasted = before === '' ? first_line.trim() : first_line.trimEnd()
    const last_line = assert_exists(lines[lines.length - 1])
    const last_pasted = after === '' ? last_line.trim() : last_line.trimStart()
    const last_text = row_text(`${last_pasted}${after}`)
    await logic.text.set(row_text(`${before}${first_pasted}`))
    for (let index = 1; index < lines.length - 1; index++) {
      await assert_exists(pasted_rows[index]).text.set(assert_exists(lines[index]).trim())
    }
    await last_row.text.set(last_text)
    last_row.set_focused()
    last_row.associate.set_cursor(Math.min(last_pasted.length, last_text.length))
  }

  textbox.addEventListener('paste', (event) => {
    const pasted = event.clipboardData?.getData('text/plain')
    if (pasted === undefined) {
      return
    }
    // A single line break at the very end does not start another row.
    const lines = pasted.replace(/(\r\n|\r|\n)$/, '').split(LINE_BREAK)
    if (lines.length < 2) {
      return
    }
    event.preventDefault()
    paste_lines(lines).catch((e) => {
      throw new Error(`Unable to paste lines! ${e.message}`)
    })
  })

  textbox.onfocus = () => {
    element.classList.add('focused')
    // Keep the block's focused row in step with the keyboard focus (Tab, or
    // a click straight into the box), so that the arrow keys start from it.
    logic.set_focused()
  }

  textbox.onblur = () => {
    element.classList.remove('focused')
  }

  logic.on_focus((is_focused) => {
    if (is_focused) {
      textbox.focus()
    } else {
      textbox.blur()
    }
  })

  element.onclick = () => {
    logic.set_focused()
  }

  const set_cursor = (position: number): void => {
    if (position < 0) {
      textbox.setSelectionRange(textbox.value.length, textbox.value.length)
    } else {
      textbox.setSelectionRange(position, position)
    }
  }

  // const refresh_display = () => {
  //   logic.text.set(textbox.value)
  // }

  return {
    element,
    set_cursor,
    get_text,
    sync,
  }
}

const split_input_block = <ParseOutput extends {}>(
  block_logic: InputBlockLogic<ParseOutput, SplitInput>,
  // display: (output: ParseOutput) => Element,
): InputBlock => {
  const split_inputs_container = el('div', {})
  const parent = el('div', { class: 'split-input-block' }, split_inputs_container)

  block_logic.on_insert((to_insert, lead) => {
    if (lead === undefined) {
      split_inputs_container.insertAdjacentElement('afterbegin', to_insert.associate.element)
    } else {
      lead.associate.element.insertAdjacentElement('afterend', to_insert.associate.element)
    }
  })

  block_logic.on_remove((to_remove) => {
    to_remove.associate.element.remove()
  })

  block_logic.insert_input_after(undefined)

  // The rows' logic must always hold what their boxes show. Text can reach a
  // box without an 'input' event when the browser restores form state on
  // history navigation, so re-read every box when the page is shown and
  // whenever the page is used: any press of a pointer or a key and any move
  // of the keyboard focus, which includes the ones that lead to Find Model.
  // A row that is re-read updates the block's output before sync_all
  // returns, and so before the click that the press produces.
  const sync_all = () => {
    for (const input of block_logic.get_inputs()) {
      input.associate.sync().catch((e) => {
        throw new Error(`Unable to sync a row with its textbox! ${e.message}`)
      })
    }
  }
  window.addEventListener('pageshow', sync_all)
  window.addEventListener('focusin', sync_all)
  window.addEventListener('pointerdown', sync_all, true)
  window.addEventListener('keydown', sync_all, true)

  return {
    element: parent,
    set_fields: (fields) => block_logic.set_fields(fields),
    set_disabled: disabler_for_all_children(parent),
  }
}

// Disables or re-enables every control inside e. Re-enabling touches only the
// controls this function disabled, so a control that was already disabled
// for its own reason (the lone row's delete button) stays disabled.
const disabler_for_all_children = (e: HTMLElement): ((disabled: boolean) => void) => {
  const disabled_here = new Set<HTMLInputElement | HTMLTextAreaElement>()
  return (disabled) => {
    if (disabled) {
      for (const control of [...e.getElementsByTagName('input'), ...e.getElementsByTagName('textarea')]) {
        if (!control.disabled) {
          control.disabled = true
          disabled_here.add(control)
        }
      }
    } else {
      for (const control of disabled_here) {
        control.disabled = false
      }
      disabled_here.clear()
    }
  }
}

const batch_input_block = <ParseOutput extends {}>(
  batch_logic: BatchInputLogic<ParseOutput, SplitInput>,
  placeholder_text: string,
  test_ids: TestId.GenericMultiInputTestIds,
): InputBlock => {
  const textbox = tel(test_ids.batch.textbox, 'textarea', { placeholder: placeholder_text, style: 'display: block; border-radius: 0.4em;', rows: '10', cols: '50', autocomplete: 'off' }) as HTMLTextAreaElement
  const parse_button = button('⇩ Parse', { style: 'margin-right: 0.4em;' }, test_ids.batch.parse)

  parse_button.onclick = async () => {
    // Parse what the box shows (the buffer misses text that arrived without
    // an 'input' event), and leave the rows alone when the box is blank.
    batch_logic.text.set(textbox.value)
    if (textbox.value.trim() === '') {
      return
    }
    await batch_logic.send()
    batch_logic.text.set('')
    textbox.value = ''
  }

  // textbox.addEventListener('input', debounce(DEFAULT_DEBOUNCE_MS, {
  //   trail: () => {
  //     batch_logic.text.set(textbox.value)
  //   },
  // }))
  textbox.addEventListener('input', () => {
    batch_logic.text.set(textbox.value)
  })

  const element = el('div', { class: 'batch-input', style: 'width: fit-content;' },
    textbox,
    el('span', { style: 'display: flex; margin-top: 0.4em;' },
      parse_button,
      // sync_status_container,
    ),
  )
  return {
    element,
    set_fields: async (fields) => {
      const text = fields.join('\n')
      batch_logic.text.set(text)
      textbox.value = text
    },
    set_disabled: disabler_for_all_children(element),
  }
}

const button = (label: string, attrs: Record<string, string> = {}, test_id?: string): HTMLButtonElement => {
  if (test_id === undefined) {
    return el('input', { ...attrs, type: 'button', value: label }) as HTMLButtonElement
  } else {
    return tel(test_id, 'input', { ...attrs, type: 'button', value: label }) as HTMLButtonElement
  }
}

export const generic_input_block = <ParseOutput extends {}>(
  block: InputBlockLogic<ParseOutput, SplitInput>,
  batch_placeholder_text: string,
  test_ids: TestId.GenericMultiInputTestIds,
  extra_toolbar_buttons: HTMLElement[] = [],
): InputBlock => {
  const batch_logic = new BatchInputLogic(block)
  const batch_block = batch_input_block(batch_logic, batch_placeholder_text, test_ids)
  const split_block = split_input_block(block)

  const file_loader = el('input', { type: 'file', style: 'display: none;' }) as HTMLInputElement
  const load_button = button('Load From File', { style: 'margin-right: 0.4em;' })
  const save_button = button('Save to File')
  const copy_button = button('Copy to Clipboard', { style: 'margin-left: 0.4em;' })
  const copy_message_container = el('span', { style: 'margin-left: 0.4em;', class: 'copy-message' }, 'Copied Constraints!')
  const show_batch_button = button('', {}, test_ids.toggle)

  const clear_button = button('Clear', { style: 'margin-left: 0.4em;' })
  clear_button.onclick = async () => {
    await block.set_fields([''])
  }

  const show_batch_block = new Editable(true)
  make_hideable(batch_block.element, show_batch_block)
  show_batch_button.onclick = () => {
    show_batch_block.set(!show_batch_block.get())
  }
  show_batch_block.watch((show) => {
    if (show) {
      show_batch_button.value = 'Show Batch Input'
    } else {
      show_batch_button.value = 'Hide Batch Input'
    }
  }).call()

  load_button.onclick = () => {
    file_loader.click()
  }

  // What the rows show now. block.get_fields() lags the boxes by the debounce
  // delay, so text typed just before Save or Copy would be left out.
  const shown_fields = (): string[] => [...block.get_inputs()].map((input) => input.associate.get_text())

  save_button.onclick = () => {
    const combined_fields = shown_fields().join('\n')
    download(combined_fields, 'constraints.txt', 'text/plain')
  }

  let copy_message_animation_timer: ReturnType<typeof setTimeout> | undefined = undefined
  copy_button.onclick = async () => {
    const all_text = shown_fields().join('\n')
    try {
      await navigator.clipboard.writeText(all_text)
      copy_message_container.textContent = 'Copied Constraints!'
      copy_message_container.classList.add('show')
      copy_button.disabled = true
      copy_message_animation_timer = setTimeout(() => {
        copy_message_container.classList.remove('show')
        copy_button.disabled = false
        clearTimeout(copy_message_animation_timer)
      }, 800)  // This value needs to align with animation-duration in .copy-message.show!
    } catch (e: any) {
      copy_message_container.textContent = `Copy failed: ${e.message ?? String(e)}`
      copy_message_container.classList.add('show')
    }
  }

  file_loader.onchange = async () => {
    const files = assert_exists(file_loader.files, 'file_loader.files is null!')
    assert(files.length === 1, `Number of files in file_loader != 1!\nactually: ${files.length}`)
    const f = assert_exists(files[0], 'files[0] is null!')
    try {
      batch_logic.text.set(await f.text())
      await batch_logic.send()
      // The file's text now lives in the rows. Clear the batch buffer and box
      // so a later Parse click cannot re-send the file over the user's edits.
      await batch_block.set_fields([''])
    } finally {
      // Always reset, or choosing the same file again fires no 'change'.
      file_loader.value = ''
    }
  }

  const element = tel(test_ids.id, 'div', { class: 'generic-input-block' },
    file_loader,
    el('div', { style: 'width: fit-content;' },
      el('div', { style: 'margin-bottom: 0.4em;' },
        load_button,
        show_batch_button,
        clear_button,
        ...extra_toolbar_buttons,
      ),
      batch_block.element,
    ),
    split_block.element,
    el('div', { style: 'margin-top: 0.4em;' },
      save_button,
      el('span', {}, copy_button, copy_message_container)),
  )
  return {
    element,
    set_fields: async (fields) => {
      await batch_block.set_fields(fields)
      await split_block.set_fields(fields)
    },
    set_disabled: disabler_for_all_children(element),
  }
}

// type Constraint = PrSat['Constraint']
// const block_logic = new InputBlockLogic<Constraint, SplitInput>(
//   parse_constraint,
//   (logic) => split_input(logic, constraint_to_html, CONSTRAINT_INPUT_PLACEHOLDER))

// const generic_block = generic_input_block(block_logic, BATCH_CONSTRAINT_INPUT_PLACEHOLDER)
// root.append(generic_block.element)
