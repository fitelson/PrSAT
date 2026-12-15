// @vitest-environment jsdom
// Regressions for the December 2026 code review of the constraint-row block
// (display_logic.ts, block_playground.ts, prsat_to_html.ts).
import { beforeEach, describe, expect, test, vi } from 'vitest'
import { parse_constraint, assert_parse_real_expr } from './parser'
import { BatchInputLogic, InputBlockLogic } from './display_logic'
import { describe_parse_error, generic_input_block, split_input, SplitInput, InputBlock } from './block_playground'
import { constraint_to_html, real_expr_to_html } from './prsat_to_html'
import { DEFAULT_DEBOUNCE_MS } from './constants'
import { constraint_builder, real_expr_builder } from './pr_sat'
import { PrSat } from './types'
import * as TestId from '../tests/test_ids'

type Constraint = PrSat['Constraint']
type RealExpr = PrSat['RealExpr']

const sleep = (ms: number): Promise<void> => new Promise((resolve) => setTimeout(resolve, ms))

describe('row logic (display_logic.ts)', () => {
  const make_block = () => new InputBlockLogic(parse_constraint, () => undefined)
  const texts = <Associate>(block: InputBlockLogic<Constraint, Associate>) => block.get_fields()

  test('a new row takes the focus only after it is in the list', () => {
    // The page puts a row's element into the document from the insert
    // watcher; focusing before that is a no-op and drops the keyboard focus.
    const attached = new Set<unknown>()
    const focused_while_attached: boolean[] = []
    const block: InputBlockLogic<Constraint, undefined> = new InputBlockLogic<Constraint, undefined>(parse_constraint, (logic) => {
      logic.on_focus((is_focused) => {
        if (is_focused) {
          focused_while_attached.push(attached.has(logic))
        }
      })
      return undefined
    })
    block.on_insert((inserted) => { attached.add(inserted) })
    const first = block.insert_input_after(undefined)
    const second = block.insert_input_after(first)
    expect(second.is_focused.get()).toBe(true)
    expect(focused_while_attached).toEqual([true, true])
  })

  test('a removed row cannot become the focused one, and the arrow keys keep working', () => {
    const block = make_block()
    const a = block.insert_input_after(undefined)
    const b = block.insert_input_after(a)
    const c = block.insert_input_after(b)
    a.set_focused()
    b.remove()
    // The delete button's click used to bubble to the row and do this:
    b.set_focused()
    expect(a.is_focused.get()).toBe(true)
    expect(() => block.focus_next()).not.toThrow()
    expect(c.is_focused.get()).toBe(true)
    expect(() => block.focus_previous()).not.toThrow()
    expect(a.is_focused.get()).toBe(true)
  })

  test('set_fields does not move the focus to the rows it adds', async () => {
    const block = make_block()
    const first = block.insert_input_after(undefined)
    expect(first.is_focused.get()).toBe(true)
    await block.set_fields(['Pr(A) > 0', 'Pr(B) > 0', 'Pr(C) > 0'])
    expect(texts(block)).toEqual(['Pr(A) > 0', 'Pr(B) > 0', 'Pr(C) > 0'])
    expect(first.is_focused.get()).toBe(true)
  })

  test('set_fields calls do not interleave (Clear during a slow file load)', async () => {
    // Rows whose display is slow, like the Evaluate rows.
    const block: InputBlockLogic<Constraint, undefined> = new InputBlockLogic<Constraint, undefined>(parse_constraint, (logic) => {
      logic.on_state_change(async () => { await sleep(1) })
      return undefined
    })
    block.insert_input_after(undefined)
    const lines = Array.from({ length: 30 }, (_, i) => `Pr(A) > ${i}`)
    const load = block.set_fields(lines)
    await sleep(8)
    const clear = block.set_fields([''])
    await expect(load).resolves.toBeUndefined()
    await expect(clear).resolves.toBeUndefined()
    expect(texts(block)).toEqual([''])
    // And the block still works afterwards.
    await block.set_fields(['Pr(A) > 0', 'Pr(B) > 0'])
    expect(texts(block)).toEqual(['Pr(A) > 0', 'Pr(B) > 0'])
    expect(block.get_output()?.length).toBe(2)
  })

  test('set_fields survives a row being removed while it is running', async () => {
    const block: InputBlockLogic<Constraint, undefined> = new InputBlockLogic<Constraint, undefined>(parse_constraint, (logic) => {
      logic.on_state_change(async () => { await sleep(1) })
      return undefined
    })
    block.insert_input_after(undefined)
    const load = block.set_fields(Array.from({ length: 20 }, (_, i) => `Pr(A) > ${i}`))
    await sleep(8)
    const rows = [...block.get_inputs()]
    rows[rows.length - 1].remove()
    await expect(load).resolves.toBeUndefined()
  })

  test.each([
    ['LF', 'Pr(A) > 0\nPr(B) > 0'],
    ['CRLF', 'Pr(A) > 0\r\nPr(B) > 0'],
    ['CR only', 'Pr(A) > 0\rPr(B) > 0'],
  ])('batch text with %s line endings gives one row per line', async (_name, text) => {
    const block = make_block()
    block.insert_input_after(undefined)
    const batch = new BatchInputLogic(block)
    batch.text.set(text)
    await batch.send()
    expect(texts(block)).toEqual(['Pr(A) > 0', 'Pr(B) > 0'])
    expect(block.get_output()?.length).toBe(2)
  })
})

describe('describe_parse_error', () => {
  // The messages are in the format parser.ts produces.
  test('keeps a specific message, without the parser\'s column', () => {
    // The column is where the parser stopped, which is past the exponent
    // (for `Pr(A)^x = 1` it is the column of the `=`).
    expect(describe_parse_error('At column 9\nexponent must be an integer literal')).toBe('Exponent must be an integer literal.')
  })
  test('passes a message without a column through', () => {
    expect(describe_parse_error('Input is too long or too deeply nested to parse.')).toBe('Input is too long or too deeply nested to parse.')
  })
  test('says nothing when the parser only lists the tokens it expected', () => {
    expect(describe_parse_error("At column 6\nexpected '&' ')' '->' '/\\' '<->' '<>' '>' '\\/' 'v' '|' '→' '↔' '∨'")).toBe('')
  })
  test('the parser still reports a bad exponent in that format', () => {
    const [ok, message] = parse_constraint('Pr(A)^x = 1')
    expect(ok).toBe(false)
    expect(describe_parse_error(message as string)).toMatch(/^Exponent .*\.$/)
    expect(describe_parse_error(message as string)).not.toMatch(/column/i)
  })
})

describe('row block on a page (block_playground.ts)', () => {
  let block: InputBlockLogic<Constraint, SplitInput>
  let view: InputBlock
  let saved: string[]

  const boxes = (): HTMLInputElement[] => [...view.element.querySelectorAll<HTMLInputElement>('input.text')]
  const shown = (): string[] => boxes().map((b) => b.value)
  const by_value = (value: string): HTMLInputElement => {
    const found = [...view.element.querySelectorAll<HTMLInputElement>('input[type=button]')].filter((b) => b.value === value)
    expect(found.length).toBeGreaterThan(0)
    return found[0]
  }
  const row_button = (row: number, cls: 'close' | 'newline'): HTMLInputElement =>
    view.element.querySelectorAll<HTMLInputElement>(`.single-input input.${cls}`)[row]
  // What a user's typing does: the value changes and an 'input' event fires.
  const type_into = (box: HTMLInputElement, text: string): void => {
    box.focus()
    box.value = text
    box.setSelectionRange(text.length, text.length)
    box.dispatchEvent(new Event('input', { bubbles: true }))
  }
  const press = (box: HTMLInputElement, key: string): void => {
    box.dispatchEvent(new KeyboardEvent('keydown', { key, bubbles: true, cancelable: true }))
  }
  const settle = (): Promise<void> => sleep(DEFAULT_DEBOUNCE_MS + 60)

  beforeEach(() => {
    document.body.innerHTML = ''
    const test_ids = TestId.generic_multi_input('constraints')
    block = new InputBlockLogic<Constraint, SplitInput>(
      parse_constraint,
      (logic) => split_input(logic, async (c) => constraint_to_html(c, true), 'placeholder', test_ids.split))
    view = generic_input_block(block, 'batch placeholder', test_ids)
    document.body.appendChild(view.element)
    saved = []
    // jsdom has no object URLs; record what Save to File would write.
    const blob_text = new Map<string, string>()
    URL.createObjectURL = (blob: Blob | MediaSource): string => {
      const url = `blob:test-${blob_text.size}`
      void (blob as Blob).text().then((t) => { saved.push(t) })
      blob_text.set(url, '')
      return url
    }
    URL.revokeObjectURL = () => {}
  })

  test('text put into a row without an input event is picked up when the page is shown', async () => {
    // This is what a browser's form-state restoration does after Back.
    boxes()[0].value = 'Pr(A) = 1'
    expect(block.get_fields()).toEqual([''])
    window.dispatchEvent(new Event('pageshow'))
    await sleep(0)
    expect(block.get_fields()).toEqual(['Pr(A) = 1'])
    expect(block.get_output()?.length).toBe(1)
  })

  test('text put into a row without an input event is picked up when the block is used', async () => {
    boxes()[0].value = 'Pr(A) = 1'
    // The reviewer's path: add a row with the row's button, type there.
    row_button(0, 'newline').dispatchEvent(new Event('pointerdown', { bubbles: true }))
    row_button(0, 'newline').click()
    await sleep(0)
    type_into(boxes()[1], 'Pr(A) = 0')
    await settle()
    expect(shown()).toEqual(['Pr(A) = 1', 'Pr(A) = 0'])
    expect(block.get_fields()).toEqual(shown())
    expect(block.get_output()?.length).toBe(2)
  })

  test('row boxes and the batch box opt out of browser form restoration', () => {
    expect(boxes()[0].getAttribute('autocomplete')).toBe('off')
    expect(view.element.querySelector('textarea')?.getAttribute('autocomplete')).toBe('off')
  })

  test('Enter moves the keyboard focus to the new row', async () => {
    type_into(boxes()[0], 'Pr(A) > 0')
    press(boxes()[0], 'Enter')
    // Synchronously: the very next keystroke must already go to the new row.
    expect(boxes().length).toBe(2)
    expect(document.activeElement).toBe(boxes()[1])
    await settle()
    expect(shown()).toEqual(['Pr(A) > 0', ''])
    expect(document.activeElement).toBe(boxes()[1])
  })

  test('Enter in the middle of a row splits it and puts the cursor at the start of the new row', async () => {
    type_into(boxes()[0], 'Pr(A) > 0Pr(B) > 0')
    boxes()[0].setSelectionRange(9, 9)
    press(boxes()[0], 'Enter')
    expect(document.activeElement).toBe(boxes()[1])
    expect(boxes()[1].selectionStart).toBe(0)
    await settle()
    expect(shown()).toEqual(['Pr(A) > 0', 'Pr(B) > 0'])
    expect(block.get_fields()).toEqual(shown())
  })

  test('the newline button focuses the new row, not the clicked one', async () => {
    type_into(boxes()[0], 'Pr(A) > 0')
    await settle()
    row_button(0, 'newline').click()
    expect(boxes().length).toBe(2)
    expect(document.activeElement).toBe(boxes()[1])
  })

  test('after a row is deleted with its button the arrow keys still work', async () => {
    await block.set_fields(['Pr(A) > 0', 'Pr(B) > 0', 'Pr(C) > 0'])
    row_button(1, 'close').click()
    expect(shown()).toEqual(['Pr(A) > 0', 'Pr(C) > 0'])
    // Keyboard focus (Tab) into the second row, then ArrowUp.
    boxes()[1].focus()
    expect(() => press(boxes()[1], 'ArrowUp')).not.toThrow()
    expect(document.activeElement).toBe(boxes()[0])
  })

  test('the arrow keys start from the row that has the keyboard focus', async () => {
    await block.set_fields(['Pr(A) > 0', 'Pr(B) > 0', 'Pr(C) > 0'])
    boxes()[2].focus()
    boxes()[0].focus()
    press(boxes()[0], 'ArrowDown')
    expect(document.activeElement).toBe(boxes()[1])
    boxes()[2].focus()
    press(boxes()[2], 'ArrowUp')
    expect(document.activeElement).toBe(boxes()[1])
  })

  test('re-enabling the block leaves the lone row\'s delete button disabled', async () => {
    type_into(boxes()[0], 'Pr(A) > 1/2')
    await settle()
    expect(row_button(0, 'close').disabled).toBe(true)
    view.set_disabled(true)
    expect(boxes()[0].disabled).toBe(true)
    view.set_disabled(false)
    expect(boxes()[0].disabled).toBe(false)
    expect(by_value('Clear').disabled).toBe(false)
    expect(row_button(0, 'close').disabled).toBe(true)
  })

  test('Parse with a blank batch box leaves the rows alone', async () => {
    await block.set_fields(['Pr(A) > 0', 'Pr(B) > 0'])
    by_value('⇩ Parse').click()
    await sleep(0)
    expect(shown()).toEqual(['Pr(A) > 0', 'Pr(B) > 0'])
    const batch_box = view.element.querySelector('textarea') as HTMLTextAreaElement
    batch_box.value = '   \n  '
    by_value('⇩ Parse').click()
    await sleep(0)
    expect(shown()).toEqual(['Pr(A) > 0', 'Pr(B) > 0'])
  })

  test('Parse uses the text the batch box shows, even without an input event', async () => {
    await block.set_fields(['Pr(C) > 0'])
    const batch_box = view.element.querySelector('textarea') as HTMLTextAreaElement
    batch_box.value = 'Pr(A) = 1\rPr(B) = 1'
    by_value('⇩ Parse').click()
    await sleep(10)
    expect(shown()).toEqual(['Pr(A) = 1', 'Pr(B) = 1'])
    expect(batch_box.value).toBe('')
  })

  test('Backspace at the start of a row joins onto the text the row above shows', async () => {
    await block.set_fields(['', ''])
    // Typed within the debounce delay: the logic text of row 1 is still ''.
    type_into(boxes()[0], 'Pr(A) > 0')
    boxes()[1].focus()
    boxes()[1].setSelectionRange(0, 0)
    press(boxes()[1], 'Backspace')
    await settle()
    expect(shown()).toEqual(['Pr(A) > 0'])
    expect(block.get_fields()).toEqual(['Pr(A) > 0'])
  })

  // A model belongs to one output of the block, so a new output (a new array)
  // discards it. Setting a row's text again to what it already is must not
  // produce one.
  const outputs_seen = (): { count: number } => {
    const seen = { count: 0 }
    block.on_ready(() => { seen.count++ })
    return seen
  }

  test('Enter inside the debounce delay sets the row once: the trailing edge leaves the block\'s output alone', async () => {
    type_into(boxes()[0], 'Pr(A) > 0')
    press(boxes()[0], 'Enter')
    await sleep(20)
    expect(block.get_fields()).toEqual(['Pr(A) > 0', ''])
    const output = block.get_output()
    expect(output?.length).toBe(1)
    const seen = outputs_seen()
    await settle()
    expect(seen.count).toBe(0)
    expect(block.get_output()).toBe(output)
    expect(view.element.querySelector('.updating')).toBeNull()
  })

  test('a join inside the debounce delay sets the row above once', async () => {
    await block.set_fields(['', ''])
    type_into(boxes()[0], 'Pr(A) > 0')
    boxes()[1].focus()
    boxes()[1].setSelectionRange(0, 0)
    press(boxes()[1], 'Backspace')
    await sleep(20)
    expect(block.get_fields()).toEqual(['Pr(A) > 0'])
    const output = block.get_output()
    expect(output?.length).toBe(1)
    const seen = outputs_seen()
    await settle()
    expect(seen.count).toBe(0)
    expect(block.get_output()).toBe(output)
  })

  test('a row typed into after a join, inside the same delay, is pending at once', async () => {
    await block.set_fields(['', ''])
    type_into(boxes()[0], 'Pr(A) > 0')
    boxes()[1].focus()
    boxes()[1].setSelectionRange(0, 0)
    press(boxes()[1], 'Backspace')
    await sleep(20)
    // The join has set the row's text, which ended its pending state.
    expect(block.get_output()?.length).toBe(1)
    // More typing in the same burst: the debounce has no new leading edge.
    type_into(boxes()[0], 'Pr(A) > 0 & Pr(A) < 0')
    // The block must not go on offering the old `Pr(A) > 0` as its output.
    expect(block.get_output()).toBeUndefined()
    await settle()
    expect(block.get_fields()).toEqual(['Pr(A) > 0 & Pr(A) < 0'])
    expect(block.get_output()?.length).toBe(1)
  })

  test('text put into a row without an input event is picked up by a press, a key or a focus move anywhere on the page', () => {
    // Find Model is outside the block.
    const outside = document.createElement('input')
    outside.type = 'button'
    document.body.appendChild(outside)
    boxes()[0].value = 'Pr(A) = 1'
    outside.dispatchEvent(new Event('pointerdown', { bubbles: true }))
    // No await: the output is there before the click that follows the press.
    expect(block.get_fields()).toEqual(['Pr(A) = 1'])
    expect(block.get_output()?.length).toBe(1)
    boxes()[0].value = 'Pr(A) = 1 & Pr(B) = 1'
    outside.dispatchEvent(new Event('focusin', { bubbles: true }))
    expect(block.get_fields()).toEqual(['Pr(A) = 1 & Pr(B) = 1'])
    // Text that is not a constraint withdraws the output.
    boxes()[0].value = 'Pr(A) = '
    outside.dispatchEvent(new KeyboardEvent('keydown', { key: 'Enter', bubbles: true }))
    expect(block.get_fields()).toEqual(['Pr(A) = '])
    expect(block.get_output()).toBeUndefined()
  })

  test('Save to File writes the text the rows show, not the debounced text', async () => {
    type_into(boxes()[0], 'Pr(A) >= 1/2')
    await settle()
    type_into(boxes()[0], 'Pr(A) >= 1/2 + 1/10')
    by_value('Save to File').click()
    await sleep(20)
    expect(saved).toEqual(['Pr(A) >= 1/2 + 1/10'])
  })

  test('Copy to Clipboard copies the text the rows show, not the debounced text', async () => {
    const write_text = vi.fn(async (_text: string) => {})
    Object.defineProperty(navigator, 'clipboard', { value: { writeText: write_text }, configurable: true })
    type_into(boxes()[0], 'Pr(A) >= 1/2')
    await settle()
    type_into(boxes()[0], 'Pr(A) >= 1/2 + 1/10')
    by_value('Copy to Clipboard').click()
    await sleep(0)
    expect(write_text).toHaveBeenCalledWith('Pr(A) >= 1/2 + 1/10')
  })

  const paste = (box: HTMLInputElement, text: string): boolean => {
    const event = new Event('paste', { bubbles: true, cancelable: true })
    Object.defineProperty(event, 'clipboardData', { value: { getData: () => text } })
    return box.dispatchEvent(event)
  }

  test('pasting several lines into a row gives one row per line', async () => {
    boxes()[0].focus()
    const not_cancelled = paste(boxes()[0], 'Pr(A) > 0\nPr(B) > 0\r\nPr(C) > 0\rPr(D) > 0\n')
    expect(not_cancelled).toBe(false)
    await sleep(10)
    expect(shown()).toEqual(['Pr(A) > 0', 'Pr(B) > 0', 'Pr(C) > 0', 'Pr(D) > 0'])
    expect(block.get_fields()).toEqual(shown())
    expect(block.get_output()?.length).toBe(4)
    expect(document.activeElement).toBe(boxes()[3])
  })

  test('pasting several lines in the middle of a row keeps the text around the cursor', async () => {
    await block.set_fields(['Pr(A) > 0', 'Pr(Z) > 0'])
    boxes()[0].focus()
    boxes()[0].setSelectionRange(5, 5)
    paste(boxes()[0], ' > 1/2\nPr(B')
    await sleep(10)
    expect(shown()).toEqual(['Pr(A) > 1/2', 'Pr(B > 0', 'Pr(Z) > 0'])
    expect(boxes()[1].selectionStart).toBe(4)
  })

  test('pasted lines lose the white space at their edges, and a blank line gives an empty row', async () => {
    boxes()[0].focus()
    paste(boxes()[0], '  Pr(A) > 0  \n\n\tPr(B) > 0\n   \n')
    await sleep(10)
    expect(shown()).toEqual(['Pr(A) > 0', '', 'Pr(B) > 0', ''])
    // No row is a syntax error, so the block has an output.
    expect(block.get_output()?.length).toBe(2)
    expect(boxes()[3].selectionStart).toBe(0)
  })

  test('a paste that leaves only white space in its last row leaves that row empty', async () => {
    type_into(boxes()[0], 'Pr(A) > 0  ')
    await settle()
    boxes()[0].setSelectionRange(9, 9)
    paste(boxes()[0], ' & Pr(B) > 0  \n  ')
    await sleep(10)
    expect(shown()).toEqual(['Pr(A) > 0 & Pr(B) > 0', ''])
    expect(block.get_output()?.length).toBe(1)
  })

  test('pasting one line (with or without a final line break) is left to the browser', () => {
    boxes()[0].focus()
    expect(paste(boxes()[0], 'Pr(A) > 0')).toBe(true)
    expect(paste(boxes()[0], 'Pr(A) > 0\n')).toBe(true)
    expect(boxes().length).toBe(1)
  })

  test('a block can give its rows their own help text', () => {
    const test_ids = TestId.generic_multi_input('eval')
    const eval_block = new InputBlockLogic<Constraint, SplitInput>(
      parse_constraint,
      (logic) => split_input(logic, async (c) => constraint_to_html(c, true), 'placeholder', test_ids.split, 'Help for expressions.'))
    const eval_view = generic_input_block(eval_block, 'batch placeholder', test_ids)
    expect(eval_view.element.querySelector('.input-instructions')?.textContent).toContain('Help for expressions.')
    // The default is the constraint help.
    expect(view.element.querySelector('.input-instructions')?.textContent).toContain('[Constraint]')
  })

  test('the parser\'s specific message for a syntax error is shown in the row\'s help panel', async () => {
    const error_text = () => view.element.querySelector('.input-instructions .error')?.textContent
    type_into(boxes()[0], 'Pr(A)^x = 1')
    await settle()
    expect(error_text()).toMatch(/^Exponent /)
    expect(error_text()).not.toMatch(/column/i)
    // A generic syntax error adds nothing to the panel, as before.
    type_into(boxes()[0], 'Pr(A ∧ B) = 1')
    await settle()
    expect(error_text()).toBe('')
    type_into(boxes()[0], 'Pr(A & B) = 1')
    await settle()
    expect(error_text()).toBe('')
  })
})

describe('preview of long sums (prsat_to_html.ts)', () => {
  const depth = (e: Element): number => {
    let deepest = 0
    // Iterative, so the measurement itself cannot overflow the stack.
    const stack: [Element, number][] = [[e, 1]]
    while (stack.length > 0) {
      const [current, d] = stack.pop() as [Element, number]
      deepest = Math.max(deepest, d)
      for (const child of current.children) {
        stack.push([child, d + 1])
      }
    }
    return deepest
  }

  // The trees are built by hand (as the parser builds them, nested to the
  // left) so that the test does not depend on how long a line the parser takes.
  const { lit, plus, minus, multiply, pr } = real_expr_builder
  const chain = (first: RealExpr, n: number, step: (left: RealExpr, index: number) => RealExpr): RealExpr => {
    let e = first
    for (let index = 1; index <= n; index++) {
      e = step(e, index)
    }
    return e
  }
  const pr_a: RealExpr = pr({ tag: 'letter', id: 'A', index: 0 })

  test('a sum of many addends is one flat row, not one nested row per addend', () => {
    const n = 1600
    const sum = chain(pr_a, n, (left) => plus(left, lit(1)))
    const rendered = constraint_to_html(constraint_builder.gte(sum, lit(n)), true)
    expect(depth(rendered)).toBeLessThan(8)
    expect(rendered.textContent).toBe(`Pr(A)${'+1'.repeat(n)}≥${n}`)
  })

  test('a chain of sums and differences is one flat row', () => {
    const n = 600
    const sum = chain(pr_a, n, (left, index) => index % 2 === 1 ? plus(left, lit(1)) : minus(left, lit(2)))
    const rendered = real_expr_to_html(sum, true)
    expect(depth(rendered)).toBeLessThan(8)
    expect(rendered.textContent).toBe(`Pr(A)${'+1-2'.repeat(n / 2)}`)
  })

  test('a product of many factors is one flat row', () => {
    const n = 600
    const rendered = real_expr_to_html(chain(pr_a, n, (left) => multiply(left, lit(2))), true)
    expect(depth(rendered)).toBeLessThan(8)
    expect(rendered.textContent).toBe(`Pr(A)${'*2'.repeat(n)}`)
  })

  test.each([
    ['1 + 2 - 3 + 4', '1+2-3+4'],
    ['1 - (2 - 3) - 4', '1-(2-3)-4'],
    ['1 + (2 + 3) + 4', '1+(2+3)+4'],
    ['1 - 2 * 3 + 4 / 5', '1-2*3+45'],
    ['(1 + 2) * 3 * (4 - 5)', '(1+2)*3*(4-5)'],
    ['2 * (3 * 4) * 5', '2*(3*4)*5'],
    ['-(1 + 2) + 3', '-(1+2)+3'],
    ['(1 + 2)^2 + x', '(1+2)2+x'],
    ['Pr(A | B) * Pr(B) - Pr(A & B)', 'Pr(A|B)*Pr(B)-Pr(A&B)'],
  ])('%s still reads the same', (source, text) => {
    expect(real_expr_to_html(assert_parse_real_expr(source), true).textContent).toBe(text)
  })
})
