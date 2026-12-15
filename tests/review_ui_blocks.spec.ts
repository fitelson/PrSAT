// Browser regressions for the December 2026 code review of the constraint-row
// block (src/block_playground.ts, src/display_logic.ts, src/prsat_to_html.ts).
import { test, expect, Page, Locator } from '@playwright/test'
import * as TestId from './test_ids'
import * as Constants from '../src/constants'

const URL = 'http://127.0.0.1:5173/'
const DEFAULT_TIMEOUT = 20_000
const ids = TestId.generic_multi_input('constraints')
const eval_ids = TestId.generic_multi_input('eval')

const to_load = async (page: Page): Promise<void> => {
  await page.goto(URL, { waitUntil: 'domcontentloaded' })
  await expect(page.getByTestId(TestId.z3_status)).toBeEmpty({ timeout: DEFAULT_TIMEOUT })
}

const block = (page: Page): Locator => page.getByTestId(ids.id)
const boxes = (page: Page): Locator => block(page).getByTestId(ids.split.input)
const box = (page: Page, row: number): Locator => boxes(page).nth(row)
const shown = (page: Page): Promise<string[]> => boxes(page).evaluateAll((es) => es.map((e) => (e as HTMLInputElement).value))
const expect_rows = async (page: Page, rows: string[]): Promise<void> => {
  await expect.poll(() => shown(page)).toEqual(rows)
}
// The index of the row whose box has the keyboard focus, or -1.
const focused_row = (page: Page): Promise<number> =>
  boxes(page).evaluateAll((es) => es.indexOf(document.activeElement as HTMLElement))
const find_model_button = (page: Page): Locator => page.getByTestId(TestId.find_model)
const verdict = async (page: Page, expected: string): Promise<void> => {
  await expect(find_model_button(page)).toBeEnabled()
  await find_model_button(page).click()
  await expect(page.getByTestId(TestId.state_display_id)).toContainText(expected, { timeout: DEFAULT_TIMEOUT })
}
const no_exception = async (page: Page, page_errors: string[]): Promise<void> => {
  await expect(page.getByText('Unexpected Exception')).toHaveCount(0)
  expect(page_errors).toEqual([])
}
const watch_errors = (page: Page): string[] => {
  const page_errors: string[] = []
  page.on('pageerror', (e) => page_errors.push(String(e)))
  return page_errors
}
// Three rows A, B, C.
const three_rows = async (page: Page): Promise<void> => {
  await box(page, 0).fill('Pr(A) > 0')
  await block(page).getByTestId(ids.split.newline).nth(0).click()
  await box(page, 1).fill('Pr(B) > 0')
  await block(page).getByTestId(ids.split.newline).nth(1).click()
  await box(page, 2).fill('Pr(C) > 0')
  await expect_rows(page, ['Pr(A) > 0', 'Pr(B) > 0', 'Pr(C) > 0'])
  await expect(find_model_button(page)).toBeEnabled()
}

test.describe('the solve uses exactly the rows that are shown', () => {
  test('after leaving the page and coming Back', async ({ page }) => {
    await to_load(page)
    await box(page, 0).click()
    await page.keyboard.type('Pr(A) = 1')
    await expect(find_model_button(page)).toBeEnabled()

    // A history navigation; Chromium may restore the form's text.
    await page.goto('about:blank')
    await page.goBack({ waitUntil: 'domcontentloaded' })
    await expect(page.getByTestId(TestId.z3_status)).toBeEmpty({ timeout: DEFAULT_TIMEOUT })
    await page.waitForTimeout(500)

    await block(page).getByTestId(ids.split.newline).nth(0).click()
    await box(page, 1).click()
    await page.keyboard.type('Pr(A) = 0')
    await expect.poll(async () => (await shown(page))[1]).toBe('Pr(A) = 0')

    // Whatever the browser restored, the verdict must be the one for the
    // rows on screen: Pr(A) = 1 with Pr(A) = 0 has no model.
    const rows = await shown(page)
    await verdict(page, rows[0] === 'Pr(A) = 1' ? Constants.UNSAT : Constants.SAT)
    expect(await shown(page)).toEqual(rows)
  })

  test('row and batch boxes opt out of the browser\'s form restoration', async ({ page }) => {
    await to_load(page)
    await expect(box(page, 0)).toHaveAttribute('autocomplete', 'off')
    await expect(page.getByTestId(ids.batch.textbox)).toHaveAttribute('autocomplete', 'off')
  })

  test('text that reaches a row without an input event is solved once the page is shown', async ({ page }) => {
    await to_load(page)
    // What form restoration does: the value changes, no event fires.
    await box(page, 0).evaluate((e) => { (e as HTMLInputElement).value = 'Pr(A) = 1 & Pr(A) = 0' })
    await page.evaluate(() => { window.dispatchEvent(new Event('pageshow')) })
    await expect(block(page).getByTestId(ids.split.output).nth(0)).toContainText('Pr')
    await verdict(page, Constants.UNSAT)
  })

  test('text that reaches a row without an input event is solved when only Find Model is used', async ({ page }) => {
    await to_load(page)
    await box(page, 0).fill('Pr(A) = 0')
    await expect(find_model_button(page)).toBeEnabled()
    await box(page, 0).evaluate((e) => { (e as HTMLInputElement).value = 'Pr(A) = 0 & Pr(A) = 1' })
    // Nothing in the block is touched: the press on Find Model re-reads it.
    await verdict(page, Constants.UNSAT)
    // With the keyboard, the focus being on Find Model already: the key
    // press re-reads it.
    await find_model_button(page).focus()
    await box(page, 0).evaluate((e) => { (e as HTMLInputElement).value = 'Pr(A) = 0' })
    await page.keyboard.press('Enter')
    await expect(page.getByTestId(TestId.state_display_id)).toContainText(Constants.SAT, { timeout: DEFAULT_TIMEOUT })
  })

  test('text that reaches a row without an input event is solved when another row is added', async ({ page }) => {
    await to_load(page)
    await box(page, 0).evaluate((e) => { (e as HTMLInputElement).value = 'Pr(A) = 1' })
    await block(page).getByTestId(ids.split.newline).nth(0).click()
    await box(page, 1).click()
    await page.keyboard.type('Pr(A) = 0')
    await expect_rows(page, ['Pr(A) = 1', 'Pr(A) = 0'])
    await verdict(page, Constants.UNSAT)
  })
})

test.describe('keyboard focus in the rows', () => {
  test('Enter adds a row and the next keystrokes go into it', async ({ page }) => {
    await to_load(page)
    await box(page, 0).click()
    await page.keyboard.type('Pr(A) > 0')
    await page.keyboard.press('Enter')
    await page.keyboard.type('Pr(B) > 0')
    await page.keyboard.press('Enter')
    await page.keyboard.type('Pr(C) > 0')
    await expect_rows(page, ['Pr(A) > 0', 'Pr(B) > 0', 'Pr(C) > 0'])
    expect(await focused_row(page)).toBe(2)
    await verdict(page, Constants.SAT)
  })

  test('the row\'s newline button puts the cursor in the new row', async ({ page }) => {
    await to_load(page)
    await box(page, 0).click()
    await page.keyboard.type('Pr(A) > 0')
    await block(page).getByTestId(ids.split.newline).nth(0).click()
    await page.keyboard.type('Pr(B) > 0')
    await expect_rows(page, ['Pr(A) > 0', 'Pr(B) > 0'])
    expect(await focused_row(page)).toBe(1)
  })

  test('the arrow keys work after a row is deleted with its button', async ({ page }) => {
    const page_errors = watch_errors(page)
    await to_load(page)
    await three_rows(page)
    await block(page).getByTestId(ids.split.close).nth(1).click()
    await expect_rows(page, ['Pr(A) > 0', 'Pr(C) > 0'])
    // Keyboard focus without a mouse click into the row, then ArrowUp.
    await box(page, 1).focus()
    await page.keyboard.press('ArrowUp')
    await expect.poll(() => focused_row(page)).toBe(0)
    await no_exception(page, page_errors)
  })

  test('the arrow keys start from the row that has the keyboard focus', async ({ page }) => {
    await to_load(page)
    await three_rows(page)
    await box(page, 0).click()
    await box(page, 2).focus()
    await page.keyboard.press('ArrowUp')
    await expect.poll(() => focused_row(page)).toBe(1)
  })
})

test.describe('row controls', () => {
  test('the only row\'s delete button stays disabled after a solve', async ({ page }) => {
    await to_load(page)
    await box(page, 0).fill('Pr(A) > 1/2')
    const delete_button = block(page).getByTestId(ids.split.close).nth(0)
    await expect(delete_button).toBeDisabled()
    await verdict(page, Constants.SAT)
    await expect(box(page, 0)).toBeEnabled()
    await expect(delete_button).toBeDisabled()
  })

  test('Parse with an empty batch box leaves the rows alone', async ({ page }) => {
    await to_load(page)
    await three_rows(page)
    await page.getByTestId(ids.toggle).click()
    await page.getByTestId(ids.batch.parse).click()
    await page.waitForTimeout(300)
    expect(await shown(page)).toEqual(['Pr(A) > 0', 'Pr(B) > 0', 'Pr(C) > 0'])
    await expect(find_model_button(page)).toBeEnabled()
    // A filled box still replaces the rows.
    await page.getByTestId(ids.batch.textbox).fill('Pr(D) > 0\nPr(E) > 0')
    await page.getByTestId(ids.batch.parse).click()
    await expect_rows(page, ['Pr(D) > 0', 'Pr(E) > 0'])
  })

  test('the parser\'s specific message for a syntax error is shown in the row\'s help panel', async ({ page }) => {
    await to_load(page)
    await box(page, 0).fill('Pr(A)^x = 1')
    await block(page).locator('input[value="Syntax error (not a wff)."]').click()
    const error_line = block(page).locator('.input-instructions .error').first()
    await expect(error_line).toHaveText(/^Exponent .*\.$/)
    // The parser's column is past the exponent (here it is the `=`), so it
    // is not shown.
    await expect(error_line).not.toContainText('olumn')
  })
})

test.describe('text typed a moment ago is not lost', () => {
  test('Backspace at the start of a row joins onto what the row above shows', async ({ page }) => {
    await to_load(page)
    await block(page).getByTestId(ids.split.newline).nth(0).click()
    await expect(boxes(page)).toHaveCount(2)
    await box(page, 0).click()
    // No pause: the join happens inside the row's debounce delay.
    await page.keyboard.insertText('Pr(A) > 0')
    await page.keyboard.press('ArrowDown')
    await page.keyboard.press('Backspace')
    await expect_rows(page, ['Pr(A) > 0'])
    // This test is about the joined text; let the debounce delay end before
    // the solve (a solve inside the delay is tested on its own below).
    await page.waitForTimeout(Constants.DEFAULT_DEBOUNCE_MS + 100)
    await expect_rows(page, ['Pr(A) > 0'])
    await verdict(page, Constants.SAT)
  })

  test('Save to File writes what the rows show', async ({ page }) => {
    await to_load(page)
    await box(page, 0).fill('Pr(A) >= 1/2')
    await expect(find_model_button(page)).toBeEnabled()
    await box(page, 0).click()
    await page.keyboard.press('ControlOrMeta+A')
    const download_promise = page.waitForEvent('download')
    // No pause between the typing and the click.
    await page.keyboard.insertText('Pr(A) >= 1/2 + 1/10')
    await block(page).locator('input[value="Save to File"]').click()
    const download = await download_promise
    const stream = await download.createReadStream()
    const chunks: Buffer[] = []
    for await (const chunk of stream) {
      chunks.push(chunk as Buffer)
    }
    expect(Buffer.concat(chunks).toString('utf8')).toBe('Pr(A) >= 1/2 + 1/10')
  })
})

// In these tests the typing, the key and whatever follows are done inside
// the page in one go, so that all of it falls inside the row's debounce delay
// whatever the speed of the test runner.
test.describe('the row\'s text is set inside the debounce delay', () => {
  test('a model found right after Enter is still there when the delay ends', async ({ page }) => {
    await to_load(page)
    await box(page, 0).click()
    const enabled_at_click = await page.evaluate(async ([input_id, find_model_id]) => {
      const row = document.querySelector(`[data-testid="${input_id}"]`) as HTMLInputElement
      row.value = 'Pr(A) > 0'
      row.setSelectionRange(row.value.length, row.value.length)
      row.dispatchEvent(new Event('input', { bubbles: true }))
      row.dispatchEvent(new KeyboardEvent('keydown', { key: 'Enter', bubbles: true, cancelable: true }))
      await new Promise((resolve) => setTimeout(resolve, 0))
      const find_model = document.querySelector(`[data-testid="${find_model_id}"]`) as HTMLInputElement
      const enabled = !find_model.disabled
      find_model.click()
      return enabled
    }, [ids.split.input, TestId.find_model])
    expect(enabled_at_click).toBe(true)
    await expect_rows(page, ['Pr(A) > 0', ''])
    const state = page.getByTestId(TestId.state_display_id)
    await expect(state).toContainText(Constants.SAT, { timeout: DEFAULT_TIMEOUT })
    // The trailing edge of the debounce used to set the row's text again,
    // which counted as a change and discarded the model.
    await page.waitForTimeout(2 * Constants.DEFAULT_DEBOUNCE_MS + 200)
    await expect(state).toContainText(Constants.SAT)
  })

  test('a row typed into right after a join is not solved as its older text', async ({ page }) => {
    await to_load(page)
    await block(page).getByTestId(ids.split.newline).nth(0).click()
    await expect(boxes(page)).toHaveCount(2)
    await box(page, 0).click()
    const enabled = await page.evaluate(async ([input_id, find_model_id]) => {
      const rows = [...document.querySelectorAll(`[data-testid="${input_id}"]`)] as HTMLInputElement[]
      const find_model = document.querySelector(`[data-testid="${find_model_id}"]`) as HTMLInputElement
      const type = (text: string): void => {
        rows[0].value = text
        rows[0].setSelectionRange(text.length, text.length)
        rows[0].dispatchEvent(new Event('input', { bubbles: true }))
      }
      type('Pr(A) > 0')
      rows[1].focus()
      rows[1].setSelectionRange(0, 0)
      rows[1].dispatchEvent(new KeyboardEvent('keydown', { key: 'Backspace', bubbles: true, cancelable: true }))
      await new Promise((resolve) => setTimeout(resolve, 0))
      const after_join = !find_model.disabled
      // Still inside the delay that the first typing started.
      type('Pr(A) > 0 & Pr(A) < 0')
      return [after_join, !find_model.disabled]
    }, [ids.split.input, TestId.find_model])
    // After the join the row is parsed. Once it shows new text, Find Model
    // must not go on offering the old `Pr(A) > 0`.
    expect(enabled).toEqual([true, false])
    await expect_rows(page, ['Pr(A) > 0 & Pr(A) < 0'])
    await verdict(page, Constants.UNSAT)
  })
})

test.describe('one row per line', () => {
  test('a file with CR-only line endings loads as separate rows', async ({ page }) => {
    await to_load(page)
    await block(page).locator('input[type=file]').setInputFiles({
      name: 'cr_only.txt',
      mimeType: 'text/plain',
      buffer: Buffer.from('Pr(A) > 0\rPr(B) > 0\rPr(C) > 0'),
    })
    await expect_rows(page, ['Pr(A) > 0', 'Pr(B) > 0', 'Pr(C) > 0'])
    await verdict(page, Constants.SAT)
  })

  test('pasting several lines into a row gives one row per line', async ({ page }) => {
    await to_load(page)
    await box(page, 0).click()
    await box(page, 0).evaluate((e) => {
      const data = new DataTransfer()
      data.setData('text/plain', 'Pr(A) > 0\nPr(B) > 0\r\nPr(C) > 0\n')
      e.dispatchEvent(new ClipboardEvent('paste', { clipboardData: data, bubbles: true, cancelable: true }))
    })
    await expect_rows(page, ['Pr(A) > 0', 'Pr(B) > 0', 'Pr(C) > 0'])
    expect(await focused_row(page)).toBe(2)
    await verdict(page, Constants.SAT)
  })

  test('pasted lines are trimmed like the lines of a file, and a blank line is an empty row', async ({ page }) => {
    await to_load(page)
    await box(page, 0).click()
    await box(page, 0).evaluate((e) => {
      const data = new DataTransfer()
      data.setData('text/plain', '  Pr(A) > 0  \n\n\tPr(B) > 0\n   \n')
      e.dispatchEvent(new ClipboardEvent('paste', { clipboardData: data, bubbles: true, cancelable: true }))
    })
    // A row of white space only would be a syntax error and keep Find Model
    // disabled.
    await expect_rows(page, ['Pr(A) > 0', '', 'Pr(B) > 0', ''])
    await expect(block(page).locator('input[value="Syntax error (not a wff)."]')).toHaveCount(0)
    await verdict(page, Constants.SAT)
  })
})

test('a long sum is previewed as one flat row', async ({ page }) => {
  // One nested MathML row per addend made the browser's layout time grow
  // with the cube of the number of addends (a minute for 1,600 of them).
  await to_load(page)
  const n = 120
  await box(page, 0).fill(`Pr(A)${' + 1'.repeat(n)} >= ${n}`)
  const output = block(page).getByTestId(ids.split.output).nth(0)
  await expect(output).toHaveText(`Pr(A)${'+1'.repeat(n)}≥${n}`)
  const depth = await output.evaluate((e) => {
    let deepest = 0
    const stack: [Element, number][] = [[e, 0]]
    while (stack.length > 0) {
      const [current, d] = stack.pop() as [Element, number]
      deepest = Math.max(deepest, d)
      for (const child of current.children) {
        stack.push([child, d + 1])
      }
    }
    return deepest
  })
  expect(depth).toBeLessThan(10)
})

test('Clear during an Evaluate file load does not break the block', async ({ page }) => {
  const page_errors = watch_errors(page)
  await to_load(page)
  await box(page, 0).fill('Pr(A) = 1/3')
  await verdict(page, Constants.SAT)

  const eval_block = page.getByTestId(eval_ids.id)
  const eval_boxes = eval_block.getByTestId(eval_ids.split.input)
  const file = {
    name: 'expressions.txt',
    mimeType: 'text/plain',
    buffer: Buffer.from(Array.from({ length: 200 }, (_, i) => `Pr(A) + ${i}`).join('\n')),
  }
  const loader = eval_block.locator('input[type=file]')
  // Choose the file and click Clear as soon as 20 of its rows are there, so
  // while the rest are still loading. Done inside the page so that the
  // moment of the click does not depend on the test runner.
  await eval_block.evaluate((e, [lines, input_test_id]) => {
    const file_input = e.querySelector('input[type=file]') as HTMLInputElement
    const clear_button = e.querySelector('input[value="Clear"]') as HTMLInputElement
    const data = new DataTransfer()
    data.items.add(new File([lines], 'expressions.txt', { type: 'text/plain' }))
    file_input.files = data.files
    return new Promise<void>((resolve) => {
      const observer = new MutationObserver(() => {
        if (e.querySelectorAll(`[data-testid="${input_test_id}"]`).length >= 20) {
          observer.disconnect()
          clear_button.click()
          resolve()
        }
      })
      observer.observe(e, { childList: true, subtree: true })
      file_input.dispatchEvent(new Event('change', { bubbles: true }))
    })
  }, [file.buffer.toString('utf8'), eval_ids.split.input])
  // Let the load and the Clear both finish.
  await page.waitForTimeout(2000)
  await expect(eval_boxes).toHaveCount(1, { timeout: DEFAULT_TIMEOUT })
  await expect(eval_boxes.nth(0)).toHaveValue('')
  await no_exception(page, page_errors)

  // The same file can be chosen again.
  await loader.setInputFiles(file)
  await expect(eval_boxes).toHaveCount(200, { timeout: DEFAULT_TIMEOUT })
  await expect(eval_boxes.nth(199)).toHaveValue('Pr(A) + 199')
  await no_exception(page, page_errors)
})
