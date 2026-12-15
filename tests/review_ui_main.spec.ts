// Regressions for the 15 December 2026 code review (main page: text_to_display.ts,
// style.css, index.html). Same style and server as tests/simple.spec.ts.
import { test, expect, Page, Locator } from '@playwright/test'
import * as TestId from './test_ids'
import * as Constants from '../src/constants'

const URL = 'http://127.0.0.1:5173/'
const DEFAULT_TIMEOUT = 20_000

const to_load = async (page: Page): Promise<void> => {
  await page.goto(URL, { waitUntil: 'domcontentloaded' })
  await expect(page.getByTestId(TestId.z3_status)).toBeEmpty({ timeout: DEFAULT_TIMEOUT })
}

const constraint_ids = TestId.generic_multi_input('constraints')
const eval_ids = TestId.generic_multi_input('eval')

const constraint_input = (page: Page, index: number = 0): Locator =>
  page.getByTestId(constraint_ids.split.single.get(index)).getByTestId(constraint_ids.split.input)

const state_display = (page: Page): Locator => page.getByTestId(TestId.state_display_id)
const find_button = (page: Page): Locator => page.getByTestId(TestId.find_model)
const regular_box = (page: Page): Locator => page.getByTestId(TestId.regular_toggle)
const timeout_box = (page: Page): Locator => page.getByTestId(TestId.timeout.id).getByTestId(TestId.timeout.seconds)

// Replaces every constraint row through the batch box (as simple.spec.ts does).
const set_constraints = async (page: Page, lines: string[]): Promise<void> => {
  const block = page.getByTestId(constraint_ids.id)
  const textbox = block.getByTestId(constraint_ids.batch.textbox)
  const was_visible = await textbox.isVisible()
  if (!was_visible) {
    await block.getByTestId(constraint_ids.toggle).click()
  }
  await textbox.fill(lines.join('\n'))
  await block.getByTestId(constraint_ids.batch.parse).click()
  if (!was_visible) {
    await block.getByTestId(constraint_ids.toggle).click()
  }
  await expect(constraint_input(page, lines.length - 1)).toHaveValue(lines[lines.length - 1])
  await expect(find_button(page)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
}

// A table or evaluator cell showing the fraction numerator/denominator.
const expect_fraction = async (cell: Locator, numerator: string, denominator: string): Promise<void> => {
  await expect(cell.locator('mfrac > *').nth(0)).toHaveText(numerator)
  await expect(cell.locator('mfrac > *').nth(1)).toHaveText(denominator)
}

const solve = async (page: Page, expected: string | RegExp, timeout_ms: number = DEFAULT_TIMEOUT): Promise<void> => {
  await expect(find_button(page)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await find_button(page).click()
  await expect(state_display(page)).toContainText(expected, { timeout: timeout_ms })
}

// No strategy of the solver answers this quickly (the LONGISH_SOLVE problem
// of simple.spec.ts), so it keeps a search running until the time limit.
const LONG_SOLVE: string[] = [
  'Pr(A)^5 + Pr(B)^5 + Pr(C)^5 = 1/3',
  'Pr(A & B)^3 = Pr(C | A)^2 * Pr(B)',
  'Pr(A & C) * Pr(B & C) * Pr(A & B) = 1/1000',
  'Pr(A | B & C) > Pr(A)^2 + 1/5',
  'Pr(D | A) = Pr(D | ~A)^3 + 1/4',
]

// ---------------------------------------------------------------------------
// The Regular box and the Timeout box are the app's state.
// A browser that reloads a page from history restores form controls without
// firing 'change'. The search must use what the controls show.
// ---------------------------------------------------------------------------

test('a Regular box ticked without a change event is honoured by the search', async ({ page }) => {
  await to_load(page)
  // What form restoration does: the box becomes ticked and no event fires.
  await regular_box(page).evaluate((box) => { (box as HTMLInputElement).checked = true })
  await constraint_input(page).fill('Pr(A) = 0')
  // Regular requires every state to be positive, so Pr(A) = 0 has no model.
  await solve(page, Constants.UNSAT)
  await expect(regular_box(page)).toBeChecked()

  // And the other direction: unticked without an event means non-Regular.
  await regular_box(page).evaluate((box) => { (box as HTMLInputElement).checked = false })
  await solve(page, Constants.SAT)
  await expect(page.getByTestId(TestId.state_row.value(0))).toHaveText('0')
})

test('a Timeout value set without a change event is the limit the search uses', async ({ page }) => {
  await to_load(page)
  await set_constraints(page, LONG_SOLVE)
  await timeout_box(page).evaluate((box) => { (box as HTMLInputElement).value = '2' })
  await find_button(page).click()
  await expect(state_display(page)).toContainText('2-second time limit', { timeout: DEFAULT_TIMEOUT })
})

test('after leaving the page and coming Back, the search uses what Regular and Timeout show', async ({ page }) => {
  await to_load(page)
  await regular_box(page).check()
  await timeout_box(page).fill('7')
  await timeout_box(page).blur()

  // Playwright's Chromium has no back/forward cache, so Back reloads the page
  // and the browser restores whatever form state it kept.
  await page.goto('about:blank')
  await page.goBack({ waitUntil: 'domcontentloaded' })
  await expect(page.getByTestId(TestId.z3_status)).toBeEmpty({ timeout: DEFAULT_TIMEOUT })
  await page.waitForTimeout(500)

  const regular_shown = await regular_box(page).isChecked()
  const seconds_shown = parseInt(await timeout_box(page).inputValue())
  expect(Number.isFinite(seconds_shown)).toBe(true)

  // Regular: Pr(A) = 0 is UNSAT exactly when Regular is on.
  await constraint_input(page).fill('Pr(A) = 0')
  await solve(page, regular_shown ? Constants.UNSAT : Constants.SAT)
  await expect(regular_box(page)).toBeChecked({ checked: regular_shown })

  // Timeout: the countdown starts from the value in the box.
  await set_constraints(page, LONG_SOLVE)
  await find_button(page).click()
  const countdown_start = seconds_shown === 60 ? /\b(1m|59s)/ : new RegExp(`\\b(${seconds_shown}|${seconds_shown - 1})s`)
  await expect(state_display(page)).toContainText(Constants.SEARCH)
  await expect(state_display(page)).toContainText(countdown_start, { timeout: 1500 })
  await page.getByTestId(TestId.cancel_id).click()
  await expect(state_display(page)).toContainText(Constants.CANCELLED, { timeout: DEFAULT_TIMEOUT })
})

test('the Timeout box reads every number form and keeps the value in range', async ({ page }) => {
  await to_load(page)
  const box = timeout_box(page)
  const leave_with = async (text: string): Promise<void> => {
    await box.fill(text)
    await box.blur()
  }
  await leave_with('1e2')  // a valid number-box entry for 100; parseInt read it as 1
  await expect(box).toHaveValue('100')
  await leave_with('')
  await expect(box).toHaveValue('60')
  await leave_with('0')
  await expect(box).toHaveValue('1')
  await leave_with('-5')
  await expect(box).toHaveValue('1')
  await leave_with('2.7')
  await expect(box).toHaveValue('3')
  await leave_with('99999')
  await expect(box).toHaveValue('3600')

  // The value shown is the limit used: 2 seconds here.
  await leave_with('2e0')
  await expect(box).toHaveValue('2')
  await set_constraints(page, LONG_SOLVE)
  await find_button(page).click()
  await expect(state_display(page)).toContainText('2-second time limit', { timeout: DEFAULT_TIMEOUT })
})

// ---------------------------------------------------------------------------
// Time limit, cancel and solver failure.
// ---------------------------------------------------------------------------

// Records every distinct text the status line shows from now on.
const record_status_texts = async (page: Page): Promise<() => Promise<string[]>> => {
  await state_display(page).evaluate((status) => {
    const seen: string[] = []
    const note = () => {
      const text = (status.textContent ?? '').replace(/[0-9]+[hms](, )?/g, '').trim()
      if (seen[seen.length - 1] !== text) {
        seen.push(text)
      }
    }
    note()
    new MutationObserver(note).observe(status, { childList: true, subtree: true, characterData: true })
    ;(window as any).__status_texts = seen
  })
  return () => page.evaluate(() => (window as any).__status_texts as string[])
}

test('a large problem that reaches the time limit is not reported as cancelled', async ({ page }) => {
  test.setTimeout(60_000)
  await to_load(page)
  // Twelve letters: preparing the search alone takes about a second, which
  // used to let the page's own countdown end the search as a "cancel".
  await set_constraints(page, [
    ...LONG_SOLVE,
    'Pr(A v B v C v D v E v F v G v H v I v J v K v L) > Pr(E | F) * Pr(G | H) + Pr(I & J) * Pr(K | L)',
  ])
  await timeout_box(page).fill('3')
  await timeout_box(page).blur()
  const status_texts = await record_status_texts(page)
  await find_button(page).click()
  await expect(state_display(page)).toContainText('3-second time limit', { timeout: 40_000 })
  await expect(state_display(page)).toContainText(Constants.UNKNOWN)
  const seen = await status_texts()
  expect(seen.filter((text) => text.includes(Constants.CANCELLING) || text.includes(Constants.CANCELLED))).toEqual([])
  await expect(page.locator('.global-error')).toBeHidden()

  // The page is usable afterwards.
  await set_constraints(page, ['Pr(A) = 1/2'])
  await solve(page, Constants.SAT)
})

// The next tests replace the solver's `solve` by a stand-in, to pin down what
// the page shows for each result the solver can hand back. They need the dev
// server's module URLs, so they are skipped against a built bundle.
type FakeSolve = 'timeout' | 'failure' | 'never-returns' | 'other-exception' | 'failure-with-engine-error' | 'timeout-with-engine-error'
const fake_solver = async (page: Page, kind: FakeSolve): Promise<boolean> => {
  return await page.evaluate(async (kind) => {
    const entry = performance.getEntriesByType('resource').map((r) => r.name).find((name) => /\/src\/z3_integration\.ts/.test(name))
    if (entry === undefined) {
      return false
    }
    const module = await import(/* @vite-ignore */ entry)
    // What Z3's script does on the page when one of its threads dies.
    const engine_error = () => {
      window.dispatchEvent(new ErrorEvent('error', {
        message: 'Uncaught RangeError: Maximum call stack size exceeded',
        filename: `${location.origin}/z3-built.js?v=0`,
        lineno: 627,
        colno: 7,
      }))
    }
    module.WrappedSolver.prototype.solve = async (_smtlib: string, _timeout_ms: number, abort_signal?: AbortSignal) => {
      if (kind === 'failure-with-engine-error') {
        engine_error()
        await new Promise((resolve) => setTimeout(resolve, 300))
        setTimeout(engine_error, 300)  // a second thread dies after the report
        return { status: 'exception', message: 'The solver stopped unexpectedly: Z3 ran out of stack space.' }
      } else if (kind === 'timeout-with-engine-error') {
        engine_error()
        return { status: 'unknown', reason: 'timeout' }
      } else if (kind === 'timeout') {
        return { status: 'unknown', reason: 'timeout' }
      } else if (kind === 'failure') {
        return { status: 'exception', message: 'The solver stopped unexpectedly: it ran out of memory' }
      } else if (kind === 'other-exception') {
        return { status: 'exception', message: 'something else went wrong' }
      } else {
        // Ignores its time limit; only an abort ends it (as a cancel does).
        await new Promise<void>((resolve) => abort_signal?.addEventListener('abort', () => resolve()))
        return { status: 'cancelled' }
      }
    }
    return true
  }, kind)
}

test('a solver result of "unknown, timeout" shows the time-limit message', async ({ page }) => {
  await to_load(page)
  test.skip(!(await fake_solver(page, 'timeout')), 'needs the dev server')
  await timeout_box(page).fill('9')
  await timeout_box(page).blur()
  await constraint_input(page).fill('Pr(A) = 1/2')
  await solve(page, Constants.unknown_after_timeout(9))
})

test('a solver that stopped unexpectedly is reported in plain words, with what to do', async ({ page }) => {
  await to_load(page)
  test.skip(!(await fake_solver(page, 'failure')), 'needs the dev server')
  await constraint_input(page).fill('Pr(A) = 1/2')
  await solve(page, 'The solver stopped unexpectedly: it ran out of memory.')
  await expect(state_display(page)).toContainText(/smaller problem/i)
  await expect(state_display(page)).toContainText(/solver has been restarted/i)
  await expect(state_display(page)).not.toContainText('Exception!')
  await expect(state_display(page)).not.toContainText(Constants.CANCELLED)
  await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
})

test('a Z3 failure that the solver reports does not also raise the bug-report banner', async ({ page }) => {
  await to_load(page)
  test.skip(!(await fake_solver(page, 'failure-with-engine-error')), 'needs the dev server')
  await constraint_input(page).fill('Pr(A) = 1/2')
  await expect(find_button(page)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await find_button(page).click()
  // Until the solver reports it, the engine's error is all the page knows.
  await expect(page.locator('.global-error')).toBeVisible()
  await expect(state_display(page)).toContainText('The solver stopped unexpectedly: Z3 ran out of stack space.', { timeout: DEFAULT_TIMEOUT })
  await expect(page.locator('.global-error')).toBeHidden()
  // An engine error arriving after the report does not bring the banner back.
  await page.waitForTimeout(700)
  await expect(page.locator('.global-error')).toBeHidden()
})

test('a Z3 engine error that the solver does not report still raises the banner', async ({ page }) => {
  await to_load(page)
  test.skip(!(await fake_solver(page, 'timeout-with-engine-error')), 'needs the dev server')
  await constraint_input(page).fill('Pr(A) = 1/2')
  await solve(page, Constants.UNKNOWN)
  await expect(page.locator('.global-error')).toBeVisible()
  await expect(page.locator('.global-error')).toContainText('Maximum call stack size exceeded')
})

test('any other solver exception is still shown as an exception', async ({ page }) => {
  await to_load(page)
  test.skip(!(await fake_solver(page, 'other-exception')), 'needs the dev server')
  await constraint_input(page).fill('Pr(A) = 1/2')
  await solve(page, 'Exception! something else went wrong')
})

test('if the page has to end an overdue search itself, it reports the time limit', async ({ page }) => {
  test.setTimeout(60_000)
  await to_load(page)
  test.skip(!(await fake_solver(page, 'never-returns')), 'needs the dev server')
  await timeout_box(page).fill('1')
  await timeout_box(page).blur()
  await constraint_input(page).fill('Pr(A) = 1/2')
  const status_texts = await record_status_texts(page)
  const started = Date.now()
  await expect(find_button(page)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await find_button(page).click()
  await expect(state_display(page)).toContainText(Constants.unknown_after_timeout(1), { timeout: 30_000 })
  // The page's backstop is a last resort: it waits a few seconds past the limit.
  expect(Date.now() - started).toBeGreaterThan(3_000)
  const seen = await status_texts()
  expect(seen.filter((text) => text.includes(Constants.CANCELLING) || text.includes(Constants.CANCELLED))).toEqual([])
  // While the search runs past zero the countdown reads "0s", not nothing.
  expect(seen).toContain(Constants.SEARCH)
})

test('pressing Cancel still reports a cancelled search', async ({ page }) => {
  test.setTimeout(60_000)
  await to_load(page)
  test.skip(!(await fake_solver(page, 'never-returns')), 'needs the dev server')
  await constraint_input(page).fill('Pr(A) = 1/2')
  await expect(find_button(page)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await find_button(page).click()
  await expect(state_display(page)).toContainText(Constants.SEARCH)
  await page.getByTestId(TestId.cancel_id).click()
  await expect(state_display(page)).toHaveText(Constants.CANCELLED, { timeout: DEFAULT_TIMEOUT })
})

test('the countdown shows 0s when it runs out', async ({ page }) => {
  test.setTimeout(60_000)
  await to_load(page)
  test.skip(!(await fake_solver(page, 'never-returns')), 'needs the dev server')
  await timeout_box(page).fill('1')
  await timeout_box(page).blur()
  await constraint_input(page).fill('Pr(A) = 1/2')
  await expect(find_button(page)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await find_button(page).click()
  await expect(state_display(page)).toHaveText(`${Constants.SEARCH} 0s`, { timeout: 5_000 })
})

test('a Z3 engine that cannot be loaded gives a plain message and a way forward', async ({ page }) => {
  await page.route('**/z3-built.wasm*', (route) => route.abort())
  await page.goto(URL, { waitUntil: 'domcontentloaded' })
  const status = page.getByTestId(TestId.z3_status)
  await expect(status).toContainText('The Z3 solver could not be loaded', { timeout: DEFAULT_TIMEOUT })
  await expect(status).toContainText(/reload the page/i)
  await expect(status.getByRole('button', { name: 'Reload page' })).toBeVisible()
  await expect(find_button(page)).toBeDisabled()
  await constraint_input(page).fill('Pr(A) = 1/3')
  await page.unroute('**/z3-built.wasm*')
  await status.getByRole('button', { name: 'Retry loading Z3' }).click()
  await expect(status).toBeEmpty({ timeout: DEFAULT_TIMEOUT })
  await solve(page, Constants.SAT)
  await expect_fraction(page.getByTestId(TestId.state_row.value(0)), '1', '3')
})

// ---------------------------------------------------------------------------
// A result is only shown as current for the rows that were solved.
// ---------------------------------------------------------------------------

test('rows replaced by a file load during a search do not get the old rows\' model', async ({ page }) => {
  test.setTimeout(60_000)
  await to_load(page)
  await set_constraints(page, ['Pr(A & B) = 1/7', 'Pr(A | B) = 1/2'])

  // Choose the file and click Find Model in one step: the click lands before
  // the file's text has been read, so the search runs on the old rows.
  await page.evaluate(() => {
    const loader = document.querySelector('[data-testid="constraints"] input[type="file"]') as HTMLInputElement
    const transfer = new DataTransfer()
    transfer.items.add(new File(['Pr(A & B) = 1/3\nPr(A | B) = 1'], 'constraints.txt', { type: 'text/plain' }))
    loader.files = transfer.files
    loader.dispatchEvent(new Event('change'))
    ;(document.querySelector('[data-testid="find-model"]') as HTMLInputElement).click()
  })

  await expect(constraint_input(page, 0)).toHaveValue('Pr(A & B) = 1/3', { timeout: DEFAULT_TIMEOUT })
  await expect(constraint_input(page, 1)).toHaveValue('Pr(A | B) = 1')
  // The finished search was for the old rows, so its model is marked stale.
  await expect(state_display(page)).toHaveText('No up-to-date model to display', { timeout: DEFAULT_TIMEOUT })
  await expect(page.locator('.invalidated')).toHaveCount(1)

  // Solving again gives a model of the rows now shown.
  await solve(page, Constants.SAT)
  await expect(page.locator('.invalidated')).toHaveCount(0)
  await expect_fraction(page.getByTestId(TestId.state_row.value(0)), '1', '3')
})

// ---------------------------------------------------------------------------
// Save table as image.
// ---------------------------------------------------------------------------

const save_image_button = (page: Page): Locator => page.getByRole('button', { name: 'Save table as image' })

// Width and height of a PNG file, from its IHDR chunk.
const png_size = async (path: string): Promise<{ width: number, height: number }> => {
  const { readFile } = await import('node:fs/promises')
  const bytes = await readFile(path)
  return { width: bytes.readUInt32BE(16), height: bytes.readUInt32BE(20) }
}

test('a table too large for a readable image is refused at once, with a message', async ({ page }) => {
  test.setTimeout(60_000)
  await to_load(page)
  // Ten letters: 1024 rows. The image used to be squeezed to 16384 pixels of
  // height (unreadable) after freezing the page for many seconds.
  await constraint_input(page).fill('Pr(A & B & C & D & E & F & G & H & I & J) = 1/3')
  await solve(page, Constants.SAT)
  await expect(page.getByTestId(TestId.model_table)).toBeVisible()

  let downloads = 0
  page.on('download', () => { downloads += 1 })
  let dialogs = 0
  page.on('dialog', (dialog) => { dialogs += 1; void dialog.dismiss() })
  await save_image_button(page).click()
  await expect(page.getByText(/too large to save as a readable image \(1024 rows\)/)).toBeVisible({ timeout: 3_000 })
  await page.waitForTimeout(1_000)
  expect(downloads).toBe(0)
  expect(dialogs).toBe(0)
  await expect(page.locator('.global-error')).toBeHidden()
})

test('a small table is saved as an image at full size', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A & B) = 1/3')
  await solve(page, Constants.SAT)
  const [download] = await Promise.all([page.waitForEvent('download'), save_image_button(page).click()])
  expect(download.suggestedFilename()).toBe('probability_table.png')
  const shown = await page.locator('.model-container').evaluate((e) => ({ width: e.clientWidth, height: e.clientHeight }))
  const saved = await png_size(await download.path())
  // Two image pixels per page pixel.
  expect(saved.height).toBeGreaterThanOrEqual(2 * shown.height)
  expect(saved.width).toBeGreaterThanOrEqual(2 * shown.width)
})

test('an eight-letter table can still be saved, at no less than page resolution', async ({ page }) => {
  test.setTimeout(90_000)
  await to_load(page)
  await constraint_input(page).fill('Pr(A & B & C & D & E & F & G & H) = 1/3')
  await solve(page, Constants.SAT)
  const [download] = await Promise.all([page.waitForEvent('download', { timeout: 60_000 }), save_image_button(page).click()])
  const shown = await page.locator('.model-container').evaluate((e) => ({ width: e.clientWidth, height: e.clientHeight }))
  const saved = await png_size(await download.path())
  // At least one image pixel per page pixel, so the text is readable.
  expect(saved.height).toBeGreaterThanOrEqual(shown.height)
  expect(saved.width).toBeGreaterThanOrEqual(shown.width)
})

// ---------------------------------------------------------------------------
// Exact values and their decimal approximations.
// ---------------------------------------------------------------------------

const eval_input = (page: Page, index: number = 0): Locator =>
  page.getByTestId(eval_ids.id).getByTestId(eval_ids.split.input).nth(index)
const eval_output = (page: Page, index: number = 0): Locator =>
  page.getByTestId(eval_ids.id).getByTestId(eval_ids.split.output).nth(index)
const decimals_button = (page: Page): Locator => page.getByRole('button', { name: 'Decimals' })

test('a quadratic value with very long coefficients is displayed at once', async ({ page }) => {
  await to_load(page)
  // Z3 answers this in milliseconds. Displaying the model then needs the
  // integer square root of a number of about fifty digits, which used to be
  // found by counting and froze the page for minutes.
  await set_constraints(page, [
    'Pr(A)^2 = 1/2',
    'Pr(B) = 0.31415926535897932384626463',
    'Pr(A & B) = Pr(A) * Pr(B)',
  ])
  await find_button(page).click()
  await expect(state_display(page)).toContainText(Constants.SAT, { timeout: 15_000 })
  await expect(page.getByTestId(TestId.model_table)).toBeVisible({ timeout: 5_000 })
  // Pr(A) = √2/2 and Pr(B) = 0.31415926...: the four states, to four decimals.
  await expect(page.getByTestId(TestId.state_row.value(0))).toContainText('≈0.2221')
  await expect(page.getByTestId(TestId.state_row.value(1))).toContainText('≈0.4850')
  await expect(page.getByTestId(TestId.state_row.value(2))).toContainText('≈0.0920')
  await expect(page.getByTestId(TestId.state_row.value(3))).toContainText('≈0.2009')
})

test('the approximation of a quadratic irrational is right when its two terms nearly cancel', async ({ page }) => {
  await to_load(page)
  // The smaller root is 0.12345678901230...; in double precision the
  // difference of the two terms (each about 5e12) kept no correct digit.
  await set_constraints(page, ['x^2 - 10000000000000*x + 1234567890123 = 0', 'x < 1'])
  await solve(page, Constants.SAT)
  const value = page.getByTestId(TestId.variable_value('x'))
  await expect(value.locator('msqrt')).toHaveText('24999999999998765432109877')
  await expect(value).toContainText('≈0.1235')

  // The Decimals view of the same value agrees.
  await eval_input(page).fill('x')
  await expect(eval_output(page)).toContainText('⟾')
  await decimals_button(page).click()
  await expect(eval_output(page)).toContainText('⟾0.1235')
})

test('the Decimals view is exact for very large and very small values', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A) = 1/300000')
  await solve(page, Constants.SAT)
  const expressions = ['(3/2)^1024', '2^1024', 'Pr(A)', 'Pr(A) - Pr(A) - 1/100000', 'Pr(~A)', '1/3', '0 * Pr(A)']
  await eval_input(page, 0).fill(expressions[0])
  for (let index = 1; index < expressions.length; index++) {
    await eval_input(page, index - 1).press('End')
    await eval_input(page, index - 1).press('Enter')
    await eval_input(page, index).fill(expressions[index])
  }
  await expect(eval_output(page, expressions.length - 1)).toContainText('⟾')
  await decimals_button(page).click()
  // Both numerator and denominator of (3/2)^1024 overflow a double: it read NaN.
  await expect(eval_output(page, 0)).toContainText('⟾2.0771e+180')
  // 2^1024 is just past the largest double: it read Infinity.
  await expect(eval_output(page, 1)).toContainText('⟾1.7977e+308')
  // A nonzero value is not shown as 0.0000 or -0.0000.
  await expect(eval_output(page, 2)).toContainText('⟾3.3333e-6')
  await expect(eval_output(page, 3)).toContainText('⟾-1.0000e-5')
  // Ordinary values keep four decimals.
  await expect(eval_output(page, 4)).toContainText('⟾1.0000')
  await expect(eval_output(page, 5)).toContainText('⟾0.3333')
  await expect(eval_output(page, 6)).toContainText('⟾0.0000')
})

// ---------------------------------------------------------------------------
// Translated constraints of large problems.
// ---------------------------------------------------------------------------

// 'Pr(A | B) > Pr(A)', 'Pr(B | C) > Pr(B)', ... over the first n letters.
const conditional_chain = (n_letters: number): string[] => {
  const letters = 'ABCDEFGHIJKL'.slice(0, n_letters).split('')
  return letters.slice(0, -1).map((letter, index) => `Pr(${letter} | ${letters[index + 1]}) > Pr(${letter})`)
}

test('translated constraints of a large problem are rendered only on request, and Save still has them all', async ({ page }) => {
  test.setTimeout(60_000)
  await to_load(page)
  // Nine letters: 512 states. Every translated constraint is a quotient of
  // sums of hundreds of states (for 12 letters the panel held 230,000 nodes).
  await set_constraints(page, conditional_chain(9))
  await solve(page, Constants.SAT)
  const panel = page.locator('.translated-constraints')
  await expect(panel.locator('math')).toHaveCount(0)
  await expect(panel).toContainText('translated constraints are not shown')

  // Save works without rendering them.
  const [download] = await Promise.all([
    page.waitForEvent('download'),
    page.getByRole('button', { name: 'Save translated constraints' }).click(),
  ])
  const { readFile } = await import('node:fs/promises')
  const saved = (await readFile(await download.path(), 'utf8')).split('\n')
  expect(saved).toHaveLength(8)
  expect(saved[0]).toContain('a_1')

  // They can still be shown.
  await panel.getByRole('button', { name: /Show translated constraints/ }).click()
  await expect(panel.locator('math')).toHaveCount(8)
  await expect(panel).not.toContainText('translated constraints are not shown')
})

test('translated constraints of an ordinary problem are shown as before', async ({ page }) => {
  await to_load(page)
  await set_constraints(page, conditional_chain(8))
  await solve(page, Constants.SAT)
  const panel = page.locator('.translated-constraints')
  await expect(panel.locator('math')).toHaveCount(7)
  await expect(panel.getByRole('button', { name: /Show translated constraints/ })).toHaveCount(0)
})

// ---------------------------------------------------------------------------
// Accessibility and narrow screens.
// ---------------------------------------------------------------------------

test('the result of a search is announced, and the page has headings', async ({ page }) => {
  await to_load(page)
  // The status line is a live region: screen readers read it out when it changes.
  await expect(state_display(page)).toHaveAttribute('role', 'status')
  await expect(state_display(page)).toHaveAttribute('aria-live', 'polite')
  await expect(page.getByRole('heading', { level: 1 })).toHaveText('PrSAT 3.1')

  await constraint_input(page).fill('Pr(A) = 1/2')
  await solve(page, Constants.SAT)
  await expect(page.getByRole('status').filter({ hasText: Constants.SAT })).toHaveCount(1)
  await expect(page.getByRole('heading', { level: 2, name: 'Evaluate model' })).toBeVisible()

  // The countdown is not part of what is read out, or it would be announced
  // every second of a search.
  await set_constraints(page, LONG_SOLVE)
  await find_button(page).click()
  await expect(state_display(page)).toContainText(Constants.SEARCH)
  await expect(state_display(page).locator('[aria-hidden="true"]')).toHaveText(/^(1m|[0-9]+s)$/)
  await page.getByTestId(TestId.cancel_id).click()
  await expect(state_display(page)).toHaveText(Constants.CANCELLED, { timeout: DEFAULT_TIMEOUT })
})

test('starting a search from the keyboard leaves the focus on Find Model when it ends', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A) = 1/2')
  await expect(find_button(page)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await find_button(page).focus()
  await page.keyboard.press('Space')
  await expect(state_display(page)).toContainText(Constants.SAT, { timeout: DEFAULT_TIMEOUT })
  await expect(find_button(page)).toBeFocused()
})

test('the help of an Evaluate row says that a bare expression may be entered', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A) = 1/2')
  await solve(page, Constants.SAT)
  const row = page.getByTestId(eval_ids.id).locator('.single-input').first()
  await row.locator('input[type="button"]:not(.close):not(.newline)').click()
  await expect(row.locator('.input-instructions')).toContainText('You can either insert a Constraint or a Real Expression.')
  // A constraint row's help is the constraint help alone.
  const constraint_row = page.getByTestId(constraint_ids.id).locator('.single-input').first()
  await constraint_row.locator('input[type="button"]:not(.close):not(.newline)').click()
  await expect(constraint_row.locator('.input-instructions')).toContainText('To insert a [Constraint]')
  await expect(constraint_row.locator('.input-instructions')).not.toContainText('You can either insert')
})

test('on a phone-width screen the Evaluate panel is below the table, inside the screen', async ({ page }) => {
  await page.setViewportSize({ width: 375, height: 800 })
  await to_load(page)
  // A row longer than the screen is wide.
  await set_constraints(page, ['Pr(A & B | C) > Pr(A | C) * Pr(B | C) + 1/100'])
  await solve(page, Constants.SAT)

  const table = await page.getByTestId(TestId.model_table).boundingBox()
  const evaluator = await page.locator('.model-evaluators').boundingBox()
  expect(table).not.toBeNull()
  expect(evaluator).not.toBeNull()
  // Below the table, and starting inside the visible width.
  expect(evaluator!.y).toBeGreaterThanOrEqual(table!.y + table!.height)
  expect(evaluator!.x).toBeLessThan(100)
  // The page itself does not scroll sideways, with the batch box shown too.
  await page.getByTestId(constraint_ids.toggle).click()
  await expect(page.getByTestId(constraint_ids.batch.textbox)).toBeVisible()
  const overflow = await page.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth)
  expect(overflow).toBeLessThanOrEqual(0)
})

test('on a wide screen the Evaluate panel stays beside the table', async ({ page }) => {
  await to_load(page)
  await set_constraints(page, ['Pr(A | B) > Pr(A)', 'Pr(C) = 1/3'])
  await solve(page, Constants.SAT)
  const table = await page.getByTestId(TestId.model_table).boundingBox()
  const evaluator = await page.locator('.model-evaluators').boundingBox()
  expect(evaluator!.x).toBeGreaterThan(table!.x + table!.width)
  expect(evaluator!.y).toBeLessThan(table!.y + table!.height)
})

test('the eliminated state displays an exact expression for a high-degree root', async ({ page }) => {
  await to_load(page)
  await set_constraints(page, ['Pr(A)^65 = 1/2'])
  await solve(page, Constants.SAT)
  await expect(page.getByTestId(TestId.state_row.value(1))).toHaveText('1 - Root #1 of (2*x^65 - 1)')
})

test('a theorem of probability and a Regular-only contradiction', async ({ page }) => {
  await to_load(page)
  await set_constraints(page, ['Pr(X > Y) < Pr(Y | X)'])
  await solve(page, Constants.UNSAT)
  await regular_box(page).check()
  await solve(page, Constants.UNSAT)
  await set_constraints(page, ['Pr(A) = 0'])
  await solve(page, Constants.UNSAT)
  await regular_box(page).uncheck()
  await solve(page, Constants.SAT)
})

test('all eight displayed states agree with the marginals and Evaluate', async ({ page }) => {
  await to_load(page)
  await regular_box(page).check()
  await set_constraints(page, ['Pr(A) = 1/2', 'Pr(B) = 1/3', 'Pr(C) = 1/5'])
  await solve(page, Constants.SAT)
  const cells = page.locator('[data-testid^="state-value-"]')
  await expect(cells).toHaveCount(8)
  const fractions = await cells.evaluateAll(nodes => nodes.map(node =>
    Array.from(node.querySelectorAll('mfrac > *'), el => el.textContent)))
  // The three singleton cliques are combined as an independent product.
  let total = 0n
  for (const [i, parts] of fractions.entries()) {
    expect(parts).toHaveLength(2)
    const [n, d] = parts.map(BigInt)
    const weight = (i & 2 ? 2n : 1n) * (i & 1 ? 4n : 1n)
    expect(30n * n).toBe(weight * d)
    total += 30n * n / d
  }
  expect(total).toBe(30n)
  const row = page.getByTestId(eval_ids.split.single.get(0))
  await row.getByTestId(eval_ids.split.input).fill('Pr(A & B & C)')
  await expect_fraction(row.getByTestId(eval_ids.split.output), '1', '30')
})

test('a non-isolated page explains why Z3 cannot start', async ({ page }) => {
  await page.addInitScript(() => Object.defineProperty(window, 'crossOriginIsolated', { value: false }))
  await page.goto(URL, { waitUntil: 'domcontentloaded' })
  await expect(page.getByTestId(TestId.z3_status)).toContainText('Z3 needs cross-origin isolation')
  await expect(find_button(page)).toBeDisabled()
})

test('a failed reload after Cancel can be retried with the same rows', async ({ page }) => {
  await to_load(page)
  await set_constraints(page, LONG_SOLVE)
  await page.route('**/z3-built.wasm*', route => route.abort())
  await find_button(page).click()
  await expect(state_display(page)).toContainText(Constants.SEARCH)
  await page.getByTestId(TestId.cancel_id).click()
  const status = page.getByTestId(TestId.z3_status)
  await expect(status).toContainText('could not be loaded', { timeout: DEFAULT_TIMEOUT })
  await expect(state_display(page)).toContainText(Constants.CANCELLED)
  await page.unroute('**/z3-built.wasm*')
  await status.getByRole('button', { name: 'Retry loading Z3' }).click()
  await expect(status).toBeEmpty({ timeout: DEFAULT_TIMEOUT })
  for (const [i, line] of LONG_SOLVE.entries()) await expect(constraint_input(page, i)).toHaveValue(line)
  await set_constraints(page, ['Pr(A) = 1/3'])
  await solve(page, Constants.SAT)
  await expect_fraction(page.getByTestId(TestId.state_row.value(0)), '1', '3')
})

test('four irrational marginals fit alongside Evaluate and keep the exact roots accessible', async ({ page }) => {
  await page.setViewportSize({ width: 1100, height: 850 })
  await to_load(page)
  await set_constraints(page, ['Pr(A)^2 = 1/2', 'Pr(B)^2 = 1/3', 'Pr(C)^2 = 1/5', 'Pr(D)^2 = 1/7'])
  await solve(page, Constants.SAT)
  const table = page.getByTestId(TestId.model_table)
  await expect(table.locator('summary')).toHaveCount(15)
  await expect(page.getByTestId(TestId.state_row.value(0))).toContainText('≈0.0690')
  await expect(table.locator('summary').first()).toHaveText('≈ 0.1136')
  await eval_input(page).fill('Pr(A)')
  await expect(eval_output(page)).toContainText('≈0.7071')
  await expect(eval_output(page).locator('msqrt')).toHaveText('2')
  await expect(eval_output(page).locator('mfrac > *').last()).toHaveText('2')
  await decimals_button(page).click()
  await expect(eval_output(page)).toContainText('⟾0.7071')

  const row = page.getByTestId(TestId.state_row.value(11))
  await row.locator('summary').click()
  await expect(row.locator('.exact-root')).toContainText('Root #9 of 182401906640625')
  await expect(row.locator('sup').first()).toHaveText('16')
  for (const width of [1440, 980, 720, 375]) {
    await page.setViewportSize({ width, height: 900 })
    const overflow = await page.evaluate(() => {
      const selectors = ['.model-finder', '.model-split', '.model-evaluators', '.model-evaluators .single-input']
      return selectors.filter(sel => {
        const el = document.querySelector(sel)!
        return el.scrollWidth > el.clientWidth + 1 || el.getBoundingClientRect().right > document.documentElement.clientWidth + 1
      })
    })
    expect(overflow, String(width)).toEqual([])
  }
  await row.locator('summary').click()
  await expect(row.locator('.exact-root')).toBeHidden()
  await expect(eval_output(page)).toContainText('0.7071')
})

test('a higher-degree variable and its evaluation offer the exact root in either display mode', async ({ page }) => {
  await to_load(page)
  await set_constraints(page, ['x^4 = 1/2', 'x < 0'])
  await solve(page, Constants.SAT)
  const variable = page.getByTestId(TestId.variable_value('x'))
  await expect(variable.locator('summary')).toHaveText('≈ -0.8409')
  await variable.locator('summary').press('Enter')
  await expect(variable.locator('.exact-root')).toContainText('Root #1')
  await eval_input(page).fill('-x')
  await expect(eval_output(page).locator('summary')).toHaveText('≈ 0.8409')
  await decimals_button(page).click()
  await expect(eval_output(page).locator('summary')).toHaveText('≈ 0.8409')
  await eval_output(page).locator('summary').click()
  await expect(eval_output(page).locator('.exact-root')).toContainText('Root #2')
  await eval_input(page).fill('x = -0.8409')
  await expect(eval_output(page)).toContainText('⊥')
})

test('the full Evaluate message wraps on a narrow screen', async ({ page }) => {
  await page.setViewportSize({ width: 375, height: 812 })
  await to_load(page)
  await set_constraints(page, ['Pr(A)^65 = 1/2'])
  await solve(page, Constants.SAT)
  await eval_input(page).fill('Pr(A)^65 = 1/2')
  const message = eval_output(page).locator('.error')
  await expect(message).toHaveText('This could not be evaluated exactly (Z3 left it undecided).')
  const visible = await message.evaluate(node => {
    const r = node.getBoundingClientRect()
    const row = node.closest('.single-input')!.getBoundingClientRect()
    return r.left >= row.left && r.right <= row.right && r.right <= document.documentElement.clientWidth
  })
  expect(visible).toBe(true)
})

test('the Regular four-root model answers conditional queries and marks bounded decimals', async ({ page }) => {
  await to_load(page)
  await regular_box(page).check()
  await set_constraints(page, ['Pr(A)^2 = 1/2', 'Pr(B)^2 = 1/3', 'Pr(C)^2 = 1/5', 'Pr(D)^2 = 1/7'])
  await solve(page, Constants.SAT)
  await eval_input(page).fill('Pr(A | C <-> D)')
  await expect(eval_output(page)).toContainText('≈0.7071')
  await expect(eval_output(page).locator('msqrt')).toHaveText('2')
  // Neither side of the arrow gets its own scrollbar. Chromium can
  // report overflow for ordinary MathML glyphs, including ⊤ and ⊥.
  for (const [op, symbol] of [['>', '⊤'], ['<', '⊥']]) {
    await eval_input(page).fill(`Pr(A | C <-> D) ${op} 1/2`)
    await expect(eval_output(page)).toContainText(symbol)
    const layout = await eval_output(page).evaluate(node => {
      const [formula, result] = node.querySelectorAll('.evaluation-result > math')
      const row = node.closest('.single-input')!
      return {
        overflow: [formula, result].map(el => getComputedStyle(el).overflowY),
        rowOverflow: getComputedStyle(row).overflowY,
        gap: result.getBoundingClientRect().left - formula.getBoundingClientRect().right,
      }
    })
    expect(layout.overflow).toEqual(['visible', 'visible'])
    expect(layout.rowOverflow).toBe('hidden')
    expect(layout.gap).toBeGreaterThanOrEqual(0)
    expect(layout.gap).toBeLessThan(10)
  }
  await eval_input(page).fill('Pr(A | A <-> (C & D))')
  await expect(eval_output(page)).toContainText('0.3293', { timeout: 8000 })
  await expect(eval_output(page)).toContainText('≈')
  await eval_input(page).fill('Pr(A | C & ~C)')
  await expect(eval_output(page)).toContainText(Constants.DIV0)
})

test('Evaluate input grows and shrinks without hiding the start of the expression', async ({ page }) => {
  await to_load(page)
  await set_constraints(page, ['Pr(A)^2 = 1/2', 'Pr(B)^2 = 1/3', 'Pr(C)^2 = 1/5', 'Pr(D)^2 = 1/7'])
  await solve(page, Constants.SAT)
  const field = eval_input(page)
  const checkFit = async () => {
    await field.press('End')
    const size = await field.evaluate(input => ({
      hidden: input.scrollWidth - input.clientWidth,
      left: input.scrollLeft,
      width: input.clientWidth,
      right: input.getBoundingClientRect().right,
    }))
    expect(size.hidden).toBeLessThanOrEqual(1)
    expect(size.left).toBeLessThanOrEqual(1)
    expect(size.right).toBeLessThanOrEqual(page.viewportSize()!.width)
    return size.width
  }
  const short = await checkFit()
  const comparison = 'Pr(A | C <-> D)>1/2'
  await field.pressSequentially(comparison)
  await expect(eval_output(page)).toContainText('⊤')
  const medium = await checkFit()
  expect(medium).toBeGreaterThan(short)
  await field.fill(comparison + ' & Pr(A | B <-> C) > 1/3')
  expect(await checkFit()).toBeGreaterThan(medium)
  await field.fill('Pr(A)')
  expect(await checkFit()).toBe(short)
  await page.setViewportSize({ width: 375, height: 812 })
  await field.fill(comparison)
  await expect(eval_output(page)).toContainText('⊤')
  await checkFit()
})
