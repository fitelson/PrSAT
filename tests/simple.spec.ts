import { test, expect, Page, Locator } from '@playwright/test'
import * as TestId from './test_ids'
import * as Constants from '../src/constants'
import { fallthrough } from '../src/utils'

const URL = 'http://127.0.0.1:5173/'
const DEFAULT_TIMEOUT = 20_000

const to_load = async (page: Page): Promise<void> => {
  await page.goto(URL, { waitUntil: 'domcontentloaded' })
  await expect(page.getByTestId(TestId.z3_status)).toBeEmpty({ timeout: DEFAULT_TIMEOUT })
}

const find_model = async (page: Page, with_result: 'sat' | 'unsat' | 'unknown' | 'cancelled', timeout_ms?: number) => {
  const state_display = page.getByTestId(TestId.state_display_id)
  const result_timeout = timeout_ms ?? DEFAULT_TIMEOUT
  await page.getByTestId(TestId.find_model).click()
  // Right after we click, we want to be searching!
  await state_display.getByText(Constants.SEARCH).isVisible()

  if (with_result === 'sat') {
    await expect(state_display).toContainText(Constants.SAT, { timeout: result_timeout })
  } else if (with_result === 'unsat') {
    await expect(state_display).toContainText(Constants.UNSAT, { timeout: result_timeout })
  } else if (with_result === 'unknown') {
    await expect(state_display).toContainText(Constants.UNKNOWN, { timeout: result_timeout })
  } else if (with_result === 'cancelled') {
    // expect(state_display).toContainText(Constants.CANCELLED)
  } else {
    fallthrough('find_model', with_result)
  }
}

test('single constraint', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  const single_input = page.getByTestId(test_ids.split.single.get(0))
  await single_input.getByTestId(test_ids.split.input).fill('Pr(A & B) = Pr(A) * Pr(B)')
  await page.getByTestId(TestId.find_model).click()
  await page.getByTestId(TestId.regular_toggle).check()
  await page.getByTestId(TestId.find_model).click()

  await expect(page.getByTestId(TestId.model_table)).toBeVisible({ timeout: DEFAULT_TIMEOUT })
  await expect(page.getByText(Constants.SAT)).toBeVisible()
});

test('public build exposes only the Z3 decision procedure', async ({ page }) => {
  await to_load(page)

  await expect(page.locator('select')).toHaveCount(0)
})

test('trivalent toggle runs through Z3', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  const single_input = page.getByTestId(test_ids.split.single.get(0))
  await single_input.getByTestId(test_ids.split.input).fill('Pr((A -> B) & C) > Pr(A -> B)')

  await page.getByTestId(TestId.solver_method.trivalent_toggle).check()
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })

  await page.getByTestId(TestId.find_model).click()
  await expect(page.getByText(Constants.SAT)).toBeVisible({ timeout: DEFAULT_TIMEOUT })

  const badge = page.getByTestId(TestId.solver_method.badge)
  await expect(badge).toBeVisible()
  await expect(badge).toContainText('Pr3SAT')
  await expect(badge).toContainText('ERS')
})

test('CCK toggle runs through Z3 with genuinely gappy rows', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')
  const single_input = page.getByTestId(test_ids.split.single.get(0))
  await single_input.getByTestId(test_ids.split.input).fill('Pr(A) = 1 & Pr(~A) = 1')
  await page.getByTestId(TestId.solver_method.trivalent_cck_toggle).check()
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await find_model(page, 'sat')

  const badge = page.getByTestId(TestId.solver_method.badge)
  await expect(badge).toContainText('CCK')
  await expect(page.getByTestId(TestId.model_table).locator('tbody tr')).toHaveCount(3)
})

test('CCK state budget fails cleanly instead of freezing', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')
  const single_input = page.getByTestId(test_ids.split.single.get(0))
  await single_input.getByTestId(test_ids.split.input).fill('Pr(A v B v C v D v E v F v G v H) = 1')
  await page.getByTestId(TestId.solver_method.trivalent_cck_toggle).check()
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await page.getByTestId(TestId.find_model).click()
  await expect(page.getByTestId(TestId.state_display_id)).toContainText('CCK mode supports at most 7 distinct sentence letters')
})

test('arithmetic-only constraints do not show a probability table', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')
  const single_input = page.getByTestId(test_ids.split.single.get(0))

  await single_input.getByTestId(test_ids.split.input).fill('1 / (2 / 4) = 2')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
  await expect(page.getByTestId(TestId.state_row.state(0))).toHaveCount(0)
  await expect(page.getByText('Evaluate model')).toHaveCount(0)

  await single_input.getByTestId(test_ids.split.input).fill('1 / (2 / 4) != 2')
  await find_model(page, 'unsat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
  await expect(page.getByTestId(TestId.state_row.state(0))).toHaveCount(0)
  await expect(page.getByText('Evaluate model')).toHaveCount(0)
});

test('adding a bunch of constraints', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  const n_constraints = 10
  for (let cindex = 0; cindex < n_constraints; cindex++) {
    const si = page.getByTestId(test_ids.split.single.get(cindex))
    await expect(si).toBeVisible()
    await si.getByTestId(test_ids.split.newline).click()
  }

  const si = page.getByTestId(test_ids.split.single.get(n_constraints - 1))
  await expect(si).toBeVisible()
})

test('adding then removing a bunch of constraints', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  const n_constraints = 10
  for (let cindex = 0; cindex < n_constraints; cindex++) {
    const si = page.getByTestId(test_ids.split.single.get(cindex))
    await expect(si).toBeVisible()
    await si.getByTestId(test_ids.split.newline).click()
  }

  const si = page.getByTestId(test_ids.split.single.get(n_constraints - 1))
  await expect(si).toBeVisible()

  for (let cindex = 0; cindex < n_constraints; cindex++) {
    const si = page.getByTestId(test_ids.split.single.get(cindex))
    await expect(si).toBeVisible()
    await si.getByTestId(test_ids.split.close).click()
    await expect(si).not.toBeVisible()
  }
})

test('multiple constraints', async ({ page }) => {
  await to_load(page)
  const single_inputs: Locator[] = []
  const test_ids = TestId.generic_multi_input('constraints')

  single_inputs.push(page.getByTestId(test_ids.split.single.get(0)))
  await expect(single_inputs[0]).toBeVisible()
  await single_inputs[0].getByTestId(test_ids.split.input).fill('Pr(A & B & C) = Pr(A) * Pr(B) * Pr(C)')
  await single_inputs[0].getByTestId(test_ids.split.newline).click()

  single_inputs.push(page.getByTestId(test_ids.split.single.get(1)))
  await expect(single_inputs[1]).toBeVisible()
  await single_inputs[1].getByTestId(test_ids.split.input).fill('Pr(A & B) = Pr(A) * Pr(B)')
  await single_inputs[1].getByTestId(test_ids.split.newline).click()

  single_inputs.push(page.getByTestId(test_ids.split.single.get(2)))
  await expect(single_inputs[2]).toBeVisible()
  await single_inputs[2].getByTestId(test_ids.split.input).fill('Pr(A & C) = Pr(A) * Pr(C)')
  await single_inputs[2].getByTestId(test_ids.split.newline).click()

  single_inputs.push(page.getByTestId(test_ids.split.single.get(3)))
  await expect(single_inputs[3]).toBeVisible()
  await single_inputs[3].getByTestId(test_ids.split.input).fill('Pr(B & C) = Pr(B) * Pr(C)')

  await find_model(page, 'sat')
  await expect(page.getByTestId(TestId.model_table)).toBeVisible({ timeout: DEFAULT_TIMEOUT })
  await expect(page.getByText(Constants.SAT)).toBeVisible()
})

test('weird model', async ({ page }) => {
  await to_load(page)
  const single_inputs: Locator[] = []
  const test_ids = TestId.generic_multi_input('constraints')

  await page.getByTestId(TestId.regular_toggle).check()

  single_inputs.push(page.getByTestId(test_ids.split.single.get(0)))
  await expect(single_inputs[0]).toBeVisible()
  await single_inputs[0].getByTestId(test_ids.split.input).fill('Pr(A & B & C) > Pr(A & B) * Pr(C)')
  await single_inputs[0].getByTestId(test_ids.split.newline).click()

  single_inputs.push(page.getByTestId(test_ids.split.single.get(1)))
  await expect(single_inputs[1]).toBeVisible()
  await single_inputs[1].getByTestId(test_ids.split.input).fill('Pr(A & B) = Pr(A) * Pr(B)')
  await single_inputs[1].getByTestId(test_ids.split.newline).click()

  single_inputs.push(page.getByTestId(test_ids.split.single.get(2)))
  await expect(single_inputs[2]).toBeVisible()
  await single_inputs[2].getByTestId(test_ids.split.input).fill('Pr(A & C) = Pr(A) * Pr(C)')
  await single_inputs[2].getByTestId(test_ids.split.newline).click()

  single_inputs.push(page.getByTestId(test_ids.split.single.get(3)))
  await expect(single_inputs[3]).toBeVisible()
  await single_inputs[3].getByTestId(test_ids.split.input).fill('Pr(B & C) = Pr(B) * Pr(C)')
  await single_inputs[3].getByTestId(test_ids.split.newline).click()

  single_inputs.push(page.getByTestId(test_ids.split.single.get(4)))
  await expect(single_inputs[4]).toBeVisible()
  await single_inputs[4].getByTestId(test_ids.split.input).fill('Pr(A & B) = Pr(C)')

  await page.waitForTimeout(Constants.DEFAULT_DEBOUNCE_MS)  // Wait for all the inputs to update correctly.

  await find_model(page, 'sat')
  // await expect(page.getByTestId(TestId.state_display_id)).toBeVisible()
  // await expect(page.getByText(Constants.SAT)).toBeVisible({ timeout: DEFAULT_TIMEOUT })  // Done searching for the model.
  await expect(page.getByTestId(TestId.exception_id)).not.toBeVisible()
})

test('show and hide batch input', async ({ page }) => {
  await to_load(page)

  const test_ids = TestId.generic_multi_input('constraints')
  const toggle_button = page.getByTestId(test_ids.toggle)
  const textbox = page.getByTestId(test_ids.batch.textbox)
  const parse_button = page.getByTestId(test_ids.batch.parse)

  await expect(textbox).not.toBeVisible()
  await expect(parse_button).not.toBeVisible()

  await toggle_button.click()
  await expect(textbox).toBeVisible()
  await expect(parse_button).toBeVisible()

  await toggle_button.click()
  await expect(textbox).not.toBeVisible()
  await expect(parse_button).not.toBeVisible()
})

const set_block_input = async (page: Page, test_ids: TestId.GenericMultiInputTestIds, constraints_text: string[]) => {
  const toggle_button = page.getByTestId(test_ids.toggle)
  const textbox = page.getByTestId(test_ids.batch.textbox)
  const parse_button = page.getByTestId(test_ids.batch.parse)

  const originally_visible = await textbox.isVisible()
  if (!originally_visible) {
    await toggle_button.click()
  }

  await textbox.fill(constraints_text.join('\n'))
  await page.waitForTimeout(Constants.DEFAULT_DEBOUNCE_MS)
  await parse_button.click()

  if (!originally_visible) {
    await toggle_button.click()
  }
}

test('pending edits cannot solve a stale constraint set', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, test_ids, ['1 = 1', '2 = 2'])

  const first_input = page.getByTestId(test_ids.split.single.get(0)).getByTestId(test_ids.split.input)
  await first_input.fill('1 = 2')
  // The button is disabled only for the 150 ms debounce window, too short to
  // assert on reliably. The UNSAT outcome below is what proves the stale
  // `1 = 1` was not solved.
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await find_model(page, 'unsat')
})

test('parse from batch input', async ({ page }) => {
  await to_load(page)

  const test_ids = TestId.generic_multi_input('constraints')
  const inputs = [
    'Pr(A & B & C) = Pr(A) * Pr(B) * Pr(B)',
    'Pr(A & B) = Pr(A) * Pr(B)',
    'Pr(B & C) = Pr(B) * Pr(C)',
    'Pr(A & C) = Pr(A) * Pr(C)',
  ]

  await set_block_input(page, test_ids, inputs)

  for (const [index, text] of inputs.entries()) {
    const element = page.getByTestId(test_ids.split.single.get(index))
    const element_textbox = element.getByTestId(test_ids.split.input)
    await expect(element_textbox).toBeVisible()
    await expect(element_textbox).toHaveValue(text)
  }
})

test('setting multiple evals at once', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, ['Pr(A & B) = Pr(A) * Pr(B)'])
  await find_model(page, 'sat')

  const eval_test_ids = TestId.generic_multi_input('eval')
  await set_block_input(page, eval_test_ids, ['Pr(A)', 'Pr(B)'])
  await expect(page.getByText('Exception')).not.toBeVisible()
})

test('detect division by zero', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, ['Pr(A & B) = Pr(A) * Pr(B)'])
  await find_model(page, 'sat')

  const eval_test_ids = TestId.generic_multi_input('eval')
  await set_block_input(page, eval_test_ids, ['Pr(A) / 0'])
  await expect(page.getByTestId(eval_test_ids.split.single.get(0))).toContainText(Constants.DIV0)
})

const cancel_solve = async (page: Page, timeout_ms?: number): Promise<void> => {
  const cancel_button = page.getByTestId(TestId.cancel_id)
  await cancel_button.click()

  const state_display = page.getByTestId(TestId.state_display_id)
  await expect(state_display).toContainText(Constants.CANCELLED, { timeout: timeout_ms })
}

  // This problem was picked because it should take a while to solve.
// The solver tries several inputs and strategies (see src/solver_inputs.ts).
// None of them answers this problem quickly, so it keeps a solve running.
const LONGISH_SOLVE: string[] = [
  'Pr(A)^5 + Pr(B)^5 + Pr(C)^5 = 1/3',
  'Pr(A & B)^3 = Pr(C | A)^2 * Pr(B)',
  'Pr(A & C) * Pr(B & C) * Pr(A & B) = 1/1000',
  'Pr(A | B & C) > Pr(A)^2 + 1/5',
  'Pr(D | A) = Pr(D | ~A)^3 + 1/4',
]
// A satisfiable problem that stays in flight long enough to inspect the
// no-model state (3-way independence now solves in ~15 ms).
const MEDIUM_SOLVE: string[] = [
  'Pr(X & Y) = Pr(X) * Pr(Y)', 'Pr(X & Z) = Pr(X) * Pr(Z)', 'Pr(X & U) = Pr(X) * Pr(U)', 'Pr(X & V) = Pr(X) * Pr(V)',
  'Pr(Y & Z) = Pr(Y) * Pr(Z)', 'Pr(Y & U) = Pr(Y) * Pr(U)', 'Pr(Y & V) = Pr(Y) * Pr(V)',
  'Pr(Z & U) = Pr(Z) * Pr(U)', 'Pr(Z & V) = Pr(Z) * Pr(V)', 'Pr(U & V) = Pr(U) * Pr(V)',
  'Pr(X & Y & Z) = Pr(X) * Pr(Y) * Pr(Z)', 'Pr(X & Y & U) = Pr(X) * Pr(Y) * Pr(U)', 'Pr(X & Y & V) = Pr(X) * Pr(Y) * Pr(V)',
  'Pr(X & Z & U) = Pr(X) * Pr(Z) * Pr(U)', 'Pr(X & Z & V) = Pr(X) * Pr(Z) * Pr(V)', 'Pr(X & U & V) = Pr(X) * Pr(U) * Pr(V)',
  'Pr(Y & Z & U) = Pr(Y) * Pr(Z) * Pr(U)', 'Pr(Y & Z & V) = Pr(Y) * Pr(Z) * Pr(V)', 'Pr(Y & U & V) = Pr(Y) * Pr(U) * Pr(V)',
  'Pr(Z & U & V) = Pr(Z) * Pr(U) * Pr(V)',
  'Pr(X & Y & Z & U) = Pr(X) * Pr(Y) * Pr(Z) * Pr(U)', 'Pr(X & Y & Z & V) = Pr(X) * Pr(Y) * Pr(Z) * Pr(V)',
  'Pr(X & Y & U & V) = Pr(X) * Pr(Y) * Pr(U) * Pr(V)', 'Pr(X & Z & U & V) = Pr(X) * Pr(Z) * Pr(U) * Pr(V)',
  'Pr(Y & Z & U & V) = Pr(Y) * Pr(Z) * Pr(U) * Pr(V)',
  'Pr(X & Y & Z & U & V) != Pr(X) * Pr(Y) * Pr(Z) * Pr(U) * Pr(V)',
]
const SUPER_LONG_SOLVE: string[] = LONGISH_SOLVE
const SHORT_WAIT_MS = 50

test('cancelling shows cancel message', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, LONGISH_SOLVE)

  void find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(SHORT_WAIT_MS)
  await cancel_solve(page, 20 * 1000)
})

type SplitInputLocators = {
  element: Locator
  input: Locator
  close: Locator
  newline: Locator
  output: Locator
}

type MultiInputBlockLocators = {
  element: Locator
  batch: {
    element: Locator,
    textbox: Locator
    parse_button: Locator
  }
  splits: SplitInputLocators[]
}

const get_multi_input_block = (page: Page, test_ids: TestId.GenericMultiInputTestIds, split_input_start_index: number, n_split_inputs: number): MultiInputBlockLocators => {
  const block = page.getByTestId(test_ids.id)
  const batch = block.getByTestId(test_ids.batch.id)
  const batch_textbox = block.getByTestId(test_ids.batch.textbox)
  const batch_parse_button = block.getByTestId(test_ids.batch.parse)
  const split_inputs: SplitInputLocators[] = []

  // Won't always work starting from zero, so check difference in actual test-id index and expected input_index if the element appears missing.
  const start_index = split_input_start_index
  const end_index = start_index + n_split_inputs
  for (let input_index = start_index; input_index < end_index; input_index++) {
    const si = block.getByTestId(test_ids.split.single.get(input_index))
    split_inputs.push({
      element: si,
      input: si.getByTestId(test_ids.split.input),
      close: si.getByTestId(test_ids.split.close),
      newline: si.getByTestId(test_ids.split.newline),
      output: si.getByTestId(test_ids.split.output),
    })
  }

  return {
    element: block,
    batch: {
      element: batch,
      textbox: batch_textbox,
      parse_button: batch_parse_button,
    },
    splits: split_inputs,
  }
}

const expect_disabled = async (loc: Locator, disabled: boolean): Promise<void> => {
  if (disabled) {
    await expect(loc).toBeDisabled()
  } else {
    await expect(loc).not.toBeDisabled()
  }
}

const expect_multi_input_block_disabled = async (block: MultiInputBlockLocators, disabled: boolean): Promise<void> => {
  if (await block.batch.element.isVisible()) {
    await expect_disabled(block.batch.textbox, disabled)
    await expect_disabled(block.batch.parse_button, disabled)
  }

  for (const si of block.splits) {
    await expect_disabled(si.close, disabled)
    await expect_disabled(si.input, disabled)
    await expect_disabled(si.newline, disabled)
  }
}

test('disable all input elements during solve', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = LONGISH_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array)

  void find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(SHORT_WAIT_MS)

  const constraint_block = get_multi_input_block(page, constraint_test_ids, 0, constraint_input_array.length)
  await expect_multi_input_block_disabled(constraint_block, true)
})

test('re-enable all input elements on cancel', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = LONGISH_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array)

  void find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(SHORT_WAIT_MS)
  await cancel_solve(page, Constants.CANCEL_OVERRIDE_TIMEOUT_MS + 10 * 1000)  // Boooo!

  const constraint_block = get_multi_input_block(page, constraint_test_ids, 0, constraint_input_array.length)
  await expect_multi_input_block_disabled(constraint_block, false)
})

test('re-enable all input elements on solve', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = ['Pr(A & B) = Pr(A) * Pr(B)']
  await set_block_input(page, constraint_test_ids, constraint_input_array)
  await find_model(page, 'sat')

  const constraint_block = get_multi_input_block(page, constraint_test_ids, 0, constraint_input_array.length)
  await expect_multi_input_block_disabled(constraint_block, false)
})

test('cancel takes at most a few seconds on long solves', { tag: '@slow' }, async ({ page }) => {
  test.setTimeout(30 * 1000)
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = SUPER_LONG_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array)

  void find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(SHORT_WAIT_MS)

  await cancel_solve(page, Constants.CANCEL_OVERRIDE_TIMEOUT_MS + 2000)  // booooooo
})

test('eval during 2nd solve says no model', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array1 = ['Pr(A & B) = Pr(A) * Pr(B)']
  await set_block_input(page, constraint_test_ids, constraint_input_array1)
  await find_model(page, 'sat')

  const constraint_input_array2 = LONGISH_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array2)
  const second_solve = find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(SHORT_WAIT_MS)

  const eval_test_ids = TestId.generic_multi_input('eval')
  const eval_input_array = ['Pr(A)', 'Pr(B)']
  await set_block_input(page, eval_test_ids, eval_input_array)

  const eval_block = get_multi_input_block(page, eval_test_ids, 0, eval_input_array.length)
  await expect(eval_block.splits[0].output).toContainText(Constants.NO_MODEL)

  await cancel_solve(page)
  await second_solve
})

test('eval after 1st solve after invalidation does NOT say no model', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array1 = ['Pr(A & B) = Pr(A) * Pr(B)']
  await set_block_input(page, constraint_test_ids, constraint_input_array1)
  await find_model(page, 'sat')

  const constraint_input_array2 = LONGISH_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array2)

  const eval_test_ids = TestId.generic_multi_input('eval')
  const eval_input_array = ['Pr(A)', 'Pr(B)']
  await set_block_input(page, eval_test_ids, eval_input_array)

  const eval_block = get_multi_input_block(page, eval_test_ids, 0, eval_input_array.length)
  await expect(eval_block.splits[0].output).not.toContainText(Constants.NO_MODEL)
})

const set_timeout = async (page: Page, total_seconds: number): Promise<void> => {
  const timeout_e = page.getByTestId(TestId.timeout.id)
  const seconds_e = timeout_e.getByTestId(TestId.timeout.seconds)
  await seconds_e.fill(total_seconds.toString())
}

test('eval during 2nd solve says no model then updates correctly with model', { tag: '@slow' }, async ({ page }) => {
  test.setTimeout(2 * 1000 * 60)  // 2 minutes to account for solve.
  await to_load(page)

  const solve_timeout_s = 2 * 60
  await set_timeout(page, solve_timeout_s)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = ['Pr(A & B) = Pr(A) * Pr(B)']
  await set_block_input(page, constraint_test_ids, constraint_input_array)
  await find_model(page, 'sat')

  const constraint_input_array2 = MEDIUM_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array2)
  const second_solve = find_model(page, 'sat', solve_timeout_s * 1000)
  // await find_model(page, 'sat', solve_timeout_s * 1000)
  await page.waitForTimeout(SHORT_WAIT_MS)

  const eval_test_ids = TestId.generic_multi_input('eval')
  const eval_input_array = ['Pr(-A & -B)']
  await set_block_input(page, eval_test_ids, eval_input_array)

  const eval_block = get_multi_input_block(page, eval_test_ids, 0, 1)
  await expect(eval_block.splits[0].output).toContainText(Constants.NO_MODEL)
  await second_solve
  await expect(eval_block.splits[0].output).not.toContainText(Constants.NO_MODEL)
})

// Regressions from the December 2026 code review.

const constraint_input = (page: Page, index: number = 0): Locator => {
  const test_ids = TestId.generic_multi_input('constraints')
  return page.getByTestId(test_ids.split.single.get(index)).getByTestId(test_ids.split.input)
}

test('ticking Regular does not enable Find Model for an invalid or empty input', async ({ page }) => {
  await to_load(page)
  const find = page.getByTestId(TestId.find_model)
  await expect(find).toBeDisabled()
  await page.getByTestId(TestId.regular_toggle).check()
  await expect(find).toBeDisabled()

  await constraint_input(page).fill('Pr(A) = ')
  await expect(find).toBeDisabled()
  await page.getByTestId(TestId.regular_toggle).uncheck()
  await expect(find).toBeDisabled()

  await constraint_input(page).fill('Pr(A) = 1/2')
  await expect(find).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await expect(page.locator('.global-error')).toBeHidden()
})

test('a failed solve does not leave the previous model on screen', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A & B) = Pr(A) * Pr(B)')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.model_table)).toBeVisible()

  await constraint_input(page).fill('Pr(A & B & C & D & E & F & G & H & I & J & K & L & M) = 1')
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await page.getByTestId(TestId.find_model).click()
  await expect(page.getByTestId(TestId.state_display_id)).toContainText('at most 12 distinct sentence letters')
  await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
  await expect(page.getByText('Evaluate model')).toHaveCount(0)
})

test('Backspace at the start of the first row does not merge it into the second row', async ({ page }) => {
  await to_load(page)
  await constraint_input(page, 0).fill('Pr(A) = 1')
  await constraint_input(page, 0).press('End')
  await constraint_input(page, 0).press('Enter')
  await constraint_input(page, 1).fill('Pr(B) = 1')
  await page.waitForTimeout(2 * Constants.DEFAULT_DEBOUNCE_MS)

  await constraint_input(page, 0).focus()
  await constraint_input(page, 0).evaluate((element: HTMLInputElement) => element.setSelectionRange(0, 0))
  await constraint_input(page, 0).press('Backspace')
  await page.waitForTimeout(2 * Constants.DEFAULT_DEBOUNCE_MS)
  await expect(constraint_input(page, 0)).toHaveValue('Pr(A) = 1')
  await expect(constraint_input(page, 1)).toHaveValue('Pr(B) = 1')

  // At the start of a later row it still joins onto the end of the row above.
  await constraint_input(page, 1).focus()
  await constraint_input(page, 1).evaluate((element: HTMLInputElement) => element.setSelectionRange(0, 0))
  await constraint_input(page, 1).press('Backspace')
  await expect(constraint_input(page, 0)).toHaveValue('Pr(A) = 1Pr(B) = 1')
})

test('real variables are shown with the model, even without sentence letters', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('x^2 = 2 & x > 0')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
  await expect(page.getByTestId(TestId.variable_table)).toBeVisible()
  await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('1.4142')
  await expect(page.getByText('Evaluate model')).toBeVisible()

  await constraint_input(page).fill('Pr(A) = x & x = 1/3')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.model_table)).toBeVisible()
  await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('1')
  await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('3')
})

test('an upper-case letter outside Pr(...) is a syntax error, not a variable', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A) > B')
  await page.waitForTimeout(2 * Constants.DEFAULT_DEBOUNCE_MS)
  await expect(page.getByTestId(TestId.find_model)).toBeDisabled()
  await constraint_input(page).fill('Pr(A) > Pr(B)')
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
})

test('large exact values are displayed without rounding', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A) = 12345678901234567891/100000000000000000000')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.state_row.value(0))).toContainText('12345678901234567891')
  await expect(page.getByTestId(TestId.state_row.value(1))).toContainText('87654321098765432109')
})

test('reaching the time limit is reported as a timeout', async ({ page }) => {
  await to_load(page)
  await set_block_input(page, TestId.generic_multi_input('constraints'), SUPER_LONG_SOLVE)
  const seconds = page.getByTestId(TestId.timeout.id).getByTestId(TestId.timeout.seconds)
  await seconds.fill('2')
  await seconds.blur()
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await page.getByTestId(TestId.find_model).click()
  const state = page.getByTestId(TestId.state_display_id)
  await expect(state).toContainText(Constants.UNKNOWN, { timeout: DEFAULT_TIMEOUT })
  await expect(state).toContainText('2-second time limit')
})

test('many solves in one session keep working', { tag: '@slow' }, async ({ page }) => {
  test.setTimeout(5 * 60 * 1000)
  await to_load(page)
  await constraint_input(page).fill('Pr(A) = 1/2')
  const find = page.getByTestId(TestId.find_model)
  const state = page.getByTestId(TestId.state_display_id)
  await expect(find).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  // One Z3 context per solve used to exhaust Z3's memory after about 186 solves.
  for (let i = 0; i < 260; i++) {
    await page.getByTestId(TestId.regular_toggle).setChecked(i % 2 === 0)
    await find.click()
    await expect(state).toContainText(Constants.SAT, { timeout: DEFAULT_TIMEOUT })
  }
  await expect(page.locator('.global-error')).toBeHidden()
})

// The same regressions in the trivalent modes, which have their own
// translation and model evaluator but share the solver and the interface.

type SemanticMode = 'classical' | 'ers' | 'cck'
const TRIVALENT_MODES: SemanticMode[] = ['ers', 'cck']
const ALL_MODES: SemanticMode[] = ['classical', 'ers', 'cck']

// The two toggles are mutually exclusive; ticking one unticks the other.
const set_semantics = async (page: Page, mode: SemanticMode): Promise<void> => {
  await page.getByTestId(TestId.solver_method.trivalent_toggle).setChecked(mode === 'ers')
  await page.getByTestId(TestId.solver_method.trivalent_cck_toggle).setChecked(mode === 'cck')
}

test('the semantic toggles do not enable Find Model for an invalid or empty input', async ({ page }) => {
  await to_load(page)
  const find = page.getByTestId(TestId.find_model)
  await expect(find).toBeDisabled()
  await set_semantics(page, 'ers')
  await expect(find).toBeDisabled()

  await constraint_input(page).fill('Pr(A) = ')
  await expect(find).toBeDisabled()
  await set_semantics(page, 'cck')
  await expect(find).toBeDisabled()
  await set_semantics(page, 'classical')
  await expect(find).toBeDisabled()

  await constraint_input(page).fill('Pr(A) = 1/2')
  await expect(find).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await expect(page.locator('.global-error')).toBeHidden()
})

for (const mode of TRIVALENT_MODES) {
  test(`real variables are shown with the model in ${mode} mode`, async ({ page }) => {
    await to_load(page)
    await set_semantics(page, mode)
    await constraint_input(page).fill('x^2 = 2 & x > 0')
    await find_model(page, 'sat', DEFAULT_TIMEOUT)
    await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
    await expect(page.getByTestId(TestId.variable_table)).toBeVisible()
    await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('1.4142')
    await expect(page.getByText('Evaluate model')).toBeVisible()

    await constraint_input(page).fill('x = 12345678901234567891/100000000000000000000')
    await find_model(page, 'sat', DEFAULT_TIMEOUT)
    await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('12345678901234567891')

    await constraint_input(page).fill('Pr(A) = x & x = 1/3')
    await find_model(page, 'sat', DEFAULT_TIMEOUT)
    await expect(page.getByTestId(TestId.model_table)).toBeVisible()
    await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('1')
    await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('3')
    await expect(page.getByTestId(TestId.solver_method.badge)).toContainText(mode === 'ers' ? 'ERS' : 'CCK')
  })
}

for (const mode of ALL_MODES) {
  test(`a variable Z3 left unassigned can be evaluated in ${mode} mode`, async ({ page }) => {
    await to_load(page)
    await set_semantics(page, mode)
    await constraint_input(page).fill('Pr(A) = 1/2 & 0*x = 0')
    await find_model(page, 'sat', DEFAULT_TIMEOUT)

    const eval_test_ids = TestId.generic_multi_input('eval')
    await set_block_input(page, eval_test_ids, ['x'])
    const eval_block = get_multi_input_block(page, eval_test_ids, 0, 1)
    await expect(eval_block.splits[0].output).toContainText('⟾', { timeout: DEFAULT_TIMEOUT })
    await expect(eval_block.splits[0].output).not.toContainText('Exception')
  })
}

test('the evaluator marks a result that depends on an undefined term', async ({ page }) => {
  await to_load(page)
  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, ['Pr(B) = 0', 'Pr(A) = 1/2'])
  await find_model(page, 'sat')

  const eval_test_ids = TestId.generic_multi_input('eval')
  await set_block_input(page, eval_test_ids, ['Pr(A | B) = 0'])
  const eval_block = get_multi_input_block(page, eval_test_ids, 0, 1)
  await expect(eval_block.splits[0].output).toContainText(Constants.UNDEFINED_TERM_NOTE, { timeout: DEFAULT_TIMEOUT })

  await set_block_input(page, eval_test_ids, ['Pr(A) = 1/2'])
  await expect(eval_block.splits[0].output).toContainText('⊤', { timeout: DEFAULT_TIMEOUT })
  await expect(eval_block.splits[0].output).not.toContainText(Constants.UNDEFINED_TERM_NOTE)
})

test('a trivalent probability with zero true-plus-false mass is defined; a zero denominator is marked', async ({ page }) => {
  await to_load(page)
  await set_semantics(page, 'ers')
  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, ['Pr(A -> B) = 1', 'Pr(A) = 0'])
  await find_model(page, 'sat')

  const eval_test_ids = TestId.generic_multi_input('eval')
  await set_block_input(page, eval_test_ids, ['Pr(B | A) = 1'])
  const eval_block = get_multi_input_block(page, eval_test_ids, 0, 1)
  await expect(eval_block.splits[0].output).toContainText('⊤', { timeout: DEFAULT_TIMEOUT })
  await expect(eval_block.splits[0].output).not.toContainText(Constants.UNDEFINED_TERM_NOTE)

  await set_block_input(page, eval_test_ids, ['1 / Pr(A) = 0'])
  await expect(eval_block.splits[0].output).toContainText(Constants.UNDEFINED_TERM_NOTE, { timeout: DEFAULT_TIMEOUT })
})

test('a failed CCK solve does not leave the previous model on screen', async ({ page }) => {
  await to_load(page)
  await set_semantics(page, 'cck')
  await constraint_input(page).fill('Pr(A) = 1 & Pr(~A) = 1')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.model_table)).toBeVisible()

  await constraint_input(page).fill('Pr(A v B v C v D v E v F v G v H) = 1')
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await page.getByTestId(TestId.find_model).click()
  await expect(page.getByTestId(TestId.state_display_id)).toContainText('CCK mode supports at most 7 distinct sentence letters')
  await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
  await expect(page.getByText('Evaluate model')).toHaveCount(0)
})

test('many solves across the three semantic modes keep working', { tag: '@slow' }, async ({ page }) => {
  test.setTimeout(5 * 60 * 1000)
  await to_load(page)
  await constraint_input(page).fill('Pr(A) = 1/2')
  const find = page.getByTestId(TestId.find_model)
  const state = page.getByTestId(TestId.state_display_id)
  await expect(find).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  // Every mode solves through the one shared Z3 context. Changing the mode
  // invalidates the previous result, so each SAT below is a new solve.
  for (let i = 0; i < 260; i++) {
    await set_semantics(page, ALL_MODES[i % ALL_MODES.length])
    await find.click()
    await expect(state).toContainText(Constants.SAT, { timeout: DEFAULT_TIMEOUT })
  }
  await expect(page.locator('.global-error')).toBeHidden()
})
