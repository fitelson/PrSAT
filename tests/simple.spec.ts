import { test, expect, Page, Locator } from '@playwright/test'
import * as TestId from './test_ids'
import * as Constants from '../src/constants'
import { fallthrough } from '../src/utils'

const URL = 'http://127.0.0.1:5174/'
const DEFAULT_TIMEOUT = 20_000

const to_load = async (page: Page): Promise<void> => {
  await page.goto(URL, { waitUntil: 'domcontentloaded' })
  await expect(page.getByTestId(TestId.z3_status)).toBeEmpty({ timeout: DEFAULT_TIMEOUT })
}

const find_model = async (page: Page, with_result: 'sat' | 'unsat' | 'unknown' | 'cancelled', timeout_ms?: number) => {
  const state_display = page.getByTestId(TestId.state_display_id)
  await page.getByTestId(TestId.find_model).click()
  // Right after we click, we want to be searching!
  await state_display.getByText(Constants.SEARCH).isVisible()

  if (with_result === 'sat') {
    await expect(state_display).toContainText(Constants.SAT, { timeout: timeout_ms })
  } else if (with_result === 'unsat') {
    await expect(state_display).toContainText(Constants.UNSAT, { timeout: timeout_ms })
  } else if (with_result === 'unknown') {
    await expect(state_display).toContainText(Constants.UNKNOWN, { timeout: timeout_ms })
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

test('random search SAT for Pr(A) = 1/2', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  const single_input = page.getByTestId(test_ids.split.single.get(0))
  await single_input.getByTestId(test_ids.split.input).fill('Pr(A) = 1/2')

  // Switch solver to random search.
  const solver_select = page.getByTestId(TestId.solver_method.select)
  await solver_select.selectOption('random')

  // Seed + attempts inputs should appear.
  await expect(page.getByTestId(TestId.solver_method.seed_input)).toBeVisible()
  await expect(page.getByTestId(TestId.solver_method.attempts_input)).toBeVisible()

  // Use a fixed seed so the run is reproducible.
  await page.getByTestId(TestId.solver_method.seed_input).fill('e2e-sat-half')

  await page.getByTestId(TestId.find_model).click()

  await expect(page.getByText(Constants.SAT)).toBeVisible({ timeout: DEFAULT_TIMEOUT })
  const badge = page.getByTestId(TestId.solver_method.badge)
  await expect(badge).toBeVisible()
  await expect(badge).toContainText('Random Search')
  await expect(badge).toContainText('e2e-sat-half')
})

test('random search returns unknown for irrational constraint', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  const single_input = page.getByTestId(test_ids.split.single.get(0))
  // Pr(A)^2 = 1/2 → Pr(A) = sqrt(1/2), irrational; random search returns unknown.
  await single_input.getByTestId(test_ids.split.input).fill('Pr(A)^2 = 1/2')

  const solver_select = page.getByTestId(TestId.solver_method.select)
  await solver_select.selectOption('random')
  await page.getByTestId(TestId.solver_method.seed_input).fill('e2e-irrational')

  await page.getByTestId(TestId.find_model).click()
  await expect(page.getByText(Constants.UNKNOWN)).toBeVisible({ timeout: DEFAULT_TIMEOUT })
})

test('solver dropdown shows options only for Random Search', async ({ page }) => {
  await page.route('http://127.0.0.1:31415/ping', async (route) => await route.abort())
  await to_load(page)

  // Default: Z3 selected, random options hidden.
  await expect(page.getByTestId(TestId.solver_method.seed_input)).not.toBeVisible()
  const maple_bridge = page.getByTestId(TestId.solver_method.maple_bridge_toggle)
  await expect(maple_bridge).not.toBeVisible()

  const solver_select = page.getByTestId(TestId.solver_method.select)
  await solver_select.selectOption('random')
  await expect(page.getByTestId(TestId.solver_method.seed_input)).toBeVisible()
  await expect(maple_bridge).toBeVisible()
  await expect(maple_bridge).not.toBeChecked()
  await expect(maple_bridge).toBeDisabled()

  await solver_select.selectOption('z3')
  await expect(page.getByTestId(TestId.solver_method.seed_input)).not.toBeVisible()
  await expect(maple_bridge).not.toBeVisible()
})

test('Maple bridge can be selected only when it is connected', async ({ page }) => {
  await page.route('http://127.0.0.1:31415/ping', async (route) => await route.fulfill({
    status: 200,
    contentType: 'application/json',
    headers: { 'Access-Control-Allow-Origin': '*' },
    body: JSON.stringify({ ok: true }),
  }))
  await to_load(page)
  await page.getByTestId(TestId.solver_method.select).selectOption('random')
  const maple_bridge = page.getByTestId(TestId.solver_method.maple_bridge_toggle)
  await expect(maple_bridge).toBeEnabled()
  await expect(maple_bridge).not.toBeChecked()
  await maple_bridge.check()
  await expect(maple_bridge).toBeChecked()
})

test('editing a parsed constraint immediately disables stale solving', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')
  const input = page.getByTestId(test_ids.split.single.get(0)).getByTestId(test_ids.split.input)
  const find_button = page.getByTestId(TestId.find_model)

  await input.fill('Pr(A) = 1/2')
  await page.waitForTimeout(Constants.DEFAULT_DEBOUNCE_MS + 50)
  await expect(find_button).toBeEnabled()

  await input.fill('this is not a constraint')
  await expect(find_button).toBeDisabled()
})

test('Random Search short-circuits an undefined disjunct', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')
  const input = page.getByTestId(test_ids.split.single.get(0)).getByTestId(test_ids.split.input)
  await input.fill('(1 = 1) ∨ (1 / 0 = 0)')
  await page.getByTestId(TestId.solver_method.select).selectOption('random')
  await find_model(page, 'sat')
})

test('CCK rejects a truth table that exceeds the local resource limit', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')
  const input = page.getByTestId(test_ids.split.single.get(0)).getByTestId(test_ids.split.input)
  await input.fill('Pr(A & B & C & D & E & F & G & H) = 1')
  await page.getByTestId(TestId.solver_method.trivalent_cck_toggle).check()
  await page.getByTestId(TestId.find_model).click()
  await expect(page.getByTestId(TestId.state_display_id)).toContainText('CCK mode supports at most 7')
})

test('trivalent toggle runs through the visible selector', async ({ page }) => {
  await to_load(page)
  const test_ids = TestId.generic_multi_input('constraints')

  const single_input = page.getByTestId(test_ids.split.single.get(0))
  await single_input.getByTestId(test_ids.split.input).fill('Pr((A -> B) & C) > Pr(A -> B)')

  const solver_select = page.getByTestId(TestId.solver_method.select)
  await solver_select.selectOption('z3')
  await page.getByTestId(TestId.solver_method.trivalent_toggle).check()
  await expect(page.getByTestId(TestId.solver_method.seed_input)).not.toBeVisible()

  await page.getByTestId(TestId.find_model).click()
  await expect(page.getByText(Constants.SAT)).toBeVisible({ timeout: DEFAULT_TIMEOUT })

  const badge = page.getByTestId(TestId.solver_method.badge)
  await expect(badge).toBeVisible()
  await expect(badge).toContainText('Pr3SAT')
  await expect(badge).toContainText('ERS')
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
const LIKELIHOOD_RATIO_SOLVE: string[] = [
  '(Pr(H | E1 & E2) - Pr(H | ~E1 & E2)) = (Pr(H | E1) - Pr(H | ~E1))',
  '(Pr(H | E2 & E1) - Pr(H | ~E2 & E1)) = (Pr(H | E2) - Pr(H | ~E2))',
  'Pr(H | E1) - Pr(H | ~E1) = 1/2',
  'Pr(H | E2) - Pr(H | ~E2) = -1/2',
  'Pr(H | E1 & E2) - Pr(H | ~(E1 & E2)) != 0',
]
const SUPER_LONG_SOLVE: string[] = LONGISH_SOLVE
const SHORT_WAIT_MS = 50

test('direct Z3 preserves the fast regular likelihood-ratio UNSAT result', async ({ page }) => {
  await to_load(page)
  await set_block_input(page, TestId.generic_multi_input('constraints'), LIKELIHOOD_RATIO_SOLVE)
  await page.getByTestId(TestId.regular_toggle).check()
  await find_model(page, 'unsat', 10_000)
})

test('direct ERS Z3 preserves totalized zero-denominator semantics', async ({ page }) => {
  await to_load(page)
  await set_block_input(page, TestId.generic_multi_input('constraints'), [
    'Pr(A -> B) = 0',
    'Pr(A) = 0',
  ])
  await page.getByTestId(TestId.solver_method.trivalent_toggle).check()
  await find_model(page, 'unsat', 10_000)
})

test('cancelling shows cancel message', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  await set_block_input(page, constraint_test_ids, LONGISH_SOLVE)

  await find_model(page, 'cancelled')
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
  const batch_parse_button = block.getByTestId(test_ids.batch.textbox)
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

  find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(SHORT_WAIT_MS)

  const constraint_block = get_multi_input_block(page, constraint_test_ids, 0, constraint_input_array.length)
  await expect_multi_input_block_disabled(constraint_block, true)
})

test('re-enable all input elements on cancel', async ({ page }) => {
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = LONGISH_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array)

  await find_model(page, 'cancelled')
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

test.skip('cancel takes at most a few seconds on long solves', { tag: '@slow' }, async ({ page }) => {
  test.setTimeout(2 * 1000 * 60)  // 2 minutes to account for the long waits.
  await to_load(page)

  const constraint_test_ids = TestId.generic_multi_input('constraints')
  const constraint_input_array = SUPER_LONG_SOLVE
  await set_block_input(page, constraint_test_ids, constraint_input_array)

  find_model(page, 'cancelled').catch((e) => { throw e })
  await page.waitForTimeout(1.5 * 1000 * 60)  // I'm not going to want to run this test every time, but this should ensure the cancel takes forever.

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

  // The second direct Z3 call remains in flight long enough to inspect the
  // no-model state.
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

// The same regressions in this app's other semantic modes and second solver.

test('real variables are shown with the model in the trivalent modes', async ({ page }) => {
  for (const toggle of [TestId.solver_method.trivalent_toggle, TestId.solver_method.trivalent_cck_toggle]) {
    await to_load(page)
    await constraint_input(page).fill('Pr(A -> B) = x & x = 1/3')
    await page.getByTestId(toggle).check()
    await find_model(page, 'sat', DEFAULT_TIMEOUT)
    await expect(page.getByTestId(TestId.solver_method.badge)).toContainText('Pr3SAT')
    await expect(page.getByTestId(TestId.model_table)).toBeVisible()
    await expect(page.getByTestId(TestId.variable_table)).toBeVisible()
    await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('1')
    await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('3')

    // No sentence letters: the variables table and the evaluator still appear.
    await constraint_input(page).fill('x^2 = 2 & x > 0')
    await find_model(page, 'sat', DEFAULT_TIMEOUT)
    await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
    await expect(page.getByTestId(TestId.variable_value('x'))).toContainText('1.4142')
    await expect(page.getByText('Evaluate model')).toBeVisible()
  }
})

test('a failed Random Search solve does not leave the previous model on screen', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(A & B) = Pr(A) * Pr(B)')
  await page.getByTestId(TestId.solver_method.select).selectOption('random')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)
  await expect(page.getByTestId(TestId.model_table)).toBeVisible()
  // Random Search has no real variables, so it never shows a variables table.
  await expect(page.getByTestId(TestId.variable_table)).toHaveCount(0)

  // Random Search rejects free real variables; the old model must go away.
  await constraint_input(page).fill('Pr(A) = x')
  await expect(page.getByTestId(TestId.find_model)).toBeEnabled({ timeout: DEFAULT_TIMEOUT })
  await page.getByTestId(TestId.find_model).click()
  await expect(page.getByTestId(TestId.state_display_id)).toContainText('free real variables', { timeout: DEFAULT_TIMEOUT })
  await expect(page.getByTestId(TestId.model_table)).toHaveCount(0)
  await expect(page.getByText('Evaluate model')).toHaveCount(0)
})

test('the evaluator marks a result that depends on an undefined term', async ({ page }) => {
  await to_load(page)
  await constraint_input(page).fill('Pr(B) = 0 & Pr(A) = 1/2')
  await find_model(page, 'sat', DEFAULT_TIMEOUT)

  const eval_test_ids = TestId.generic_multi_input('eval')
  await set_block_input(page, eval_test_ids, ['Pr(A | B) = 0', 'Pr(A) = 1/2'])
  const rows = get_multi_input_block(page, eval_test_ids, 0, 2)
  await expect(rows.splits[0].output).toContainText(Constants.UNDEFINED_TERM_NOTE)
  await expect(rows.splits[1].output).toContainText('⊤')
  await expect(rows.splits[1].output).not.toContainText(Constants.UNDEFINED_TERM_NOTE)
})
