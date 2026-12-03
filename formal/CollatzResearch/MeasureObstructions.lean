import CollatzResearch.Basic

/-!
Concrete counterexamples to plausible monotonic measures for the shortcut map.
Nothing here proves or disproves the Collatz conjecture.
-/

namespace CollatzResearch.MeasureCounterexamples

/-!
## 1. Odd numbers need not descend in one `step`
-/

theorem step_three : step 3 = 5 := by decide

theorem not_every_odd_descends :
    ¬ ∀ n : Nat, 1 < n → n % 2 = 1 → step n < n := by
  intro h
  have hlt := h 3 (by decide) (by decide)
  rw [step_three] at hlt
  omega

/-!
## 2. Two steps need not yield strict descent
-/

theorem iter2_at_three : iter step 2 3 = 8 := by decide

theorem not_every_two_step_descends :
    ¬ ∀ n : Nat, 1 < n → iter step 2 n < n := by
  intro h
  have hlt := h 3 (by decide)
  rw [iter2_at_three] at hlt
  omega

/-!
## 3. Explicit long non-descent: `255 = 2^8 - 1`
-/

theorem two_pow_eight_minus_one : 2 ^ 8 - 1 = 255 := by decide

theorem iter_step_0_255 : iter step 0 255 = 255 := rfl
theorem iter_step_1_255 : iter step 1 255 = 383 := by decide
theorem iter_step_2_255 : iter step 2 255 = 575 := by decide
theorem iter_step_3_255 : iter step 3 255 = 863 := by decide
theorem iter_step_4_255 : iter step 4 255 = 1295 := by decide
theorem iter_step_5_255 : iter step 5 255 = 1943 := by decide
theorem iter_step_6_255 : iter step 6 255 = 2915 := by decide
theorem iter_step_7_255 : iter step 7 255 = 4373 := by decide
theorem iter_step_8_255 : iter step 8 255 = 6560 := by decide

theorem iter255_ge_start (j : Nat) (hj : j ≤ 8) : 255 ≤ iter step j 255 := by
  match j with
  | 0 => rw [iter_step_0_255]; decide
  | 1 => rw [iter_step_1_255]; decide
  | 2 => rw [iter_step_2_255]; decide
  | 3 => rw [iter_step_3_255]; decide
  | 4 => rw [iter_step_4_255]; decide
  | 5 => rw [iter_step_5_255]; decide
  | 6 => rw [iter_step_6_255]; decide
  | 7 => rw [iter_step_7_255]; decide
  | 8 => rw [iter_step_8_255]; decide
  | k + 9 => omega

theorem two_fifty_five_eight_steps_nondecreasing :
    ∀ j : Nat, j ≤ 8 → 255 ≤ iter step j 255 :=
  iter255_ge_start

theorem no_uniform_bound_witness :
    ∃ n : Nat, 1 < n ∧ ∀ j : Nat, j ≤ 8 → n ≤ iter step j n :=
  ⟨255, by decide, fun j hj => iter255_ge_start j hj⟩

/-!
## 4. Syracuse odd-part map: local definitions (no Syracuse import)
-/

/-- 2-adic valuation; `v2 0 = 0` by convention. -/
def v2 (n : Nat) : Nat :=
  if n = 0 ∨ n % 2 = 1 then
    0
  else
    v2 (n / 2) + 1
decreasing_by
  refine Nat.div_lt_self ?_ (by decide)
  have hne : n ≠ 0 := by
    intro hz
    exact absurd (Or.inl hz) ‹¬ (n = 0 ∨ n % 2 = 1)›
  exact Nat.pos_of_ne_zero hne

/-- Strip all factors of two. -/
def oddPart (n : Nat) : Nat := n / 2 ^ v2 n

/-- Syracuse reduction on an odd seed: `oddPart (3n+1)`. -/
def S (n : Nat) : Nat := oddPart (3 * n + 1)

theorem S_three : S 3 = 5 := by native_decide

theorem not_S_always_descends :
    ¬ ∀ n : Nat, 1 < n → n % 2 = 1 → S n < n := by
  intro h
  have hlt := h 3 (by decide) (by decide)
  rw [S_three] at hlt
  omega

/-- First odd re-entry along `11 ↦ 17 ↦ 26 ↦ 13`. -/
theorem iter_step_3_11 : iter step 3 11 = 13 := by decide

theorem oddPart_twelve : oddPart 12 = 3 := by native_decide

theorem oddPart_fourteen : oddPart (13 + 1) = 7 := by native_decide

theorem oddPart_succ_drop_fails_at_eleven :
    oddPart (iter step 3 11 + 1) > oddPart (11 + 1) := by
  rw [iter_step_3_11, oddPart_twelve, oddPart_fourteen]
  decide

theorem not_always_oddPart_succ_drop_after_three_steps :
    ¬ ∀ n : Nat, 1 < n → n % 2 = 1 → oddPart (iter step 3 n + 1) < oddPart (n + 1) := by
  intro h
  have hlt := h 11 (by decide) (by decide)
  have hg := oddPart_succ_drop_fails_at_eleven
  omega

end CollatzResearch.MeasureCounterexamples
