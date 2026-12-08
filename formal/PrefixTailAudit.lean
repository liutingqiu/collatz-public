import CollatzResearch.FixedDenominatorCollision
import CollatzResearch.SignedTailControls
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option pp.fullNames true
set_option format.width 120

-- These complete interfaces keep every premise of the seven final results.
section PrefixTypes
open CollatzResearch CollatzResearch.FixedDenominatorCollision

example : ∀ {d L a b : Nat}, d % 2 = 1 → SharedParity d L a b →
    ((2 ^ L : Nat) : Int) *
      ((iter (numeratorStep d) L a : Int) - (iter (numeratorStep d) L b : Int)) =
    ((3 ^ oddSteps d L a : Nat) : Int) * ((a : Int) - (b : Int)) :=
  @shared_word_difference

example : ∀ {d L a b : Nat}, d % 2 = 1 → SharedParity d L a b →
    ((2 ^ L : Nat) : Int) ∣ (a : Int) - (b : Int) := @shared_future_two_dvd

example : ∀ {d L a b : Nat}, d % 2 = 1 →
    (∀ t, t < L → iter (numeratorStep d) t a % 2 = iter (numeratorStep d) t b % 2) →
    a < 2 ^ L → b < 2 ^ L → a = b := @equal_of_shared_prefix_of_lt

-- The shared prefix stops before L; either strict height bound is necessary.
example : SharedParity 3 3 0 8 ∧ (0 : Nat) ≠ 8 ∧
    iter (numeratorStep 3) 3 0 % 2 ≠ iter (numeratorStep 3) 3 8 % 2 := by
  refine ⟨?_, by decide⟩
  intro t ht
  have h : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide
example : SharedParity 3 3 8 0 ∧ (8 : Nat) ≠ 0 := by
  refine ⟨?_, by decide⟩
  intro t ht
  have h : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide
example : SharedParity 3 0 0 0 := by intro t ht; omega
example : iter (numeratorStep 3) 3 1 = 3 ∧ iter (numeratorStep 3) 3 9 = 12 ∧
    (8 : Int) * (3 - 12) = 9 * (1 - 9) := by decide
end PrefixTypes

section TailTypes
open CollatzResearch.SignedTailMinimum

example : ∀ (d : Nat) (a : Int), 0 < d → d % 2 = 1 → ∀ t : Nat,
    0 < d ∧
    (2 * orbit d a (t + 1) =
      if orbit d a t % 2 = 0 then orbit d a t else 3 * orbit d a t + (d : Int)) ∧
    2 * (orbit d a (t + 1)).natAbs ≤ 3 * (orbit d a t).natAbs + d :=
  actual_orbit_recursion_and_bound

example : ∀ (d : Nat) (a : Int),
    (∀ i j, orbit d a i = orbit d a j → i = j) →
    ∀ B : Nat, ∃ T : Nat, ∀ t : Nat, T ≤ t → B ≤ (orbit d a t).natAbs :=
  actual_orbit_escape

example : ∀ (d : Nat) (a : Int), 0 < d → d % 2 = 1 →
    (∀ i j, orbit d a i = orbit d a j → i = j) →
    ∀ n : Nat, a.natAbs < d * 2 ^ n → ∃ s : Nat,
      d * 2 ^ n ≤ (orbit d a s).natAbs ∧
      (orbit d a s).natAbs < d * 2 ^ (n + 1) ∧
      ∀ t : Nat, s ≤ t → (orbit d a s).natAbs ≤ (orbit d a t).natAbs :=
  actual_orbit_tail_minimum_at_scale

example : ∀ (d : Nat) (a : Int), 0 < d → d % 2 = 1 →
    (∀ i j, orbit d a i = orbit d a j → i = j) →
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ∃ s : Nat,
      d * 2 ^ n ≤ (orbit d a s).natAbs ∧
      (orbit d a s).natAbs < d * 2 ^ (n + 1) ∧
      ∀ t : Nat, s ≤ t → (orbit d a s).natAbs ≤ (orbit d a t).natAbs :=
  actual_orbit_tail_minimum_all_large_scales
end TailTypes

-- The declaration list and kernel-value checks below cover every selected theorem.

#check CollatzResearch.FixedDenominatorCollision.numeratorStep
#check CollatzResearch.FixedDenominatorCollision.SharedParity
#check CollatzResearch.FixedDenominatorCollision.oddSteps
#check CollatzResearch.SignedTailMinimum.signedStep
#check CollatzResearch.SignedTailMinimum.orbit
#check CollatzResearch.FixedDenominatorCollision.numeratorStep_one
#check CollatzResearch.FixedDenominatorCollision.even_step_double
#check CollatzResearch.FixedDenominatorCollision.odd_step_double
#check CollatzResearch.FixedDenominatorCollision.sharedParity_tail
#check CollatzResearch.FixedDenominatorCollision.step_difference
#check CollatzResearch.FixedDenominatorCollision.shared_oddSteps_eq
#check CollatzResearch.FixedDenominatorCollision.shared_word_difference
#check CollatzResearch.FixedDenominatorCollision.shared_future_two_dvd
#check CollatzResearch.FixedDenominatorCollision.equal_of_shared_prefix_of_lt
#check CollatzResearch.SignedTailMinimum.signedStep_one
#check CollatzResearch.SignedTailMinimum.orbit_zero
#check CollatzResearch.SignedTailMinimum.orbit_succ
#check CollatzResearch.SignedTailMinimum.orbit_add
#check CollatzResearch.SignedTailMinimum.even_branch_exact
#check CollatzResearch.SignedTailMinimum.odd_branch_divisible
#check CollatzResearch.SignedTailMinimum.odd_branch_exact
#check CollatzResearch.SignedTailMinimum.signed_branch_semantics
#check CollatzResearch.SignedTailMinimum.signedStep_magnitude
#check CollatzResearch.SignedTailMinimum.actual_orbit_recursion_and_bound
#check CollatzResearch.SignedTailMinimum.signedShortcut_recursion_and_bound
#check CollatzResearch.SignedTailMinimum.signedStep_one_nat
#check CollatzResearch.SignedTailMinimum.tail_minimum_restart
#check CollatzResearch.SignedTailMinimum.signedStep_odd_rescale
#check CollatzResearch.SignedTailMinimum.orbit_odd_rescale
#check CollatzResearch.SignedTailMinimum.eventually_avoids_integer
#check CollatzResearch.SignedTailMinimum.injective_integer_escape
#check CollatzResearch.SignedTailMinimum.actual_orbit_escape
#check CollatzResearch.SignedTailMinimum.exists_least_nat
#check CollatzResearch.SignedTailMinimum.last_low_time
#check CollatzResearch.SignedTailMinimum.suffix_minimum
#check CollatzResearch.SignedTailMinimum.pow_two_pos
#check CollatzResearch.SignedTailMinimum.actual_orbit_tail_minimum_at_scale
#check CollatzResearch.SignedTailMinimum.index_lt_pow_two
#check CollatzResearch.SignedTailMinimum.pow_two_mono
#check CollatzResearch.SignedTailMinimum.actual_orbit_tail_minimum_all_large_scales
#check CollatzResearch.SignedTailMinimum.Controls.negative_states
#check CollatzResearch.SignedTailMinimum.Controls.zero_state
#check CollatzResearch.SignedTailMinimum.Controls.divisible_by_three_unreduced
#check CollatzResearch.SignedTailMinimum.Controls.denominator_one_cycle
#check CollatzResearch.SignedTailMinimum.Controls.negative_fixed_point
#check CollatzResearch.SignedTailMinimum.Controls.even_denominator_fails
#check CollatzResearch.SignedTailMinimum.Controls.nonreduced_actual_path
#check CollatzResearch.SignedTailMinimum.Controls.strict_scale_endpoints
#check CollatzResearch.SignedTailMinimum.Controls.exit_bound_at_scale_zero
#check CollatzResearch.SignedTailMinimum.Controls.suffix_minimum_without_escape
#check CollatzResearch.JointSpacing.nat_dvd_int_iff
#check CollatzResearch.JointSpacing.cancel_coprime_nat
#check CollatzResearch.JointSpacing.cancel_coprime_int
#print axioms CollatzResearch.FixedDenominatorCollision.numeratorStep_one
#print axioms CollatzResearch.FixedDenominatorCollision.even_step_double
#print axioms CollatzResearch.FixedDenominatorCollision.odd_step_double
#print axioms CollatzResearch.FixedDenominatorCollision.sharedParity_tail
#print axioms CollatzResearch.FixedDenominatorCollision.step_difference
#print axioms CollatzResearch.FixedDenominatorCollision.shared_oddSteps_eq
#print axioms CollatzResearch.FixedDenominatorCollision.shared_word_difference
#print axioms CollatzResearch.FixedDenominatorCollision.shared_future_two_dvd
#print axioms CollatzResearch.FixedDenominatorCollision.equal_of_shared_prefix_of_lt
#print axioms CollatzResearch.SignedTailMinimum.signedStep_one
#print axioms CollatzResearch.SignedTailMinimum.orbit_zero
#print axioms CollatzResearch.SignedTailMinimum.orbit_succ
#print axioms CollatzResearch.SignedTailMinimum.orbit_add
#print axioms CollatzResearch.SignedTailMinimum.even_branch_exact
#print axioms CollatzResearch.SignedTailMinimum.odd_branch_divisible
#print axioms CollatzResearch.SignedTailMinimum.odd_branch_exact
#print axioms CollatzResearch.SignedTailMinimum.signed_branch_semantics
#print axioms CollatzResearch.SignedTailMinimum.signedStep_magnitude
#print axioms CollatzResearch.SignedTailMinimum.actual_orbit_recursion_and_bound
#print axioms CollatzResearch.SignedTailMinimum.signedShortcut_recursion_and_bound
#print axioms CollatzResearch.SignedTailMinimum.signedStep_one_nat
#print axioms CollatzResearch.SignedTailMinimum.tail_minimum_restart
#print axioms CollatzResearch.SignedTailMinimum.signedStep_odd_rescale
#print axioms CollatzResearch.SignedTailMinimum.orbit_odd_rescale
#print axioms CollatzResearch.SignedTailMinimum.eventually_avoids_integer
#print axioms CollatzResearch.SignedTailMinimum.injective_integer_escape
#print axioms CollatzResearch.SignedTailMinimum.actual_orbit_escape
#print axioms CollatzResearch.SignedTailMinimum.exists_least_nat
#print axioms CollatzResearch.SignedTailMinimum.last_low_time
#print axioms CollatzResearch.SignedTailMinimum.suffix_minimum
#print axioms CollatzResearch.SignedTailMinimum.pow_two_pos
#print axioms CollatzResearch.SignedTailMinimum.actual_orbit_tail_minimum_at_scale
#print axioms CollatzResearch.SignedTailMinimum.index_lt_pow_two
#print axioms CollatzResearch.SignedTailMinimum.pow_two_mono
#print axioms CollatzResearch.SignedTailMinimum.actual_orbit_tail_minimum_all_large_scales
#print axioms CollatzResearch.SignedTailMinimum.Controls.negative_states
#print axioms CollatzResearch.SignedTailMinimum.Controls.zero_state
#print axioms CollatzResearch.SignedTailMinimum.Controls.divisible_by_three_unreduced
#print axioms CollatzResearch.SignedTailMinimum.Controls.denominator_one_cycle
#print axioms CollatzResearch.SignedTailMinimum.Controls.negative_fixed_point
#print axioms CollatzResearch.SignedTailMinimum.Controls.even_denominator_fails
#print axioms CollatzResearch.SignedTailMinimum.Controls.nonreduced_actual_path
#print axioms CollatzResearch.SignedTailMinimum.Controls.strict_scale_endpoints
#print axioms CollatzResearch.SignedTailMinimum.Controls.exit_bound_at_scale_zero
#print axioms CollatzResearch.SignedTailMinimum.Controls.suffix_minimum_without_escape
#print axioms CollatzResearch.JointSpacing.nat_dvd_int_iff
#print axioms CollatzResearch.JointSpacing.cancel_coprime_nat
#print axioms CollatzResearch.JointSpacing.cancel_coprime_int

open Lean in
run_cmd do
  let env ← getEnv
  unless env.header.trustLevel == 0 do throwError "Expected trust level zero"
  let roots : Array Name := #[
    `CollatzResearch.FixedDenominatorCollision.numeratorStep_one,
    `CollatzResearch.FixedDenominatorCollision.even_step_double,
    `CollatzResearch.FixedDenominatorCollision.odd_step_double,
    `CollatzResearch.FixedDenominatorCollision.sharedParity_tail,
    `CollatzResearch.FixedDenominatorCollision.step_difference,
    `CollatzResearch.FixedDenominatorCollision.shared_oddSteps_eq,
    `CollatzResearch.FixedDenominatorCollision.shared_word_difference,
    `CollatzResearch.FixedDenominatorCollision.shared_future_two_dvd,
    `CollatzResearch.FixedDenominatorCollision.equal_of_shared_prefix_of_lt,
    `CollatzResearch.SignedTailMinimum.signedStep_one,
    `CollatzResearch.SignedTailMinimum.orbit_zero,
    `CollatzResearch.SignedTailMinimum.orbit_succ,
    `CollatzResearch.SignedTailMinimum.orbit_add,
    `CollatzResearch.SignedTailMinimum.even_branch_exact,
    `CollatzResearch.SignedTailMinimum.odd_branch_divisible,
    `CollatzResearch.SignedTailMinimum.odd_branch_exact,
    `CollatzResearch.SignedTailMinimum.signed_branch_semantics,
    `CollatzResearch.SignedTailMinimum.signedStep_magnitude,
    `CollatzResearch.SignedTailMinimum.actual_orbit_recursion_and_bound,
    `CollatzResearch.SignedTailMinimum.signedShortcut_recursion_and_bound,
    `CollatzResearch.SignedTailMinimum.signedStep_one_nat,
    `CollatzResearch.SignedTailMinimum.tail_minimum_restart,
    `CollatzResearch.SignedTailMinimum.signedStep_odd_rescale,
    `CollatzResearch.SignedTailMinimum.orbit_odd_rescale,
    `CollatzResearch.SignedTailMinimum.eventually_avoids_integer,
    `CollatzResearch.SignedTailMinimum.injective_integer_escape,
    `CollatzResearch.SignedTailMinimum.actual_orbit_escape,
    `CollatzResearch.SignedTailMinimum.exists_least_nat,
    `CollatzResearch.SignedTailMinimum.last_low_time,
    `CollatzResearch.SignedTailMinimum.suffix_minimum,
    `CollatzResearch.SignedTailMinimum.pow_two_pos,
    `CollatzResearch.SignedTailMinimum.actual_orbit_tail_minimum_at_scale,
    `CollatzResearch.SignedTailMinimum.index_lt_pow_two,
    `CollatzResearch.SignedTailMinimum.pow_two_mono,
    `CollatzResearch.SignedTailMinimum.actual_orbit_tail_minimum_all_large_scales,
    `CollatzResearch.SignedTailMinimum.Controls.negative_states,
    `CollatzResearch.SignedTailMinimum.Controls.zero_state,
    `CollatzResearch.SignedTailMinimum.Controls.divisible_by_three_unreduced,
    `CollatzResearch.SignedTailMinimum.Controls.denominator_one_cycle,
    `CollatzResearch.SignedTailMinimum.Controls.negative_fixed_point,
    `CollatzResearch.SignedTailMinimum.Controls.even_denominator_fails,
    `CollatzResearch.SignedTailMinimum.Controls.nonreduced_actual_path,
    `CollatzResearch.SignedTailMinimum.Controls.strict_scale_endpoints,
    `CollatzResearch.SignedTailMinimum.Controls.exit_bound_at_scale_zero,
    `CollatzResearch.SignedTailMinimum.Controls.suffix_minimum_without_escape,
    `CollatzResearch.JointSpacing.nat_dvd_int_iff,
    `CollatzResearch.JointSpacing.cancel_coprime_nat,
    `CollatzResearch.JointSpacing.cancel_coprime_int]
  for name in roots do
    let some (.thmInfo info) := env.checked.get.find? name
      | throwError "Expected a checked theorem: {name}"
    let wrapper := Expr.lam `proof info.type (.bvar 0) .default
    match Kernel.check env {} (Expr.app wrapper info.value) with
    | .ok _ => logInfo m!"KERNEL_VALUE_OK {name}"
    | .error _ => throwError "Kernel rejected the stored proof value: {name}"
    match Kernel.check env {} (Expr.app wrapper (mkNatLit 0)) with
    | .error _ => logInfo m!"INVALID_VALUE_REJECTED {name}"
    | .ok _ => throwError "Kernel accepted an invalid proof value: {name}"
