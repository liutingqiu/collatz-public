import CollatzResearch.SignedTailMinimum

set_option autoImplicit false

namespace CollatzResearch.SignedTailMinimum.Controls

open CollatzResearch.SignedTailMinimum

/-- Negative odd remainder is 1; exact division is also valid for negative numerators. -/
theorem negative_states :
    (-5 : Int) % 2 = 1 ∧ signedStep 1 (-5) = -7 ∧
    signedStep 1 (-3) = -4 ∧ signedStep 1 (-2) = -1 := by decide

theorem zero_state (d t : Nat) : orbit d 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit_succ, ih]; rfl

/-- d=3 is odd, includes a factor 3, and 9/3 is not a reduced representation. -/
theorem divisible_by_three_unreduced :
    signedStep 3 9 = 15 ∧ signedStep 3 (-9) = -12 ∧
    signedStep 9 (-9) = -9 ∧ orbit 3 9 3 = 12 := by decide

theorem denominator_one_cycle : orbit 1 1 1 = 2 ∧ orbit 1 1 2 = 1 := by decide

/-- This signed d=1 orbit repeats, so the escape root cannot be applied to it. -/
theorem negative_fixed_point : orbit 1 (-1) 0 = orbit 1 (-1) 1 := by decide

/-- A positive even denominator would lose exact odd-branch division. -/
theorem even_denominator_fails : 2 * signedStep 2 1 ≠ 3 * (1 : Int) + 2 := by decide

/-- No reduced-fraction premise is concealed: actual orbits rescale by odd 3. -/
theorem nonreduced_actual_path (a : Int) (t : Nat) :
    orbit 3 (3 * a) t = 3 * orbit 1 a t := by
  exact orbit_odd_rescale 1 3 a (by decide) (by decide) t

/-- Equality at a threshold is not a low visit; an equality at the upper
endpoint belongs to the next bin. -/
theorem strict_scale_endpoints :
    ¬ ((3 : Nat) < 3 * 2 ^ 0) ∧
    3 * 2 ^ 0 ≤ 3 ∧ 3 < 3 * 2 ^ (0 + 1) ∧
    ¬ ((6 : Nat) < 3 * 2 ^ (0 + 1)) ∧
    3 * 2 ^ 1 ≤ 6 ∧ 6 < 3 * 2 ^ (1 + 1) := by decide

/-- Integer strictness makes the exit bound work even at n=0. -/
theorem exit_bound_at_scale_zero (d M N : Nat)
    (hbelow : M < d) (hstep : 2 * N ≤ 3 * M + d) : N < 2 * d := by omega

/-- Tail minima are attained without an escape hypothesis, but the preceding
last-low construction is what supplies their exact dyadic scale. -/
theorem suffix_minimum_without_escape :
    ∃ s, 0 ≤ s ∧ (s + 7) ≤ 7 ∧ ∀ t, 0 ≤ t → (s + 7) ≤ t + 7 := by
  exact suffix_minimum (fun t => t + 7) 0

end CollatzResearch.SignedTailMinimum.Controls
