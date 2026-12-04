import Lean.Elab.Tactic.Omega
import Init.Data.Nat.Lemmas

/- A finite algebraic lemma only. The actual-cycle product bound and the
   shortcut-cycle interface are separate obligations. No Collatz claim. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FiveProductPreflight

def coefficient (p q r s : Nat) : Nat :=
  81 + 27 * 2 ^ p + 9 * 2 ^ (p + q) +
    3 * 2 ^ (p + q + r) + 2 ^ (p + q + r + s)

private theorem finite_nondisivibility :
    ∀ p : Nat, p < 5 → ∀ q : Nat, q < 5 →
      ∀ r : Nat, r < 5 → ∀ s : Nat, s < 5 →
      1 ≤ p → 1 ≤ q → 1 ≤ r → 1 ≤ s →
      p + q + r + s ≤ 7 → coefficient p q r s % 13 ≠ 0 := by
  intro p hp5 q hq5 r hr5 s hs5 hp hq hr hs hprefix
  have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases hp_cases with rfl | rfl | rfl | rfl <;>
    rcases hq_cases with rfl | rfl | rfl | rfl <;>
      rcases hr_cases with rfl | rfl | rfl | rfl <;>
        rcases hs_cases with rfl | rfl | rfl | rfl
  all_goals first | omega | decide

theorem no_positive_composition_sum_eight
    (p q r s u x : Nat)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : 1 ≤ u)
    (htotal : p + q + r + s + u = 8)
    (hclose : x * (2 ^ (p + q + r + s + u) - 243) = coefficient p q r s) :
    False := by
  have hp5 : p < 5 := by omega
  have hq5 : q < 5 := by omega
  have hr5 : r < 5 := by omega
  have hs5 : s < 5 := by omega
  have hprefix : p + q + r + s ≤ 7 := by omega
  have hnonzero := finite_nondisivibility
    p hp5 q hq5 r hr5 s hs5 hp hq hr hs hprefix
  rw [htotal] at hclose
  change x * 13 = coefficient p q r s at hclose
  have hdvd : 13 ∣ coefficient p q r s :=
    ⟨x, by simpa [Nat.mul_comm] using hclose.symm⟩
  exact hnonzero (Nat.mod_eq_zero_of_dvd hdvd)

#print axioms no_positive_composition_sum_eight

end FiveProductPreflight
