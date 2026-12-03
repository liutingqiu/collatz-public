import CollatzResearch.Basic

/-!
Finite initial segment of the shortcut Collatz map.

`step` is `n / 2` on evens and `(3 * n + 1) / 2` on odds.
This file checks a concrete bound by computation. It does not prove
the Collatz conjecture.
-/

namespace CollatzResearch

/--
Fuel-bounded evaluator.
`collatzFuel 0 n` is `false`. For positive fuel, `n ≤ 1` returns `n == 1`
(so `0` is rejected: it does not reach `1`), and every larger `n` recurses
on `step n` with one less fuel.
-/
def collatzFuel : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, n =>
    if n ≤ 1 then n == 1 else collatzFuel fuel (step n)

theorem collatzFuel_zero (n : Nat) : collatzFuel 0 n = false := rfl

theorem collatzFuel_succ (fuel n : Nat) :
    collatzFuel (fuel + 1) n =
      if n ≤ 1 then n == 1 else collatzFuel fuel (step n) := rfl

theorem collatzFuel_reachesOne (fuel n : Nat) (h : collatzFuel fuel n = true) :
    ReachesOne n := by
  induction fuel generalizing n with
  | zero =>
    simp [collatzFuel_zero] at h
  | succ fuel ih =>
    rw [collatzFuel_succ] at h
    by_cases hn : n ≤ 1
    · rw [if_pos hn] at h
      have hn1 : n = 1 := by
        rw [← Nat.beq_eq_true_eq]
        exact h
      exact ⟨0, by simp [iter, hn1]⟩
    · rw [if_neg hn] at h
      obtain ⟨k, hk⟩ := ih (step n) h
      exact ⟨k + 1, by simpa [iter] using hk⟩

/-!
Longest shortcut orbit among `0 < n < 2048` has 115 steps (`n = 1161`),
so fuel `116` is the least value that still accepts the terminal `1`.
-/
def finiteRangeBound : Nat := 2048

def finiteRangeFuel : Nat := 116

theorem collatzFuel_below_bound :
    ∀ n, n < finiteRangeBound → 0 < n → collatzFuel finiteRangeFuel n = true := by
  native_decide

theorem reachesOne_below_bound :
    ∀ n, 0 < n → n < finiteRangeBound → ReachesOne n := by
  intro n hpos hlt
  exact collatzFuel_reachesOne _ n (collatzFuel_below_bound n hlt hpos)

end CollatzResearch
