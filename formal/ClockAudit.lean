import CollatzResearch.ExactClock

open CollatzResearch CollatzResearch.ExactTime

example (k n : Nat) : rawClock k n = k + oddCount k n := rawClock_eq k n

example (k n : Nat) : iter raw (rawClock k n) n = iter step k n :=
  exact_clock k n

example (s n : Nat) :
    ∃ k, s = rawClock k n ∨
      (s = rawClock k n + 1 ∧ iter step k n % 2 = 1) :=
  raw_time_decomposition s n

example (t n : Nat)
    (before : ∀ j, j < t → n ≤ iter step j n)
    (endpoint : iter step t n < n) :
    (∀ s, s < rawClock t n → n ≤ iter raw s n) ∧
      iter raw (rawClock t n) n < n :=
  first_descent_exact t n before endpoint

example (t n : Nat)
    (before : ∀ j, j < t → iter step j n ≠ 1)
    (endpoint : iter step t n = 1) :
    (∀ s, s < rawClock t n → iter raw s n ≠ 1) ∧
      iter raw (rawClock t n) n = 1 :=
  first_one_exact t n before endpoint

-- The convergence implication keeps its unproved global descent premise.
example (descent : EventualDescent) : ∀ n, 0 < n → rawReachesOne n :=
  raw_convergence_of_descent descent

example :
    (∀ n, 0 < n → rawReachesOne n) ↔ (∀ n, 0 < n → ReachesOne n) :=
  global_raw_shortcut_equivalence

-- These concrete checks keep the clocks and the n=1 boundary distinct.
example : rawClock 4 3 = 6 ∧ iter step 4 3 = 2 ∧ iter raw 4 3 = 8 := by decide
example : rawClock 5 3 = 7 ∧ iter raw 7 3 = 1 := by decide
example : rawClock 0 1 = 0 ∧ iter raw 0 1 = 1 := by decide
example : rawClock 2 1 = 3 ∧ iter step 2 1 = 1 ∧ iter raw 2 1 = 2 := by decide

#print axioms CollatzResearch.ExactTime.rawCost_bounds
#print axioms CollatzResearch.ExactTime.oddCount_le
#print axioms CollatzResearch.ExactTime.rawClock_eq
#print axioms CollatzResearch.ExactTime.rawClock_bounds
#print axioms CollatzResearch.ExactTime.step_eq_raw_cost
#print axioms CollatzResearch.ExactTime.exact_clock
#print axioms CollatzResearch.ExactTime.rawClock_add
#print axioms CollatzResearch.ExactTime.rawClock_succ
#print axioms CollatzResearch.ExactTime.rawClock_mono
#print axioms CollatzResearch.ExactTime.rawClock_strict
#print axioms CollatzResearch.ExactTime.rawClock_lt_reflect
#print axioms CollatzResearch.ExactTime.raw_time_decomposition
#print axioms CollatzResearch.ExactTime.inserted_peak
#print axioms CollatzResearch.ExactTime.first_descent_exact
#print axioms CollatzResearch.ExactTime.first_one_exact
#print axioms CollatzResearch.ExactTime.raw_convergence_of_descent
#print axioms CollatzResearch.ExactTime.global_raw_shortcut_equivalence
#print axioms CollatzResearch.convergence_iff_eventual_descent
#print axioms CollatzResearch.rawReachesOne_iff_reachesOne
