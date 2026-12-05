import CollatzResearch.Syracuse

namespace RawShortcutBridge

open CollatzResearch

/-- The existing pointwise theorem is exposed from a fresh wrapper so the
bridge can be rebuilt independently of the project `.olean` cache. -/
theorem pointwise_reachability (n : Nat) (hn : 0 < n) :
    rawReachesOne n ↔ ReachesOne n :=
  rawReachesOne_iff_reachesOne n hn

/-- Universal positive-domain convergence is unchanged by replacing each
shortcut step with its one-or-two raw steps. -/
theorem universal_reachability :
    (∀ n : Nat, 0 < n → rawReachesOne n) ↔
      (∀ n : Nat, 0 < n → ReachesOne n) := by
  constructor
  · intro h n hn
    exact (pointwise_reachability n hn).mp (h n hn)
  · intro h n hn
    exact (pointwise_reachability n hn).mpr (h n hn)

/-- The raw map's odd branch is exactly two raw iterations of the shortcut
map, while its even branch is exactly one. -/
theorem odd_step_clock (n : Nat) (hn : n % 2 = 1) :
    step n = iter raw 2 n :=
  step_eq_iter_raw_of_odd n hn

theorem even_step_clock (n : Nat) (hn : n % 2 = 0) :
    step n = raw n :=
  (raw_eq_step_of_even n hn).symm

#print axioms pointwise_reachability
#print axioms universal_reachability
#print axioms odd_step_clock
#print axioms even_step_clock

end RawShortcutBridge
