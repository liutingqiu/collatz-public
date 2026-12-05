import CollatzResearch.CycleWordForward
import CollatzResearch.CycleWordReverse
import CollatzResearch.CycleWordInterface
import CollatzResearch.RawShortcutBridge

example (k : Nat) (hk : 0 < k) :
    CollatzWordBridge.defect k (fun _ => 1) ∣
      CollatzWordBridge.coefficient k (fun _ => 1) := by
  exact CollatzWordBridge.all_two_word_divisibility k hk

example (s : Nat → Nat) (hs : ∀ i, 0 < s i) (k : Nat) (hk : 0 < k)
    (hD : 0 < 2 ^ CollatzResearch.sigma s k - 3 ^ k)
    (hdiv : 2 ^ CollatzResearch.sigma s k - 3 ^ k ∣
      CollatzWordReverse.prefixCoeff s k) :
    ∃ x : Nat, ∃ b : Nat → Nat,
      b 0 = x ∧ b k = x := by
  rcases CollatzWordReverse.reverse_closed_word_from_dvd s hs k hk hD hdiv with
    ⟨x, b, hb0, hbk, _, _, _⟩
  exact ⟨x, b, hb0, hbk⟩

example {L k : Nat} {c : CollatzResearch.ShortcutCycle L}
    (d : CollatzInterface.OddBoundaryData c k) :
    ∀ i j : Fin k, i ≠ j → d.b i ≠ d.b j :=
  CollatzInterface.odd_boundary_pairwise d

example (n : Nat) (hn : 0 < n) :
    CollatzResearch.rawReachesOne n ↔ CollatzResearch.ReachesOne n :=
  RawShortcutBridge.pointwise_reachability n hn

#print axioms CollatzWordBridge.closed_word_implies_divisibility
#print axioms CollatzWordBridge.all_two_word_divisibility
#print axioms CollatzWordReverse.reverse_closed_word_from_dvd
#print axioms CollatzWordReverse.reverse_closed_word_exact
#print axioms CollatzInterface.odd_boundary_pairwise
#print axioms RawShortcutBridge.pointwise_reachability
#print axioms RawShortcutBridge.universal_reachability
#print axioms RawShortcutBridge.odd_step_clock
#print axioms RawShortcutBridge.even_step_clock
