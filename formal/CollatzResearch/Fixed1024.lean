import CollatzResearch.NonThreeExclusions

/- The optional large fixed-count arithmetic is kept separate from the two cones. -/
set_option maxRecDepth 200000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 4096

namespace NonThreeExclusions
open CollatzResearch FiveProductConstruction CycleMod3Adapter

theorem upper1024 : nonThreeNum 1024 < 2^1624*nonThreeDen 1024 := by decide

theorem lower1024 : (2:Nat)^1623 ≤ 3^1024 := by decide

theorem no_actual_cycle_1024 {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : (oddPositions c).length = 1024) : False := by
  exact no_actual_cycle_fixed (e := 1624) c hL hk (by decide) (by decide)
    lower1024 upper1024

theorem no_actual_cycle_new_counts {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : (oddPositions c).length=13 ∨ (oddPositions c).length=30 ∨
      (oddPositions c).length=35 ∨ (oddPositions c).length=40 ∨
      (oddPositions c).length=1024) : False := by
  rcases hk with h | h | h | h | h
  · exact no_actual_cycle_thirteen c hL h
  · exact no_actual_cycle_thirty c hL h
  · exact no_actual_cycle_thirty_five c hL h
  · exact no_actual_cycle_forty c hL h
  · exact no_actual_cycle_1024 c hL h

/-- Direct actual-cycle summary. No sorted sequence or product certificate is
an input: only the existing cycle structure and the nontrivial length condition. -/
theorem actual_cycle_new_constraints {L : Nat} (c : ShortcutCycle L) (hL : 2 < L) :
    (oddPositions c).length ≠ 13 ∧
    (oddPositions c).length ≠ 30 ∧
    (oddPositions c).length ≠ 35 ∧
    (oddPositions c).length ≠ 40 ∧
    (oddPositions c).length ≠ 1024 ∧
    (26 ≤ (oddPositions c).length → 5*L < 8*(oddPositions c).length) ∧
    (222 ≤ (oddPositions c).length → 17*L < 27*(oddPositions c).length) := by
  refine ⟨(fun h => no_actual_cycle_thirteen c hL h),
    (fun h => no_actual_cycle_thirty c hL h),
    (fun h => no_actual_cycle_thirty_five c hL h),
    (fun h => no_actual_cycle_forty c hL h),
    (fun h => no_actual_cycle_1024 c hL h), ?_, ?_⟩
  · intro hk
    by_cases h : 5*L < 8*(oddPositions c).length
    · exact h
    · exact False.elim (no_actual_cycle_coneA c hL hk (by omega))
  · intro hk
    by_cases h : 17*L < 27*(oddPositions c).length
    · exact h
    · exact False.elim (no_actual_cycle_coneB c hL hk (by omega))

end NonThreeExclusions
