import CollatzResearch.CycleMod3RunIntervals
import CollatzResearch.Fixed1024

open CollatzResearch FiveProductConstruction CycleMod3Adapter

-- The adapter is stated over an actual positive, pairwise-distinct shortcut
-- cycle.  It does not take a product identity or a sorted rank bound as an
-- extra hypothesis.
example {L : Nat} (c : ShortcutCycle L) (hL : 2 < L) :
    2^L * DistinctOddProduct.den (oddPositions c).length ≤
      DistinctOddProduct.num (oddPositions c).length :=
  actual_sorted_power_bound c hL

example {L : Nat} (c : ShortcutCycle L) (hL : 2 < L) :
    2^L * nonThreeDen (oddPositions c).length ≤
      nonThreeNum (oddPositions c).length :=
  actual_non_three_power_bound c hL

example {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : 45 ≤ (oddPositions c).length)
    (hcone : 8 * (oddPositions c).length ≤ 5 * L) : False :=
  no_actual_cycle_in_cone c hL hk hcone

example {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : (oddPositions c).length = 6 ∨ (oddPositions c).length = 7 ∨
      (oddPositions c).length = 8 ∨ (oddPositions c).length = 9) : False :=
  no_actual_cycle_six_to_nine c hL hk

example {L : Nat} (c : ShortcutCycle L) (hpos : ∀ i, 0 < c.x i) :
    2^L * DistinctOddProduct.prod (oddPositions c).length
        (nth (sortedOddValues c)) =
      DistinctOddProduct.prod (oddPositions c).length
        (fun i => 3 * nth (sortedOddValues c) i + 1) :=
  actual_sorted_product_from_runs c hpos

example : (List.range 8).map nonThreeRank =
    [7, 11, 13, 17, 19, 23, 25, 29] := by decide

-- Check the new conclusions using the literal odd-source count, independently
-- of the helper used in their implementation.
namespace CycleMod3TypeChecks
open NonThreeExclusions

def actualOddCount {L : Nat} (c : ShortcutCycle L) : Nat :=
  ((List.range L).filter (fun j =>
    (c.x ⟨j % L, Nat.mod_lt _ c.hL⟩) % 2 == 1)).length

example {L : Nat} (c : ShortcutCycle L) :
    actualOddCount c = (oddPositions c).length := rfl

example {L : Nat} (positiveLength : 0 < L) (values : Fin L → Nat)
    (successor : ∀ i : Fin L,
      (if values i % 2 = 0 then values i / 2 else (3*values i+1)/2) =
        values (cycNext positiveLength i))
    (distinct : ∀ i j : Fin L, i ≠ j → values i ≠ values j) : ShortcutCycle L :=
  ⟨positiveLength, values, successor, distinct⟩

example {L : Nat} (c : ShortcutCycle L) (h : 2 < L)
    (hk : 26 ≤ actualOddCount c) (hs : 8 * actualOddCount c ≤ 5 * L) : False :=
  no_actual_cycle_coneA c h hk hs

example {L : Nat} (c : ShortcutCycle L) (h : 2 < L)
    (hk : 222 ≤ actualOddCount c) (hs : 27 * actualOddCount c ≤ 17 * L) : False :=
  no_actual_cycle_coneB c h hk hs

example {L : Nat} (c : ShortcutCycle L) (h : 2 < L)
    (hk : actualOddCount c = 13) : False := no_actual_cycle_thirteen c h hk
example {L : Nat} (c : ShortcutCycle L) (h : 2 < L)
    (hk : actualOddCount c = 30) : False := no_actual_cycle_thirty c h hk
example {L : Nat} (c : ShortcutCycle L) (h : 2 < L)
    (hk : actualOddCount c = 35) : False := no_actual_cycle_thirty_five c h hk
example {L : Nat} (c : ShortcutCycle L) (h : 2 < L)
    (hk : actualOddCount c = 40) : False := no_actual_cycle_forty c h hk
example {L : Nat} (c : ShortcutCycle L) (h : 2 < L)
    (hk : actualOddCount c = 1024) : False := no_actual_cycle_1024 c h hk

example {L : Nat} (c : ShortcutCycle L) (h : 2 < L)
    (hk : actualOddCount c = 13 ∨ actualOddCount c = 30 ∨
      actualOddCount c = 35 ∨ actualOddCount c = 40 ∨ actualOddCount c = 1024) : False :=
  no_actual_cycle_new_counts c h hk

example {L : Nat} (c : ShortcutCycle L) (h : 2 < L) :
    actualOddCount c ≠ 13 ∧ actualOddCount c ≠ 30 ∧
    actualOddCount c ≠ 35 ∧ actualOddCount c ≠ 40 ∧ actualOddCount c ≠ 1024 ∧
    (26 ≤ actualOddCount c → 5 * L < 8 * actualOddCount c) ∧
    (222 ≤ actualOddCount c → 17 * L < 27 * actualOddCount c) :=
  actual_cycle_new_constraints c h

example (k L : Nat) : coneAExponent k ≤ L ↔ 8*k ≤ 5*L := by
  unfold coneAExponent
  omega
example (k L : Nat) : coneBExponent k ≤ L ↔ 27*k ≤ 17*L := by
  unfold coneBExponent
  omega

end CycleMod3TypeChecks

-- Audit every public theorem in the five mod-3 mathematical modules.
#print axioms DistinctOddProduct.prod_pos
#print axioms DistinctOddProduct.prod_mul
#print axioms DistinctOddProduct.prod_mono
#print axioms DistinctOddProduct.prod_scale
#print axioms DistinctOddProduct.rank_of_gaps
#print axioms DistinctOddProduct.factor_bound
#print axioms DistinctOddProduct.sorted_product_bound
#print axioms DistinctOddProduct.interface_power_bound
#print axioms DistinctOddProduct.prod_add
#print axioms DistinctOddProduct.block_factor
#print axioms DistinctOddProduct.five_block_bound
#print axioms DistinctOddProduct.lengthBound_add_five
#print axioms DistinctOddProduct.cone_step
#print axioms DistinctOddProduct.cone_bound
#print axioms DistinctOddProduct.no_sorted_product_in_cone
#print axioms DistinctOddProduct.strict_lower
#print axioms DistinctOddProduct.no_sorted_product_six_to_nine
#print axioms DistinctOddProduct.envelope_saturated
#print axioms CycleMod3Adapter.odd_state_ge_seven
#print axioms CycleMod3Adapter.odd_step_non_three
#print axioms CycleMod3Adapter.step_preserves_non_three
#print axioms CycleMod3Adapter.iter_preserves_non_three
#print axioms CycleMod3Adapter.cycle_non_three
#print axioms CycleMod3Adapter.odd_sources_after_first_non_three
#print axioms CycleMod3Adapter.lprod_append
#print axioms CycleMod3Adapter.lprod_map
#print axioms CycleMod3Adapter.lprod_perm
#print axioms CycleMod3Adapter.valueAt_succ
#print axioms CycleMod3Adapter.oddValuesUpTo_succ
#print axioms CycleMod3Adapter.parity_interval_product
#print axioms CycleMod3Adapter.actual_orbit_product
#print axioms CycleMod3Adapter.orbit_odd_mem
#print axioms CycleMod3Adapter.orbit_odd_nodup
#print axioms CycleMod3Adapter.sorted_perm
#print axioms CycleMod3Adapter.sorted_strict
#print axioms CycleMod3Adapter.nth_eq
#print axioms CycleMod3Adapter.nth_mem
#print axioms CycleMod3Adapter.sorted_length
#print axioms CycleMod3Adapter.sorted_terms
#print axioms CycleMod3Adapter.sorted_rank
#print axioms CycleMod3Adapter.sorted_non_three_rank
#print axioms CycleMod3Adapter.prod_head
#print axioms CycleMod3Adapter.lprod_to_prod
#print axioms CycleMod3Adapter.actual_sorted_product
#print axioms CycleMod3Adapter.actual_sorted_power_bound
#print axioms CycleMod3Adapter.actual_non_three_power_bound
#print axioms CycleMod3Adapter.no_actual_cycle_in_cone
#print axioms CycleMod3Adapter.no_actual_cycle_six_to_nine
#print axioms CycleMod3Adapter.nth_strict
#print axioms CycleMod3Adapter.nth_mono
#print axioms CycleMod3Adapter.odd_positions_strict
#print axioms CycleMod3Adapter.odd_positions_nonempty
#print axioms CycleMod3Adapter.cut_is_odd_position
#print axioms CycleMod3Adapter.runCut_increases
#print axioms CycleMod3Adapter.interval_no_odd
#print axioms CycleMod3Adapter.actual_run_equation
#print axioms CycleMod3Adapter.runCut_close
#print axioms CycleMod3Adapter.actual_run_total
#print axioms CycleMod3Adapter.prod_congr
#print axioms CycleMod3Adapter.prod_pow_sum
#print axioms CycleMod3Adapter.prod_shift_close
#print axioms CycleMod3Adapter.product_of_run_equations
#print axioms CycleMod3Adapter.actual_run_product
#print axioms CycleMod3Adapter.actual_sorted_product_from_runs

#print axioms NonThreeExclusions.rank_pos
#print axioms NonThreeExclusions.den_pos
#print axioms NonThreeExclusions.num_add
#print axioms NonThreeExclusions.den_add
#print axioms NonThreeExclusions.block_bound
#print axioms NonThreeExclusions.block_strict
#print axioms NonThreeExclusions.envelope_step
#print axioms NonThreeExclusions.coneAExponent_step
#print axioms NonThreeExclusions.coneBExponent_step
#print axioms NonThreeExclusions.multiplierA
#print axioms NonThreeExclusions.multiplierB
#print axioms NonThreeExclusions.coneA_step
#print axioms NonThreeExclusions.coneB_step
#print axioms NonThreeExclusions.coneA_base
#print axioms NonThreeExclusions.coneB_base
#print axioms NonThreeExclusions.coneA_bound
#print axioms NonThreeExclusions.coneB_bound
#print axioms NonThreeExclusions.no_actual_cycle_coneA
#print axioms NonThreeExclusions.no_actual_cycle_coneB
#print axioms NonThreeExclusions.actual_strict_lower
#print axioms NonThreeExclusions.no_actual_cycle_fixed
#print axioms NonThreeExclusions.no_actual_cycle_thirteen
#print axioms NonThreeExclusions.no_actual_cycle_thirty
#print axioms NonThreeExclusions.no_actual_cycle_thirty_five
#print axioms NonThreeExclusions.no_actual_cycle_forty
#print axioms NonThreeExclusions.upper1024
#print axioms NonThreeExclusions.lower1024
#print axioms NonThreeExclusions.no_actual_cycle_1024
#print axioms NonThreeExclusions.no_actual_cycle_new_counts
#print axioms NonThreeExclusions.actual_cycle_new_constraints
