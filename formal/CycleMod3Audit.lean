import CollatzResearch.CycleMod3RunIntervals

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

-- Audit every public theorem in the three added mathematical modules.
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
