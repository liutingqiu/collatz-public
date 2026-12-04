import CollatzResearch.FiveShortcut
import CollatzResearch.SixSevenOddCycle

-- Check the precise interfaces without an assumed bound on shortcut length.
example {L : Nat} (c : CollatzResearch.ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i)
    (hfive : (FiveProductConstruction.oddPositions c).length = 5) : False :=
  FiveProductConstruction.no_shortcut_cycle_five_odds c hpos hfive

example {L : Nat} (c : CollatzResearch.ShortcutCycle L)
    (hcount : SixSevenOddCycle.oddStateCount c = 6) : False :=
  SixSevenOddCycle.no_cycle_exactly_six_odds c hcount

example {L : Nat} (c : CollatzResearch.ShortcutCycle L)
    (hcount : SixSevenOddCycle.oddStateCount c = 7) : False :=
  SixSevenOddCycle.no_cycle_exactly_seven_odds c hcount

-- The actual trivial cycle remains a valid boundary case with one odd state.
private def trivialCycle : CollatzResearch.ShortcutCycle 2 where
  hL := by decide
  x i := i.val + 1
  stepSucc i := by
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with hi | hi <;>
      simp [CollatzResearch.step, CollatzResearch.cycNext, hi]
  pairwise i j hij heq := by
    have hval : i.val = j.val := by omega
    exact hij (Fin.ext hval)

example : (FiveProductConstruction.oddPositions trivialCycle).length = 1 := by decide
example : SixSevenOddCycle.oddStateCount trivialCycle = 1 := by decide

#check FiveProductConstruction.no_shortcut_cycle_five_odds
#check SixSevenOddCycle.no_cycle_exactly_six_odds
#check SixSevenOddCycle.no_cycle_exactly_seven_odds

#print axioms FiveProductPreflight.no_positive_composition_sum_eight
#print axioms FiveProductConstruction.product_identity
#print axioms FiveProductConstruction.affine_closing
#print axioms FiveProductConstruction.product_power_bounds
#print axioms FiveProductConstruction.exponent_sum_eight
#print axioms FiveProductConstruction.no_closed_chain_ge_three
#print axioms FiveProductConstruction.positive_odd_closed_chain_contains_one
#print axioms FiveProductConstruction.no_five_odds_ordered
#print axioms FiveProductConstruction.no_shortcut_cycle_five_odds
#print axioms FiveOddCycleBridge.odd_term_ge_seven
#print axioms SixSevenOddCycle.cycle_power_bounds
#print axioms SixSevenOddCycle.six_exact_arithmetic
#print axioms SixSevenOddCycle.seven_exact_arithmetic
#print axioms SixSevenOddCycle.no_positive_cycle_exactly_six_odds
#print axioms SixSevenOddCycle.no_positive_cycle_exactly_seven_odds
#print axioms SixSevenOddCycle.no_cycle_exactly_six_odds
#print axioms SixSevenOddCycle.no_cycle_exactly_seven_odds
