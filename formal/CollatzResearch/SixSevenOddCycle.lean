import CollatzResearch.OddCycleBridge
import Init.Data.List.FinRange
import Init.Data.List.Range

/-!
Exact exclusion of positive, pairwise-distinct shortcut cycles with six or
seven odd states.  This is a local cycle theorem, not Collatz convergence.

We telescope inequalities along every shortcut step.  This is the product
argument without an assumed enumeration of odd positions or gap witnesses.
The odd-state count is literally the length of a filtered list containing
every index in `Fin L` once; `prefix_count_full` connects the induction to it.
-/

namespace SixSevenOddCycle

open CollatzResearch

/-- Every cycle position appears once, including position zero.  Counts states
(equivalently, odd shortcut steps), not repeated periods or just odd values. -/
def oddStateCount {L : Nat} (c : ShortcutCycle L) : Nat :=
  ((List.finRange L).filter (fun i => decide (c.x i % 2 = 1))).length

/-- Periodic extension of the stored cycle to natural-number indices. -/
def value {L : Nat} (c : ShortcutCycle L) (n : Nat) : Nat :=
  c.x ⟨n % L, Nat.mod_lt _ c.hL⟩

/-- Number of odd positions in the half-open prefix `[0,n)`. -/
def prefixCount {L : Nat} (c : ShortcutCycle L) (n : Nat) : Nat :=
  ((List.range n).filter (fun j => decide (value c j % 2 = 1))).length

/-- Denominator-cleared value after `n` shortcut steps. -/
def weighted {L : Nat} (c : ShortcutCycle L) (n : Nat) : Nat :=
  2 ^ n * value c n

theorem finRange_vals (L : Nat) :
    (List.finRange L).map Fin.val = List.range L := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem value_index {L : Nat} (c : ShortcutCycle L) (i : Fin L) :
    value c i.val = c.x i := by
  unfold value
  have hi : (⟨i.val % L, Nat.mod_lt i.val c.hL⟩ : Fin L) = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  rw [hi]

/-- The inductive prefix count really counts all and only the stored odd
states, each once, with no supplied odd-position extraction hypothesis. -/
theorem prefix_count_full {L : Nat} (c : ShortcutCycle L) :
    prefixCount c L = oddStateCount c := by
  unfold prefixCount oddStateCount
  rw [← finRange_vals L, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp [Function.comp_def, value_index]

theorem odd_count_le_length {L : Nat} (c : ShortcutCycle L) :
    oddStateCount c ≤ L := by
  have h := List.length_filter_le
    (fun i : Fin L => decide (c.x i % 2 = 1)) (List.finRange L)
  simpa [oddStateCount] using h

theorem prefix_count_zero {L : Nat} (c : ShortcutCycle L) :
    prefixCount c 0 = 0 := by
  simp [prefixCount]

theorem prefix_count_succ_odd {L : Nat} (c : ShortcutCycle L) (n : Nat)
    (h : value c n % 2 = 1) :
    prefixCount c (n + 1) = prefixCount c n + 1 := by
  simp [prefixCount, List.range_succ, h]

theorem prefix_count_succ_even {L : Nat} (c : ShortcutCycle L) (n : Nat)
    (h : value c n % 2 = 0) :
    prefixCount c (n + 1) = prefixCount c n := by
  have hnot : ¬ value c n % 2 = 1 := by omega
  simp [prefixCount, List.range_succ, hnot]

theorem value_succ {L : Nat} (c : ShortcutCycle L) (n : Nat) :
    value c (n + 1) = step (value c n) := by
  have hnext :
      (⟨(n + 1) % L, Nat.mod_lt _ c.hL⟩ : Fin L) =
        cycNext c.hL ⟨n % L, Nat.mod_lt _ c.hL⟩ := by
    apply Fin.ext
    simp only [cycNext]
    exact (Nat.mod_add_mod n L 1).symm
  unfold value
  rw [hnext, ← c.stepSucc]

theorem value_full {L : Nat} (c : ShortcutCycle L) :
    value c L = value c 0 := by
  simp [value]

theorem weighted_zero {L : Nat} (c : ShortcutCycle L) :
    weighted c 0 = value c 0 := by
  simp [weighted]

theorem weighted_full {L : Nat} (c : ShortcutCycle L) :
    weighted c L = 2 ^ L * value c 0 := by
  rw [weighted, value_full]

theorem weighted_succ_even {L : Nat} (c : ShortcutCycle L) (n : Nat)
    (h : value c n % 2 = 0) : weighted c (n + 1) = weighted c n := by
  have hdouble : 2 * value c (n + 1) = value c n := by
    rw [value_succ, even_step_eq h, Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  unfold weighted
  rw [Nat.pow_succ, Nat.mul_assoc, hdouble]

theorem weighted_succ_odd {L : Nat} (c : ShortcutCycle L) (n : Nat)
    (h : value c n % 2 = 1) :
    weighted c (n + 1) = 3 * weighted c n + 2 ^ n := by
  have hdouble : 2 * value c (n + 1) = 3 * value c n + 1 := by
    rw [value_succ, Nat.mul_comm]
    exact odd_step_double h
  unfold weighted
  rw [Nat.pow_succ, Nat.mul_assoc, hdouble, Nat.mul_add, Nat.mul_one]
  congr 1
  ac_rfl

/-- The small positive correction at each odd step gives strictness as soon
as at least one odd state has appeared.  No numerical lower floor is used. -/
theorem lower_prefix {L : Nat} (c : ShortcutCycle L) (n : Nat) :
    3 ^ prefixCount c n * value c 0 + prefixCount c n ≤ weighted c n := by
  induction n with
  | zero => simp [prefix_count_zero, weighted_zero]
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one (value c n) with heven | hodd
    · rw [prefix_count_succ_even c n heven, weighted_succ_even c n heven]
      exact ih
    · rw [prefix_count_succ_odd c n hodd, weighted_succ_odd c n hodd]
      have hthree := Nat.mul_le_mul_left 3 ih
      rw [Nat.mul_add] at hthree
      have hpow : 0 < 2 ^ n := Nat.pow_pos (by decide)
      have hreassoc :
          3 ^ (prefixCount c n + 1) * value c 0 =
            3 * (3 ^ prefixCount c n * value c 0) := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [hreassoc]
      omega

/-- For a positive odd integer `x ≥ 7`, the exact ratio bound is
`7 * (3*x+1) ≤ 22*x`. -/
theorem local_seven_bound (x : Nat) (hx : 7 ≤ x) :
    7 * (3 * x + 1) ≤ 22 * x := by
  omega

theorem weighted_succ_odd_upper {L : Nat} (c : ShortcutCycle L) (n : Nat)
    (h : value c n % 2 = 1) (hx : 7 ≤ value c n) :
    7 * weighted c (n + 1) ≤ 22 * weighted c n := by
  have hb := Nat.mul_le_mul_left (2 ^ n) (local_seven_bound (value c n) hx)
  rw [weighted_succ_odd c n h]
  simpa [weighted, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm] using hb

/-- Telescoped product bound; even steps keep the weighted value fixed. -/
theorem upper_prefix {L : Nat} (c : ShortcutCycle L)
    (hfloor : ∀ i, c.x i % 2 = 1 → 7 ≤ c.x i) (n : Nat) :
    7 ^ prefixCount c n * weighted c n ≤
      22 ^ prefixCount c n * value c 0 := by
  induction n with
  | zero => simp [prefix_count_zero, weighted_zero]
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one (value c n) with heven | hodd
    · rw [prefix_count_succ_even c n heven, weighted_succ_even c n heven]
      exact ih
    · have hfloorN : 7 ≤ value c n := hfloor _ hodd
      rw [prefix_count_succ_odd c n hodd]
      calc
        7 ^ (prefixCount c n + 1) * weighted c (n + 1) =
            7 ^ prefixCount c n * (7 * weighted c (n + 1)) := by
              rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ 7 ^ prefixCount c n * (22 * weighted c n) :=
          Nat.mul_le_mul_left _ (weighted_succ_odd_upper c n hodd hfloorN)
        _ = 22 * (7 ^ prefixCount c n * weighted c n) := by ac_rfl
        _ ≤ 22 * (22 ^ prefixCount c n * value c 0) :=
          Nat.mul_le_mul_left _ ih
        _ = 22 ^ (prefixCount c n + 1) * value c 0 := by
          rw [Nat.pow_succ]
          ac_rfl

/-- Exact necessary inequalities for any positive long cycle.  The lower
floor is derived from the actual cycle via the pinned five-cycle bridge. -/
theorem cycle_power_bounds {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (hL : 2 < L)
    (hodd : 0 < oddStateCount c) :
    3 ^ oddStateCount c < 2 ^ L ∧
      7 ^ oddStateCount c * 2 ^ L ≤ 22 ^ oddStateCount c := by
  have hlo := lower_prefix c L
  rw [prefix_count_full, weighted_full] at hlo
  have hstrict : 3 ^ oddStateCount c * value c 0 < 2 ^ L * value c 0 := by
    omega
  have hfloor : ∀ i, c.x i % 2 = 1 → 7 ≤ c.x i := by
    intro i hi
    exact FiveOddCycleBridge.odd_term_ge_seven c hL i (hpos i) hi
  have hup := upper_prefix c hfloor L
  rw [prefix_count_full, weighted_full, ← Nat.mul_assoc] at hup
  exact ⟨Nat.lt_of_mul_lt_mul_right hstrict,
    Nat.le_of_mul_le_mul_right hup (hpos _)⟩

/-- Integer-power separation criterion, specialized below with no supplied
gap data, no fixed cycle length, and no bound on the magnitude of states. -/
theorem exclude_count_by_integer_bounds (k m : Nat) (hk : 2 < k)
    (hlower : 2 ^ m < 3 ^ k) (hupper : 22 ^ k < 7 ^ k * 2 ^ (m + 1))
    {L : Nat} (c : ShortcutCycle L) (hpos : ∀ i, 0 < c.x i)
    (hcount : oddStateCount c = k) : False := by
  have hle := odd_count_le_length c
  have hL : 2 < L := by omega
  have hodd : 0 < oddStateCount c := by omega
  obtain ⟨hlo, hup⟩ := cycle_power_bounds c hpos hL hodd
  rw [hcount] at hlo hup
  have hlength : m + 1 ≤ L := by
    by_cases h : L ≤ m
    · have hp : 2 ^ L ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h
      omega
    · omega
  have hpower : 7 ^ k * 2 ^ (m + 1) ≤ 7 ^ k * 2 ^ L :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hlength)
  omega

theorem six_exact_arithmetic :
    3 ^ 6 = (729 : Nat) ∧ 2 ^ 9 = (512 : Nat) ∧
    7 ^ 6 * 2 ^ 10 = (120472576 : Nat) ∧ 22 ^ 6 = (113379904 : Nat) ∧
    2 ^ 9 < (3 : Nat) ^ 6 ∧ (22 : Nat) ^ 6 < 7 ^ 6 * 2 ^ 10 := by
  decide

theorem seven_exact_arithmetic :
    3 ^ 7 = (2187 : Nat) ∧ 2 ^ 11 = (2048 : Nat) ∧
    7 ^ 7 = (823543 : Nat) ∧ (823543 : Nat) * 4096 = 3373232128 ∧
    7 ^ 7 * 2 ^ 12 = (3373232128 : Nat) ∧ 22 ^ 7 = (2494357888 : Nat) ∧
    2 ^ 11 < (3 : Nat) ^ 7 ∧ (22 : Nat) ^ 7 < 7 ^ 7 * 2 ^ 12 := by
  decide

/-- No positive pairwise-distinct shortcut cycle has exactly six odd states. -/
theorem no_positive_cycle_exactly_six_odds {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (hcount : oddStateCount c = 6) : False := by
  exact exclude_count_by_integer_bounds 6 9 (by decide)
    (by decide) (by decide) c hpos hcount

/-- No positive pairwise-distinct shortcut cycle has exactly seven odd states. -/
theorem no_positive_cycle_exactly_seven_odds {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (hcount : oddStateCount c = 7) : False := by
  exact exclude_count_by_integer_bounds 7 11 (by decide)
    (by decide) (by decide) c hpos hcount

/-- The same six-state claim with the full cardinal interpretation exposed. -/
theorem no_positive_cycle_six_filter_count {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i)
    (hcount : ((List.finRange L).filter (fun i => decide (c.x i % 2 = 1))).length = 6) :
    False := no_positive_cycle_exactly_six_odds c hpos hcount

/-- The same seven-state claim with the full cardinal interpretation exposed. -/
theorem no_positive_cycle_seven_filter_count {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i)
    (hcount : ((List.finRange L).filter (fun i => decide (c.x i % 2 = 1))).length = 7) :
    False := no_positive_cycle_exactly_seven_odds c hpos hcount

/-- A concrete `ShortcutCycle` of odd count six is automatically positive:
the count forces its length above one, so the repository's cycle positivity
lemma supplies the hypothesis used by the arithmetic exclusion. -/
theorem no_cycle_exactly_six_odds {L : Nat} (c : ShortcutCycle L)
    (hcount : oddStateCount c = 6) : False := by
  have hL : 1 < L := by
    have hle := odd_count_le_length c
    omega
  exact no_positive_cycle_exactly_six_odds c (c.all_pos hL) hcount

/-- The same automatic-positivity wrapper for seven odd states. -/
theorem no_cycle_exactly_seven_odds {L : Nat} (c : ShortcutCycle L)
    (hcount : oddStateCount c = 7) : False := by
  have hL : 1 < L := by
    have hle := odd_count_le_length c
    omega
  exact no_positive_cycle_exactly_seven_odds c (c.all_pos hL) hcount

/-- Full filtered-cardinality entry point without a separate positivity
hypothesis. -/
theorem no_cycle_six_filter_count {L : Nat} (c : ShortcutCycle L)
    (hcount : ((List.finRange L).filter (fun i => decide (c.x i % 2 = 1))).length = 6) :
    False := by
  exact no_cycle_exactly_six_odds c hcount

/-- Full filtered-cardinality entry point without a separate positivity
hypothesis. -/
theorem no_cycle_seven_filter_count {L : Nat} (c : ShortcutCycle L)
    (hcount : ((List.finRange L).filter (fun i => decide (c.x i % 2 = 1))).length = 7) :
    False := by
  exact no_cycle_exactly_seven_odds c hcount

end SixSevenOddCycle
