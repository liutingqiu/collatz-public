import CollatzResearch.Cycle

/-!
A small bridge from the repository's concrete shortcut-cycle structure to five
consecutive odd-run recurrences.  The witness fields describe the five odd
positions in cyclic order; in particular, `complete` excludes any omitted odd
position.  No lower bound on odd values is assumed here.
-/
namespace FiveOddCycleBridge

open CollatzResearch

def nextFive (i : Fin 5) : Fin 5 :=
  ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩

def fiveIndex (n : Nat) : Fin 5 :=
  ⟨n % 5, Nat.mod_lt _ (by decide)⟩

theorem fiveIndex_succ (n : Nat) : fiveIndex (n + 1) = nextFive (fiveIndex n) := by
  apply Fin.ext
  simp [fiveIndex, nextFive, Nat.add_mod]

/-- In a pairwise-distinct shortcut cycle of length greater than two, no term
can equal 1: its two-step iterate is 1 again. -/
theorem no_one_in_long_cycle {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (i : Fin L) (hOne : c.x i = 1) : False := by
  have htwo : c.x (cycAdd c.hL i 2) = 1 := by
    calc
      c.x (cycAdd c.hL i 2) = iter step 2 (c.x i) := x_cycAdd c i 2
      _ = 1 := by rw [hOne]; decide
  have hne : cycAdd c.hL i 2 ≠ i := by
    intro heq
    have hcancel : (2 : Nat) = 0 :=
      cycAdd_left_cancel c.hL i (show 2 < L by omega) (show 0 < L by omega)
        (by simpa only [cycAdd_zero] using heq)
    omega
  exact c.pairwise (cycAdd c.hL i 2) i hne (by rw [htwo, hOne])

/-- An odd term on such a positive cycle is at least 3, derived from the
cycle dynamics and pairwise distinctness rather than assumed as a floor. -/
theorem odd_term_ge_three {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (i : Fin L) (hpos : 0 < c.x i) (hodd : c.x i % 2 = 1) : 3 ≤ c.x i := by
  have hne : c.x i ≠ 1 := by
    intro hone
    exact no_one_in_long_cycle c hL i hone
  omega

/-- The actual shortcut trajectories of 3 and 5 reach 1, so neither occurs
on a pairwise-distinct cycle longer than the trivial 1↔2 cycle. -/
theorem no_three_or_five_in_long_cycle {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (i : Fin L) : c.x i ≠ 3 ∧ c.x i ≠ 5 := by
  constructor
  · intro hThree
    have hOne : c.x (cycAdd c.hL i 5) = 1 := by
      rw [x_cycAdd]
      rw [hThree]
      decide
    exact no_one_in_long_cycle c hL (cycAdd c.hL i 5) hOne
  · intro hFive
    have hOne : c.x (cycAdd c.hL i 4) = 1 := by
      rw [x_cycAdd]
      rw [hFive]
      decide
    exact no_one_in_long_cycle c hL (cycAdd c.hL i 4) hOne

/-- Stronger derived floor for a nontrivial actual cycle: positive odd values
cannot be 1, 3, or 5. This is available but not needed for the product bound
below, which uses only the weaker and simpler floor 3. -/
theorem odd_term_ge_seven {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (i : Fin L) (hpos : 0 < c.x i) (hodd : c.x i % 2 = 1) : 7 ≤ c.x i := by
  have hne1 : c.x i ≠ 1 := by
    intro hone
    exact no_one_in_long_cycle c hL i hone
  have hne35 := no_three_or_five_in_long_cycle c hL i
  rcases Nat.mod_two_eq_zero_or_one (c.x i) with heven | hodd'
  · omega
  · omega

/-- Geometric data for the five odd positions of an actual pairwise-distinct
shortcut cycle. `interior_even` says each listed gap ends at the next odd term. -/
structure Witness (L : Nat) where
  cycle : ShortcutCycle L
  positions : Fin 5 → Fin L
  gaps : Fin 5 → Nat
  positions_injective : ∀ i j, positions i = positions j → i = j
  starts_odd : ∀ i, cycle.x (positions i) % 2 = 1
  complete : ∀ i, cycle.x i % 2 = 1 → ∃ j, positions j = i
  gaps_pos : ∀ i, 0 < gaps i
  gaps_sum : gaps ⟨0, by decide⟩ + gaps ⟨1, by decide⟩ +
      gaps ⟨2, by decide⟩ + gaps ⟨3, by decide⟩ + gaps ⟨4, by decide⟩ = L
  next_position : ∀ i,
    positions (nextFive i) = cycAdd cycle.hL (positions i) (gaps i)
  interior_even : ∀ i e, 0 < e → e < gaps i →
    cycle.x (cycAdd cycle.hL (positions i) e) % 2 = 0

def totalGap {L : Nat} (w : Witness L) : Nat :=
  w.gaps ⟨0, by decide⟩ + w.gaps ⟨1, by decide⟩ +
    w.gaps ⟨2, by decide⟩ + w.gaps ⟨3, by decide⟩ + w.gaps ⟨4, by decide⟩

theorem length_gt_two {L : Nat} (w : Witness L) : 2 < L := by
  let i0 : Fin 5 := ⟨0, by decide⟩
  let i1 : Fin 5 := ⟨1, by decide⟩
  let i2 : Fin 5 := ⟨2, by decide⟩
  have hv01 : (w.positions i0).val ≠ (w.positions i1).val := by
    intro h
    have heq : w.positions i0 = w.positions i1 := Fin.ext h
    have hidx := w.positions_injective i0 i1 heq
    have : i0.val = i1.val := congrArg Fin.val hidx
    simp [i0, i1] at this
  have hv02 : (w.positions i0).val ≠ (w.positions i2).val := by
    intro h
    have heq : w.positions i0 = w.positions i2 := Fin.ext h
    have hidx := w.positions_injective i0 i2 heq
    have : i0.val = i2.val := congrArg Fin.val hidx
    simp [i0, i2] at this
  have hv12 : (w.positions i1).val ≠ (w.positions i2).val := by
    intro h
    have heq : w.positions i1 = w.positions i2 := Fin.ext h
    have hidx := w.positions_injective i1 i2 heq
    have : i1.val = i2.val := congrArg Fin.val hidx
    simp [i1, i2] at this
  have h0 := (w.positions i0).isLt
  have h1 := (w.positions i1).isLt
  have h2 := (w.positions i2).isLt
  omega

theorem five_run_recurrence {L : Nat} (w : Witness L) (i : Fin 5) :
    w.cycle.x (w.positions (nextFive i)) * 2 ^ (w.gaps i) =
      3 * w.cycle.x (w.positions i) + 1 := by
  have h := cyc_run_formula w.cycle (w.positions i) (w.gaps i)
    (w.gaps_pos i) (w.starts_odd i) (fun e he0 helt => w.interior_even i e he0 helt)
  calc
    w.cycle.x (w.positions (nextFive i)) * 2 ^ w.gaps i =
        w.cycle.x (cycAdd w.cycle.hL (w.positions i) (w.gaps i)) * 2 ^ w.gaps i := by
          rw [w.next_position i]
    _ = 3 * w.cycle.x (w.positions i) + 1 := h

theorem five_odd_values_positive {L : Nat} (w : Witness L) (i : Fin 5) :
    0 < w.cycle.x (w.positions i) := by
  have hL := length_gt_two w
  exact w.cycle.all_pos (by omega) (w.positions i)

theorem five_closing_equation {L : Nat} (w : Witness L) :
    (2 ^ totalGap w - 3 ^ 5) * w.cycle.x (w.positions (fiveIndex 0)) =
      cycleRhs 5 (fun n => w.gaps (fiveIndex n)) := by
  let b : Nat → Nat := fun n => w.cycle.x (w.positions (fiveIndex n))
  let t : Nat → Nat := fun n => w.gaps (fiveIndex n) - 1
  have hgapAdd : ∀ n, t n + 1 = w.gaps (fiveIndex n) := by
    intro n
    exact Nat.sub_add_cancel (w.gaps_pos (fiveIndex n))
  have hrel : ∀ n, n < 5 → b (n + 1) * 2 ^ (t n + 1) = 3 * b n + 1 := by
    intro n _
    have hrun := five_run_recurrence w (fiveIndex n)
    change w.cycle.x (w.positions (fiveIndex (n + 1))) *
        2 ^ (w.gaps (fiveIndex n) - 1 + 1) =
      3 * w.cycle.x (w.positions (fiveIndex n)) + 1
    rw [fiveIndex_succ, Nat.sub_add_cancel (w.gaps_pos (fiveIndex n))]
    exact hrun
  have hcloseIdx : fiveIndex 5 = fiveIndex 0 := by
    apply Fin.ext
    simp [fiveIndex]
  have hclose : b 5 = b 0 := by
    dsimp [b]
    rw [hcloseIdx]
  have hb : 0 < b 0 := by
    dsimp [b]
    exact five_odd_values_positive w (fiveIndex 0)
  have hform := odd_run_formula 5 (by decide) b t hrel hclose hb
  have hsum : 5 + sumBelow 5 t = totalGap w := by
    simp only [sumBelow]
    unfold totalGap
    have h0 : t 0 + 1 = w.gaps ⟨0, by decide⟩ := by simpa [fiveIndex] using hgapAdd 0
    have h1 : t 1 + 1 = w.gaps ⟨1, by decide⟩ := by simpa [fiveIndex] using hgapAdd 1
    have h2 : t 2 + 1 = w.gaps ⟨2, by decide⟩ := by simpa [fiveIndex] using hgapAdd 2
    have h3 : t 3 + 1 = w.gaps ⟨3, by decide⟩ := by simpa [fiveIndex] using hgapAdd 3
    have h4 : t 4 + 1 = w.gaps ⟨4, by decide⟩ := by simpa [fiveIndex] using hgapAdd 4
    omega
  have hrhs : cycleRhs 5 (fun n => t n + 1) =
      cycleRhs 5 (fun n => w.gaps (fiveIndex n)) := by
    apply congrArg (cycleRhs 5)
    funext n
    exact hgapAdd n
  rw [hsum, hrhs] at hform
  simpa [b] using hform

theorem five_odd_values_ge_three {L : Nat} (w : Witness L) (i : Fin 5) :
    3 ≤ w.cycle.x (w.positions i) :=
  odd_term_ge_three w.cycle (length_gt_two w) (w.positions i)
    (five_odd_values_positive w i) (w.starts_odd i)

theorem five_odd_values_ge_seven {L : Nat} (w : Witness L) (i : Fin 5) :
    7 ≤ w.cycle.x (w.positions i) :=
  odd_term_ge_seven w.cycle (length_gt_two w) (w.positions i)
    (five_odd_values_positive w i) (w.starts_odd i)

end FiveOddCycleBridge
