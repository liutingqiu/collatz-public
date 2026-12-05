import CollatzResearch.Cycle

namespace CollatzWordBridge

open CollatzResearch

/-
  A positive valuation word is represented by `t`, whose actual odd-only
  exponents are `t i + 1`.  The definitions below deliberately reuse the
  independently checked `sigma` and `cycleRhs` definitions from `Cycle.lean`.
-/

def exponentSum (k : Nat) (t : Nat → Nat) : Nat :=
  k + sumBelow k t

def coefficient (k : Nat) (t : Nat → Nat) : Nat :=
  cycleRhs k (fun i => t i + 1)

def defect (k : Nat) (t : Nat → Nat) : Nat :=
  2 ^ exponentSum k t - 3 ^ k

theorem closed_word_implies_divisibility
    (k : Nat) (hk : 0 < k) (b t : Nat → Nat)
    (hrel : ∀ i, i < k → b (i + 1) * 2 ^ (t i + 1) = 3 * b i + 1)
    (hclose : b k = b 0) (hb : 0 < b 0) :
    defect k t ∣ coefficient k t := by
  refine ⟨b 0, ?_⟩
  have h := odd_run_formula k hk b t hrel hclose hb
  exact h.symm

theorem closed_word_has_positive_defect
    (k : Nat) (hk : 0 < k) (b t : Nat → Nat)
    (hrel : ∀ i, i < k → b (i + 1) * 2 ^ (t i + 1) = 3 * b i + 1)
    (hclose : b k = b 0) (hb : 0 < b 0) :
    0 < defect k t := by
  have hformula := odd_run_formula k hk b t hrel hclose hb
  have hcoeff : 0 < coefficient k t := odd_run_rhs_pos k hk t
  change defect k t * b 0 = coefficient k t at hformula
  by_cases hpos : 0 < defect k t
  · exact hpos
  · have hzero : defect k t = 0 := Nat.eq_zero_of_not_pos hpos
    rw [hzero, Nat.zero_mul] at hformula
    exact False.elim ((Nat.ne_of_gt hcoeff) hformula.symm)

theorem closed_word_formula
    (k : Nat) (hk : 0 < k) (b t : Nat → Nat)
    (hrel : ∀ i, i < k → b (i + 1) * 2 ^ (t i + 1) = 3 * b i + 1)
    (hclose : b k = b 0) (hb : 0 < b 0) :
    2 ^ exponentSum k t * b 0 = 3 ^ k * b 0 + coefficient k t := by
  have h := odd_run_formula k hk b t hrel hclose hb
  change (2 ^ exponentSum k t - 3 ^ k) * b 0 = coefficient k t at h
  have hcoeff : 3 ^ k ≤ 2 ^ exponentSum k t := by
    by_cases hle : 3 ^ k ≤ 2 ^ exponentSum k t
    · exact hle
    · have hgt : 2 ^ exponentSum k t < 3 ^ k := Nat.lt_of_not_ge hle
      have hzero : 2 ^ exponentSum k t - 3 ^ k = 0 :=
        Nat.sub_eq_zero_of_le (Nat.le_of_lt hgt)
      have hcoeff0 : coefficient k t = 0 := by
        have hzero' : defect k t = 0 := by
          unfold defect
          exact hzero
        have hzero'' : (2 ^ exponentSum k t - 3 ^ k) = 0 := hzero
        rw [hzero'', Nat.zero_mul] at h
        exact h.symm
      have hpos := odd_run_rhs_pos k hk t
      exact False.elim ((Nat.ne_of_gt hpos) hcoeff0)
  have hprod : 3 ^ k * b 0 ≤ 2 ^ exponentSum k t * b 0 :=
    Nat.mul_le_mul_right _ hcoeff
  have hsub : 2 ^ exponentSum k t * b 0 - 3 ^ k * b 0 = coefficient k t := by
    rw [← Nat.mul_sub_right_distrib]
    exact h
  calc
    2 ^ exponentSum k t * b 0 =
        (2 ^ exponentSum k t * b 0 - 3 ^ k * b 0) + 3 ^ k * b 0 :=
      (Nat.sub_add_cancel hprod).symm
    _ = coefficient k t + 3 ^ k * b 0 := by rw [hsub]
    _ = 3 ^ k * b 0 + coefficient k t := Nat.add_comm _ _

/-
  The exact divisibility criterion has an arbitrary-length family of trivial
  witnesses.  The word whose every odd-only exponent is `2` is a repetition
  of the fixed point `1`; its quotient is always `1`.  This is a structural
  reason that the criterion alone cannot prove least-period exclusion.
-/

theorem all_two_word_exponent_sum (k : Nat) :
    exponentSum k (fun _ => 1) = k + k := by
  unfold exponentSum
  induction k with
  | zero => simp [sumBelow]
  | succ k ih =>
      simp only [sumBelow_succ]
      have hsum : sumBelow k (fun _ => 1) = k := by omega
      rw [hsum]

theorem all_two_word_exact_repetition (k : Nat) (hk : 0 < k) :
    defect k (fun _ => 1) = coefficient k (fun _ => 1) := by
  have hrel : ∀ i, i < k → (1 : Nat) * 2 ^ ((1 : Nat) + 1) = 3 * 1 + 1 := by
    intro i hi
    decide
  have h := closed_word_formula k hk (fun _ => 1)
    (fun _ => 1) hrel (by rfl) (by decide)
  have hs : exponentSum k (fun _ => 1) = k + k := all_two_word_exponent_sum k
  rw [hs] at h
  have hle : 3 ^ k ≤ 2 ^ exponentSum k (fun _ => 1) := by
    rw [hs]
    have hpow : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
    calc
      3 ^ k ≤ 4 ^ k := hpow
      _ = 2 ^ (k + k) := by
        rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
        congr 1
        omega
  apply (Nat.sub_eq_iff_eq_add' hle).2
  have h' : 2 ^ exponentSum k (fun _ => 1) =
      3 ^ k + coefficient k (fun _ => 1) := by
    rw [hs]
    simpa [Nat.one_mul, Nat.mul_one] using h
  simpa [defect] using h'

theorem all_two_word_divisibility (k : Nat) (hk : 0 < k) :
    defect k (fun _ => 1) ∣ coefficient k (fun _ => 1) := by
  refine ⟨1, ?_⟩
  rw [all_two_word_exact_repetition k hk]
  simp

theorem all_two_word_criterion_has_fixed_point_witness
    (k : Nat) (hk : 0 < k) :
    ∃ x : Nat, x = 1 ∧
      defect k (fun _ => 1) * x = coefficient k (fun _ => 1) := by
  exact ⟨1, rfl, by rw [all_two_word_exact_repetition k hk]; simp⟩

end CollatzWordBridge
