import CollatzResearch.PrefixDivisibility

/-!
Finite shared prefixes for the numerator map at a fixed odd denominator.
The denominator and numerators need not form reduced fractions.
-/

namespace CollatzResearch.FixedDenominatorCollision

/-- The numerator update with the same fixed denominator at every step. -/
def numeratorStep (d p : Nat) : Nat :=
  if p % 2 = 0 then p / 2 else (3 * p + d) / 2

/-- Agreement at times `0, ..., L - 1` along the actual numerator iterates. -/
def SharedParity (d L a b : Nat) : Prop :=
  ∀ t, t < L →
    iter (numeratorStep d) t a % 2 = iter (numeratorStep d) t b % 2

/-- The number of actual odd branches in the given finite prefix. -/
def oddSteps (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, a => a % 2 + oddSteps d L (numeratorStep d a)

theorem numeratorStep_one (p : Nat) : numeratorStep 1 p = step p := by
  rfl

theorem even_step_double {d p : Nat} (hp : p % 2 = 0) :
    numeratorStep d p * 2 = p := by
  simp only [numeratorStep, if_pos hp]
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hp)

theorem odd_step_double {d p : Nat} (hd : d % 2 = 1) (hp : p % 2 = 1) :
    numeratorStep d p * 2 = 3 * p + d := by
  have hne : ¬ p % 2 = 0 := by omega
  simp only [numeratorStep, if_neg hne]
  have heven : (3 * p + d) % 2 = 0 := by omega
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero heven)

theorem sharedParity_tail {d L a b : Nat} (hab : SharedParity d (L + 1) a b) :
    SharedParity d L (numeratorStep d a) (numeratorStep d b) := by
  intro t ht
  exact hab (t + 1) (Nat.succ_lt_succ ht)

/-- The common additive term cancels in two actual branches of the same parity. -/
theorem step_difference {d a b : Nat} (hd : d % 2 = 1)
    (hab : a % 2 = b % 2) :
    2 * ((numeratorStep d a : Int) - (numeratorStep d b : Int)) =
      ((3 ^ (a % 2) : Nat) : Int) * ((a : Int) - (b : Int)) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · have hb : b % 2 = 0 := hab.symm.trans ha
    have hsa := even_step_double (d := d) ha
    have hsb := even_step_double (d := d) hb
    simp only [ha, Nat.pow_zero, Int.natCast_one, Int.one_mul]
    omega
  · have hb : b % 2 = 1 := hab.symm.trans ha
    have hsa := odd_step_double hd ha
    have hsb := odd_step_double hd hb
    simp only [ha, Nat.pow_one]
    omega

theorem shared_oddSteps_eq {d L a b : Nat} (hab : SharedParity d L a b) :
    oddSteps d L a = oddSteps d L b := by
  induction L generalizing a b with
  | zero => rfl
  | succ L ih =>
      have hhead : a % 2 = b % 2 := hab 0 (Nat.zero_lt_succ L)
      change a % 2 + oddSteps d L (numeratorStep d a) =
        b % 2 + oddSteps d L (numeratorStep d b)
      rw [hhead, ih (sharedParity_tail hab)]

/-- Exact signed difference identity for a shared actual branch word. -/
theorem shared_word_difference {d L a b : Nat} (hd : d % 2 = 1)
    (hab : SharedParity d L a b) :
    ((2 ^ L : Nat) : Int) *
        ((iter (numeratorStep d) L a : Int) - (iter (numeratorStep d) L b : Int)) =
      ((3 ^ oddSteps d L a : Nat) : Int) * ((a : Int) - (b : Int)) := by
  induction L generalizing a b with
  | zero => simp [iter, oddSteps]
  | succ L ih =>
      have htail := ih (sharedParity_tail hab)
      have hhead : a % 2 = b % 2 := hab 0 (Nat.zero_lt_succ L)
      have hstep := step_difference hd hhead
      change ((2 ^ (L + 1) : Nat) : Int) *
          ((iter (numeratorStep d) L (numeratorStep d a) : Int) -
            (iter (numeratorStep d) L (numeratorStep d b) : Int)) = _
      calc
        ((2 ^ (L + 1) : Nat) : Int) *
            ((iter (numeratorStep d) L (numeratorStep d a) : Int) -
              (iter (numeratorStep d) L (numeratorStep d b) : Int)) =
            2 * (((2 ^ L : Nat) : Int) *
              ((iter (numeratorStep d) L (numeratorStep d a) : Int) -
                (iter (numeratorStep d) L (numeratorStep d b) : Int))) := by
                  simp [Nat.pow_succ', Int.natCast_mul, Int.mul_assoc]
        _ = 2 * (((3 ^ oddSteps d L (numeratorStep d a) : Nat) : Int) *
              ((numeratorStep d a : Int) - (numeratorStep d b : Int))) := by
                rw [htail]
        _ = ((3 ^ oddSteps d L (numeratorStep d a) : Nat) : Int) *
              (2 * ((numeratorStep d a : Int) - (numeratorStep d b : Int))) := by
                simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = ((3 ^ oddSteps d L (numeratorStep d a) : Nat) : Int) *
              (((3 ^ (a % 2) : Nat) : Int) * ((a : Int) - (b : Int))) := by
                rw [hstep]
        _ = ((3 ^ oddSteps d (L + 1) a : Nat) : Int) *
              ((a : Int) - (b : Int)) := by
                simp [oddSteps, Nat.pow_add, Int.natCast_mul,
                  Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- A shared actual prefix determines the initial numerator modulo `2^L`. -/
theorem shared_future_two_dvd {d L a b : Nat} (hd : d % 2 = 1)
    (hab : SharedParity d L a b) :
    ((2 ^ L : Nat) : Int) ∣ (a : Int) - (b : Int) := by
  have hid := shared_word_difference hd hab
  have hdvd : ((2 ^ L : Nat) : Int) ∣
      ((3 ^ oddSteps d L a : Nat) : Int) * ((a : Int) - (b : Int)) :=
    ⟨(iter (numeratorStep d) L a : Int) - (iter (numeratorStep d) L b : Int), hid.symm⟩
  exact JointSpacing.cancel_coprime_int
    (Nat.pow_gcd_pow_of_gcd_eq_one (by decide : Nat.gcd 2 3 = 1)) hdvd

/-- The shared-prefix map is injective on the numerators below `2^L`. -/
theorem equal_of_shared_prefix_of_lt {d L a b : Nat} (hd : d % 2 = 1)
    (hab : ∀ t, t < L →
      iter (numeratorStep d) t a % 2 = iter (numeratorStep d) t b % 2)
    (ha : a < 2 ^ L) (hb : b < 2 ^ L) : a = b := by
  have hdvd := shared_future_two_dvd hd hab
  have hnat := (JointSpacing.nat_dvd_int_iff (2 ^ L) ((a : Int) - (b : Int))).mp hdvd
  by_cases heq : a = b
  · exact heq
  · have hnonzero : (a : Int) - (b : Int) ≠ 0 := by omega
    have hlower := Nat.le_of_dvd (Int.natAbs_pos.mpr hnonzero) hnat
    rcases Int.natAbs_eq ((a : Int) - (b : Int)) with hsign | hsign <;> omega

end CollatzResearch.FixedDenominatorCollision
