import CollatzResearch.CycleThree

/-!
Positive shortcut cycles with exactly four odd terms.

`CycleThree.lean` excludes exactly three odd terms. This file excludes exactly
four, for every length. The closing equation is

`(2^(p+q+r+s) - 81) * a = 27 + 9 * 2^p + 3 * 2^(p+q) + 2^(p+q+r)`

with `p, q, r, s ≥ 1`. The only positive solution is `p = q = r = s = 2` and
`a = 1`. Those run lengths force all four odd values to equal `1`, which a
pairwise-distinct cycle cannot do.

Cycles with five or more odd terms stay open. `EventualDescent` is untouched.
This is not a proof of the Collatz conjecture.
-/

namespace CollatzResearch

def fourRhs (p q r : Nat) : Nat :=
  27 + 9 * 2 ^ p + 3 * 2 ^ (p + q) + 2 ^ (p + q + r)

theorem no_four_of_sum_lt {S rhs a : Nat} (ha : 0 < a)
    (heq : a * (2 ^ S - 81) = rhs) (hlt : rhs + 81 < 2 ^ S) : False := by
  have hgap_le : 2 ^ S - 81 ≤ rhs := by
    have hmul : 2 ^ S - 81 ≤ a * (2 ^ S - 81) :=
      Nat.le_mul_of_pos_left (2 ^ S - 81) ha
    simpa [heq] using hmul
  have hSle : 2 ^ S ≤ rhs + 81 := (Nat.sub_le_iff_le_add).1 hgap_le
  omega

theorem no_four_between {k gap rhs a : Nat} (_ha : 0 < a) (_hk : 0 < k)
    (hlo : k * gap < rhs) (hhi : rhs < (k + 1) * gap) (heq : a * gap = rhs) : False := by
  have hsplit : a ≤ k ∨ k + 1 ≤ a := by omega
  rcases hsplit with hle | hge
  · have : a * gap ≤ k * gap := Nat.mul_le_mul_right gap hle
    have : a * gap < a * gap := Nat.lt_of_le_of_lt this (by simpa [heq] using hlo)
    omega
  · have : (k + 1) * gap ≤ a * gap := Nat.mul_le_mul_right gap hge
    have : a * gap < a * gap := Nat.lt_of_lt_of_le (by simpa [heq] using hhi) this
    omega

theorem four_sum_lt_of (p q r s C : Nat)
    (hC : C ≤ 2 ^ r * (2 ^ s - 1))
    (hlin : 108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < C * 2 ^ (p + q)) :
    fourRhs p q r + 81 < 2 ^ (p + q + r + s) := by
  have hone : 1 ≤ 2 ^ s := Nat.succ_le_of_lt (Nat.two_pow_pos s)
  have hsplit : 2 ^ (p + q + r) = 2 ^ (p + q) * 2 ^ r := by
    have hexp : p + q + r = (p + q) + r := rfl
    rw [hexp, Nat.pow_add]
  have hprod : C * 2 ^ (p + q) ≤ 2 ^ (p + q + r) * (2 ^ s - 1) := by
    have h1 : C * 2 ^ (p + q) ≤ (2 ^ r * (2 ^ s - 1)) * 2 ^ (p + q) :=
      Nat.mul_le_mul_right _ hC
    calc
      C * 2 ^ (p + q) ≤ (2 ^ r * (2 ^ s - 1)) * 2 ^ (p + q) := h1
      _ = 2 ^ (p + q) * (2 ^ r * (2 ^ s - 1)) := by rw [Nat.mul_comm]
      _ = 2 ^ (p + q) * 2 ^ r * (2 ^ s - 1) := by rw [← Nat.mul_assoc]
      _ = 2 ^ (p + q + r) * (2 ^ s - 1) := by rw [← hsplit]
  have hrest :
      108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 2 ^ (p + q + r) * (2 ^ s - 1) :=
    Nat.lt_of_lt_of_le hlin hprod
  have hadd :
      108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) + 2 ^ (p + q + r) <
        2 ^ (p + q + r) * (2 ^ s - 1) + 2 ^ (p + q + r) :=
    Nat.add_lt_add_right hrest _
  have hfactor :
      2 ^ (p + q + r) * (2 ^ s - 1) + 2 ^ (p + q + r) = 2 ^ (p + q + r + s) := by
    calc
      2 ^ (p + q + r) * (2 ^ s - 1) + 2 ^ (p + q + r)
          = 2 ^ (p + q + r) * (2 ^ s - 1) + 2 ^ (p + q + r) * 1 := by rw [Nat.mul_one]
      _ = 2 ^ (p + q + r) * (2 ^ s - 1 + 1) := by rw [← Nat.mul_add]
      _ = 2 ^ (p + q + r) * 2 ^ s := by rw [Nat.sub_add_cancel hone]
      _ = 2 ^ (p + q + r + s) := by rw [← Nat.pow_add]
  have hrhs : fourRhs p q r + 81 =
      108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) + 2 ^ (p + q + r) := by
    unfold fourRhs
    omega
  rw [hrhs, ← hfactor]
  exact hadd

theorem four_lin_48 (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 48 * 2 ^ (p + q) := by
  have hx : 2 ≤ 2 ^ p := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    simpa using this
  have hy : 2 ≤ 2 ^ q := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    simpa using this
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have h108 : 108 < 81 * 2 ^ p := by
    have : 81 * 2 ≤ 81 * 2 ^ p := Nat.mul_le_mul_left 81 hx
    omega
  have h90 : 90 ≤ 45 * 2 ^ q := by
    have : 45 * 2 ≤ 45 * 2 ^ q := Nat.mul_le_mul_left 45 hy
    omega
  have h81 : 81 * 2 ^ p ≤ 45 * (2 ^ p * 2 ^ q) := by
    have hmul : 81 * 2 ^ p ≤ 90 * 2 ^ p := by omega
    have : 90 * 2 ^ p = (45 * 2) * 2 ^ p := by omega
    have hre : (45 * 2) * 2 ^ p ≤ (45 * 2 ^ q) * 2 ^ p :=
      Nat.mul_le_mul_right (2 ^ p) h90
    have hcomm : (45 * 2 ^ q) * 2 ^ p = 45 * (2 ^ p * 2 ^ q) := by
      rw [Nat.mul_comm (2 ^ p) (2 ^ q), Nat.mul_assoc, Nat.mul_comm (2 ^ q) (2 ^ p)]
    omega
  omega

theorem four_sum_r_ge_four (p q r s : Nat)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 4 ≤ r) (hs : 2 ≤ s) :
    fourRhs p q r + 81 < 2 ^ (p + q + r + s) := by
  have h16 : 16 ≤ 2 ^ r := by
    have : (2 : Nat) ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    simpa using this
  have h3 : 3 ≤ 2 ^ s - 1 := by
    have h4 : 4 ≤ 2 ^ s := by
      have : (2 : Nat) ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
      simpa using this
    omega
  have hC : 48 ≤ 2 ^ r * (2 ^ s - 1) := by
    have : 16 * 3 ≤ 2 ^ r * (2 ^ s - 1) := Nat.mul_le_mul h16 h3
    omega
  exact four_sum_lt_of p q r s 48 hC (four_lin_48 p q hp hq)

theorem four_lin_24_p (p q : Nat) (hp : 2 ≤ p) (hq : 1 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 24 * 2 ^ (p + q) := by
  have hx : 4 ≤ 2 ^ p := by
    have : (2 : Nat) ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    simpa using this
  have hy : 2 ≤ 2 ^ q := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    simpa using this
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have h108 : 108 < 33 * 2 ^ p := by
    have : 33 * 4 ≤ 33 * 2 ^ p := Nat.mul_le_mul_left 33 hx
    omega
  have h42 : 108 + 9 * 2 ^ p < 42 * 2 ^ p := by omega
  have hmul : 21 * 2 ≤ 21 * 2 ^ q := Nat.mul_le_mul_left 21 hy
  have hge : 42 * 2 ^ p ≤ 21 * (2 ^ p * 2 ^ q) := by
    have hstep : 42 * 2 ^ p ≤ (21 * 2 ^ q) * 2 ^ p := by
      have : 42 * 2 ^ p = (21 * 2) * 2 ^ p := by omega
      exact Nat.mul_le_mul_right (2 ^ p) hmul
    have hcomm : (21 * 2 ^ q) * 2 ^ p = 21 * (2 ^ p * 2 ^ q) := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q) (2 ^ p), ← Nat.mul_assoc]
    omega
  have hlt : 108 + 9 * 2 ^ p < 21 * (2 ^ p * 2 ^ q) := Nat.lt_of_lt_of_le h42 hge
  have hadd :
      108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
        21 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) :=
    Nat.add_lt_add_right hlt _
  have h24 : 21 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 24 * (2 ^ p * 2 ^ q) := by
    omega
  rw [← h24]
  exact hadd

theorem four_lin_24_q (p q : Nat) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 24 * 2 ^ (p + q) := by
  have hx : 2 ≤ 2 ^ p := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    simpa using this
  have hy : 4 ≤ 2 ^ q := by
    have : (2 : Nat) ^ 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    simpa using this
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have h108 : 108 < 75 * 2 ^ p := by
    have : 75 * 2 ≤ 75 * 2 ^ p := Nat.mul_le_mul_left 75 hx
    omega
  have h84 : 108 + 9 * 2 ^ p < 84 * 2 ^ p := by omega
  have hmul : 21 * 4 ≤ 21 * 2 ^ q := Nat.mul_le_mul_left 21 hy
  have hge : 84 * 2 ^ p ≤ 21 * (2 ^ p * 2 ^ q) := by
    have hstep : 84 * 2 ^ p ≤ (21 * 2 ^ q) * 2 ^ p := by
      have : 84 * 2 ^ p = (21 * 4) * 2 ^ p := by omega
      exact Nat.mul_le_mul_right (2 ^ p) hmul
    have hcomm : (21 * 2 ^ q) * 2 ^ p = 21 * (2 ^ p * 2 ^ q) := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q) (2 ^ p), ← Nat.mul_assoc]
    omega
  have hlt : 108 + 9 * 2 ^ p < 21 * (2 ^ p * 2 ^ q) := Nat.lt_of_lt_of_le h84 hge
  have hadd :
      108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
        21 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) :=
    Nat.add_lt_add_right hlt _
  have h24 : 21 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 24 * (2 ^ p * 2 ^ q) := by
    omega
  rw [← h24]
  exact hadd

theorem four_sum_r_eq_three (p q s : Nat)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 2 ≤ s) (hside : 2 ≤ p ∨ 2 ≤ q) :
    fourRhs p q 3 + 81 < 2 ^ (p + q + 3 + s) := by
  have h8 : (8 : Nat) ≤ 2 ^ 3 := by decide
  have h3 : 3 ≤ 2 ^ s - 1 := by
    have h4 : 4 ≤ 2 ^ s := by
      have : (2 : Nat) ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
      simpa using this
    omega
  have hC : 24 ≤ 2 ^ 3 * (2 ^ s - 1) := by
    have : 8 * 3 ≤ 2 ^ 3 * (2 ^ s - 1) := Nat.mul_le_mul h8 h3
    omega
  have hlin : 108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 24 * 2 ^ (p + q) := by
    rcases hside with hp2 | hq2
    · exact four_lin_24_p p q hp2 hq
    · exact four_lin_24_q p q hp hq2
  exact four_sum_lt_of p q 3 s 24 hC hlin

theorem four_sum_113_large_s (s : Nat) (hs : 3 ≤ s) :
    fourRhs 1 1 3 + 81 < 2 ^ (1 + 1 + 3 + s) := by
  have h7 : 7 ≤ 2 ^ s - 1 := by
    have h8 : 8 ≤ 2 ^ s := by
      have : (2 : Nat) ^ 3 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
      simpa using this
    omega
  have h8 : (8 : Nat) ≤ 2 ^ 3 := by decide
  have hC : 8 * 7 ≤ 2 ^ 3 * (2 ^ s - 1) := Nat.mul_le_mul h8 h7
  have hlin : 138 < 32 * 7 := by decide
  have hscale : 32 * 7 ≤ 32 * (2 ^ s - 1) := Nat.mul_le_mul_left 32 h7
  have hlin' : 108 + 9 * 2 ^ 1 + 3 * 2 ^ (1 + 1) < (8 * (2 ^ s - 1)) * 2 ^ (1 + 1) := by
    have h138 : 108 + 9 * 2 ^ 1 + 3 * 2 ^ (1 + 1) = 138 := by decide
    have h4 : (2 : Nat) ^ (1 + 1) = 4 := by decide
    have h32 : (8 * (2 ^ s - 1)) * 2 ^ (1 + 1) = 32 * (2 ^ s - 1) := by
      rw [h4]
      omega
    omega
  exact four_sum_lt_of 1 1 3 s (8 * (2 ^ s - 1)) (by
    have : 8 * (2 ^ s - 1) ≤ 2 ^ 3 * (2 ^ s - 1) := Nat.mul_le_mul_right _ h8
    exact this) hlin'

theorem four_small_total_false (p q r s a : Nat) (_hp : 1 ≤ p) (_hq : 1 ≤ q)
    (_hr : 1 ≤ r) (_hs : 1 ≤ s) (_ha : 0 < a) (hS : p + q + r + s ≤ 6)
    (heq : a * (2 ^ (p + q + r + s) - 81) = fourRhs p q r) : False := by
  have hpow : 2 ^ (p + q + r + s) ≤ 64 := by
    have : 2 ^ (p + q + r + s) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hS
    simpa using this
  have hzero : 2 ^ (p + q + r + s) - 81 = 0 := by omega
  rw [hzero, Nat.mul_zero, fourRhs] at heq
  have h27 : (27 : Nat) ≤ 27 + (9 * 2 ^ p + 3 * 2 ^ (p + q) + 2 ^ (p + q + r)) :=
    Nat.le_add_right 27 _
  have hassoc :
      27 + 9 * 2 ^ p + 3 * 2 ^ (p + q) + 2 ^ (p + q + r) =
        27 + (9 * 2 ^ p + 3 * 2 ^ (p + q) + 2 ^ (p + q + r)) := by
    repeat rw [Nat.add_assoc]
  omega

/-- Inside `1 ≤ p,q,r,s ≤ 8`, the only positive solution is the repeated `1 ↔ 2` run. -/
def fourOk (p q r s : Nat) : Bool :=
  if p == 0 || q == 0 || r == 0 || s == 0 || 2 ^ (p + q + r + s) - 81 == 0 then
    true
  else if fourRhs p q r % (2 ^ (p + q + r + s) - 81) == 0 &&
      !Nat.blt (fourRhs p q r) (2 ^ (p + q + r + s) - 81) then
    p == 2 && q == 2 && r == 2 && s == 2 &&
      fourRhs p q r / (2 ^ (p + q + r + s) - 81) == 1
  else
    true

theorem four_box_fin : ∀ p q r s : Fin 9,
    fourOk p.val q.val r.val s.val = true := by
  intro p q r s
  cases p using Fin.cases
  all_goals cases q using Fin.cases
  all_goals cases r using Fin.cases
  all_goals cases s using Fin.cases
  all_goals decide +revert

theorem four_box :
    ∀ i, i < 6561 →
      fourOk (i / 729) (i / 81 % 9) (i / 9 % 9) (i % 9) = true := by
  intro i hi
  have hp : i / 729 < 9 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 729)).2
    omega
  have hq : i / 81 % 9 < 9 := Nat.mod_lt _ (by decide)
  have hr : i / 9 % 9 < 9 := Nat.mod_lt _ (by decide)
  have hs : i % 9 < 9 := Nat.mod_lt _ (by decide)
  exact four_box_fin ⟨i / 729, hp⟩ ⟨i / 81 % 9, hq⟩
    ⟨i / 9 % 9, hr⟩ ⟨i % 9, hs⟩

theorem four_digits (p q r s : Nat)
    (hp : p ≤ 8) (hq : q ≤ 8) (hr : r ≤ 8) (hs : s ≤ 8) :
    let i := ((p * 9 + q) * 9 + r) * 9 + s
    i < 6561 ∧ i / 729 = p ∧ i / 81 % 9 = q ∧ i / 9 % 9 = r ∧ i % 9 = s := by
  intro i
  have hi : i < 6561 := by
    dsimp [i]
    omega
  have hrest : q * 81 + (r * 9 + s) < 729 := by omega
  have hid : i = 729 * p + (q * 81 + (r * 9 + s)) := by
    dsimp [i]
    omega
  have hdivp : i / 729 = p := by
    rw [hid, Nat.mul_add_div (by decide : 0 < 729)]
    have : (q * 81 + (r * 9 + s)) / 729 = 0 := Nat.div_eq_of_lt hrest
    omega
  have hqrest : r * 9 + s < 81 := by omega
  have hid81 : i = 81 * (9 * p + q) + (r * 9 + s) := by
    dsimp [i]
    omega
  have hdiv81 : i / 81 = 9 * p + q := by
    rw [hid81, Nat.mul_add_div (by decide : 0 < 81)]
    have : (r * 9 + s) / 81 = 0 := Nat.div_eq_of_lt hqrest
    omega
  have hmodq : (9 * p + q) % 9 = q := by
    have : (q + 9 * p) % 9 = q % 9 := by rw [Nat.add_mul_mod_self_left]
    have hq9 : q % 9 = q := Nat.mod_eq_of_lt (by omega)
    omega
  have hs9 : s < 9 := by omega
  have hid9 : i = 9 * (81 * p + 9 * q + r) + s := by
    dsimp [i]
    omega
  have hdiv9 : i / 9 = 81 * p + 9 * q + r := by
    rw [hid9, Nat.mul_add_div (by decide : 0 < 9)]
    have : s / 9 = 0 := Nat.div_eq_of_lt hs9
    omega
  have hmodr : (81 * p + 9 * q + r) % 9 = r := by
    have : (r + 9 * (9 * p + q)) % 9 = r % 9 := by
      rw [Nat.add_mul_mod_self_left]
    have hr9 : r % 9 = r := Nat.mod_eq_of_lt (by omega)
    omega
  have hmods : i % 9 = s := by
    rw [hid9, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hs9
  exact ⟨hi, hdivp, by rw [hdiv81, hmodq], by rw [hdiv9, hmodr], hmods⟩

theorem four_box_only (p q r s a : Nat)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hp8 : p ≤ 8) (hq8 : q ≤ 8) (hr8 : r ≤ 8) (hs8 : s ≤ 8)
    (ha : 0 < a)
    (heq : a * (2 ^ (p + q + r + s) - 81) = fourRhs p q r) :
    p = 2 ∧ q = 2 ∧ r = 2 ∧ s = 2 ∧ a = 1 := by
  have hdig := four_digits p q r s hp8 hq8 hr8 hs8
  have hok := four_box _ hdig.1
  rw [hdig.2.1, hdig.2.2.1, hdig.2.2.2.1, hdig.2.2.2.2] at hok
  have hp0 : (p == 0) = false := by
    have : p ≠ 0 := by omega
    simpa [beq_eq_false_iff_ne] using this
  have hq0 : (q == 0) = false := by
    have : q ≠ 0 := by omega
    simpa [beq_eq_false_iff_ne] using this
  have hr0 : (r == 0) = false := by
    have : r ≠ 0 := by omega
    simpa [beq_eq_false_iff_ne] using this
  have hs0 : (s == 0) = false := by
    have : s ≠ 0 := by omega
    simpa [beq_eq_false_iff_ne] using this
  unfold fourOk at hok
  simp [hp0, hq0, hr0, hs0, Bool.or_false, Bool.false_or] at hok
  by_cases hgap : 2 ^ (p + q + r + s) - 81 = 0
  · simp [hgap] at hok
    have : a * 0 = fourRhs p q r := by simpa [hgap] using heq
    rw [Nat.mul_zero] at this
    unfold fourRhs at this
    have h27 : (27 : Nat) ≤ 27 + (9 * 2 ^ p + (3 * 2 ^ (p + q) + 2 ^ (p + q + r))) :=
      Nat.le_add_right 27 _
    omega
  · have hmod : fourRhs p q r % (2 ^ (p + q + r + s) - 81) = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨a, by rw [Nat.mul_comm, heq]⟩
    have hge : 2 ^ (p + q + r + s) - 81 ≤ fourRhs p q r := by
      have : 2 ^ (p + q + r + s) - 81 ≤ a * (2 ^ (p + q + r + s) - 81) :=
        Nat.le_mul_of_pos_left _ ha
      simpa [heq] using this
    rcases hok with hzero | hbad | hsol
    · exact (hgap hzero).elim
    · rcases hbad with hmod' | hlt
      · exact (hmod' hmod).elim
      · omega
    · rcases hsol with ⟨⟨⟨⟨hp2, hq2⟩, hr2⟩, hs2⟩, hdiv⟩
      subst hp2; subst hq2; subst hr2; subst hs2
      have hgap8 : 2 ^ 8 - 81 = 175 := by decide
      have hexp : (2 : Nat) + 2 + 2 + 2 = 8 := by decide
      have hrhs : fourRhs 2 2 2 = 175 := by decide
      rw [hexp, hgap8, hrhs] at heq
      have ha1 : a = 1 := by omega
      exact ⟨rfl, rfl, rfl, rfl, ha1⟩

theorem no_four_scaled {a k M B R : Nat} (ha : 0 < a) (hk : 0 < k)
    (hB : B ≤ M) (hlo : k * M < R + k * B) (hhi : R + (k + 1) * B < (k + 1) * M)
    (heq : a * (M - B) = R) : False := by
  have hmul : k * (M - B) = k * M - k * B := Nat.mul_sub_left_distrib k M B
  have hgap_lo : k * (M - B) < R := by
    rw [hmul]
    exact Nat.sub_lt_right_of_lt_add (Nat.mul_le_mul_left k hB) hlo
  have hmul' : (k + 1) * (M - B) = (k + 1) * M - (k + 1) * B :=
    Nat.mul_sub_left_distrib (k + 1) M B
  have hgap_hi : R < (k + 1) * (M - B) := by
    rw [hmul']
    exact Nat.lt_sub_of_add_lt hhi
  exact no_four_between ha hk hgap_lo hgap_hi heq

theorem two_pow_add_right (n e : Nat) : 2 ^ (n + e) = 2 ^ e * 2 ^ n := by
  rw [Nat.pow_add, Nat.mul_comm]

theorem four_pow_le (e n : Nat) (h : e ≤ n) : 2 ^ e ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide) h

theorem four_rhs_q1r1 (p : Nat) : fourRhs p 1 1 = 27 + 19 * 2 ^ p := by
  unfold fourRhs
  have h1 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [two_pow_add_right]
  have h2 : 2 ^ (p + 1 + 1) = 4 * 2 ^ p := by
    rw [show p + 1 + 1 = p + 2 from by omega, two_pow_add_right]
  rw [h1, h2]
  omega

theorem four_rhs_q1r2 (p : Nat) : fourRhs p 1 2 = 27 + 23 * 2 ^ p := by
  unfold fourRhs
  have h1 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [two_pow_add_right]
  have h2 : 2 ^ (p + 1 + 2) = 8 * 2 ^ p := by
    rw [show p + 1 + 2 = p + 3 from by omega, two_pow_add_right]
  rw [h1, h2]
  omega

theorem four_rhs_q2r2 (p : Nat) : fourRhs p 2 2 = 27 + 37 * 2 ^ p := by
  unfold fourRhs
  have h1 : 2 ^ (p + 2) = 4 * 2 ^ p := by
    rw [two_pow_add_right]
  have h2 : 2 ^ (p + 2 + 2) = 16 * 2 ^ p := by
    rw [show p + 2 + 2 = p + 4 from by omega, two_pow_add_right]
  rw [h1, h2]
  omega

theorem four_rhs_q3r2 (p : Nat) : fourRhs p 3 2 = 27 + 65 * 2 ^ p := by
  unfold fourRhs
  have h1 : 2 ^ (p + 3) = 8 * 2 ^ p := by
    rw [two_pow_add_right]
  have h2 : 2 ^ (p + 3 + 2) = 32 * 2 ^ p := by
    rw [show p + 3 + 2 = p + 5 from by omega, two_pow_add_right]
  rw [h1, h2]
  omega

theorem four_rhs_r1 (p q : Nat) :
    fourRhs p q 1 = 27 + 9 * 2 ^ p + 5 * 2 ^ (p + q) := by
  unfold fourRhs
  have h1 : 2 ^ (p + q + 1) = 2 * 2 ^ (p + q) := by rw [two_pow_add_right]
  rw [h1]
  omega

theorem four_lt_coeff (c e p : Nat) (he : e ≤ p) (hbase : 189 < c * 2 ^ e) :
    189 < c * 2 ^ p := by
  have hpow : 2 ^ e ≤ 2 ^ p := four_pow_le e p he
  exact Nat.lt_of_lt_of_le hbase (Nat.mul_le_mul_left c hpow)

/-- `k = 1`, with `2^S = unit * 2^p` and slack `coeff ≤ unit`. -/
theorem four_bet_k1 (p a unit coeff : Nat) (ha : 0 < a)
    (hcu : coeff ≤ unit) (hbase : 189 < coeff * 2 ^ p) (h81 : 81 ≤ unit * 2 ^ p)
    (heq : a * (unit * 2 ^ p - 81) = 27 + (2 * unit - coeff) * 2 ^ p) : False := by
  have hle2 : coeff ≤ 2 * unit :=
    Nat.le_trans hcu (Nat.le_mul_of_pos_left unit (by decide : 0 < 2))
  have hlinear : unit ≤ 2 * unit - coeff := by
    have : unit + coeff ≤ 2 * unit := by omega
    exact Nat.le_sub_of_add_le this
  have hsum : 189 + (2 * unit - coeff) * 2 ^ p < (2 * unit) * 2 ^ p := by
    have hstep : 189 + (2 * unit - coeff) * 2 ^ p <
        coeff * 2 ^ p + (2 * unit - coeff) * 2 ^ p :=
      Nat.add_lt_add_right hbase _
    have hjoin : coeff * 2 ^ p + (2 * unit - coeff) * 2 ^ p = (2 * unit) * 2 ^ p := by
      calc
        coeff * 2 ^ p + (2 * unit - coeff) * 2 ^ p
            = (coeff + (2 * unit - coeff)) * 2 ^ p := by rw [← Nat.add_mul]
        _ = (2 * unit) * 2 ^ p := by rw [Nat.add_sub_cancel' hle2]
    omega
  have hlo : 1 * (unit * 2 ^ p) < 27 + (2 * unit - coeff) * 2 ^ p + 1 * 81 := by
    have hmul : unit * 2 ^ p ≤ (2 * unit - coeff) * 2 ^ p :=
      Nat.mul_le_mul_right _ hlinear
    have : unit * 2 ^ p < 108 + (2 * unit - coeff) * 2 ^ p := by omega
    omega
  have hhi : 27 + (2 * unit - coeff) * 2 ^ p + (1 + 1) * 81 < (1 + 1) * (unit * 2 ^ p) := by
    have h162 : (1 + 1) * 81 = 162 := by decide
    have h2 : (1 + 1) * (unit * 2 ^ p) = 2 * (unit * 2 ^ p) := by omega
    have h32 : 2 * (unit * 2 ^ p) = (2 * unit) * 2 ^ p := by rw [Nat.mul_assoc]
    have hassoc : 27 + (2 * unit - coeff) * 2 ^ p + 162 =
        189 + (2 * unit - coeff) * 2 ^ p := by omega
    omega
  exact no_four_scaled ha (by decide) h81 hlo hhi heq

theorem four_false_q1r1s2 (p a : Nat) (hp : 4 ≤ p) (ha : 0 < a)
    (heq : a * (2 ^ (p + 1 + 1 + 2) - 81) = fourRhs p 1 1) : False := by
  have hS : 2 ^ (p + 1 + 1 + 2) = 16 * 2 ^ p := by
    rw [show p + 1 + 1 + 2 = p + 4 from by omega, two_pow_add_right]
  have heq' : a * (16 * 2 ^ p - 81) = 27 + 19 * 2 ^ p := by
    rw [hS, four_rhs_q1r1] at heq
    exact heq
  have h19 : (2 * 16 - 13) = 19 := by decide
  rw [← h19] at heq'
  have hbase : 189 < 13 * 2 ^ p := four_lt_coeff 13 4 p hp (by decide)
  have h81 : 81 ≤ 16 * 2 ^ p := by
    have hpow : 16 ≤ 2 ^ p := by simpa using four_pow_le 4 p hp
    have : 81 ≤ 16 * 16 := by decide
    have : 16 * 16 ≤ 16 * 2 ^ p := Nat.mul_le_mul_left 16 hpow
    omega
  exact four_bet_k1 p a 16 13 ha (by decide) hbase h81 heq'

theorem four_false_q1r2s1 (p a : Nat) (hp : 5 ≤ p) (ha : 0 < a)
    (heq : a * (2 ^ (p + 1 + 2 + 1) - 81) = fourRhs p 1 2) : False := by
  have hS : 2 ^ (p + 1 + 2 + 1) = 16 * 2 ^ p := by
    rw [show p + 1 + 2 + 1 = p + 4 from by omega, two_pow_add_right]
  have heq' : a * (16 * 2 ^ p - 81) = 27 + 23 * 2 ^ p := by
    rw [hS, four_rhs_q1r2] at heq
    exact heq
  have h23 : (2 * 16 - 9) = 23 := by decide
  rw [← h23] at heq'
  have hbase : 189 < 9 * 2 ^ p := four_lt_coeff 9 5 p hp (by decide)
  have h81 : 81 ≤ 16 * 2 ^ p := by
    have hpow : 32 ≤ 2 ^ p := by simpa using four_pow_le 5 p hp
    have : 81 ≤ 16 * 32 := by decide
    have : 16 * 32 ≤ 16 * 2 ^ p := Nat.mul_le_mul_left 16 hpow
    omega
  exact four_bet_k1 p a 16 9 ha (by decide) hbase h81 heq'

theorem four_false_q2r2s1 (p a : Nat) (hp : 3 ≤ p) (ha : 0 < a)
    (heq : a * (2 ^ (p + 2 + 2 + 1) - 81) = fourRhs p 2 2) : False := by
  have hS : 2 ^ (p + 2 + 2 + 1) = 32 * 2 ^ p := by
    rw [show p + 2 + 2 + 1 = p + 5 from by omega, two_pow_add_right]
  have heq' : a * (32 * 2 ^ p - 81) = 27 + 37 * 2 ^ p := by
    rw [hS, four_rhs_q2r2] at heq
    exact heq
  have h37 : (2 * 32 - 27) = 37 := by decide
  rw [← h37] at heq'
  have hbase : 189 < 27 * 2 ^ p := four_lt_coeff 27 3 p hp (by decide)
  have h81 : 81 ≤ 32 * 2 ^ p := by
    have hpow : 8 ≤ 2 ^ p := by simpa using four_pow_le 3 p hp
    have : 81 ≤ 32 * 8 := by decide
    have : 32 * 8 ≤ 32 * 2 ^ p := Nat.mul_le_mul_left 32 hpow
    omega
  exact four_bet_k1 p a 32 27 ha (by decide) hbase h81 heq'

theorem four_false_q3r2s1 (p a : Nat) (hp : 2 ≤ p) (ha : 0 < a)
    (heq : a * (2 ^ (p + 3 + 2 + 1) - 81) = fourRhs p 3 2) : False := by
  have hS : 2 ^ (p + 3 + 2 + 1) = 64 * 2 ^ p := by
    rw [show p + 3 + 2 + 1 = p + 6 from by omega, two_pow_add_right]
  have heq' : a * (64 * 2 ^ p - 81) = 27 + 65 * 2 ^ p := by
    rw [hS, four_rhs_q3r2] at heq
    exact heq
  have h65 : (2 * 64 - 63) = 65 := by decide
  rw [← h65] at heq'
  have hbase : 189 < 63 * 2 ^ p := four_lt_coeff 63 2 p hp (by decide)
  have h81 : 81 ≤ 64 * 2 ^ p := by
    have hpow : 4 ≤ 2 ^ p := by simpa using four_pow_le 2 p hp
    have : 81 ≤ 64 * 4 := by decide
    have : 64 * 4 ≤ 64 * 2 ^ p := Nat.mul_le_mul_left 64 hpow
    omega
  exact four_bet_k1 p a 64 63 ha (by decide) hbase h81 heq'

theorem four_false_q1r1s1 (p a : Nat) (hp : 6 ≤ p) (ha : 0 < a)
    (heq : a * (2 ^ (p + 1 + 1 + 1) - 81) = fourRhs p 1 1) : False := by
  have hS : 2 ^ (p + 1 + 1 + 1) = 8 * 2 ^ p := by
    rw [show p + 1 + 1 + 1 = p + 3 from by omega, two_pow_add_right]
  have heq' : a * (8 * 2 ^ p - 81) = 27 + 19 * 2 ^ p := by
    rw [hS, four_rhs_q1r1] at heq
    exact heq
  have h270 : 270 < 5 * 2 ^ p := by
    have hpow : 2 ^ 6 ≤ 2 ^ p := four_pow_le 6 p hp
    have : 270 < 5 * 2 ^ 6 := by decide
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_left 5 hpow)
  have h81 : 81 ≤ 8 * 2 ^ p := by
    have hpow : 64 ≤ 2 ^ p := by simpa using four_pow_le 6 p hp
    have : 81 ≤ 8 * 64 := by decide
    have : 8 * 64 ≤ 8 * 2 ^ p := Nat.mul_le_mul_left 8 hpow
    omega
  have hlo : 2 * (8 * 2 ^ p) < 27 + 19 * 2 ^ p + 2 * 81 := by
    have : 16 * 2 ^ p ≤ 19 * 2 ^ p := Nat.mul_le_mul_right _ (by decide)
    have : 2 * (8 * 2 ^ p) = 16 * 2 ^ p := by omega
    omega
  have hhi : 27 + 19 * 2 ^ p + (2 + 1) * 81 < (2 + 1) * (8 * 2 ^ p) := by
    have h243 : (2 + 1) * 81 = 243 := by decide
    have h3 : (2 + 1) * (8 * 2 ^ p) = 24 * 2 ^ p := by omega
    have hassoc : 27 + 19 * 2 ^ p + 243 = 270 + 19 * 2 ^ p := by omega
    have hstep : 270 + 19 * 2 ^ p < 5 * 2 ^ p + 19 * 2 ^ p := Nat.add_lt_add_right h270 _
    have hjoin : 5 * 2 ^ p + 19 * 2 ^ p = 24 * 2 ^ p := by omega
    omega
  exact no_four_scaled ha (by decide) h81 hlo hhi heq'

theorem four_false_r1s1 (p q a : Nat) (ha : 0 < a)
    (h81 : 81 ≤ 4 * 2 ^ (p + q))
    (h3 : 189 + 9 * 2 ^ p < 3 * 2 ^ (p + q))
    (heq : a * (2 ^ (p + q + 1 + 1) - 81) = fourRhs p q 1) : False := by
  have hS : 2 ^ (p + q + 1 + 1) = 4 * 2 ^ (p + q) := by
    rw [show p + q + 1 + 1 = (p + q) + 2 from by omega, Nat.pow_add, Nat.mul_comm]
  have heq' : a * (4 * 2 ^ (p + q) - 81) = 27 + 9 * 2 ^ p + 5 * 2 ^ (p + q) := by
    rw [hS, four_rhs_r1] at heq
    exact heq
  generalize hX : 2 ^ (p + q) = X at heq' h81 h3
  have hlo : 1 * (4 * X) < 27 + 9 * 2 ^ p + 5 * X + 1 * 81 := by
    have : 4 * X ≤ 5 * X := Nat.mul_le_mul_right X (by decide)
    omega
  have hhi : 27 + 9 * 2 ^ p + 5 * X + (1 + 1) * 81 < (1 + 1) * (4 * X) := by
    have h162 : (1 + 1) * 81 = 162 := by decide
    have h8 : (1 + 1) * (4 * X) = 8 * X := by omega
    have hassoc : 27 + 9 * 2 ^ p + 5 * X + 162 = 189 + 9 * 2 ^ p + 5 * X := by omega
    have hstep : 189 + 9 * 2 ^ p + 5 * X < 3 * X + 5 * X := Nat.add_lt_add_right h3 _
    have hjoin : 3 * X + 5 * X = 8 * X := by omega
    omega
  exact no_four_scaled ha (by decide) h81 hlo hhi heq'

theorem four_sum_r1_closed (p q s : Nat) (hs : 2 ≤ s)
    (hlin : 108 + 9 * 2 ^ p < 2 ^ (p + q) * (2 ^ (s + 1) - 5)) :
    fourRhs p q 1 + 81 < 2 ^ (p + q + 1 + s) := by
  have hrhs : fourRhs p q 1 + 81 = 108 + 9 * 2 ^ p + 5 * 2 ^ (p + q) := by
    rw [four_rhs_r1]
    omega
  have hpow : 2 ^ (p + q + 1 + s) = 2 ^ (p + q) * 2 ^ (s + 1) := by
    rw [show p + q + 1 + s = (p + q) + (s + 1) from by omega, Nat.pow_add]
  have h5 : 5 ≤ 2 ^ (s + 1) := by
    have h3 : 3 ≤ s + 1 := by omega
    have : (2 : Nat) ^ 3 ≤ 2 ^ (s + 1) := four_pow_le 3 (s + 1) h3
    omega
  rw [hrhs, hpow]
  have hstep : 108 + 9 * 2 ^ p + 5 * 2 ^ (p + q) <
      2 ^ (p + q) * (2 ^ (s + 1) - 5) + 5 * 2 ^ (p + q) :=
    Nat.add_lt_add_right hlin _
  have hjoin : 2 ^ (p + q) * (2 ^ (s + 1) - 5) + 5 * 2 ^ (p + q) =
      2 ^ (p + q) * 2 ^ (s + 1) := by
    calc
      2 ^ (p + q) * (2 ^ (s + 1) - 5) + 5 * 2 ^ (p + q)
          = 2 ^ (p + q) * (2 ^ (s + 1) - 5) + 2 ^ (p + q) * 5 := by rw [Nat.mul_comm 5]
      _ = 2 ^ (p + q) * (2 ^ (s + 1) - 5 + 5) := by rw [← Nat.mul_add]
      _ = 2 ^ (p + q) * 2 ^ (s + 1) := by rw [Nat.sub_add_cancel h5]
  omega

theorem four_small_vs_pow (c d p : Nat) (hp : 1 ≤ p) (hbase : c < d * 2) :
    c < d * 2 ^ p := by
  have hx : 2 ≤ 2 ^ p := by simpa using four_pow_le 1 p hp
  exact Nat.lt_of_lt_of_le hbase (Nat.mul_le_mul_left d hx)

theorem four_sum_r1_s5 (p q s : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 5 ≤ s) :
    fourRhs p q 1 + 81 < 2 ^ (p + q + 1 + s) := by
  have h59 : 59 ≤ 2 ^ (s + 1) - 5 := by
    have h6 : 6 ≤ s + 1 := by omega
    have : (2 : Nat) ^ 6 ≤ 2 ^ (s + 1) := four_pow_le 6 (s + 1) h6
    omega
  have h118 : 108 + 9 * 2 ^ p < 118 * 2 ^ p := by
    have : 105 * 2 ≤ 105 * 2 ^ p := Nat.mul_le_mul_left 105 (by simpa using four_pow_le 1 p hp)
    omega
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  have hy : 2 ≤ 2 ^ q := by simpa using four_pow_le 1 q hq
  have hge : 118 * 2 ^ p ≤ 2 ^ (p + q) * 59 := by
    rw [hsplit]
    have h2 : 2 ^ p * 2 ≤ 2 ^ p * 2 ^ q := Nat.mul_le_mul_left (2 ^ p) hy
    have h59m : (2 ^ p * 2) * 59 ≤ (2 ^ p * 2 ^ q) * 59 := Nat.mul_le_mul_right 59 h2
    have hleft : 118 * 2 ^ p = (2 ^ p * 2) * 59 := by omega
    have hright : (2 ^ p * 2 ^ q) * 59 = 2 ^ p * 2 ^ q * 59 := by rw [Nat.mul_assoc]
    omega
  have hlin : 108 + 9 * 2 ^ p < 2 ^ (p + q) * (2 ^ (s + 1) - 5) := by
    have hmul : 2 ^ (p + q) * 59 ≤ 2 ^ (p + q) * (2 ^ (s + 1) - 5) :=
      Nat.mul_le_mul_left _ h59
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h118 hge) hmul
  exact four_sum_r1_closed p q s (by omega) hlin

theorem four_sum_r1_q1 (p s : Nat) (hp : 4 ≤ p) (hs : 3 ≤ s) :
    fourRhs p 1 1 + 81 < 2 ^ (p + 1 + 1 + s) := by
  have hrhs : fourRhs p 1 1 + 81 = 108 + 19 * 2 ^ p := by
    rw [four_rhs_q1r1]
    omega
  have hpow : 2 ^ (p + 1 + 1 + s) = 2 ^ p * 2 ^ (s + 2) := by
    rw [show p + 1 + 1 + s = p + (s + 2) from by omega, Nat.pow_add]
  have h13 : 13 ≤ 2 ^ (s + 2) - 19 := by
    have h5 : 5 ≤ s + 2 := by omega
    have : (2 : Nat) ^ 5 ≤ 2 ^ (s + 2) := four_pow_le 5 (s + 2) h5
    omega
  have h108 : 108 < 2 ^ p * 13 := by
    have h16 : 16 ≤ 2 ^ p := by simpa using four_pow_le 4 p hp
    have : 108 < 16 * 13 := by decide
    have : 16 * 13 ≤ 2 ^ p * 13 := Nat.mul_le_mul_right 13 h16
    omega
  have hlin : 108 < 2 ^ p * (2 ^ (s + 2) - 19) := by
    have : 2 ^ p * 13 ≤ 2 ^ p * (2 ^ (s + 2) - 19) := Nat.mul_le_mul_left _ h13
    exact Nat.lt_of_lt_of_le h108 this
  rw [hrhs, hpow]
  have hstep : 108 + 19 * 2 ^ p < 2 ^ p * (2 ^ (s + 2) - 19) + 19 * 2 ^ p :=
    Nat.add_lt_add_right hlin _
  have hjoin : 2 ^ p * (2 ^ (s + 2) - 19) + 19 * 2 ^ p = 2 ^ p * 2 ^ (s + 2) := by
    have h19 : 19 ≤ 2 ^ (s + 2) := by omega
    calc
      2 ^ p * (2 ^ (s + 2) - 19) + 19 * 2 ^ p
          = 2 ^ p * (2 ^ (s + 2) - 19) + 2 ^ p * 19 := by rw [Nat.mul_comm 19]
      _ = 2 ^ p * (2 ^ (s + 2) - 19 + 19) := by rw [← Nat.mul_add]
      _ = 2 ^ p * 2 ^ (s + 2) := by rw [Nat.sub_add_cancel h19]
  omega

theorem four_coeff3 (p q : Nat) (hq : 2 ≤ q) (h : 108 < 2 ^ p * (3 * 2 ^ q - 9)) :
    108 + 9 * 2 ^ p < 3 * 2 ^ (p + q) := by
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  have h9 : 9 ≤ 3 * 2 ^ q := by
    have : (2 : Nat) ^ 2 ≤ 2 ^ q := four_pow_le 2 q hq
    omega
  have hmul : 2 ^ p * (3 * 2 ^ q) = 3 * (2 ^ p * 2 ^ q) := by
    calc
      2 ^ p * (3 * 2 ^ q) = (2 ^ p * 3) * 2 ^ q := by rw [Nat.mul_assoc]
      _ = (3 * 2 ^ p) * 2 ^ q := by rw [Nat.mul_comm (2 ^ p) 3]
      _ = 3 * (2 ^ p * 2 ^ q) := by rw [Nat.mul_assoc]
  have hjoin : 2 ^ p * (3 * 2 ^ q - 9) + 9 * 2 ^ p = 3 * (2 ^ p * 2 ^ q) := by
    calc
      2 ^ p * (3 * 2 ^ q - 9) + 9 * 2 ^ p
          = 2 ^ p * (3 * 2 ^ q - 9) + 2 ^ p * 9 := by rw [Nat.mul_comm 9]
      _ = 2 ^ p * (3 * 2 ^ q - 9 + 9) := by rw [← Nat.mul_add]
      _ = 2 ^ p * (3 * 2 ^ q) := by rw [Nat.sub_add_cancel h9]
      _ = 3 * (2 ^ p * 2 ^ q) := hmul
  have hstep : 108 + 9 * 2 ^ p < 2 ^ p * (3 * 2 ^ q - 9) + 9 * 2 ^ p :=
    Nat.add_lt_add_right h _
  rw [hsplit, ← hjoin]
  exact hstep

theorem four_sum_r1_coeff3 (p q s : Nat) (hs : 2 ≤ s)
    (hlin : 108 + 9 * 2 ^ p < 3 * 2 ^ (p + q)) :
    fourRhs p q 1 + 81 < 2 ^ (p + q + 1 + s) := by
  have hdiff : 3 ≤ 2 ^ (s + 1) - 5 := by
    have h3 : 3 ≤ s + 1 := by omega
    have : (2 : Nat) ^ 3 ≤ 2 ^ (s + 1) := four_pow_le 3 (s + 1) h3
    omega
  have hlin' : 108 + 9 * 2 ^ p < 2 ^ (p + q) * (2 ^ (s + 1) - 5) := by
    have : 3 * 2 ^ (p + q) ≤ 2 ^ (p + q) * (2 ^ (s + 1) - 5) := by
      have hmul : 2 ^ (p + q) * 3 ≤ 2 ^ (p + q) * (2 ^ (s + 1) - 5) :=
        Nat.mul_le_mul_left _ hdiff
      have : 3 * 2 ^ (p + q) = 2 ^ (p + q) * 3 := by rw [Nat.mul_comm]
      omega
    exact Nat.lt_of_lt_of_le hlin this
  exact four_sum_r1_closed p q s hs hlin'

theorem four_sum_r2_s4 (p q s : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 4 ≤ s) :
    fourRhs p q 2 + 81 < 2 ^ (p + q + 2 + s) := by
  have h15 : 15 ≤ 2 ^ s - 1 := by
    have : (2 : Nat) ^ 4 ≤ 2 ^ s := four_pow_le 4 s hs
    omega
  have hC : 60 ≤ 2 ^ 2 * (2 ^ s - 1) := by
    have h4 : (4 : Nat) ≤ 2 ^ 2 := by decide
    have : 4 * 15 ≤ 2 ^ 2 * (2 ^ s - 1) := Nat.mul_le_mul h4 h15
    omega
  have hlin : 108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 60 * 2 ^ (p + q) := by
    have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
    rw [hsplit]
    have h118 : 108 + 9 * 2 ^ p < 114 * 2 ^ p := by
      have : 105 * 2 ≤ 105 * 2 ^ p :=
        Nat.mul_le_mul_left 105 (by simpa using four_pow_le 1 p hp)
      omega
    have hy : 2 ≤ 2 ^ q := by simpa using four_pow_le 1 q hq
    have hge : 114 * 2 ^ p ≤ 57 * (2 ^ p * 2 ^ q) := by
      have h2 : 2 ^ p * 2 ≤ 2 ^ p * 2 ^ q := Nat.mul_le_mul_left (2 ^ p) hy
      have h59 : 57 * (2 ^ p * 2) ≤ 57 * (2 ^ p * 2 ^ q) := Nat.mul_le_mul_left 57 h2
      have hleft : 114 * 2 ^ p = 57 * (2 ^ p * 2) := by
        have : 114 * 2 ^ p = 57 * 2 * 2 ^ p := by omega
        have : 57 * 2 * 2 ^ p = 57 * (2 * 2 ^ p) := by rw [Nat.mul_assoc]
        have : 2 * 2 ^ p = 2 ^ p * 2 := by rw [Nat.mul_comm]
        omega
      omega
    have hlt : 108 + 9 * 2 ^ p < 57 * (2 ^ p * 2 ^ q) := Nat.lt_of_lt_of_le h118 hge
    have hadd : 108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
        57 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) := Nat.add_lt_add_right hlt _
    have h60 : 57 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 60 * (2 ^ p * 2 ^ q) := by omega
    rw [← h60]
    exact hadd
  exact four_sum_lt_of p q 2 s 60 hC hlin


theorem four_81_4 (p q : Nat) (h : 6 ≤ p + q) : 81 ≤ 4 * 2 ^ (p + q) := by
  have hpow : 64 ≤ 2 ^ (p + q) := by simpa using four_pow_le 6 (p + q) h
  have : 81 ≤ 4 * 64 := by decide
  have : 4 * 64 ≤ 4 * 2 ^ (p + q) := Nat.mul_le_mul_left 4 hpow
  omega

theorem four_h3_of (p q : Nat) (hq : 2 ≤ q) (h : 189 < 3 * 2 ^ p * (2 ^ q - 3)) :
    189 + 9 * 2 ^ p < 3 * 2 ^ (p + q) := by
  have hpq : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  have h3 : 3 ≤ 2 ^ q := by
    have : (2 : Nat) ^ 2 ≤ 2 ^ q := four_pow_le 2 q hq
    omega
  have hsplit : 3 * 2 ^ (p + q) = 3 * 2 ^ p * (2 ^ q - 3) + 9 * 2 ^ p := by
    calc
      3 * 2 ^ (p + q) = 3 * (2 ^ p * 2 ^ q) := by rw [hpq]
      _ = 3 * 2 ^ p * 2 ^ q := by rw [Nat.mul_assoc]
      _ = 3 * 2 ^ p * ((2 ^ q - 3) + 3) := by rw [Nat.sub_add_cancel h3]
      _ = 3 * 2 ^ p * (2 ^ q - 3) + 3 * 2 ^ p * 3 := by rw [Nat.mul_add]
      _ = 3 * 2 ^ p * (2 ^ q - 3) + 9 * 2 ^ p := by omega
  have hstep : 189 + 9 * 2 ^ p < 3 * 2 ^ p * (2 ^ q - 3) + 9 * 2 ^ p :=
    Nat.add_lt_add_right h _
  rw [← hsplit] at hstep
  exact hstep

theorem four_slack_p (p q : Nat) (hp : 6 ≤ p) (hq : 2 ≤ q) :
    189 < 3 * 2 ^ p * (2 ^ q - 3) := by
  have hone : 1 ≤ 2 ^ q - 3 := by
    have : (2 : Nat) ^ 2 ≤ 2 ^ q := four_pow_le 2 q hq
    omega
  have h189 : 189 < 3 * 2 ^ p := by
    have hpow : 64 ≤ 2 ^ p := by simpa using four_pow_le 6 p hp
    have : 189 < 3 * 64 := by decide
    have : 3 * 64 ≤ 3 * 2 ^ p := Nat.mul_le_mul_left 3 hpow
    omega
  have hmul : 3 * 2 ^ p * 1 ≤ 3 * 2 ^ p * (2 ^ q - 3) := Nat.mul_le_mul_left _ hone
  have : 3 * 2 ^ p = 3 * 2 ^ p * 1 := by rw [Nat.mul_one]
  omega

theorem four_slack_q (p q : Nat) (hp : 1 ≤ p) (hq : 6 ≤ q) :
    189 < 3 * 2 ^ p * (2 ^ q - 3) := by
  have h61 : 61 ≤ 2 ^ q - 3 := by
    have : (2 : Nat) ^ 6 ≤ 2 ^ q := four_pow_le 6 q hq
    omega
  have hx : 2 ≤ 2 ^ p := by simpa using four_pow_le 1 p hp
  have hbase : 189 < 3 * 2 * 61 := by decide
  have hstep : 3 * 2 * 61 ≤ 3 * 2 ^ p * 61 :=
    Nat.mul_le_mul_right 61 (Nat.mul_le_mul_left 3 hx)
  have hlast : 3 * 2 ^ p * 61 ≤ 3 * 2 ^ p * (2 ^ q - 3) := Nat.mul_le_mul_left _ h61
  omega

theorem four_lin12_p (p q : Nat) (hp : 4 ≤ p) (hq : 1 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 12 * 2 ^ (p + q) := by
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have h108 : 108 < 9 * 2 ^ p := by
    have h16 : 16 ≤ 2 ^ p := by simpa using four_pow_le 4 p hp
    have : 108 < 9 * 16 := by decide
    have : 9 * 16 ≤ 9 * 2 ^ p := Nat.mul_le_mul_left 9 h16
    omega
  have h18 : 108 + 9 * 2 ^ p < 18 * 2 ^ p := by omega
  have hy : 2 ≤ 2 ^ q := by simpa using four_pow_le 1 q hq
  have h18eq : 18 * 2 ^ p = 9 * (2 ^ p * 2) := by
    have : 18 * 2 ^ p = 9 * 2 * 2 ^ p := by omega
    have : 9 * 2 * 2 ^ p = 9 * (2 * 2 ^ p) := by rw [Nat.mul_assoc]
    have : 2 * 2 ^ p = 2 ^ p * 2 := by rw [Nat.mul_comm]
    omega
  have hge : 9 * (2 ^ p * 2) ≤ 9 * (2 ^ p * 2 ^ q) :=
    Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left (2 ^ p) hy)
  have hlt : 108 + 9 * 2 ^ p < 9 * (2 ^ p * 2 ^ q) := by
    have : 108 + 9 * 2 ^ p < 9 * (2 ^ p * 2) := by
      rw [← h18eq]
      exact h18
    exact Nat.lt_of_lt_of_le this hge
  have hadd : 108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
      9 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) := Nat.add_lt_add_right hlt _
  have h12 : 9 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 12 * (2 ^ p * 2 ^ q) := by omega
  rw [← h12]
  exact hadd

theorem four_lin12_q (p q : Nat) (hp : 1 ≤ p) (hq : 4 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 12 * 2 ^ (p + q) := by
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have h15 : 15 ≤ 2 ^ q - 1 := by
    have : (2 : Nat) ^ 4 ≤ 2 ^ q := four_pow_le 4 q hq
    omega
  have hx : 2 ≤ 2 ^ p := by simpa using four_pow_le 1 p hp
  have h108 : 108 < 9 * 2 ^ p * 15 := by
    have : 108 < 9 * 2 * 15 := by decide
    have : 9 * 2 * 15 ≤ 9 * 2 ^ p * 15 :=
      Nat.mul_le_mul_right 15 (Nat.mul_le_mul_left 9 hx)
    omega
  have hmul : 9 * 2 ^ p * 15 ≤ 9 * 2 ^ p * (2 ^ q - 1) := Nat.mul_le_mul_left _ h15
  have hlt0 : 108 < 9 * 2 ^ p * (2 ^ q - 1) := Nat.lt_of_lt_of_le h108 hmul
  have hjoin : 9 * 2 ^ p * (2 ^ q - 1) + 9 * 2 ^ p = 9 * (2 ^ p * 2 ^ q) := by
    calc
      9 * 2 ^ p * (2 ^ q - 1) + 9 * 2 ^ p
          = 9 * 2 ^ p * (2 ^ q - 1) + 9 * 2 ^ p * 1 := by rw [Nat.mul_one]
      _ = 9 * 2 ^ p * (2 ^ q - 1 + 1) := by rw [← Nat.mul_add]
      _ = 9 * 2 ^ p * 2 ^ q := by
          rw [Nat.sub_add_cancel (by
            have : (2 : Nat) ^ 1 ≤ 2 ^ q := four_pow_le 1 q (by omega)
            omega)]
      _ = 9 * (2 ^ p * 2 ^ q) := by rw [Nat.mul_assoc]
  have hlt : 108 + 9 * 2 ^ p < 9 * (2 ^ p * 2 ^ q) := by
    rw [← hjoin]
    exact Nat.add_lt_add_right hlt0 _
  have hadd : 108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
      9 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) := Nat.add_lt_add_right hlt _
  have h12 : 9 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 12 * (2 ^ p * 2 ^ q) := by omega
  rw [← h12]
  exact hadd

theorem four_lin28_p (p q : Nat) (hp : 4 ≤ p) (hq : 1 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 28 * 2 ^ (p + q) := by
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have h108 : 108 < 41 * 2 ^ p := by
    have h16 : 16 ≤ 2 ^ p := by simpa using four_pow_le 4 p hp
    have : 108 < 41 * 16 := by decide
    have : 41 * 16 ≤ 41 * 2 ^ p := Nat.mul_le_mul_left 41 h16
    omega
  have h50 : 108 + 9 * 2 ^ p < 50 * 2 ^ p := by omega
  have hy : 2 ≤ 2 ^ q := by simpa using four_pow_le 1 q hq
  have h50eq : 50 * 2 ^ p = 25 * (2 ^ p * 2) := by
    have : 50 * 2 ^ p = 25 * 2 * 2 ^ p := by omega
    have : 25 * 2 * 2 ^ p = 25 * (2 * 2 ^ p) := by rw [Nat.mul_assoc]
    have : 2 * 2 ^ p = 2 ^ p * 2 := by rw [Nat.mul_comm]
    omega
  have hge : 25 * (2 ^ p * 2) ≤ 25 * (2 ^ p * 2 ^ q) :=
    Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left (2 ^ p) hy)
  have hlt : 108 + 9 * 2 ^ p < 25 * (2 ^ p * 2 ^ q) := by
    have : 108 + 9 * 2 ^ p < 25 * (2 ^ p * 2) := by
      rw [← h50eq]
      exact h50
    exact Nat.lt_of_lt_of_le this hge
  have hadd : 108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
      25 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) := Nat.add_lt_add_right hlt _
  have h28 : 25 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 28 * (2 ^ p * 2 ^ q) := by omega
  rw [← h28]
  exact hadd

theorem four_lin28_q (p q : Nat) (hp : 1 ≤ p) (hq : 4 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 28 * 2 ^ (p + q) := by
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have hx : 2 ≤ 2 ^ p := by simpa using four_pow_le 1 p hp
  have h108 : 108 < 391 * 2 ^ p := by
    have : 108 < 391 * 2 := by decide
    have : 391 * 2 ≤ 391 * 2 ^ p := Nat.mul_le_mul_left 391 hx
    omega
  have h400 : 108 + 9 * 2 ^ p < 400 * 2 ^ p := by omega
  have hy : 16 ≤ 2 ^ q := by simpa using four_pow_le 4 q hq
  have h400eq : 400 * 2 ^ p = 25 * (2 ^ p * 16) := by
    have : 400 * 2 ^ p = 25 * 16 * 2 ^ p := by omega
    have : 25 * 16 * 2 ^ p = 25 * (16 * 2 ^ p) := by rw [Nat.mul_assoc]
    have : 16 * 2 ^ p = 2 ^ p * 16 := by rw [Nat.mul_comm]
    omega
  have hge : 25 * (2 ^ p * 16) ≤ 25 * (2 ^ p * 2 ^ q) :=
    Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left (2 ^ p) hy)
  have hlt : 108 + 9 * 2 ^ p < 25 * (2 ^ p * 2 ^ q) := by
    have : 108 + 9 * 2 ^ p < 25 * (2 ^ p * 16) := by
      rw [← h400eq]
      exact h400
    exact Nat.lt_of_lt_of_le this hge
  have hadd : 108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
      25 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) := Nat.add_lt_add_right hlt _
  have h28 : 25 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 28 * (2 ^ p * 2 ^ q) := by omega
  rw [← h28]
  exact hadd

theorem four_sum_r2_s2 (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (hside : 4 ≤ p ∨ 4 ≤ q) :
    fourRhs p q 2 + 81 < 2 ^ (p + q + 2 + 2) := by
  have hC : (12 : Nat) ≤ 2 ^ 2 * (2 ^ 2 - 1) := by decide
  have hlin : 108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 12 * 2 ^ (p + q) := by
    rcases hside with hp4 | hq4
    · exact four_lin12_p p q hp4 hq
    · exact four_lin12_q p q hp hq4
  exact four_sum_lt_of p q 2 2 12 hC hlin

theorem four_sum_r2_s3 (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (hside : 4 ≤ p ∨ 4 ≤ q) :
    fourRhs p q 2 + 81 < 2 ^ (p + q + 2 + 3) := by
  have hC : (28 : Nat) ≤ 2 ^ 2 * (2 ^ 3 - 1) := by decide
  have hlin : 108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 28 * 2 ^ (p + q) := by
    rcases hside with hp4 | hq4
    · exact four_lin28_p p q hp4 hq
    · exact four_lin28_q p q hp hq4
  exact four_sum_lt_of p q 2 3 28 hC hlin

theorem four_lin16_q (p q : Nat) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 16 * 2 ^ (p + q) := by
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have h108 : 108 < 95 * 2 ^ p := by
    have hx : 2 ≤ 2 ^ p := by simpa using four_pow_le 1 p hp
    have : 108 < 95 * 2 := by decide
    have : 95 * 2 ≤ 95 * 2 ^ p := Nat.mul_le_mul_left 95 hx
    omega
  have h104 : 108 + 9 * 2 ^ p < 104 * 2 ^ p := by omega
  have hy : 8 ≤ 2 ^ q := by simpa using four_pow_le 3 q hq
  have heq : 104 * 2 ^ p = 13 * (2 ^ p * 8) := by
    have : 104 * 2 ^ p = 13 * 8 * 2 ^ p := by omega
    have : 13 * 8 * 2 ^ p = 13 * (8 * 2 ^ p) := by rw [Nat.mul_assoc]
    have : 8 * 2 ^ p = 2 ^ p * 8 := by rw [Nat.mul_comm]
    omega
  have hge : 13 * (2 ^ p * 8) ≤ 13 * (2 ^ p * 2 ^ q) :=
    Nat.mul_le_mul_left 13 (Nat.mul_le_mul_left (2 ^ p) hy)
  have hlt : 108 + 9 * 2 ^ p < 13 * (2 ^ p * 2 ^ q) := by
    have : 108 + 9 * 2 ^ p < 13 * (2 ^ p * 8) := by rw [← heq]; exact h104
    exact Nat.lt_of_lt_of_le this hge
  have hadd : 108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
      13 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) := Nat.add_lt_add_right hlt _
  have h16 : 13 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 16 * (2 ^ p * 2 ^ q) := by omega
  rw [← h16]
  exact hadd

theorem four_lin16_p (p q : Nat) (hp : 3 ≤ p) (hq : 1 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 16 * 2 ^ (p + q) := by
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have h108 : 108 < 17 * 2 ^ p := by
    have h8 : 8 ≤ 2 ^ p := by simpa using four_pow_le 3 p hp
    have : 108 < 17 * 8 := by decide
    have : 17 * 8 ≤ 17 * 2 ^ p := Nat.mul_le_mul_left 17 h8
    omega
  have h26 : 108 + 9 * 2 ^ p < 26 * 2 ^ p := by omega
  have hy : 2 ≤ 2 ^ q := by simpa using four_pow_le 1 q hq
  have heq : 26 * 2 ^ p = 13 * (2 ^ p * 2) := by
    have : 26 * 2 ^ p = 13 * 2 * 2 ^ p := by omega
    have : 13 * 2 * 2 ^ p = 13 * (2 * 2 ^ p) := by rw [Nat.mul_assoc]
    have : 2 * 2 ^ p = 2 ^ p * 2 := by rw [Nat.mul_comm]
    omega
  have hge : 13 * (2 ^ p * 2) ≤ 13 * (2 ^ p * 2 ^ q) :=
    Nat.mul_le_mul_left 13 (Nat.mul_le_mul_left (2 ^ p) hy)
  have hlt : 108 + 9 * 2 ^ p < 13 * (2 ^ p * 2 ^ q) := by
    have : 108 + 9 * 2 ^ p < 13 * (2 ^ p * 2) := by rw [← heq]; exact h26
    exact Nat.lt_of_lt_of_le this hge
  have hadd : 108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
      13 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) := Nat.add_lt_add_right hlt _
  have h16 : 13 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 16 * (2 ^ p * 2 ^ q) := by omega
  rw [← h16]
  exact hadd

theorem four_sum_s1_r4 (p q r : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 4 ≤ r)
    (hside : 3 ≤ p ∨ 3 ≤ q) :
    fourRhs p q r + 81 < 2 ^ (p + q + r + 1) := by
  have h16 : 16 ≤ 2 ^ r := by simpa using four_pow_le 4 r hr
  have hC : 16 ≤ 2 ^ r * (2 ^ 1 - 1) := by
    have : (2 : Nat) ^ 1 - 1 = 1 := by decide
    rw [this, Nat.mul_one]
    exact h16
  have hlin : 108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 16 * 2 ^ (p + q) := by
    rcases hside with hp3 | hq3
    · exact four_lin16_p p q hp3 hq
    · exact four_lin16_q p q hp hq3
  exact four_sum_lt_of p q r 1 16 hC hlin

theorem four_lin512 (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 512 * 2 ^ (p + q) := by
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have h108 : 108 < 1009 * 2 ^ p := by
    have hx : 2 ≤ 2 ^ p := by simpa using four_pow_le 1 p hp
    have : 108 < 1009 * 2 := by decide
    have : 1009 * 2 ≤ 1009 * 2 ^ p := Nat.mul_le_mul_left 1009 hx
    omega
  have h1018 : 108 + 9 * 2 ^ p < 1018 * 2 ^ p := by omega
  have hy : 2 ≤ 2 ^ q := by simpa using four_pow_le 1 q hq
  have heq : 1018 * 2 ^ p = 509 * (2 ^ p * 2) := by
    have : 1018 * 2 ^ p = 509 * 2 * 2 ^ p := by omega
    have : 509 * 2 * 2 ^ p = 509 * (2 * 2 ^ p) := by rw [Nat.mul_assoc]
    have : 2 * 2 ^ p = 2 ^ p * 2 := by rw [Nat.mul_comm]
    omega
  have hge : 509 * (2 ^ p * 2) ≤ 509 * (2 ^ p * 2 ^ q) :=
    Nat.mul_le_mul_left 509 (Nat.mul_le_mul_left (2 ^ p) hy)
  have hlt : 108 + 9 * 2 ^ p < 509 * (2 ^ p * 2 ^ q) := by
    have : 108 + 9 * 2 ^ p < 509 * (2 ^ p * 2) := by rw [← heq]; exact h1018
    exact Nat.lt_of_lt_of_le this hge
  have hadd : 108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
      509 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) := Nat.add_lt_add_right hlt _
  have h512 : 509 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 512 * (2 ^ p * 2 ^ q) := by omega
  rw [← h512]
  exact hadd

theorem four_sum_s1_r9 (p q r : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 9 ≤ r) :
    fourRhs p q r + 81 < 2 ^ (p + q + r + 1) := by
  have h512 : 512 ≤ 2 ^ r := by simpa using four_pow_le 9 r hr
  have hC : 512 ≤ 2 ^ r * (2 ^ 1 - 1) := by
    have : (2 : Nat) ^ 1 - 1 = 1 := by decide
    rw [this, Nat.mul_one]
    exact h512
  exact four_sum_lt_of p q r 1 512 hC (four_lin512 p q hp hq)

theorem four_lin8_q (p q : Nat) (hp : 1 ≤ p) (hq : 4 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 8 * 2 ^ (p + q) := by
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have h108 : 108 < 71 * 2 ^ p := by
    have hx : 2 ≤ 2 ^ p := by simpa using four_pow_le 1 p hp
    have : 108 < 71 * 2 := by decide
    have : 71 * 2 ≤ 71 * 2 ^ p := Nat.mul_le_mul_left 71 hx
    omega
  have h80 : 108 + 9 * 2 ^ p < 80 * 2 ^ p := by omega
  have hy : 16 ≤ 2 ^ q := by simpa using four_pow_le 4 q hq
  have heq : 80 * 2 ^ p = 5 * (2 ^ p * 16) := by
    have : 80 * 2 ^ p = 5 * 16 * 2 ^ p := by omega
    have : 5 * 16 * 2 ^ p = 5 * (16 * 2 ^ p) := by rw [Nat.mul_assoc]
    have : 16 * 2 ^ p = 2 ^ p * 16 := by rw [Nat.mul_comm]
    omega
  have hge : 5 * (2 ^ p * 16) ≤ 5 * (2 ^ p * 2 ^ q) :=
    Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left (2 ^ p) hy)
  have hlt : 108 + 9 * 2 ^ p < 5 * (2 ^ p * 2 ^ q) := by
    have : 108 + 9 * 2 ^ p < 5 * (2 ^ p * 16) := by rw [← heq]; exact h80
    exact Nat.lt_of_lt_of_le this hge
  have hadd : 108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
      5 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) := Nat.add_lt_add_right hlt _
  have h8 : 5 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 8 * (2 ^ p * 2 ^ q) := by omega
  rw [← h8]
  exact hadd

theorem four_lin8_p (p q : Nat) (hp : 7 ≤ p) (hq : 1 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 8 * 2 ^ (p + q) := by
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  rw [hsplit]
  have h108 : 108 < 2 ^ p := by
    have h128 : 128 ≤ 2 ^ p := by simpa using four_pow_le 7 p hp
    omega
  have h10 : 108 + 9 * 2 ^ p < 10 * 2 ^ p := by omega
  have hy : 2 ≤ 2 ^ q := by simpa using four_pow_le 1 q hq
  have heq : 10 * 2 ^ p = 5 * (2 ^ p * 2) := by
    have : 10 * 2 ^ p = 5 * 2 * 2 ^ p := by omega
    have : 5 * 2 * 2 ^ p = 5 * (2 * 2 ^ p) := by rw [Nat.mul_assoc]
    have : 2 * 2 ^ p = 2 ^ p * 2 := by rw [Nat.mul_comm]
    omega
  have hge : 5 * (2 ^ p * 2) ≤ 5 * (2 ^ p * 2 ^ q) :=
    Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left (2 ^ p) hy)
  have hlt : 108 + 9 * 2 ^ p < 5 * (2 ^ p * 2 ^ q) := by
    have : 108 + 9 * 2 ^ p < 5 * (2 ^ p * 2) := by rw [← heq]; exact h10
    exact Nat.lt_of_lt_of_le this hge
  have hadd : 108 + 9 * 2 ^ p + 3 * (2 ^ p * 2 ^ q) <
      5 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) := Nat.add_lt_add_right hlt _
  have h8 : 5 * (2 ^ p * 2 ^ q) + 3 * (2 ^ p * 2 ^ q) = 8 * (2 ^ p * 2 ^ q) := by omega
  rw [← h8]
  exact hadd

theorem four_sum_s1_r3 (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (hside : 7 ≤ p ∨ 4 ≤ q) :
    fourRhs p q 3 + 81 < 2 ^ (p + q + 3 + 1) := by
  have hC : (8 : Nat) ≤ 2 ^ 3 * (2 ^ 1 - 1) := by decide
  have hlin : 108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 8 * 2 ^ (p + q) := by
    rcases hside with hp7 | hq4
    · exact four_lin8_p p q hp7 hq
    · exact four_lin8_q p q hp hq4
  exact four_sum_lt_of p q 3 1 8 hC hlin

theorem four_gap_r2 (p q : Nat) (h : 108 < 2 ^ p * (2 ^ q - 9)) (hq : 4 ≤ q) :
    108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 4 * 2 ^ (p + q) := by
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  have h9 : 9 ≤ 2 ^ q := by
    have : (2 : Nat) ^ 4 ≤ 2 ^ q := four_pow_le 4 q hq
    omega
  have hjoin : 2 ^ p * (2 ^ q - 9) + 9 * 2 ^ p = 2 ^ p * 2 ^ q := by
    calc
      2 ^ p * (2 ^ q - 9) + 9 * 2 ^ p
          = 2 ^ p * (2 ^ q - 9) + 2 ^ p * 9 := by rw [Nat.mul_comm 9]
      _ = 2 ^ p * (2 ^ q - 9 + 9) := by rw [← Nat.mul_add]
      _ = 2 ^ p * 2 ^ q := by rw [Nat.sub_add_cancel h9]
  have hlt : 108 + 9 * 2 ^ p < 2 ^ (p + q) := by
    rw [hsplit, ← hjoin]
    exact Nat.add_lt_add_right h _
  have hadd : 108 + 9 * 2 ^ p + 3 * 2 ^ (p + q) < 2 ^ (p + q) + 3 * 2 ^ (p + q) :=
    Nat.add_lt_add_right hlt _
  have h4 : 2 ^ (p + q) + 3 * 2 ^ (p + q) = 4 * 2 ^ (p + q) := by omega
  rw [← h4]
  exact hadd

theorem four_sum_s1_r2 (p q : Nat) (hp : 1 ≤ p) (hq : 4 ≤ q) (hside : 4 ≤ p ∨ 6 ≤ q) :
    fourRhs p q 2 + 81 < 2 ^ (p + q + 2 + 1) := by
  have hC : (4 : Nat) ≤ 2 ^ 2 * (2 ^ 1 - 1) := by decide
  have hbound : 108 < 2 ^ p * (2 ^ q - 9) := by
    rcases hside with hp4 | hq6
    · have h7 : 7 ≤ 2 ^ q - 9 := by
        have : (2 : Nat) ^ 4 ≤ 2 ^ q := four_pow_le 4 q hq
        omega
      have h16 : 16 ≤ 2 ^ p := by simpa using four_pow_le 4 p hp4
      have : 108 < 16 * 7 := by decide
      have : 16 * 7 ≤ 2 ^ p * (2 ^ q - 9) := Nat.mul_le_mul h16 h7
      omega
    · have h55 : 55 ≤ 2 ^ q - 9 := by
        have : (2 : Nat) ^ 6 ≤ 2 ^ q := four_pow_le 6 q hq6
        omega
      have h2 : 2 ≤ 2 ^ p := by simpa using four_pow_le 1 p hp
      have : 108 < 2 * 55 := by decide
      have : 2 * 55 ≤ 2 ^ p * (2 ^ q - 9) := Nat.mul_le_mul h2 h55
      omega
  exact four_sum_lt_of p q 2 1 4 hC (four_gap_r2 p q hbound hq)

theorem four_coeff_q5 (p q : Nat) (hp : 1 ≤ p) (hq : 5 ≤ q) :
    108 < 2 ^ p * (3 * 2 ^ q - 9) := by
  have h87 : 87 ≤ 3 * 2 ^ q - 9 := by
    have : (2 : Nat) ^ 5 ≤ 2 ^ q := four_pow_le 5 q hq
    omega
  have h2 : 2 ≤ 2 ^ p := by simpa using four_pow_le 1 p hp
  have : 108 < 2 * 87 := by decide
  have : 2 * 87 ≤ 2 ^ p * (3 * 2 ^ q - 9) := Nat.mul_le_mul h2 h87
  omega

theorem four_coeff_p6 (p q : Nat) (hp : 6 ≤ p) (hq : 2 ≤ q) :
    108 < 2 ^ p * (3 * 2 ^ q - 9) := by
  have hone : 3 ≤ 3 * 2 ^ q - 9 := by
    have : (2 : Nat) ^ 2 ≤ 2 ^ q := four_pow_le 2 q hq
    omega
  have h64 : 64 ≤ 2 ^ p := by simpa using four_pow_le 6 p hp
  have : 108 < 64 * 3 := by decide
  have : 64 * 3 ≤ 2 ^ p * (3 * 2 ^ q - 9) := Nat.mul_le_mul h64 hone
  omega

theorem four_outside_false (p q r s a : Nat)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 0 < a)
    (hbig : 9 ≤ p ∨ 9 ≤ q ∨ 9 ≤ r ∨ 9 ≤ s)
    (heq : a * (2 ^ (p + q + r + s) - 81) = fourRhs p q r) : False := by
  by_cases hs1 : s = 1
  · subst hs1
    by_cases hr1 : r = 1
    · subst hr1
      by_cases hq1 : q = 1
      · subst hq1
        have hp9 : 9 ≤ p := by rcases hbig with h | h | h | h <;> omega
        exact four_false_q1r1s1 p a (by omega) ha heq
      · have hq2 : 2 ≤ q := by omega
        by_cases hp6 : 6 ≤ p
        · have h3 := four_h3_of p q hq2 (four_slack_p p q hp6 hq2)
          exact four_false_r1s1 p q a ha (four_81_4 p q (by omega)) h3 heq
        · have hq6 : 6 ≤ q := by rcases hbig with h | h | h | h <;> omega
          have h3 := four_h3_of p q hq2 (four_slack_q p q hp hq6)
          exact four_false_r1s1 p q a ha (four_81_4 p q (by omega)) h3 heq
    · by_cases hr2 : r = 2
      · subst hr2
        by_cases hq4 : 4 ≤ q
        · by_cases hq6 : 6 ≤ q
          · exact no_four_of_sum_lt ha heq (four_sum_s1_r2 p q hp hq4 (Or.inr hq6))
          · have hp9 : 9 ≤ p := by rcases hbig with h | h | h | h <;> omega
            exact no_four_of_sum_lt ha heq (four_sum_s1_r2 p q hp hq4 (Or.inl (by omega)))
        · have hp9 : 9 ≤ p := by rcases hbig with h | h | h | h <;> omega
          have hq123 : q = 1 ∨ q = 2 ∨ q = 3 := by omega
          rcases hq123 with rfl | rfl | rfl
          · exact four_false_q1r2s1 p a (by omega) ha heq
          · exact four_false_q2r2s1 p a (by omega) ha heq
          · exact four_false_q3r2s1 p a (by omega) ha heq
      · by_cases hr3 : r = 3
        · subst hr3
          have hside : 7 ≤ p ∨ 4 ≤ q := by rcases hbig with h | h | h | h <;> omega
          exact no_four_of_sum_lt ha heq (four_sum_s1_r3 p q hp hq hside)
        · have hr4 : 4 ≤ r := by omega
          by_cases hside : 3 ≤ p ∨ 3 ≤ q
          · exact no_four_of_sum_lt ha heq (four_sum_s1_r4 p q r hp hq hr4 hside)
          · have hr9 : 9 ≤ r := by rcases hbig with h | h | h | h <;> omega
            exact no_four_of_sum_lt ha heq (four_sum_s1_r9 p q r hp hq hr9)
  · have hs2 : 2 ≤ s := by omega
    by_cases hr1 : r = 1
    · subst hr1
      by_cases hq1 : q = 1
      · subst hq1
        by_cases hs2' : s = 2
        · subst hs2'
          have hp9 : 9 ≤ p := by rcases hbig with h | h | h | h <;> omega
          exact four_false_q1r1s2 p a (by omega) ha heq
        · have hs3 : 3 ≤ s := by omega
          by_cases hs5 : 5 ≤ s
          · exact no_four_of_sum_lt ha heq (four_sum_r1_s5 p 1 s hp (by decide) hs5)
          · have hp9 : 9 ≤ p := by rcases hbig with h | h | h | h <;> omega
            exact no_four_of_sum_lt ha heq (four_sum_r1_q1 p s (by omega) hs3)
      · have hq2 : 2 ≤ q := by omega
        by_cases hs5 : 5 ≤ s
        · exact no_four_of_sum_lt ha heq (four_sum_r1_s5 p q s hp hq hs5)
        · by_cases hq5 : 5 ≤ q
          · exact no_four_of_sum_lt ha heq
              (four_sum_r1_coeff3 p q s hs2 (four_coeff3 p q hq2 (four_coeff_q5 p q hp hq5)))
          · have hp9 : 9 ≤ p := by rcases hbig with h | h | h | h <;> omega
            exact no_four_of_sum_lt ha heq
              (four_sum_r1_coeff3 p q s hs2 (four_coeff3 p q hq2 (four_coeff_p6 p q (by omega) hq2)))
    · have hr2 : 2 ≤ r := by omega
      by_cases hr4 : 4 ≤ r
      · exact no_four_of_sum_lt ha heq (four_sum_r_ge_four p q r s hp hq hr4 hs2)
      · by_cases hr3 : r = 3
        · subst hr3
          by_cases hside : 2 ≤ p ∨ 2 ≤ q
          · exact no_four_of_sum_lt ha heq (four_sum_r_eq_three p q s hp hq hs2 hside)
          · have hp1 : p = 1 := by omega
            have hq1 : q = 1 := by omega
            subst hp1
            subst hq1
            have hs9 : 9 ≤ s := by rcases hbig with h | h | h | h <;> omega
            exact no_four_of_sum_lt ha heq (four_sum_113_large_s s (by omega))
        · have hr2' : r = 2 := by omega
          subst hr2'
          by_cases hs4 : 4 ≤ s
          · exact no_four_of_sum_lt ha heq (four_sum_r2_s4 p q s hp hq hs4)
          · have hside : 4 ≤ p ∨ 4 ≤ q := by rcases hbig with h | h | h | h <;> omega
            by_cases hs3 : s = 3
            · subst hs3
              exact no_four_of_sum_lt ha heq (four_sum_r2_s3 p q hp hq hside)
            · have hs2' : s = 2 := by omega
              subst hs2'
              exact no_four_of_sum_lt ha heq (four_sum_r2_s2 p q hp hq hside)

/-- The only positive solution of the four-odd cycle equation, for every total length. -/
theorem four_odd_run_equation (p q r s a : Nat)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 0 < a)
    (heq : a * (2 ^ (p + q + r + s) - 81) = fourRhs p q r) :
    p = 2 ∧ q = 2 ∧ r = 2 ∧ s = 2 ∧ a = 1 := by
  by_cases hS : p + q + r + s ≤ 6
  · exact (four_small_total_false p q r s a hp hq hr hs ha hS heq).elim
  · by_cases hp8 : p ≤ 8
    · by_cases hq8 : q ≤ 8
      · by_cases hr8 : r ≤ 8
        · by_cases hs8 : s ≤ 8
          · exact four_box_only p q r s a hp hq hr hs hp8 hq8 hr8 hs8 ha heq
          · exact (four_outside_false p q r s a hp hq hr hs ha
              (Or.inr (Or.inr (Or.inr (by omega)))) heq).elim
        · exact (four_outside_false p q r s a hp hq hr hs ha
            (Or.inr (Or.inr (Or.inl (by omega)))) heq).elim
      · exact (four_outside_false p q r s a hp hq hr hs ha
          (Or.inr (Or.inl (by omega))) heq).elim
    · exact (four_outside_false p q r s a hp hq hr hs ha (Or.inl (by omega)) heq).elim

theorem cycleRhs_four (p q r s : Nat) :
    cycleRhs 4 (fun n => if n = 0 then p else if n = 1 then q else if n = 2 then r else s) =
      fourRhs p q r := by
  unfold cycleRhs fourRhs
  rw [sumBelow_succ, sumBelow_succ, sumBelow_succ, sumBelow_succ, sumBelow_zero, Nat.zero_add]
  have hσ0 :
      sigma (fun n => if n = 0 then p else if n = 1 then q else if n = 2 then r else s) 0 = 0 :=
    rfl
  have hσ1 :
      sigma (fun n => if n = 0 then p else if n = 1 then q else if n = 2 then r else s) 1 = p := by
    simp [sigma]
  have hσ2 :
      sigma (fun n => if n = 0 then p else if n = 1 then q else if n = 2 then r else s) 2 =
        p + q := by
    simp [sigma]
  have hσ3 :
      sigma (fun n => if n = 0 then p else if n = 1 then q else if n = 2 then r else s) 3 =
        p + q + r := by
    simp [sigma]
  rw [hσ0, hσ1, hσ2, hσ3]
  have h0 : (3 : Nat) ^ (4 - 1 - 0) * 2 ^ 0 = 27 := by decide
  have h1 : (3 : Nat) ^ (4 - 1 - 1) * 2 ^ p = 9 * 2 ^ p := by
    have hc : (3 : Nat) ^ (4 - 1 - 1) = 9 := by decide
    rw [hc]
  have h2 : (3 : Nat) ^ (4 - 1 - 2) * 2 ^ (p + q) = 3 * 2 ^ (p + q) := by
    have hc : (3 : Nat) ^ (4 - 1 - 2) = 3 := by decide
    rw [hc]
  have h3 : (3 : Nat) ^ (4 - 1 - 3) * 2 ^ (p + q + r) = 2 ^ (p + q + r) := by
    have hc : (3 : Nat) ^ (4 - 1 - 3) = 1 := by decide
    rw [hc, Nat.one_mul]
  rw [h0, h1, h2, h3]

theorem four_offset_of_odd {L : Nat} (hL : 0 < L) (i j k m : Fin L)
    (d1 dk dm e : Nat)
    (hj : cycAdd hL i d1 = j) (hk : cycAdd hL i dk = k) (hm : cycAdd hL i dm = m)
    (hd1 : d1 < L) (hdk : dk < L) (hdm : dm < L) (he : e < L)
    (ht : cycAdd hL i e = i ∨ cycAdd hL i e = j ∨ cycAdd hL i e = k ∨ cycAdd hL i e = m) :
    e = 0 ∨ e = d1 ∨ e = dk ∨ e = dm := by
  rcases ht with ht | ht | ht | ht
  · left
    have hid : cycAdd hL i e = cycAdd hL i 0 := by rw [cycAdd_zero]; exact ht
    exact cycAdd_left_cancel hL i he hL hid
  · right; left
    have hid : cycAdd hL i e = cycAdd hL i d1 := by rw [hj]; exact ht
    exact cycAdd_left_cancel hL i he hd1 hid
  · right; right; left
    have hid : cycAdd hL i e = cycAdd hL i dk := by rw [hk]; exact ht
    exact cycAdd_left_cancel hL i he hdk hid
  · right; right; right
    have hid : cycAdd hL i e = cycAdd hL i dm := by rw [hm]; exact ht
    exact cycAdd_left_cancel hL i he hdm hid

theorem no_positive_cycle_with_four_odds_ordered {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (i j k m : Fin L)
    (hij : i ≠ j) (_hik : i ≠ k) (him : i ≠ m)
    (hi : c.x i % 2 = 1) (hj : c.x j % 2 = 1) (hk : c.x k % 2 = 1) (hm : c.x m % 2 = 1)
    (honly : ∀ t, c.x t % 2 = 1 → t = i ∨ t = j ∨ t = k ∨ t = m)
    (horder : finDist i j < finDist i k) (horder2 : finDist i k < finDist i m) : False := by
  let d1 : Nat := finDist i j
  let dk : Nat := finDist i k
  let dm : Nat := finDist i m
  have hd1 : 0 < d1 := finDist_pos_of_ne c.hL i j hij
  have hdkL : dk < L := finDist_lt c.hL i k
  have hdmL : dm < L := finDist_lt c.hL i m
  have hdk1 : d1 < dk := horder
  have hdkm : dk < dm := horder2
  have hd2pos : 0 < dk - d1 := by omega
  have hd3pos : 0 < dm - dk := by omega
  have hjadd : cycAdd c.hL i d1 = j := cycAdd_finDist c.hL i j
  have hkadd : cycAdd c.hL i dk = k := cycAdd_finDist c.hL i k
  have hmadd : cycAdd c.hL i dm = m := cycAdd_finDist c.hL i m
  have hd2eq : finDist j k = dk - d1 := by
    have hidx : cycAdd c.hL j (dk - d1) = k := by
      have hadd : cycAdd c.hL j (dk - d1) = cycAdd c.hL i (d1 + (dk - d1)) := by
        simpa [hjadd] using (cycAdd_add c.hL i d1 (dk - d1)).symm
      have hsum : d1 + (dk - d1) = dk := by omega
      rw [hadd, hsum, hkadd]
    have hlt : dk - d1 < L := by omega
    have hfin : cycAdd c.hL j (finDist j k) = k := cycAdd_finDist c.hL j k
    have hflt : finDist j k < L := finDist_lt c.hL j k
    exact cycAdd_left_cancel c.hL j hflt hlt (hfin.trans hidx.symm)
  have hd3eq : finDist k m = dm - dk := by
    have hidx : cycAdd c.hL k (dm - dk) = m := by
      have hadd : cycAdd c.hL k (dm - dk) = cycAdd c.hL i (dk + (dm - dk)) := by
        simpa [hkadd] using (cycAdd_add c.hL i dk (dm - dk)).symm
      have hsum : dk + (dm - dk) = dm := by omega
      rw [hadd, hsum, hmadd]
    have hlt : dm - dk < L := by omega
    have hfin : cycAdd c.hL k (finDist k m) = m := cycAdd_finDist c.hL k m
    have hflt : finDist k m < L := finDist_lt c.hL k m
    exact cycAdd_left_cancel c.hL k hflt hlt (hfin.trans hidx.symm)
  let d2 : Nat := dk - d1
  let d3 : Nat := dm - dk
  let d4 : Nat := L - dm
  have hd4 : 0 < d4 := by
    have hposm : 0 < finDist m i := finDist_pos_of_ne c.hL m i (Ne.symm him)
    have hrev : finDist i m + finDist m i = L := finDist_add_rev c.hL i m him
    have : d4 = finDist m i := by
      dsimp [d4, dm]
      omega
    omega
  have hslots : ∀ e, e < L →
      (c.x (cycAdd c.hL i e) % 2 = 1) → e = 0 ∨ e = d1 ∨ e = dk ∨ e = dm := by
    intro e heL hodd
    have ht := honly _ hodd
    have ht' : cycAdd c.hL i e = i ∨ cycAdd c.hL i e = j ∨
        cycAdd c.hL i e = k ∨ cycAdd c.hL i e = m := by
      rcases ht with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    exact four_offset_of_odd c.hL i j k m d1 dk dm e hjadd hkadd hmadd
      (finDist_lt c.hL i j) hdkL hdmL heL ht'
  have hev1 : ∀ e, 0 < e → e < d1 → c.x (cycAdd c.hL i e) % 2 = 0 := by
    intro e he0 hed
    rcases Nat.mod_two_eq_zero_or_one (c.x (cycAdd c.hL i e)) with h | h
    · exact h
    · have hoff := hslots e (by omega) h
      rcases hoff with h0 | h1 | h2 | h3
      · omega
      · omega
      · omega
      · omega
  have hmul1 := cyc_run_formula c i d1 hd1 hi hev1
  rw [hjadd] at hmul1
  have hev2 : ∀ e, 0 < e → e < d2 → c.x (cycAdd c.hL j e) % 2 = 0 := by
    intro e he0 hed
    have hidx : cycAdd c.hL j e = cycAdd c.hL i (d1 + e) := by
      simpa [hjadd] using (cycAdd_add c.hL i d1 e).symm
    rw [hidx]
    have hlt : d1 + e < L := by omega
    rcases Nat.mod_two_eq_zero_or_one (c.x (cycAdd c.hL i (d1 + e))) with h | h
    · exact h
    · have hoff := hslots (d1 + e) hlt h
      rcases hoff with h0 | h1 | h2 | h3
      · omega
      · omega
      · omega
      · omega
  have hmul2 := cyc_run_formula c j d2 hd2pos hj hev2
  have hkfromj : cycAdd c.hL j d2 = k := by
    have hd2fin : d2 = finDist j k := by
      dsimp [d2]
      exact hd2eq.symm
    rw [hd2fin]
    exact cycAdd_finDist c.hL j k
  rw [hkfromj] at hmul2
  have hev3 : ∀ e, 0 < e → e < d3 → c.x (cycAdd c.hL k e) % 2 = 0 := by
    intro e he0 hed
    have hidx : cycAdd c.hL k e = cycAdd c.hL i (dk + e) := by
      simpa [hkadd] using (cycAdd_add c.hL i dk e).symm
    rw [hidx]
    have hlt : dk + e < L := by omega
    rcases Nat.mod_two_eq_zero_or_one (c.x (cycAdd c.hL i (dk + e))) with h | h
    · exact h
    · have hoff := hslots (dk + e) hlt h
      rcases hoff with h0 | h1 | h2 | h3
      · omega
      · omega
      · omega
      · omega
  have hmul3 := cyc_run_formula c k d3 hd3pos hk hev3
  have hmfromk : cycAdd c.hL k d3 = m := by
    have hd3fin : d3 = finDist k m := by
      dsimp [d3]
      exact hd3eq.symm
    rw [hd3fin]
    exact cycAdd_finDist c.hL k m
  rw [hmfromk] at hmul3
  have hev4 : ∀ e, 0 < e → e < d4 → c.x (cycAdd c.hL m e) % 2 = 0 := by
    intro e he0 hed
    have hidx : cycAdd c.hL m e = cycAdd c.hL i (dm + e) := by
      simpa [hmadd] using (cycAdd_add c.hL i dm e).symm
    rw [hidx]
    have hlt : dm + e < L := by omega
    rcases Nat.mod_two_eq_zero_or_one (c.x (cycAdd c.hL i (dm + e))) with h | h
    · exact h
    · have hoff := hslots (dm + e) hlt h
      rcases hoff with h0 | h1 | h2 | h3
      · omega
      · omega
      · omega
      · omega
  have hmul4 := cyc_run_formula c m d4 hd4 hm hev4
  have hback : cycAdd c.hL m d4 = i := by
    have hrev : finDist i m + finDist m i = L := finDist_add_rev c.hL i m him
    have hd4eq : d4 = finDist m i := by
      dsimp [d4, dm]
      omega
    rw [hd4eq]
    exact cycAdd_finDist c.hL m i
  rw [hback] at hmul4
  let b : Nat → Nat := fun n =>
    if n = 0 then c.x i else if n = 1 then c.x j else if n = 2 then c.x k else
      if n = 3 then c.x m else c.x i
  let tfun : Nat → Nat := fun n =>
    if n = 0 then d1 - 1 else if n = 1 then d2 - 1 else if n = 2 then d3 - 1 else d4 - 1
  have ht0 : tfun 0 + 1 = d1 := by simp [tfun]; omega
  have ht1 : tfun 1 + 1 = d2 := by simp [tfun]; omega
  have ht2 : tfun 2 + 1 = d3 := by simp [tfun]; omega
  have ht3 : tfun 3 + 1 = d4 := by simp [tfun]; omega
  have hrel : ∀ r, r < 4 → b (r + 1) * 2 ^ (tfun r + 1) = 3 * b r + 1 := by
    intro r hr
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr' with rfl | rfl | rfl | rfl
    · simp [b, ht0, hmul1]
    · simp [b, ht1, hmul2]
    · simp [b, ht2, hmul3]
    · simp [b, ht3, hmul4]
  have hclose : b 4 = b 0 := by simp [b]
  have hb : 0 < b 0 := by simpa [b] using hpos i
  have hform := odd_run_formula 4 (by decide) b tfun hrel hclose hb
  have hSsum : 4 + sumBelow 4 tfun = d1 + d2 + d3 + d4 := by
    simp [sumBelow, tfun]
    omega
  have hLsum : d1 + d2 + d3 + d4 = L := by
    dsimp [d2, d3, d4]
    omega
  have hrhs : cycleRhs 4 (fun n => tfun n + 1) = fourRhs d1 d2 d3 := by
    have hs :
        (fun n => tfun n + 1) =
          fun n => if n = 0 then d1 else if n = 1 then d2 else if n = 2 then d3 else d4 := by
      funext n
      by_cases h0 : n = 0
      · simp [h0, tfun]; omega
      · by_cases h1 : n = 1
        · simp [h0, h1, tfun]; omega
        · by_cases h2 : n = 2
          · simp [h0, h1, h2, tfun]; omega
          · simp [h0, h1, h2, tfun]; omega
    rw [hs, cycleRhs_four, fourRhs]
  rw [hSsum, hLsum, hrhs] at hform
  have hform' : c.x i * (2 ^ L - 81) = fourRhs d1 d2 d3 := by
    have hb0 : b 0 = c.x i := by simp [b]
    have h81 : (3 : Nat) ^ 4 = 81 := by decide
    rw [h81, hb0, Nat.mul_comm] at hform
    exact hform
  have hform'' : c.x i * (2 ^ (d1 + d2 + d3 + d4) - 81) = fourRhs d1 d2 d3 := by
    have hpow : 2 ^ (d1 + d2 + d3 + d4) = 2 ^ L := congrArg (fun n => 2 ^ n) hLsum
    rw [hpow]
    exact hform'
  have hsol := four_odd_run_equation d1 d2 d3 d4 (c.x i)
    (by omega) (by omega) (by omega) (by omega) (hpos i) hform''
  have hmulj : c.x j * 4 = 4 := by
    simpa [hsol.1, hsol.2.2.2.2] using hmul1
  have hxj : c.x j = 1 := by omega
  have hxi : c.x i = 1 := hsol.2.2.2.2
  exact c.pairwise i j hij (by rw [hxi, hxj])

theorem four_distance_order (A B C : Nat) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    (A < B ∧ B < C) ∨ (A < C ∧ C < B) ∨ (B < A ∧ A < C) ∨
      (B < C ∧ C < A) ∨ (C < A ∧ A < B) ∨ (C < B ∧ B < A) := by
  omega

/-- A positive shortcut cycle cannot contain exactly four odd terms. -/
theorem no_positive_cycle_with_four_odds {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (i j k m : Fin L)
    (hij : i ≠ j) (hik : i ≠ k) (him : i ≠ m) (hjk : j ≠ k) (hjm : j ≠ m) (hkm : k ≠ m)
    (hi : c.x i % 2 = 1) (hj : c.x j % 2 = 1) (hk : c.x k % 2 = 1) (hm : c.x m % 2 = 1)
    (honly : ∀ t, c.x t % 2 = 1 → t = i ∨ t = j ∨ t = k ∨ t = m) : False := by
  let A := finDist i j
  let B := finDist i k
  let C := finDist i m
  have hAB : A ≠ B := by
    intro h
    apply hjk
    have hj' : j = cycAdd c.hL i A := (cycAdd_finDist c.hL i j).symm
    have hk' : k = cycAdd c.hL i B := (cycAdd_finDist c.hL i k).symm
    rw [hj', hk', h]
  have hAC : A ≠ C := by
    intro h
    apply hjm
    have hj' : j = cycAdd c.hL i A := (cycAdd_finDist c.hL i j).symm
    have hm' : m = cycAdd c.hL i C := (cycAdd_finDist c.hL i m).symm
    rw [hj', hm', h]
  have hBC : B ≠ C := by
    intro h
    apply hkm
    have hk' : k = cycAdd c.hL i B := (cycAdd_finDist c.hL i k).symm
    have hm' : m = cycAdd c.hL i C := (cycAdd_finDist c.hL i m).symm
    rw [hk', hm', h]
  have hord := four_distance_order A B C hAB hAC hBC
  rcases hord with h | h | h | h | h | h
  · exact no_positive_cycle_with_four_odds_ordered c hpos i j k m hij hik him
      hi hj hk hm honly h.1 h.2
  · exact no_positive_cycle_with_four_odds_ordered c hpos i j m k hij him hik
      hi hj hm hk
      (by
        intro t ht
        rcases honly t ht with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h)))
      h.1 h.2
  · exact no_positive_cycle_with_four_odds_ordered c hpos i k j m hik hij him
      hi hk hj hm
      (by
        intro t ht
        rcases honly t ht with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
      h.1 h.2
  · exact no_positive_cycle_with_four_odds_ordered c hpos i k m j hik him hij
      hi hk hm hj
      (by
        intro t ht
        rcases honly t ht with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
      h.1 h.2
  · exact no_positive_cycle_with_four_odds_ordered c hpos i m j k him hij hik
      hi hm hj hk
      (by
        intro t ht
        rcases honly t ht with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h))
      h.1 h.2
  · exact no_positive_cycle_with_four_odds_ordered c hpos i m k j him hik hij
      hi hm hk hj
      (by
        intro t ht
        rcases honly t ht with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h))
      h.1 h.2

/-- At most four odd terms still leaves only the cycle `1 → 2 → 1` and its rotation.
    Exactly four odd terms is impossible, so a non-trivial positive shortcut cycle
    has at least five odd terms. Five or more odd terms stay open. -/
theorem only_trivial_positive_cycle_at_most_four_odds {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i)
    (hatmost : ∀ i j k p q : Fin L,
      c.x i % 2 = 1 → c.x j % 2 = 1 → c.x k % 2 = 1 → c.x p % 2 = 1 → c.x q % 2 = 1 →
        i = j ∨ i = k ∨ i = p ∨ i = q ∨ j = k ∨ j = p ∨ j = q ∨ k = p ∨ k = q ∨ p = q) :
    L = 2 ∧
      ((c.x ⟨0, c.hL⟩ = 1 ∧ c.x (cycNext c.hL ⟨0, c.hL⟩) = 2) ∨
        (c.x ⟨0, c.hL⟩ = 2 ∧ c.x (cycNext c.hL ⟨0, c.hL⟩) = 1)) := by
  have hatmost4 : ∀ i j k p : Fin L,
      c.x i % 2 = 1 → c.x j % 2 = 1 → c.x k % 2 = 1 → c.x p % 2 = 1 →
        i = j ∨ i = k ∨ i = p ∨ j = k ∨ j = p ∨ k = p := by
    intro i j k p hi hj hk hp
    exact Classical.byContradiction fun hdis => by
      have hij : i ≠ j := fun h => hdis (Or.inl h)
      have hik : i ≠ k := fun h => hdis (Or.inr (Or.inl h))
      have hip : i ≠ p := fun h => hdis (Or.inr (Or.inr (Or.inl h)))
      have hjk : j ≠ k := fun h => hdis (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hjp : j ≠ p := fun h => hdis (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      have hkp : k ≠ p := fun h => hdis (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      have honly : ∀ t, c.x t % 2 = 1 → t = i ∨ t = j ∨ t = k ∨ t = p := by
        intro t ht
        exact Classical.byContradiction fun hnot => by
          have hti : t ≠ i := fun h => hnot (Or.inl h)
          have htj : t ≠ j := fun h => hnot (Or.inr (Or.inl h))
          have htk : t ≠ k := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
          have htp : t ≠ p := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
          have hfive := hatmost i j k p t hi hj hk hp ht
          rcases hfive with h | h | h | h | h | h | h | h | h | h
          · exact hij h
          · exact hik h
          · exact hip h
          · exact hti h.symm
          · exact hjk h
          · exact hjp h
          · exact htj h.symm
          · exact hkp h
          · exact htk h.symm
          · exact htp h.symm
      exact no_positive_cycle_with_four_odds c hpos i j k p hij hik hip hjk hjp hkp
        hi hj hk hp honly
  exact only_trivial_positive_cycle_at_most_three_odds c hpos hatmost4
