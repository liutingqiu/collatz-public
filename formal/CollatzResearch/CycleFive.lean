import CollatzResearch.CycleFour

/-!
Positive shortcut cycles with exactly five odd terms.

The closing equation is

`(2^(p+q+r+s+u) - 243) * a = 81 + 27*2^p + 9*2^(p+q) + 3*2^(p+q+r) + 2^(p+q+r+s)`

with every run length at least 1. This file records the kernel-checked pieces
of that equation. It does not yet contain a single theorem saying that the
only positive solution is `p = q = r = s = u = 2` and `a = 1`.

`EventualDescent` is untouched. This is not a proof of the Collatz conjecture.
-/

namespace CollatzResearch

def fiveRhs (p q r s : Nat) : Nat :=
  81 + 27 * 2 ^ p + 9 * 2 ^ (p + q) + 3 * 2 ^ (p + q + r) + 2 ^ (p + q + r + s)

def fiveCoeff (q r s : Nat) : Nat :=
  27 + 9 * 2 ^ q + 3 * 2 ^ (q + r) + 2 ^ (q + r + s)

def fiveUnit (q r s u : Nat) : Nat :=
  2 ^ (q + r + s + u)

theorem no_five_of_sum_lt {S rhs a : Nat} (ha : 0 < a)
    (heq : a * (2 ^ S - 243) = rhs) (hlt : rhs + 243 < 2 ^ S) : False := by
  have hgap_le : 2 ^ S - 243 ≤ rhs := by
    have hmul : 2 ^ S - 243 ≤ a * (2 ^ S - 243) :=
      Nat.le_mul_of_pos_left (2 ^ S - 243) ha
    simpa [heq] using hmul
  have hSle : 2 ^ S ≤ rhs + 243 := (Nat.sub_le_iff_le_add).1 hgap_le
  omega

theorem no_five_between {k gap rhs a : Nat} (_ha : 0 < a) (_hk : 0 < k)
    (hlo : k * gap < rhs) (hhi : rhs < (k + 1) * gap) (heq : a * gap = rhs) : False := by
  have hsplit : a ≤ k ∨ k + 1 ≤ a := by omega
  rcases hsplit with hle | hge
  · have : a * gap ≤ k * gap := Nat.mul_le_mul_right gap hle
    have : a * gap < a * gap := Nat.lt_of_le_of_lt this (by simpa [heq] using hlo)
    omega
  · have : (k + 1) * gap ≤ a * gap := Nat.mul_le_mul_right gap hge
    have : a * gap < a * gap := Nat.lt_of_lt_of_le (by simpa [heq] using hhi) this
    omega

theorem no_five_scaled {a k M B R : Nat} (ha : 0 < a) (hk : 0 < k)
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
  exact no_five_between ha hk hgap_lo hgap_hi heq

theorem five_rhs_lin (p q r s : Nat) :
    fiveRhs p q r s = 81 + fiveCoeff q r s * 2 ^ p := by
  unfold fiveRhs fiveCoeff
  have h1 : 2 ^ (p + q) = 2 ^ q * 2 ^ p := by rw [Nat.pow_add, Nat.mul_comm]
  have h2 : 2 ^ (p + q + r) = 2 ^ (q + r) * 2 ^ p := by
    rw [show p + q + r = (q + r) + p from by omega, Nat.pow_add, Nat.mul_comm]
  have h3 : 2 ^ (p + q + r + s) = 2 ^ (q + r + s) * 2 ^ p := by
    rw [show p + q + r + s = (q + r + s) + p from by omega, Nat.pow_add, Nat.mul_comm]
  rw [h1, h2, h3]
  have hgather :
      27 * 2 ^ p + 9 * (2 ^ q * 2 ^ p) + 3 * (2 ^ (q + r) * 2 ^ p) +
          2 ^ (q + r + s) * 2 ^ p =
        (27 + 9 * 2 ^ q + 3 * 2 ^ (q + r) + 2 ^ (q + r + s)) * 2 ^ p := by
    calc
      27 * 2 ^ p + 9 * (2 ^ q * 2 ^ p) + 3 * (2 ^ (q + r) * 2 ^ p) +
            2 ^ (q + r + s) * 2 ^ p
          = 27 * 2 ^ p + (9 * 2 ^ q) * 2 ^ p + (3 * 2 ^ (q + r)) * 2 ^ p +
              2 ^ (q + r + s) * 2 ^ p := by
            rw [Nat.mul_assoc, Nat.mul_assoc]
      _ = (27 + 9 * 2 ^ q + 3 * 2 ^ (q + r) + 2 ^ (q + r + s)) * 2 ^ p := by
            repeat rw [Nat.add_mul]
  have hassoc :
      81 + 27 * 2 ^ p + 9 * (2 ^ q * 2 ^ p) + 3 * (2 ^ (q + r) * 2 ^ p) +
          2 ^ (q + r + s) * 2 ^ p =
        81 + (27 * 2 ^ p + 9 * (2 ^ q * 2 ^ p) + 3 * (2 ^ (q + r) * 2 ^ p) +
          2 ^ (q + r + s) * 2 ^ p) := by
    repeat rw [Nat.add_assoc]
  rw [hassoc, hgather]

theorem five_pow_lin (p q r s u : Nat) :
    2 ^ (p + q + r + s + u) = fiveUnit q r s u * 2 ^ p := by
  unfold fiveUnit
  rw [show p + q + r + s + u = (q + r + s + u) + p from by omega, Nat.pow_add, Nat.mul_comm]

/-- Coefficient bound for `1 ≤ q,r ≤ 6`, `1 ≤ s,u ≤ 4`, checked at `2^9`. -/
def fiveSmallOk (q r s u : Nat) : Bool :=
  let c := fiveCoeff q r s
  let n := fiveUnit q r s u
  if Nat.blt c n then
    Nat.blt 324 ((n - c) * 512)
  else
    let k := c / n
    let slack := (k + 1) * n - c
    Nat.blt 0 k && Nat.blt (81 + (k + 1) * 243) (slack * 512)

theorem five_small_table :
    ∀ i, i < 576 →
      fiveSmallOk (i / 96 + 1) ((i / 16) % 6 + 1) ((i / 4) % 4 + 1) (i % 4 + 1) = true := by
  native_decide

theorem five_small_index (q r s u : Nat)
    (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) (hu1 : 1 ≤ u)
    (hq6 : q ≤ 6) (hr6 : r ≤ 6) (hs4 : s ≤ 4) (hu4 : u ≤ 4) :
    let i := (((q - 1) * 6 + (r - 1)) * 4 + (s - 1)) * 4 + (u - 1)
    i < 576 ∧ i / 96 + 1 = q ∧ (i / 16) % 6 + 1 = r ∧ (i / 4) % 4 + 1 = s ∧
      i % 4 + 1 = u := by
  intro i
  have ha : q - 1 < 6 := by omega
  have hb : r - 1 < 6 := by omega
  have hc : s - 1 < 4 := by omega
  have hd : u - 1 < 4 := by omega
  have hi : i = 96 * (q - 1) + (16 * (r - 1) + (4 * (s - 1) + (u - 1))) := by
    dsimp [i]
    omega
  have hrest : 16 * (r - 1) + (4 * (s - 1) + (u - 1)) < 96 := by omega
  have hdiv : i / 96 = q - 1 := by
    rw [hi, Nat.mul_add_div (by decide : 0 < 96)]
    have : (16 * (r - 1) + (4 * (s - 1) + (u - 1))) / 96 = 0 := Nat.div_eq_of_lt hrest
    omega
  have hq : i / 96 + 1 = q := by omega
  have hrest2 : 4 * (s - 1) + (u - 1) < 16 := by omega
  have hi16 : i = 16 * (6 * (q - 1) + (r - 1)) + (4 * (s - 1) + (u - 1)) := by
    dsimp [i]
    omega
  have hdiv16 : i / 16 = 6 * (q - 1) + (r - 1) := by
    rw [hi16, Nat.mul_add_div (by decide : 0 < 16)]
    have : (4 * (s - 1) + (u - 1)) / 16 = 0 := Nat.div_eq_of_lt hrest2
    omega
  have hmodr : (6 * (q - 1) + (r - 1)) % 6 = r - 1 := by
    have : ((r - 1) + 6 * (q - 1)) % 6 = (r - 1) % 6 := by rw [Nat.add_mul_mod_self_left]
    have : (r - 1) % 6 = r - 1 := Nat.mod_eq_of_lt hb
    omega
  have hr : (i / 16) % 6 + 1 = r := by rw [hdiv16, hmodr]; omega
  have hi4 : i = 4 * (24 * (q - 1) + 4 * (r - 1) + (s - 1)) + (u - 1) := by
    dsimp [i]
    omega
  have hdiv4 : i / 4 = 24 * (q - 1) + 4 * (r - 1) + (s - 1) := by
    rw [hi4, Nat.mul_add_div (by decide : 0 < 4)]
    have : (u - 1) / 4 = 0 := Nat.div_eq_of_lt hd
    omega
  have hmods : (24 * (q - 1) + 4 * (r - 1) + (s - 1)) % 4 = s - 1 := by
    have : ((s - 1) + 4 * (6 * (q - 1) + (r - 1))) % 4 = (s - 1) % 4 := by
      rw [Nat.add_mul_mod_self_left]
    have : (s - 1) % 4 = s - 1 := Nat.mod_eq_of_lt hc
    omega
  have hs : (i / 4) % 4 + 1 = s := by rw [hdiv4, hmods]; omega
  have hu : i % 4 = u - 1 := by
    rw [hi4, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hd
  have hu' : i % 4 + 1 = u := by omega
  have hlt : i < 576 := by omega
  exact ⟨hlt, hq, hr, hs, hu'⟩

theorem five_pow_ge9 (p : Nat) (hp : 9 ≤ p) : 512 ≤ 2 ^ p := by
  have : (2 : Nat) ^ 9 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  simpa using this

theorem five_small_shape (p q r s u a : Nat)
    (hp : 9 ≤ p) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) (hu1 : 1 ≤ u)
    (hq6 : q ≤ 6) (hr6 : r ≤ 6) (hs4 : s ≤ 4) (hu4 : u ≤ 4) (ha : 0 < a)
    (heq : a * (2 ^ (p + q + r + s + u) - 243) = fiveRhs p q r s) : False := by
  have hidx := five_small_index q r s u hq1 hr1 hs1 hu1 hq6 hr6 hs4 hu4
  have hok := five_small_table _ hidx.1
  rw [hidx.2.1, hidx.2.2.1, hidx.2.2.2.1, hidx.2.2.2.2] at hok
  rw [five_pow_lin p q r s u, five_rhs_lin p q r s] at heq
  let c := fiveCoeff q r s
  let n := fiveUnit q r s u
  dsimp only [fiveSmallOk] at hok
  have hn0 : 0 < n := by
    dsimp [n, fiveUnit]
    exact Nat.two_pow_pos _
  have h512 := five_pow_ge9 p hp
  by_cases hlt : c < n
  · have hblt : Nat.blt c n = true := by simpa [Nat.blt_eq] using hlt
    rw [hblt] at hok
    have h324 : 324 < (n - c) * 512 := by simpa [Nat.blt_eq] using hok
    have hlift : (n - c) * 512 ≤ (n - c) * 2 ^ p := Nat.mul_le_mul_left _ h512
    have hmul : 324 < (n - c) * 2 ^ p := Nat.lt_of_lt_of_le h324 hlift
    have hrhs : fiveRhs p q r s + 243 = 324 + c * 2 ^ p := by
      rw [five_rhs_lin]
      dsimp [c]
      omega
    have hpow : 2 ^ (p + q + r + s + u) = n * 2 ^ p := five_pow_lin p q r s u
    have hstep : 324 + c * 2 ^ p < (n - c) * 2 ^ p + c * 2 ^ p :=
      Nat.add_lt_add_right hmul _
    have hjoin : (n - c) * 2 ^ p + c * 2 ^ p = n * 2 ^ p := by
      have hc : c ≤ n := Nat.le_of_lt hlt
      calc
        (n - c) * 2 ^ p + c * 2 ^ p = (n - c + c) * 2 ^ p := by rw [← Nat.add_mul]
        _ = n * 2 ^ p := by rw [Nat.sub_add_cancel hc]
    have hltS : fiveRhs p q r s + 243 < 2 ^ (p + q + r + s + u) := by
      rw [hrhs, hpow, ← hjoin]
      exact hstep
    rw [← five_pow_lin p q r s u, ← five_rhs_lin p q r s] at heq
    exact no_five_of_sum_lt ha heq hltS
  · have hblt : Nat.blt c n = false := by
      cases hbit : Nat.blt c n with
      | false => rfl
      | true =>
        have : c < n := by simpa [Nat.blt_eq] using hbit
        exact (hlt this).elim
    rw [hblt] at hok
    let k := c / n
    have hkpos : 0 < k := by
      have hand : Nat.blt 0 k = true ∧
          Nat.blt (81 + (k + 1) * 243) (((k + 1) * n - c) * 512) = true := by
        simpa [Bool.and_eq_true] using hok
      simpa [Nat.blt_eq] using hand.1
    have hslack : 81 + (k + 1) * 243 < ((k + 1) * n - c) * 512 := by
      have hand : Nat.blt 0 k = true ∧
          Nat.blt (81 + (k + 1) * 243) (((k + 1) * n - c) * 512) = true := by
        simpa [Bool.and_eq_true] using hok
      simpa [Nat.blt_eq] using hand.2
    have hmod : c % n < n := Nat.mod_lt c hn0
    have hle : k * n ≤ c := by
      simpa [k] using Nat.div_mul_le_self c n
    have h243 : 243 ≤ n * 2 ^ p := by
      have hexp : 4 ≤ q + r + s + u := by omega
      have hn16 : 16 ≤ n := by
        have : (2 : Nat) ^ 4 ≤ 2 ^ (q + r + s + u) := Nat.pow_le_pow_right (by decide) hexp
        simpa [n, fiveUnit] using this
      have : 16 * 512 ≤ n * 2 ^ p := Nat.mul_le_mul hn16 h512
      omega
    have hlo : k * (n * 2 ^ p) < 81 + c * 2 ^ p + k * 243 := by
      have hmul : k * (n * 2 ^ p) ≤ c * 2 ^ p := by
        have : k * (n * 2 ^ p) = k * n * 2 ^ p := by rw [← Nat.mul_assoc]
        rw [this]
        exact Nat.mul_le_mul_right _ hle
      omega
    have hlift : ((k + 1) * n - c) * 512 ≤ ((k + 1) * n - c) * 2 ^ p :=
      Nat.mul_le_mul_left _ h512
    have hconst : 81 + (k + 1) * 243 < ((k + 1) * n - c) * 2 ^ p :=
      Nat.lt_of_lt_of_le hslack hlift
    have hsub : c ≤ (k + 1) * n := by
      have hself : c = n * (c / n) + c % n := (Nat.div_add_mod c n).symm
      have hrest : c % n ≤ n := Nat.le_of_lt hmod
      have : n * (c / n) + c % n ≤ n * (c / n) + n := Nat.add_le_add_left hrest _
      have : n * (c / n) + n = n * (c / n + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have : n * (c / n + 1) = (c / n + 1) * n := by rw [Nat.mul_comm]
      omega
    have hhi : 81 + c * 2 ^ p + (k + 1) * 243 < (k + 1) * (n * 2 ^ p) := by
      have hstep : 81 + (k + 1) * 243 + c * 2 ^ p <
          ((k + 1) * n - c) * 2 ^ p + c * 2 ^ p := Nat.add_lt_add_right hconst _
      have hjoin : ((k + 1) * n - c) * 2 ^ p + c * 2 ^ p = (k + 1) * n * 2 ^ p := by
        calc
          ((k + 1) * n - c) * 2 ^ p + c * 2 ^ p
              = ((k + 1) * n - c + c) * 2 ^ p := by rw [← Nat.add_mul]
          _ = (k + 1) * n * 2 ^ p := by rw [Nat.sub_add_cancel hsub]
      have hassoc : (k + 1) * (n * 2 ^ p) = (k + 1) * n * 2 ^ p := by rw [Nat.mul_assoc]
      have horder : 81 + c * 2 ^ p + (k + 1) * 243 =
          81 + (k + 1) * 243 + c * 2 ^ p := by omega
      rw [horder, hassoc, ← hjoin]
      exact hstep
    exact no_five_scaled ha hkpos h243 hlo hhi heq

theorem five_q7_111 (p q a : Nat) (hp : 1 ≤ p) (hq : 7 ≤ q) (ha : 0 < a)
    (heq : a * (2 ^ (p + q + 1 + 1 + 1) - 243) = fiveRhs p q 1 1) : False := by
  have hSexp : p + q + 1 + 1 + 1 = (p + q) + 3 := by omega
  have hS : 2 ^ (p + q + 1 + 1 + 1) = 8 * 2 ^ (p + q) := by
    rw [hSexp, Nat.pow_add, Nat.mul_comm]
  have h1 : 2 ^ (p + q + 1) = 2 * 2 ^ (p + q) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : 2 ^ (p + q + 1 + 1) = 4 * 2 ^ (p + q) := by
    rw [show p + q + 1 + 1 = (p + q) + 2 from by omega, Nat.pow_add, Nat.mul_comm]
  have hrhs : fiveRhs p q 1 1 = 81 + 27 * 2 ^ p + 19 * 2 ^ (p + q) := by
    unfold fiveRhs
    rw [h1, h2]
    omega
  rw [hS, hrhs] at heq
  have h128 : 128 ≤ 2 ^ q := by
    have : (2 : Nat) ^ 7 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    simpa using this
  have h2p : 2 ≤ 2 ^ p := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    simpa using this
  have hB : 243 ≤ 8 * 2 ^ (p + q) := by
    have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
    rw [hsplit]
    have : 128 * 2 ≤ 2 ^ p * 2 ^ q := by
      have : 2 * 128 ≤ 2 ^ p * 128 := Nat.mul_le_mul_right 128 h2p
      have : 2 ^ p * 128 ≤ 2 ^ p * 2 ^ q := Nat.mul_le_mul_left _ h128
      omega
    have : 243 ≤ 8 * (2 * 128) := by decide
    omega
  have hlo : 2 * (8 * 2 ^ (p + q)) <
      81 + 27 * 2 ^ p + 19 * 2 ^ (p + q) + 2 * 243 := by
    have : 16 * 2 ^ (p + q) ≤ 19 * 2 ^ (p + q) := Nat.mul_le_mul_right _ (by decide)
    omega
  have h613 : 810 < 613 * 2 ^ p := by
    have : 613 * 2 ≤ 613 * 2 ^ p := Nat.mul_le_mul_left 613 h2p
    omega
  have h5 : 5 * 2 ^ (p + q) = 5 * 2 ^ p * 2 ^ q := by
    rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ p)]
  have hhi0 : 810 + 27 * 2 ^ p < 5 * 2 ^ (p + q) := by
    have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
    have hge : 613 * 2 ^ p ≤ 5 * (2 ^ p * 2 ^ q) - 27 * 2 ^ p := by
      have hmul : 613 * 2 ^ p ≤ 5 * 2 ^ p * 128 := by
        have : 613 ≤ 5 * 128 := by decide
        have : 613 * 2 ^ p ≤ (5 * 128) * 2 ^ p := Nat.mul_le_mul_right _ this
        omega
      have : 5 * 2 ^ p * 128 ≤ 5 * 2 ^ p * 2 ^ q := Nat.mul_le_mul_left _ h128
      omega
    omega
  have hhi : 81 + 27 * 2 ^ p + 19 * 2 ^ (p + q) + 3 * 243 < 3 * (8 * 2 ^ (p + q)) := by
    have : 81 + 27 * 2 ^ p + 19 * 2 ^ (p + q) + 729 < 24 * 2 ^ (p + q) := by
      have : 810 + 27 * 2 ^ p + 19 * 2 ^ (p + q) < 5 * 2 ^ (p + q) + 19 * 2 ^ (p + q) :=
        Nat.add_lt_add_right hhi0 _
      have : 5 * 2 ^ (p + q) + 19 * 2 ^ (p + q) = 24 * 2 ^ (p + q) := by omega
      omega
    omega
  exact no_five_scaled ha (by decide) hB hlo hhi heq

theorem five_q7_rge2 (p q r a : Nat) (hp : 1 ≤ p) (hq : 7 ≤ q) (hr : 2 ≤ r) (ha : 0 < a)
    (heq : a * (2 ^ (p + q + r + 2) - 243) = fiveRhs p q r 1) : False := by
  have hpow : 2 ^ (p + q + r) = 2 ^ (p + q) * 2 ^ r := by rw [Nat.pow_add]
  have hlast : 2 ^ (p + q + r + 1) = 2 * (2 ^ (p + q) * 2 ^ r) := by
    rw [Nat.pow_succ, hpow, Nat.mul_comm]
  have hS : 2 ^ (p + q + r + 2) = 4 * (2 ^ (p + q) * 2 ^ r) := by
    rw [Nat.pow_succ, hlast]
    omega
  have hrhs : fiveRhs p q r 1 =
      81 + 27 * 2 ^ p + 9 * 2 ^ (p + q) + 5 * (2 ^ (p + q) * 2 ^ r) := by
    unfold fiveRhs
    rw [hpow, hlast]
    have h5 : 3 * (2 ^ (p + q) * 2 ^ r) + 2 * (2 ^ (p + q) * 2 ^ r) =
        5 * (2 ^ (p + q) * 2 ^ r) := by omega
    omega
  have hS' : 2 ^ (p + q + r + 1 + 1) = 2 ^ (p + q + r + 2) := by omega
  rw [hS', hS, hrhs] at heq
  have h4r : 4 ≤ 2 ^ r := by
    have : (2 : Nat) ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    simpa using this
  have h128 : 128 ≤ 2 ^ q := by
    have : (2 : Nat) ^ 7 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    simpa using this
  have h2p : 2 ≤ 2 ^ p := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    simpa using this
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  have hB : 243 ≤ 4 * (2 ^ (p + q) * 2 ^ r) := by
    have : 4 * (2 * 128 * 4) ≤ 4 * ((2 ^ p * 2 ^ q) * 2 ^ r) := by
      have : 2 * 128 ≤ 2 ^ p * 2 ^ q := by
        have : 2 * 128 ≤ 2 ^ p * 128 := Nat.mul_le_mul_right 128 h2p
        have : 2 ^ p * 128 ≤ 2 ^ p * 2 ^ q := Nat.mul_le_mul_left _ h128
        omega
      have : 4 ≤ 2 ^ r := h4r
      have : (2 * 128) * 4 ≤ (2 ^ p * 2 ^ q) * 2 ^ r := Nat.mul_le_mul (by omega) h4r
      omega
    have : 243 ≤ 4 * (2 * 128 * 4) := by decide
    rw [hsplit]
    omega
  have hlo : 1 * (4 * (2 ^ (p + q) * 2 ^ r)) <
      81 + 27 * 2 ^ p + 9 * 2 ^ (p + q) + 5 * (2 ^ (p + q) * 2 ^ r) + 243 := by
    have : 4 * (2 ^ (p + q) * 2 ^ r) ≤ 5 * (2 ^ (p + q) * 2 ^ r) :=
      Nat.mul_le_mul_right _ (by decide)
    omega
  have h357 : 567 < 357 * 2 ^ p := by
    have : 357 * 2 ≤ 357 * 2 ^ p := Nat.mul_le_mul_left 357 h2p
    omega
  have hhi0 : 567 + 27 * 2 ^ p < 3 * 2 ^ (p + q) := by
    have hlt : 567 + 27 * 2 ^ p < 384 * 2 ^ p := by omega
    have h384 : 384 * 2 ^ p ≤ 3 * 2 ^ (p + q) := by
      rw [hsplit]
      have hnum : 384 ≤ 3 * 128 := by decide
      have h1 : 384 * 2 ^ p ≤ (3 * 128) * 2 ^ p := Nat.mul_le_mul_right _ hnum
      have h2 : (3 * 128) * 2 ^ p ≤ (3 * 2 ^ q) * 2 ^ p :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h128)
      have h3 : (3 * 2 ^ q) * 2 ^ p = 3 * (2 ^ p * 2 ^ q) := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q) (2 ^ p), ← Nat.mul_assoc]
      omega
    exact Nat.lt_of_lt_of_le hlt h384
  have hgrow : 3 * 2 ^ (p + q) ≤ (3 * 2 ^ r - 9) * 2 ^ (p + q) := by
    have h3 : 3 ≤ 3 * 2 ^ r - 9 := by
      have : 3 * 4 ≤ 3 * 2 ^ r := Nat.mul_le_mul_left 3 h4r
      omega
    exact Nat.mul_le_mul_right _ h3
  have hhi0' : 567 + 27 * 2 ^ p < (3 * 2 ^ r - 9) * 2 ^ (p + q) :=
    Nat.lt_of_lt_of_le hhi0 hgrow
  have hhi : 81 + 27 * 2 ^ p + 9 * 2 ^ (p + q) + 5 * (2 ^ (p + q) * 2 ^ r) + 486 <
      2 * (4 * (2 ^ (p + q) * 2 ^ r)) := by
    have hstep : 567 + 27 * 2 ^ p + 9 * 2 ^ (p + q) + 5 * (2 ^ (p + q) * 2 ^ r) <
        (3 * 2 ^ r - 9) * 2 ^ (p + q) + 9 * 2 ^ (p + q) + 5 * (2 ^ (p + q) * 2 ^ r) :=
      Nat.add_lt_add_right (Nat.add_lt_add_right hhi0' _) _
    have hjoin : (3 * 2 ^ r - 9) * 2 ^ (p + q) + 9 * 2 ^ (p + q) +
        5 * (2 ^ (p + q) * 2 ^ r) = 8 * (2 ^ (p + q) * 2 ^ r) := by
      have h5 : 5 * (2 ^ (p + q) * 2 ^ r) = (5 * 2 ^ r) * 2 ^ (p + q) := by
        calc
          5 * (2 ^ (p + q) * 2 ^ r) = 5 * (2 ^ r * 2 ^ (p + q)) := by
            rw [Nat.mul_comm (2 ^ (p + q)) (2 ^ r)]
          _ = (5 * 2 ^ r) * 2 ^ (p + q) := by rw [← Nat.mul_assoc]
      have hsum : (3 * 2 ^ r - 9) * 2 ^ (p + q) + 9 * 2 ^ (p + q) =
          (3 * 2 ^ r) * 2 ^ (p + q) := by
        have : (3 * 2 ^ r - 9) * 2 ^ (p + q) + 9 * 2 ^ (p + q) =
            (3 * 2 ^ r - 9 + 9) * 2 ^ (p + q) := by rw [← Nat.add_mul]
        have h9 : 9 ≤ 3 * 2 ^ r := by
          have : 3 * 4 ≤ 3 * 2 ^ r := Nat.mul_le_mul_left 3 h4r
          omega
        rw [this, Nat.sub_add_cancel h9]
      calc
        (3 * 2 ^ r - 9) * 2 ^ (p + q) + 9 * 2 ^ (p + q) + 5 * (2 ^ (p + q) * 2 ^ r)
            = (3 * 2 ^ r) * 2 ^ (p + q) + (5 * 2 ^ r) * 2 ^ (p + q) := by rw [hsum, h5]
        _ = (3 * 2 ^ r + 5 * 2 ^ r) * 2 ^ (p + q) := by rw [← Nat.add_mul]
        _ = (8 * 2 ^ r) * 2 ^ (p + q) := by
            have : 3 * 2 ^ r + 5 * 2 ^ r = 8 * 2 ^ r := by omega
            rw [this]
        _ = 8 * (2 ^ (p + q) * 2 ^ r) := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ r) (2 ^ (p + q)), ← Nat.mul_assoc]
    have h8 : 2 * (4 * (2 ^ (p + q) * 2 ^ r)) = 8 * (2 ^ (p + q) * 2 ^ r) := by omega
    have hord : 81 + 27 * 2 ^ p + 9 * 2 ^ (p + q) + 5 * (2 ^ (p + q) * 2 ^ r) + 486 =
        567 + 27 * 2 ^ p + 9 * 2 ^ (p + q) + 5 * (2 ^ (p + q) * 2 ^ r) := by omega
    rw [hord, h8, ← hjoin]
    exact hstep
  exact no_five_scaled ha (by decide) hB hlo hhi heq

/-- Both of the last two runs have length at least 2, and `q ≥ 7`. -/
theorem five_sum_q7_su2 (p q r s u a : Nat)
    (hp : 1 ≤ p) (hq : 7 ≤ q) (hr : 1 ≤ r) (hs : 2 ≤ s) (hu : 2 ≤ u) (ha : 0 < a)
    (heq : a * (2 ^ (p + q + r + s + u) - 243) = fiveRhs p q r s) : False := by
  have h4s : 4 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have h2r : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have h128 : 128 ≤ 2 ^ q := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have h2p : 2 ≤ 2 ^ p := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hsplit : 2 ^ (p + q) = 2 ^ p * 2 ^ q := by rw [Nat.pow_add]
  have h324 : 324 + 27 * 2 ^ p < 9 * 2 ^ (p + q) := by
    rw [hsplit]
    have h1125 : 324 < 1125 * 2 ^ p := by
      have : 1125 * 2 ≤ 1125 * 2 ^ p := Nat.mul_le_mul_left 1125 h2p
      omega
    have hge : 1125 * 2 ^ p ≤ 9 * (2 ^ p * 2 ^ q) := by
      have : 1125 ≤ 9 * 128 := by decide
      have : 1125 * 2 ^ p ≤ (9 * 128) * 2 ^ p := Nat.mul_le_mul_right _ this
      have : (9 * 128) * 2 ^ p ≤ (9 * 2 ^ q) * 2 ^ p :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 h128)
      have : (9 * 2 ^ q) * 2 ^ p = 9 * (2 ^ p * 2 ^ q) := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q) (2 ^ p), ← Nat.mul_assoc]
      omega
    exact Nat.lt_of_lt_of_le (by omega) hge
  have h9 : 324 + 27 * 2 ^ p + 9 * 2 ^ (p + q) < 18 * 2 ^ (p + q) := by
    have := Nat.add_lt_add_right h324 (9 * 2 ^ (p + q))
    have : 9 * 2 ^ (p + q) + 9 * 2 ^ (p + q) = 18 * 2 ^ (p + q) := by omega
    omega
  have hpr : 2 ^ (p + q + r) = 2 ^ (p + q) * 2 ^ r := by rw [Nat.pow_add]
  have h18 : 18 * 2 ^ (p + q) ≤ 9 * 2 ^ (p + q + r) := by
    rw [hpr]
    have : 18 ≤ 9 * 2 := by decide
    have : 18 * 2 ^ (p + q) ≤ (9 * 2) * 2 ^ (p + q) := Nat.mul_le_mul_right _ this
    have : (9 * 2) * 2 ^ (p + q) ≤ (9 * 2 ^ r) * 2 ^ (p + q) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 h2r)
    have : (9 * 2 ^ r) * 2 ^ (p + q) = 9 * (2 ^ (p + q) * 2 ^ r) := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ r), ← Nat.mul_assoc]
    omega
  have hprefix : 324 + 27 * 2 ^ p + 9 * 2 ^ (p + q) < 9 * 2 ^ (p + q + r) :=
    Nat.lt_of_lt_of_le h9 h18
  have h3 : 324 + 27 * 2 ^ p + 9 * 2 ^ (p + q) + 3 * 2 ^ (p + q + r) <
      12 * 2 ^ (p + q + r) := by
    have := Nat.add_lt_add_right hprefix (3 * 2 ^ (p + q + r))
    have : 9 * 2 ^ (p + q + r) + 3 * 2 ^ (p + q + r) = 12 * 2 ^ (p + q + r) := by omega
    omega
  have hW : 2 ^ (p + q + r + s) = 2 ^ (p + q + r) * 2 ^ s := by rw [Nat.pow_add]
  have h12 : 12 * 2 ^ (p + q + r) ≤ 3 * 2 ^ (p + q + r + s) := by
    rw [hW]
    have : 12 ≤ 3 * 4 := by decide
    have : 12 * 2 ^ (p + q + r) ≤ (3 * 4) * 2 ^ (p + q + r) := Nat.mul_le_mul_right _ this
    have : (3 * 4) * 2 ^ (p + q + r) ≤ (3 * 2 ^ s) * 2 ^ (p + q + r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h4s)
    have : (3 * 2 ^ s) * 2 ^ (p + q + r) = 3 * (2 ^ (p + q + r) * 2 ^ s) := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s), ← Nat.mul_assoc]
    omega
  have hpre : 324 + 27 * 2 ^ p + 9 * 2 ^ (p + q) + 3 * 2 ^ (p + q + r) <
      3 * 2 ^ (p + q + r + s) := Nat.lt_of_lt_of_le h3 h12
  have hadd : 324 + 27 * 2 ^ p + 9 * 2 ^ (p + q) + 3 * 2 ^ (p + q + r) +
      2 ^ (p + q + r + s) < 4 * 2 ^ (p + q + r + s) := by
    have := Nat.add_lt_add_right hpre (2 ^ (p + q + r + s))
    have : 3 * 2 ^ (p + q + r + s) + 2 ^ (p + q + r + s) = 4 * 2 ^ (p + q + r + s) := by omega
    omega
  have h4 : 4 * 2 ^ (p + q + r + s) ≤ 2 ^ (p + q + r + s + u) := by
    have hpow : 2 ^ (p + q + r + s + u) = 2 ^ (p + q + r + s) * 2 ^ u := by rw [Nat.pow_add]
    rw [hpow]
    have h4u : 4 ≤ 2 ^ u := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hu
    have hmul : 2 ^ (p + q + r + s) * 4 ≤ 2 ^ (p + q + r + s) * 2 ^ u :=
      Nat.mul_le_mul_left _ h4u
    have hcomm : 4 * 2 ^ (p + q + r + s) = 2 ^ (p + q + r + s) * 4 := by rw [Nat.mul_comm]
    rw [hcomm]
    exact hmul
  have hrhs : fiveRhs p q r s + 243 =
      324 + 27 * 2 ^ p + 9 * 2 ^ (p + q) + 3 * 2 ^ (p + q + r) + 2 ^ (p + q + r + s) := by
    unfold fiveRhs
    omega
  have hlt : fiveRhs p q r s + 243 < 2 ^ (p + q + r + s + u) := by
    rw [hrhs]
    exact Nat.lt_of_lt_of_le hadd h4
  exact no_five_of_sum_lt ha heq hlt

def fiveOk (p q r s u : Nat) : Bool :=
  if p == 0 || q == 0 || r == 0 || s == 0 || u == 0 ||
      2 ^ (p + q + r + s + u) - 243 == 0 then
    true
  else if fiveRhs p q r s % (2 ^ (p + q + r + s + u) - 243) == 0 &&
      !Nat.blt (fiveRhs p q r s) (2 ^ (p + q + r + s + u) - 243) then
    p == 2 && q == 2 && r == 2 && s == 2 && u == 2 &&
      fiveRhs p q r s / (2 ^ (p + q + r + s + u) - 243) == 1
  else
    true

theorem five_box :
    ∀ i, i < 59049 →
      fiveOk (i / 6561) (i / 729 % 9) (i / 81 % 9) (i / 9 % 9) (i % 9) = true := by
  native_decide

theorem five_digits (p q r s u : Nat)
    (hp : p ≤ 8) (hq : q ≤ 8) (hr : r ≤ 8) (hs : s ≤ 8) (hu : u ≤ 8) :
    let i := (((p * 9 + q) * 9 + r) * 9 + s) * 9 + u
    i < 59049 ∧ i / 6561 = p ∧ i / 729 % 9 = q ∧ i / 81 % 9 = r ∧
      i / 9 % 9 = s ∧ i % 9 = u := by
  intro i
  have hi : i < 59049 := by
    dsimp [i]
    omega
  have hrest : q * 729 + (r * 81 + (s * 9 + u)) < 6561 := by omega
  have hid : i = 6561 * p + (q * 729 + (r * 81 + (s * 9 + u))) := by
    dsimp [i]
    omega
  have hdivp : i / 6561 = p := by
    rw [hid, Nat.mul_add_div (by decide : 0 < 6561)]
    have : (q * 729 + (r * 81 + (s * 9 + u))) / 6561 = 0 := Nat.div_eq_of_lt hrest
    omega
  have hqrest : r * 81 + (s * 9 + u) < 729 := by omega
  have hid729 : i = 729 * (9 * p + q) + (r * 81 + (s * 9 + u)) := by
    dsimp [i]
    omega
  have hdiv729 : i / 729 = 9 * p + q := by
    rw [hid729, Nat.mul_add_div (by decide : 0 < 729)]
    have : (r * 81 + (s * 9 + u)) / 729 = 0 := Nat.div_eq_of_lt hqrest
    omega
  have hmodq : (9 * p + q) % 9 = q := by
    have : (q + 9 * p) % 9 = q % 9 := by rw [Nat.add_mul_mod_self_left]
    have hq9 : q % 9 = q := Nat.mod_eq_of_lt (by omega)
    omega
  have hrrest : s * 9 + u < 81 := by omega
  have hid81 : i = 81 * (81 * p + 9 * q + r) + (s * 9 + u) := by
    dsimp [i]
    omega
  have hdiv81 : i / 81 = 81 * p + 9 * q + r := by
    rw [hid81, Nat.mul_add_div (by decide : 0 < 81)]
    have : (s * 9 + u) / 81 = 0 := Nat.div_eq_of_lt hrrest
    omega
  have hmodr : (81 * p + 9 * q + r) % 9 = r := by
    have : (r + 9 * (9 * p + q)) % 9 = r % 9 := by rw [Nat.add_mul_mod_self_left]
    have hr9 : r % 9 = r := Nat.mod_eq_of_lt (by omega)
    omega
  have hurest : u < 9 := by omega
  have hid9 : i = 9 * (729 * p + 81 * q + 9 * r + s) + u := by
    dsimp [i]
    omega
  have hdiv9 : i / 9 = 729 * p + 81 * q + 9 * r + s := by
    rw [hid9, Nat.mul_add_div (by decide : 0 < 9)]
    have : u / 9 = 0 := Nat.div_eq_of_lt hurest
    omega
  have hmods : (729 * p + 81 * q + 9 * r + s) % 9 = s := by
    have : (s + 9 * (81 * p + 9 * q + r)) % 9 = s % 9 := by rw [Nat.add_mul_mod_self_left]
    have hs9 : s % 9 = s := Nat.mod_eq_of_lt (by omega)
    omega
  have hmodu : i % 9 = u := by
    rw [hid9, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hurest
  exact ⟨hi, hdivp, by rw [hdiv729, hmodq], by rw [hdiv81, hmodr], by rw [hdiv9, hmods], hmodu⟩

theorem five_box_only (p q r s u a : Nat)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : 1 ≤ u)
    (hp8 : p ≤ 8) (hq8 : q ≤ 8) (hr8 : r ≤ 8) (hs8 : s ≤ 8) (hu8 : u ≤ 8)
    (ha : 0 < a)
    (heq : a * (2 ^ (p + q + r + s + u) - 243) = fiveRhs p q r s) :
    p = 2 ∧ q = 2 ∧ r = 2 ∧ s = 2 ∧ u = 2 ∧ a = 1 := by
  have hdig := five_digits p q r s u hp8 hq8 hr8 hs8 hu8
  have hok := five_box _ hdig.1
  rw [hdig.2.1, hdig.2.2.1, hdig.2.2.2.1, hdig.2.2.2.2.1, hdig.2.2.2.2.2] at hok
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
  have hu0 : (u == 0) = false := by
    have : u ≠ 0 := by omega
    simpa [beq_eq_false_iff_ne] using this
  unfold fiveOk at hok
  simp [hp0, hq0, hr0, hs0, hu0, Bool.or_false, Bool.false_or] at hok
  by_cases hgap : 2 ^ (p + q + r + s + u) - 243 = 0
  · simp [hgap] at hok
    have : a * 0 = fiveRhs p q r s := by simpa [hgap] using heq
    rw [Nat.mul_zero] at this
    unfold fiveRhs at this
    have h81 : (81 : Nat) ≤ 81 + (27 * 2 ^ p + (9 * 2 ^ (p + q) +
        (3 * 2 ^ (p + q + r) + 2 ^ (p + q + r + s)))) := Nat.le_add_right 81 _
    omega
  · have hmod : fiveRhs p q r s % (2 ^ (p + q + r + s + u) - 243) = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨a, by rw [Nat.mul_comm, heq]⟩
    have hge : 2 ^ (p + q + r + s + u) - 243 ≤ fiveRhs p q r s := by
      have : 2 ^ (p + q + r + s + u) - 243 ≤ a * (2 ^ (p + q + r + s + u) - 243) :=
        Nat.le_mul_of_pos_left _ ha
      simpa [heq] using this
    rcases hok with hzero | hbad | hsol
    · exact (hgap hzero).elim
    · rcases hbad with hmod' | hlt
      · exact (hmod' hmod).elim
      · omega
    · rcases hsol with ⟨⟨⟨⟨⟨hp2, hq2⟩, hr2⟩, hs2⟩, hu2⟩, hdiv⟩
      subst hp2; subst hq2; subst hr2; subst hs2; subst hu2
      have hgap10 : 2 ^ 10 - 243 = 781 := by decide
      have hexp : (2 : Nat) + 2 + 2 + 2 + 2 = 10 := by decide
      have hrhs : fiveRhs 2 2 2 2 = 781 := by decide
      rw [hexp, hgap10, hrhs] at heq
      have ha1 : a = 1 := by omega
      exact ⟨rfl, rfl, rfl, rfl, rfl, ha1⟩
