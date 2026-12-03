import CollatzResearch.Basic
import CollatzResearch.Syracuse

/-!
`oddShift n = 2` means `n = 8 * t + 3`.

Even `t` gives `q = 2 * t + 1 ≡ 1 [MOD 4]`, hence `v2(9 * q - 1) ≥ 2`.
Since `2^2 * (2^2 - 1) = 12 ≥ 9 = 3^2`, both numerical hypotheses of
`one_descent` hold, so `oddPart(9 * q - 1) < n`. `syracuse_to_oddPart`
turns that odd part into a shortcut iterate strictly below `n`.

`t ≡ 1 [MOD 4]` is a separate five-step calculation. It is the only odd
residue handled here.

oddShift=2 的奇 t 支尚未证明。`t ≡ 3 [MOD 4]` stays open. There is no
theorem for odd `t` with `t ≡ 0 [MOD 4]`, because that conjunction is empty.
-/

namespace CollatzResearch

theorem two_mul_mod_two (a : Nat) : (2 * a) % 2 = 0 :=
  Nat.mul_mod_right 2 a

theorem two_mul_add_one_mod_two (a : Nat) : (2 * a + 1) % 2 = 1 := by
  have h1 : 1 % 2 = 1 := Nat.mod_eq_of_lt (by decide)
  rw [Nat.add_mod, Nat.mul_mod_right, h1]

theorem v2_four_mul_ge_two {k : Nat} (hk : 0 < k) : 2 ≤ v2 (4 * k) := by
  have hn : 0 < 4 * k := Nat.mul_pos (by decide) hk
  have he : (4 * k) % 2 = 0 := by
    have hform : 4 * k = 2 * (2 * k) := by
      have hfour : (4 : Nat) = 2 * 2 := by decide
      rw [hfour, Nat.mul_assoc]
    rw [hform]
    exact two_mul_mod_two (2 * k)
  have hhalf : 4 * k / 2 = 2 * k := by
    have hfour : (4 : Nat) = 2 * 2 := by decide
    rw [hfour, Nat.mul_assoc]
    exact Nat.mul_div_cancel_left (2 * k) (by decide)
  have hpos2 : 0 < 4 * k / 2 := by
    rw [hhalf]
    exact Nat.mul_pos (by decide) hk
  have he2 : (4 * k / 2) % 2 = 0 := by
    rw [hhalf]
    exact two_mul_mod_two k
  have hv : v2 (4 * k) = v2 (4 * k / 2) + 1 := v2_even hn he
  have hv2 : v2 (4 * k / 2) = v2 ((4 * k / 2) / 2) + 1 := v2_even hpos2 he2
  omega

/-- For `m = 2` and `ρ ≥ 2`, both numerical hypotheses of `one_descent` hold. -/
theorem shift_two_one_descent_bounds (q ρ : Nat) (hq : 0 < q) (hρ : 2 ≤ ρ) :
    3 ^ 2 < 2 ^ (2 + ρ) ∧ 2 ^ ρ - 1 < q * (2 ^ (2 + ρ) - 3 ^ 2) := by
  have h9 : 3 ^ 2 = 9 := by decide
  have h3 : 2 ^ 2 - 1 = 3 := by decide
  have h4 : 4 ≤ 2 ^ ρ := Nat.pow_le_pow_right (by decide : (2 : Nat) > 0) hρ
  have hpow4 : 4 ≤ 2 + ρ := by omega
  have hpow16 : 2 ^ 4 ≤ 2 ^ (2 + ρ) :=
    Nat.pow_le_pow_right (by decide : (2 : Nat) > 0) hpow4
  have hpow : 3 ^ 2 < 2 ^ (2 + ρ) := by
    rw [h9]
    exact Nat.lt_of_lt_of_le (by decide : (9 : Nat) < 2 ^ 4) hpow16
  have hsplit : 2 ^ ρ * 3 = 2 ^ (2 + ρ) - 2 ^ ρ := by
    calc
      2 ^ ρ * 3 = 2 ^ ρ * (2 ^ 2 - 1) := by rw [← h3]
      _ = 2 ^ ρ * 2 ^ 2 - 2 ^ ρ * 1 := by rw [Nat.mul_sub]
      _ = 2 ^ ρ * 2 ^ 2 - 2 ^ ρ := by rw [Nat.mul_one]
      _ = 2 ^ (ρ + 2) - 2 ^ ρ := by rw [← Nat.pow_add]
      _ = 2 ^ (2 + ρ) - 2 ^ ρ := by rw [Nat.add_comm]
  have hge12 : 12 ≤ 2 ^ ρ * 3 := by
    have hmul : 4 * 3 ≤ 2 ^ ρ * 3 := Nat.mul_le_mul_right 3 h4
    have h12 : 4 * 3 = 12 := by decide
    rw [h12] at hmul
    exact hmul
  have hge9 : 9 ≤ 2 ^ ρ * 3 := Nat.le_trans (by decide : 9 ≤ 12) hge12
  have hgap : 9 ≤ 2 ^ (2 + ρ) - 2 ^ ρ := by
    rw [← hsplit]
    exact hge9
  have hlePow : 2 ^ ρ ≤ 2 ^ (2 + ρ) :=
    Nat.pow_le_pow_right (by decide : (2 : Nat) > 0) (Nat.le_add_left ρ 2)
  have hsum : 9 + 2 ^ ρ ≤ 2 ^ (2 + ρ) := Nat.add_le_of_le_sub hlePow hgap
  have hdiff : 2 ^ ρ ≤ 2 ^ (2 + ρ) - 9 := by
    have hsum' : 2 ^ ρ + 9 ≤ 2 ^ (2 + ρ) := by
      simpa [Nat.add_comm] using hsum
    exact Nat.le_sub_of_add_le hsum'
  have hcoef9 : 2 ^ ρ - 1 < q * (2 ^ (2 + ρ) - 9) := by
    have hstrict : 2 ^ ρ - 1 < 2 ^ ρ := by
      have hposρ : 0 < 2 ^ ρ := Nat.two_pow_pos ρ
      omega
    have hleQ : 2 ^ (2 + ρ) - 9 ≤ q * (2 ^ (2 + ρ) - 9) :=
      Nat.le_mul_of_pos_left (2 ^ (2 + ρ) - 9) hq
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hstrict hdiff) hleQ
  refine ⟨hpow, ?_⟩
  rw [h9]
  exact hcoef9

theorem step_of_odd_double (n r : Nat) (ho : n % 2 = 1) (h : 3 * n + 1 = r * 2) :
    step n = r := by
  unfold step
  have hne : ¬ n % 2 = 0 := by
    rw [ho]
    decide
  rw [if_neg hne]
  exact Nat.div_eq_of_eq_mul_left (by decide) h

theorem step_of_even_double (n r : Nat) (he : n % 2 = 0) (h : n = r * 2) :
    step n = r := by
  unfold step
  rw [if_pos he]
  exact Nat.div_eq_of_eq_mul_left (by decide) h

/-- Even `t`: some shortcut iterate of `8 * t + 3` is strictly smaller. -/
theorem shift_two_even_descends (t : Nat) (ht : t % 2 = 0) :
    ∃ k : Nat, iter step k (8 * t + 3) < 8 * t + 3 := by
  have hd : 2 ∣ t := Nat.dvd_of_mod_eq_zero ht
  have hs : t = 2 * (t / 2) := (Nat.mul_div_cancel' hd).symm
  let s : Nat := t / 2
  let q : Nat := 2 * t + 1
  have hq : q = 4 * s + 1 := by
    have hs' : t = 2 * s := by
      simpa [s] using hs
    change 2 * t + 1 = 4 * s + 1
    rw [hs']
    omega
  have hodd : q % 2 = 1 := by
    have hform : q = 2 * t + 1 := rfl
    rw [hform]
    exact two_mul_add_one_mod_two t
  have hqpos : 0 < q := pos_of_odd hodd
  have hseed : 2 ^ 2 * q - 1 = 8 * t + 3 := by
    have hpow : 2 ^ 2 = 4 := by decide
    rw [hpow, hq]
    have hs' : t = 2 * s := by
      simpa [s] using hs
    rw [hs']
    omega
  have hfour : 3 ^ 2 * q - 1 = 4 * (9 * s + 2) := by
    have hpow : 3 ^ 2 = 9 := by decide
    rw [hpow, hq]
    omega
  have hkpos : 0 < 9 * s + 2 := by omega
  have hρ : 2 ≤ v2 (3 ^ 2 * q - 1) := by
    rw [hfour]
    exact v2_four_mul_ge_two hkpos
  obtain ⟨hpow, hcoef⟩ :=
    shift_two_one_descent_bounds q (v2 (3 ^ 2 * q - 1)) hqpos hρ
  have hlt : oddPart (3 ^ 2 * q - 1) < 2 ^ 2 * q - 1 :=
    (one_descent 2 q hqpos hpow hcoef).2.2
  have hiter :
      iter step (2 + v2 (3 ^ 2 * q - 1)) (2 ^ 2 * q - 1) =
        oddPart (3 ^ 2 * q - 1) :=
    syracuse_to_oddPart 2 q hodd
  refine ⟨2 + v2 (3 ^ 2 * q - 1), ?_⟩
  rw [← hseed, hiter]
  exact hlt

/-- Odd subbranch `t ≡ 1 [MOD 4]`. Five shortcut steps land strictly below `n`. -/
theorem shift_two_one_mod_four_descends (t : Nat) (ht : t % 4 = 1) :
    ∃ k : Nat, iter step k (8 * t + 3) < 8 * t + 3 := by
  have hdiv : 4 * (t / 4) + t % 4 = t := Nat.div_add_mod t 4
  let b : Nat := t / 4
  have ht4 : t = 4 * b + 1 := by
    rw [ht] at hdiv
    simpa [b] using hdiv.symm
  have hn : 8 * t + 3 = 32 * b + 11 := by
    rw [ht4]
    omega
  have h1 : step (32 * b + 11) = 48 * b + 17 := by
    apply step_of_odd_double
    · have hform : 32 * b + 11 = 2 * (16 * b + 5) + 1 := by omega
      rw [hform]
      exact two_mul_add_one_mod_two (16 * b + 5)
    · omega
  have h2 : step (48 * b + 17) = 72 * b + 26 := by
    apply step_of_odd_double
    · have hform : 48 * b + 17 = 2 * (24 * b + 8) + 1 := by omega
      rw [hform]
      exact two_mul_add_one_mod_two (24 * b + 8)
    · omega
  have h3 : step (72 * b + 26) = 36 * b + 13 := by
    apply step_of_even_double
    · have hform : 72 * b + 26 = 2 * (36 * b + 13) := by omega
      rw [hform]
      exact two_mul_mod_two (36 * b + 13)
    · omega
  have h4 : step (36 * b + 13) = 54 * b + 20 := by
    apply step_of_odd_double
    · have hform : 36 * b + 13 = 2 * (18 * b + 6) + 1 := by omega
      rw [hform]
      exact two_mul_add_one_mod_two (18 * b + 6)
    · omega
  have h5 : step (54 * b + 20) = 27 * b + 10 := by
    apply step_of_even_double
    · have hform : 54 * b + 20 = 2 * (27 * b + 10) := by omega
      rw [hform]
      exact two_mul_mod_two (27 * b + 10)
    · omega
  have hlt : 27 * b + 10 < 32 * b + 11 := by omega
  have heq : iter step 5 (32 * b + 11) = 27 * b + 10 := by
    rw [show iter step 5 (32 * b + 11) =
        step (step (step (step (step (32 * b + 11))))) from rfl]
    rw [h1, h2, h3, h4, h5]
  refine ⟨5, ?_⟩
  rw [hn, heq]
  exact hlt

end CollatzResearch
