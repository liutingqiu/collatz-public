import CollatzResearch.Cycle

/-!
Positive shortcut cycles with exactly three odd terms.

`Cycle.lean` excludes positive cycles with at most two odd terms. This file
excludes exactly three, for every length. The argument is one Diophantine
equation

`(2^(v+w+u) - 27) * a = 9 + 3 * 2^v + 2^(v+w)`

with `v, w, u ≥ 1`. The only positive solution is `v = w = u = 2` and `a = 1`,
and that solution forces the three odd values to be equal, which a
pairwise-distinct cycle cannot do.

Cycles with four or more odd terms are untouched. `EventualDescent` is
untouched. This is not a proof of the Collatz conjecture.
-/

namespace CollatzResearch

def threeRhs (v w : Nat) : Nat :=
  9 + 3 * 2 ^ v + 2 ^ (v + w)

theorem no_equation_of_sum_lt {S rhs a : Nat} (ha : 0 < a)
    (heq : a * (2 ^ S - 27) = rhs) (hlt : rhs + 27 < 2 ^ S) : False := by
  have hgap_le : 2 ^ S - 27 ≤ rhs := by
    have hmul : 2 ^ S - 27 ≤ a * (2 ^ S - 27) :=
      Nat.le_mul_of_pos_left (2 ^ S - 27) ha
    simpa [heq] using hmul
  have hSle : 2 ^ S ≤ rhs + 27 := (Nat.sub_le_iff_le_add).1 hgap_le
  omega

theorem no_equation_of_mod {S rhs a : Nat}
    (_hgap : 0 < 2 ^ S - 27) (hmod : rhs % (2 ^ S - 27) ≠ 0)
    (heq : a * (2 ^ S - 27) = rhs) : False := by
  have hdvd : 2 ^ S - 27 ∣ rhs := ⟨a, by rw [Nat.mul_comm, heq]⟩
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

theorem no_positive_mul_between {a gap rhs : Nat} (ha : 0 < a)
    (hlo : gap < rhs) (hhi : rhs < gap + gap) (heq : a * gap = rhs) : False := by
  have ha1 : a = 1 ∨ 2 ≤ a := by omega
  rcases ha1 with rfl | ha2
  · rw [Nat.one_mul] at heq
    omega
  · have hge : gap + gap ≤ a * gap := by
      have htwo : 2 * gap ≤ a * gap := Nat.mul_le_mul_right gap ha2
      simpa [Nat.two_mul] using htwo
    have : rhs < a * gap := Nat.lt_of_lt_of_le hhi hge
    rw [heq] at this
    omega

theorem rhs_sum_lt_generic (v w u A B : Nat)
    (hAw : A ≤ 2 ^ w) (hBu : B ≤ 2 ^ u - 1)
    (hlin : 36 + 3 * 2 ^ v < A * B * 2 ^ v) :
    threeRhs v w + 27 < 2 ^ (v + w + u) := by
  have hBu_pos : 0 < 2 ^ u := Nat.two_pow_pos u
  have hsplit : 2 ^ (v + w) = 2 ^ v * 2 ^ w := by rw [Nat.pow_add]
  have hvw : 2 ^ v * A ≤ 2 ^ (v + w) := by
    rw [hsplit]
    exact Nat.mul_le_mul_left (2 ^ v) hAw
  have hprod : 2 ^ v * A * B ≤ 2 ^ (v + w) * (2 ^ u - 1) := by
    have h1 : 2 ^ v * A * B ≤ 2 ^ (v + w) * B := Nat.mul_le_mul_right B hvw
    have h2 : 2 ^ (v + w) * B ≤ 2 ^ (v + w) * (2 ^ u - 1) :=
      Nat.mul_le_mul_left _ hBu
    exact Nat.le_trans h1 h2
  have hcomm : A * B * 2 ^ v = 2 ^ v * A * B := by
    calc
      A * B * 2 ^ v = A * (B * 2 ^ v) := by rw [Nat.mul_assoc]
      _ = A * (2 ^ v * B) := by rw [Nat.mul_comm B (2 ^ v)]
      _ = A * 2 ^ v * B := by rw [← Nat.mul_assoc]
      _ = 2 ^ v * A * B := by rw [Nat.mul_comm A (2 ^ v)]
  have hrest : 36 + 3 * 2 ^ v < 2 ^ (v + w) * (2 ^ u - 1) := by
    rw [hcomm] at hlin
    exact Nat.lt_of_lt_of_le hlin hprod
  have hadd :
      36 + 3 * 2 ^ v + 2 ^ (v + w) <
        2 ^ (v + w) * (2 ^ u - 1) + 2 ^ (v + w) :=
    Nat.add_lt_add_right hrest _
  have hfactor :
      2 ^ (v + w) * (2 ^ u - 1) + 2 ^ (v + w) = 2 ^ (v + w) * 2 ^ u := by
    have hone : 1 ≤ 2 ^ u := Nat.succ_le_of_lt hBu_pos
    calc
      2 ^ (v + w) * (2 ^ u - 1) + 2 ^ (v + w)
          = 2 ^ (v + w) * (2 ^ u - 1) + 2 ^ (v + w) * 1 := by rw [Nat.mul_one]
      _ = 2 ^ (v + w) * (2 ^ u - 1 + 1) := by rw [← Nat.mul_add]
      _ = 2 ^ (v + w) * 2 ^ u := by rw [Nat.sub_add_cancel hone]
  have hexp : 2 ^ (v + w) * 2 ^ u = 2 ^ (v + w + u) := by
    rw [← Nat.pow_add, Nat.add_assoc]
  have hrhs : threeRhs v w + 27 = 36 + 3 * 2 ^ v + 2 ^ (v + w) := by
    unfold threeRhs
    omega
  rw [hrhs, ← hexp, ← hfactor]
  exact hadd

theorem three_wide_sum_lt (v w u : Nat) (hv : 1 ≤ v) (hw : 2 ≤ w) (hu : 3 ≤ u) :
    threeRhs v w + 27 < 2 ^ (v + w + u) := by
  have hx : 2 ≤ 2 ^ v := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
    simpa using this
  have h4 : 4 ≤ 2 ^ w := by
    have : (2 : Nat) ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    simpa using this
  have h8 : 8 ≤ 2 ^ u := by
    have : (2 : Nat) ^ 3 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu
    simpa using this
  have h7 : 7 ≤ 2 ^ u - 1 := by omega
  have hlin : 36 + 3 * 2 ^ v < 4 * 7 * 2 ^ v := by
    have h50 : 50 ≤ 25 * 2 ^ v := by
      have : 25 * 2 ≤ 25 * 2 ^ v := Nat.mul_le_mul_left 25 hx
      simpa using this
    omega
  exact rhs_sum_lt_generic v w u 4 7 h4 h7 hlin

theorem three_u_ge_three_w_one_v_ge_two (v u : Nat) (hv : 2 ≤ v) (hu : 3 ≤ u) :
    threeRhs v 1 + 27 < 2 ^ (v + 1 + u) := by
  have hx : 4 ≤ 2 ^ v := by
    have : (2 : Nat) ^ 2 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
    simpa using this
  have h8 : 8 ≤ 2 ^ u := by
    have : (2 : Nat) ^ 3 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu
    simpa using this
  have h7 : 7 ≤ 2 ^ u - 1 := by omega
  have h2 : 2 ≤ 2 ^ 1 := by decide
  have hlin : 36 + 3 * 2 ^ v < 2 * 7 * 2 ^ v := by
    have h44 : 44 ≤ 11 * 2 ^ v := by
      have : 11 * 4 ≤ 11 * 2 ^ v := Nat.mul_le_mul_left 11 hx
      simpa using this
    omega
  exact rhs_sum_lt_generic v 1 u 2 7 h2 h7 hlin

theorem three_u_ge_four_v_one_w_one (u : Nat) (hu : 4 ≤ u) :
    threeRhs 1 1 + 27 < 2 ^ (1 + 1 + u) := by
  have h16 : 16 ≤ 2 ^ u := by
    have : (2 : Nat) ^ 4 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu
    simpa using this
  have h15 : 15 ≤ 2 ^ u - 1 := by omega
  have h2 : 2 ≤ 2 ^ 1 := by decide
  have hlin : 36 + 3 * 2 ^ 1 < 2 * 15 * 2 ^ 1 := by decide
  exact rhs_sum_lt_generic 1 1 u 2 15 h2 h15 hlin

theorem three_u_two_w_ge_three (v w : Nat) (hv : 1 ≤ v) (hw : 3 ≤ w) :
    threeRhs v w + 27 < 2 ^ (v + w + 2) := by
  have hx : 2 ≤ 2 ^ v := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
    simpa using this
  have h8 : 8 ≤ 2 ^ w := by
    have : (2 : Nat) ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    simpa using this
  have h3 : 3 ≤ 2 ^ 2 - 1 := by decide
  have hlin : 36 + 3 * 2 ^ v < 8 * 3 * 2 ^ v := by
    have h42 : 42 ≤ 21 * 2 ^ v := by
      have : 21 * 2 ≤ 21 * 2 ^ v := Nat.mul_le_mul_left 21 hx
      simpa using this
    omega
  exact rhs_sum_lt_generic v w 2 8 3 h8 h3 hlin

theorem three_u_two_w_two_v_ge_three (v : Nat) (hv : 3 ≤ v) :
    threeRhs v 2 + 27 < 2 ^ (v + 2 + 2) := by
  have hx : 8 ≤ 2 ^ v := by
    have : (2 : Nat) ^ 3 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
    simpa using this
  have h4 : 4 ≤ 2 ^ 2 := by decide
  have h3 : 3 ≤ 2 ^ 2 - 1 := by decide
  have hlin : 36 + 3 * 2 ^ v < 4 * 3 * 2 ^ v := by
    have h72 : 72 ≤ 9 * 2 ^ v := by
      have : 9 * 8 ≤ 9 * 2 ^ v := Nat.mul_le_mul_left 9 hx
      simpa using this
    omega
  exact rhs_sum_lt_generic v 2 2 4 3 h4 h3 hlin

theorem three_u_two_w_one_v_ge_four (v : Nat) (hv : 4 ≤ v) :
    threeRhs v 1 + 27 < 2 ^ (v + 1 + 2) := by
  have hx : 16 ≤ 2 ^ v := by
    have : (2 : Nat) ^ 4 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
    simpa using this
  have h2 : 2 ≤ 2 ^ 1 := by decide
  have h3 : 3 ≤ 2 ^ 2 - 1 := by decide
  have hlin : 36 + 3 * 2 ^ v < 2 * 3 * 2 ^ v := by
    have h48 : 48 ≤ 3 * 2 ^ v := by
      have : 3 * 16 ≤ 3 * 2 ^ v := Nat.mul_le_mul_left 3 hx
      simpa using this
    omega
  exact rhs_sum_lt_generic v 1 2 2 3 h2 h3 hlin

theorem three_pow_shift (v k : Nat) : 2 ^ (v + k) = 2 ^ v * 2 ^ k := by
  rw [Nat.pow_add]

theorem three_u_one_w_three_v_ge_four (v : Nat) (hv : 4 ≤ v) :
    threeRhs v 3 + 27 < 2 ^ (v + 3 + 1) := by
  have hx : 16 ≤ 2 ^ v := by
    have : (2 : Nat) ^ 4 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
    simpa using this
  have h8 : 8 ≤ 2 ^ 3 := by decide
  have h1 : 1 ≤ 2 ^ 1 - 1 := by decide
  have hlin : 36 + 3 * 2 ^ v < 8 * 1 * 2 ^ v := by
    have h80 : 80 ≤ 5 * 2 ^ v := by
      have : 5 * 16 ≤ 5 * 2 ^ v := Nat.mul_le_mul_left 5 hx
      simpa using this
    omega
  exact rhs_sum_lt_generic v 3 1 8 1 h8 h1 hlin

theorem three_u_one_w_ge_four_v_ge_two (v w : Nat) (hv : 2 ≤ v) (hw : 4 ≤ w) :
    threeRhs v w + 27 < 2 ^ (v + w + 1) := by
  have hx : 4 ≤ 2 ^ v := by
    have : (2 : Nat) ^ 2 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
    simpa using this
  have h16 : 16 ≤ 2 ^ w := by
    have : (2 : Nat) ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    simpa using this
  have h1 : 1 ≤ 2 ^ 1 - 1 := by decide
  have hlin : 36 + 3 * 2 ^ v < 16 * 1 * 2 ^ v := by
    have h52 : 52 ≤ 13 * 2 ^ v := by
      have : 13 * 4 ≤ 13 * 2 ^ v := Nat.mul_le_mul_left 13 hx
      simpa using this
    omega
  exact rhs_sum_lt_generic v w 1 16 1 h16 h1 hlin

theorem three_u_one_v_one_w_ge_six (w : Nat) (hw : 6 ≤ w) :
    threeRhs 1 w + 27 < 2 ^ (1 + w + 1) := by
  have h64 : 64 ≤ 2 ^ w := by
    have : (2 : Nat) ^ 6 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    simpa using this
  have h1 : 1 ≤ 2 ^ 1 - 1 := by decide
  have hlin : 36 + 3 * 2 ^ 1 < 64 * 1 * 2 ^ 1 := by decide
  exact rhs_sum_lt_generic 1 w 1 64 1 h64 h1 hlin

theorem three_u_one_w_ge_three_large (v w : Nat) (hv : 1 ≤ v) (hw : 3 ≤ w)
    (hsum : 7 ≤ v + w) : threeRhs v w + 27 < 2 ^ (v + w + 1) := by
  by_cases hw4 : 4 ≤ w
  · by_cases hv2 : 2 ≤ v
    · exact three_u_one_w_ge_four_v_ge_two v w hv2 hw4
    · have hv1 : v = 1 := by omega
      have hw6 : 6 ≤ w := by omega
      subst hv1
      exact three_u_one_v_one_w_ge_six w hw6
  · have hw3 : w = 3 := by omega
    have hv4 : 4 ≤ v := by omega
    subst hw3
    exact three_u_one_w_three_v_ge_four v hv4

theorem three_u_one_w_two_v_ge_six (v : Nat) (hv : 6 ≤ v) :
    threeRhs v 2 + 27 < 2 ^ (v + 2 + 1) := by
  have hx : 64 ≤ 2 ^ v := by
    have : (2 : Nat) ^ 6 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
    simpa using this
  have h4 : 4 ≤ 2 ^ 2 := by decide
  have h1 : 1 ≤ 2 ^ 1 - 1 := by decide
  have hlin : 36 + 3 * 2 ^ v < 4 * 1 * 2 ^ v := by omega
  exact rhs_sum_lt_generic v 2 1 4 1 h4 h1 hlin

theorem three_u_one_w_one_between (v a : Nat) (hv : 5 ≤ v) (ha : 0 < a)
    (heq : a * (2 ^ (v + 1 + 1) - 27) = threeRhs v 1) : False := by
  have hx : 32 ≤ 2 ^ v := by
    have : (2 : Nat) ^ 5 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
    simpa using this
  have hpow : 2 ^ (v + 2) = 2 ^ v * 4 :=
    (Nat.pow_add 2 v 2).trans (congrArg (fun n => 2 ^ v * n) (by decide : (2 : Nat) ^ 2 = 4))
  have hrhs : threeRhs v 1 = 9 + 5 * 2 ^ v := by
    unfold threeRhs
    have h2 : 2 ^ (v + 1) = 2 ^ v * 2 := by rw [Nat.pow_succ]
    rw [h2]
    omega
  have hS : v + 1 + 1 = v + 2 := by omega
  have hlo : 2 ^ (v + 2) - 27 < threeRhs v 1 := by
    rw [hpow, hrhs]
    have h27 : 27 ≤ 2 ^ v * 4 := by omega
    have hbase : 2 ^ v * 4 - 27 + 27 = 2 ^ v * 4 := Nat.sub_add_cancel h27
    have hlt : 2 ^ v * 4 < 5 * 2 ^ v + 36 := by omega
    omega
  have hhi : threeRhs v 1 < (2 ^ (v + 2) - 27) + (2 ^ (v + 2) - 27) := by
    have h96 : 96 ≤ 3 * 2 ^ v := by
      have : 3 * 32 ≤ 3 * 2 ^ v := Nat.mul_le_mul_left 3 hx
      simpa using this
    rw [hpow, hrhs]
    have h27 : 27 ≤ 2 ^ v * 4 := by omega
    have hmul : 2 * (2 ^ v * 4 - 27) = 2 ^ v * 8 - 54 := by
      calc
        2 * (2 ^ v * 4 - 27) = 2 * (2 ^ v * 4) - 2 * 27 := by rw [Nat.mul_sub]
        _ = 2 ^ v * 8 - 54 := by omega
    rw [← Nat.two_mul, hmul]
    have h63 : 63 < 3 * 2 ^ v := by omega
    omega
  rw [hS] at heq
  exact no_positive_mul_between ha hlo hhi heq

theorem three_small_total_false (v w u a : Nat)
    (_hv : 1 ≤ v) (_hw : 1 ≤ w) (_hu : 1 ≤ u) (_ha : 0 < a)
    (hS : v + w + u ≤ 4)
    (heq : a * (2 ^ (v + w + u) - 27) = threeRhs v w) : False := by
  have hpow : 2 ^ (v + w + u) ≤ 16 := by
    have : 2 ^ (v + w + u) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hS
    simpa using this
  have hzero : 2 ^ (v + w + u) - 27 = 0 := by omega
  rw [hzero, Nat.mul_zero, threeRhs] at heq
  have h9 : (9 : Nat) ≤ 9 + 3 * 2 ^ v := Nat.le_add_right 9 _
  have hrest : 9 + 3 * 2 ^ v ≤ 9 + 3 * 2 ^ v + 2 ^ (v + w) := Nat.le_add_right _ _
  have hle : 9 ≤ 9 + 3 * 2 ^ v + 2 ^ (v + w) := Nat.le_trans h9 hrest
  omega

/-- The only positive solution of the three-odd cycle equation. -/
theorem three_odd_run_equation (v w u a : Nat)
    (hv : 1 ≤ v) (hw : 1 ≤ w) (hu : 1 ≤ u) (ha : 0 < a)
    (heq : a * (2 ^ (v + w + u) - 27) = threeRhs v w) :
    v = 2 ∧ w = 2 ∧ u = 2 ∧ a = 1 := by
  by_cases hsmall : v + w + u ≤ 4
  · exact (three_small_total_false v w u a hv hw hu ha hsmall heq).elim
  · have hbig : 5 ≤ v + w + u := by omega
    by_cases hu3 : 3 ≤ u
    · by_cases hw2 : 2 ≤ w
      · exact (no_equation_of_sum_lt ha heq (three_wide_sum_lt v w u hv hw2 hu3)).elim
      · have hw1 : w = 1 := by omega
        subst hw1
        by_cases hv2 : 2 ≤ v
        · exact (no_equation_of_sum_lt ha heq
            (three_u_ge_three_w_one_v_ge_two v u hv2 hu3)).elim
        · have hv1 : v = 1 := by omega
          subst hv1
          by_cases hu4 : 4 ≤ u
          · exact (no_equation_of_sum_lt ha heq (three_u_ge_four_v_one_w_one u hu4)).elim
          · have hu3' : u = 3 := by omega
            subst hu3'
            have hmod : threeRhs 1 1 % (2 ^ 5 - 27) ≠ 0 := by decide
            have hS : 1 + 1 + 3 = 5 := by decide
            rw [hS] at heq
            exact (no_equation_of_mod (by decide) hmod heq).elim
    · have hu12 : u = 1 ∨ u = 2 := by omega
      rcases hu12 with rfl | rfl
      · by_cases hw1 : w = 1
        · subst hw1
          have hv5 : 5 ≤ v ∨ v = 3 ∨ v = 4 := by omega
          rcases hv5 with hv | hv | hv
          · exact (three_u_one_w_one_between v a hv ha heq).elim
          · subst hv
            have hmod : threeRhs 3 1 % (2 ^ 5 - 27) ≠ 0 := by decide
            have hS : 3 + 1 + 1 = 5 := by decide
            rw [hS] at heq
            exact (no_equation_of_mod (by decide) hmod heq).elim
          · subst hv
            have hmod : threeRhs 4 1 % (2 ^ 6 - 27) ≠ 0 := by decide
            have hS : 4 + 1 + 1 = 6 := by decide
            rw [hS] at heq
            exact (no_equation_of_mod (by decide) hmod heq).elim
        · by_cases hw2 : w = 2
          · subst hw2
            have hv6 : 6 ≤ v ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
            rcases hv6 with hv | hv | hv | hv | hv
            · exact (no_equation_of_sum_lt ha heq (three_u_one_w_two_v_ge_six v hv)).elim
            · subst hv
              have hmod : threeRhs 2 2 % (2 ^ 5 - 27) ≠ 0 := by decide
              have hS : 2 + 2 + 1 = 5 := by decide
              rw [hS] at heq
              exact (no_equation_of_mod (by decide) hmod heq).elim
            · subst hv
              have hmod : threeRhs 3 2 % (2 ^ 6 - 27) ≠ 0 := by decide
              have hS : 3 + 2 + 1 = 6 := by decide
              rw [hS] at heq
              exact (no_equation_of_mod (by decide) hmod heq).elim
            · subst hv
              have hmod : threeRhs 4 2 % (2 ^ 7 - 27) ≠ 0 := by decide
              have hS : 4 + 2 + 1 = 7 := by decide
              rw [hS] at heq
              exact (no_equation_of_mod (by decide) hmod heq).elim
            · subst hv
              have hmod : threeRhs 5 2 % (2 ^ 8 - 27) ≠ 0 := by decide
              have hS : 5 + 2 + 1 = 8 := by decide
              rw [hS] at heq
              exact (no_equation_of_mod (by decide) hmod heq).elim
          · have hw3 : 3 ≤ w := by omega
            by_cases hlarge : 7 ≤ v + w
            · exact (no_equation_of_sum_lt ha heq
                (three_u_one_w_ge_three_large v w hv hw3 hlarge)).elim
            · have hsmallsum : v + w ≤ 6 := by omega
              have hwsplit : w = 3 ∨ w = 4 ∨ w = 5 := by omega
              rcases hwsplit with rfl | rfl | rfl
              · have hvsplit : v = 1 ∨ v = 2 ∨ v = 3 := by omega
                rcases hvsplit with rfl | rfl | rfl
                · have hmod : threeRhs 1 3 % (2 ^ 5 - 27) ≠ 0 := by decide
                  have hS : 1 + 3 + 1 = 5 := by decide
                  rw [hS] at heq
                  exact (no_equation_of_mod (by decide) hmod heq).elim
                · have hmod : threeRhs 2 3 % (2 ^ 6 - 27) ≠ 0 := by decide
                  have hS : 2 + 3 + 1 = 6 := by decide
                  rw [hS] at heq
                  exact (no_equation_of_mod (by decide) hmod heq).elim
                · have hsum : threeRhs 3 3 + 27 < 2 ^ 7 := by decide
                  have hS : 3 + 3 + 1 = 7 := by decide
                  rw [hS] at heq
                  exact (no_equation_of_sum_lt ha heq hsum).elim
              · have hvsplit : v = 1 ∨ v = 2 := by omega
                rcases hvsplit with rfl | rfl
                · have hmod : threeRhs 1 4 % (2 ^ 6 - 27) ≠ 0 := by decide
                  have hS : 1 + 4 + 1 = 6 := by decide
                  rw [hS] at heq
                  exact (no_equation_of_mod (by decide) hmod heq).elim
                · have hsum : threeRhs 2 4 + 27 < 2 ^ 7 := by decide
                  have hS : 2 + 4 + 1 = 7 := by decide
                  rw [hS] at heq
                  exact (no_equation_of_sum_lt ha heq hsum).elim
              · have hv1 : v = 1 := by omega
                subst hv1
                have hsum : threeRhs 1 5 + 27 < 2 ^ 7 := by decide
                have hS : 1 + 5 + 1 = 7 := by decide
                rw [hS] at heq
                exact (no_equation_of_sum_lt ha heq hsum).elim
      · by_cases hw3 : 3 ≤ w
        · exact (no_equation_of_sum_lt ha heq (three_u_two_w_ge_three v w hv hw3)).elim
        · by_cases hw2 : w = 2
          · subst hw2
            have hvsplit : 3 ≤ v ∨ v = 1 ∨ v = 2 := by omega
            rcases hvsplit with hv | hv | hv
            · exact (no_equation_of_sum_lt ha heq (three_u_two_w_two_v_ge_three v hv)).elim
            · subst hv
              have hmod : threeRhs 1 2 % (2 ^ 5 - 27) ≠ 0 := by decide
              have hS : 1 + 2 + 2 = 5 := by decide
              rw [hS] at heq
              exact (no_equation_of_mod (by decide) hmod heq).elim
            · subst hv
              have hrhs : threeRhs 2 2 = 37 := by decide
              have hgap : 2 ^ 6 - 27 = 37 := by decide
              have hS : 2 + 2 + 2 = 6 := by decide
              rw [hS, hgap, hrhs] at heq
              have ha1 : a = 1 := by omega
              exact ⟨rfl, rfl, rfl, ha1⟩
          · have hw1 : w = 1 := by omega
            subst hw1
            have hvsplit : 4 ≤ v ∨ v = 2 ∨ v = 3 := by omega
            rcases hvsplit with hv | hv | hv
            · exact (no_equation_of_sum_lt ha heq (three_u_two_w_one_v_ge_four v hv)).elim
            · subst hv
              have hmod : threeRhs 2 1 % (2 ^ 5 - 27) ≠ 0 := by decide
              have hS : 2 + 1 + 2 = 5 := by decide
              rw [hS] at heq
              exact (no_equation_of_mod (by decide) hmod heq).elim
            · subst hv
              have hmod : threeRhs 3 1 % (2 ^ 6 - 27) ≠ 0 := by decide
              have hS : 3 + 1 + 2 = 6 := by decide
              rw [hS] at heq
              exact (no_equation_of_mod (by decide) hmod heq).elim

theorem cycleRhs_three (p q r : Nat) :
    cycleRhs 3 (fun n => if n = 0 then p else if n = 1 then q else r) =
      9 + 3 * 2 ^ p + 2 ^ (p + q) := by
  unfold cycleRhs
  rw [sumBelow_succ, sumBelow_succ, sumBelow_succ, sumBelow_zero, Nat.zero_add]
  have hσ0 :
      sigma (fun n => if n = 0 then p else if n = 1 then q else r) 0 = 0 := rfl
  have hσ1 :
      sigma (fun n => if n = 0 then p else if n = 1 then q else r) 1 = p := by
    simp [sigma]
  have hσ2 :
      sigma (fun n => if n = 0 then p else if n = 1 then q else r) 2 = p + q := by
    simp [sigma]
  rw [hσ0, hσ1, hσ2]
  have h0 : (3 : Nat) ^ (3 - 1 - 0) * 2 ^ 0 = 9 := by decide
  have h1 : (3 : Nat) ^ (3 - 1 - 1) * 2 ^ p = 3 * 2 ^ p := by
    have hc : (3 : Nat) ^ (3 - 1 - 1) = 3 := by decide
    rw [hc]
  have h2 : (3 : Nat) ^ (3 - 1 - 2) * 2 ^ (p + q) = 2 ^ (p + q) := by
    have hc : (3 : Nat) ^ (3 - 1 - 2) = 1 := by decide
    rw [hc, Nat.one_mul]
  rw [h0, h1, h2]

theorem no_positive_cycle_with_three_odds_ordered {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (i j k : Fin L)
    (hij : i ≠ j) (hik : i ≠ k) (_hjk : j ≠ k)
    (hi : c.x i % 2 = 1) (hj : c.x j % 2 = 1) (hk : c.x k % 2 = 1)
    (honly : ∀ t, c.x t % 2 = 1 → t = i ∨ t = j ∨ t = k)
    (horder : finDist i j < finDist i k) : False := by
  let d1 : Nat := finDist i j
  let dk : Nat := finDist i k
  have hd1 : 0 < d1 := finDist_pos_of_ne c.hL i j hij
  have hdkL : dk < L := finDist_lt c.hL i k
  have horder' : d1 < dk := horder
  have hd2pos : 0 < dk - d1 := by omega
  have hjadd : cycAdd c.hL i d1 = j := cycAdd_finDist c.hL i j
  have hkadd : cycAdd c.hL i dk = k := cycAdd_finDist c.hL i k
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
  let d2 : Nat := dk - d1
  let d3 : Nat := L - dk
  have hd3 : 0 < d3 := by
    have hposk : 0 < finDist k i := finDist_pos_of_ne c.hL k i (Ne.symm hik)
    have hrev : finDist i k + finDist k i = L := finDist_add_rev c.hL i k hik
    have : d3 = finDist k i := by
      dsimp [d3, dk]
      omega
    omega
  have hev1 : ∀ e, 0 < e → e < d1 → c.x (cycAdd c.hL i e) % 2 = 0 := by
    intro e he0 hed
    rcases Nat.mod_two_eq_zero_or_one (c.x (cycAdd c.hL i e)) with h | h
    · exact h
    · have ht := honly _ h
      rcases ht with ht | ht | ht
      · have he0' : e = 0 := by
          have hid : cycAdd c.hL i e = cycAdd c.hL i 0 := by
            rw [cycAdd_zero]
            exact ht
          exact cycAdd_left_cancel c.hL i (by omega) c.hL hid
        omega
      · have hed' : e = d1 := by
          have hid : cycAdd c.hL i e = cycAdd c.hL i d1 := by rw [hjadd, ht]
          exact cycAdd_left_cancel c.hL i (by omega) (finDist_lt c.hL i j) hid
        omega
      · have hed' : e = dk := by
          have hid : cycAdd c.hL i e = cycAdd c.hL i dk := by rw [hkadd, ht]
          exact cycAdd_left_cancel c.hL i (by omega) hdkL hid
        omega
  have hmul1 := cyc_run_formula c i d1 hd1 hi hev1
  rw [hjadd] at hmul1
  have hev2 : ∀ e, 0 < e → e < d2 → c.x (cycAdd c.hL j e) % 2 = 0 := by
    intro e he0 hed
    have hidx : cycAdd c.hL j e = cycAdd c.hL i (d1 + e) := by
      simpa [hjadd] using (cycAdd_add c.hL i d1 e).symm
    rw [hidx]
    have hlt : d1 + e < L := by
      have : d1 + e < dk := by omega
      omega
    rcases Nat.mod_two_eq_zero_or_one (c.x (cycAdd c.hL i (d1 + e))) with h | h
    · exact h
    · have ht := honly _ h
      have hdist : d1 + e ≠ 0 := by omega
      have hnot1 : d1 + e ≠ d1 := by omega
      have hnotk : d1 + e ≠ dk := by omega
      rcases ht with ht | ht | ht
      · have : d1 + e = 0 := by
          have hid : cycAdd c.hL i (d1 + e) = cycAdd c.hL i 0 := by
            rw [cycAdd_zero]
            exact ht
          exact cycAdd_left_cancel c.hL i hlt c.hL hid
        omega
      · have : d1 + e = d1 := by
          have hid : cycAdd c.hL i (d1 + e) = cycAdd c.hL i d1 := by rw [hjadd, ht]
          exact cycAdd_left_cancel c.hL i hlt (finDist_lt c.hL i j) hid
        omega
      · have : d1 + e = dk := by
          have hid : cycAdd c.hL i (d1 + e) = cycAdd c.hL i dk := by rw [hkadd, ht]
          exact cycAdd_left_cancel c.hL i hlt hdkL hid
        omega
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
    · have ht := honly _ h
      rcases ht with ht | ht | ht
      · have : dk + e = 0 := by
          have hid : cycAdd c.hL i (dk + e) = cycAdd c.hL i 0 := by
            rw [cycAdd_zero]
            exact ht
          exact cycAdd_left_cancel c.hL i hlt c.hL hid
        omega
      · have : dk + e = d1 := by
          have hid : cycAdd c.hL i (dk + e) = cycAdd c.hL i d1 := by rw [hjadd, ht]
          exact cycAdd_left_cancel c.hL i hlt (finDist_lt c.hL i j) hid
        omega
      · have : dk + e = dk := by
          have hid : cycAdd c.hL i (dk + e) = cycAdd c.hL i dk := by rw [hkadd, ht]
          exact cycAdd_left_cancel c.hL i hlt hdkL hid
        omega
  have hmul3 := cyc_run_formula c k d3 hd3 hk hev3
  have hback : cycAdd c.hL k d3 = i := by
    have hrev : finDist i k + finDist k i = L := finDist_add_rev c.hL i k hik
    have hd3eq : d3 = finDist k i := by
      dsimp [d3, dk]
      omega
    rw [hd3eq]
    exact cycAdd_finDist c.hL k i
  rw [hback] at hmul3
  let b : Nat → Nat := fun n =>
    if n = 0 then c.x i else if n = 1 then c.x j else if n = 2 then c.x k else c.x i
  let t : Nat → Nat := fun n =>
    if n = 0 then d1 - 1 else if n = 1 then d2 - 1 else d3 - 1
  have ht0 : t 0 + 1 = d1 := by simp [t]; omega
  have ht1 : t 1 + 1 = d2 := by simp [t]; omega
  have ht2 : t 2 + 1 = d3 := by simp [t]; omega
  have hrel : ∀ r, r < 3 → b (r + 1) * 2 ^ (t r + 1) = 3 * b r + 1 := by
    intro r hr
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr' with rfl | rfl | rfl
    · simp [b, ht0, hmul1]
    · simp [b, ht1, hmul2]
    · simp [b, ht2, hmul3]
  have hclose : b 3 = b 0 := by simp [b]
  have hb : 0 < b 0 := by simpa [b] using hpos i
  have hform := odd_run_formula 3 (by decide) b t hrel hclose hb
  have hSsum : 3 + sumBelow 3 t = d1 + d2 + d3 := by
    simp [sumBelow, t]
    omega
  have hLsum : d1 + d2 + d3 = L := by
    dsimp [d2, d3]
    omega
  have hrhs : cycleRhs 3 (fun n => t n + 1) = threeRhs d1 d2 := by
    have hs :
        (fun n => t n + 1) =
          fun n => if n = 0 then d1 else if n = 1 then d2 else d3 := by
      funext n
      by_cases h0 : n = 0
      · simp [h0, t]; omega
      · by_cases h1 : n = 1
        · simp [h0, h1, t]; omega
        · simp [h0, h1, t]; omega
    rw [hs, cycleRhs_three, threeRhs]
  rw [hSsum, hLsum, hrhs] at hform
  have hform' : c.x i * (2 ^ (d1 + d2 + d3) - 27) = threeRhs d1 d2 := by
    have hb0 : b 0 = c.x i := by simp [b]
    have h27 : (3 : Nat) ^ 3 = 27 := by decide
    have hpow : 2 ^ (d1 + d2 + d3) = 2 ^ L := congrArg (fun n => 2 ^ n) hLsum
    have hmul := hform
    rw [h27, hb0] at hmul
    calc
      c.x i * (2 ^ (d1 + d2 + d3) - 27)
          = c.x i * (2 ^ L - 27) := by rw [hpow]
      _ = (2 ^ L - 27) * c.x i := by rw [Nat.mul_comm]
      _ = threeRhs d1 d2 := hmul
  have hsol := three_odd_run_equation d1 d2 d3 (c.x i)
    (by omega) (by omega) (by omega) (hpos i) hform'
  have hd1eq : d1 = 2 := hsol.1
  have hd2eq : d2 = 2 := hsol.2.1
  have hxi : c.x i = 1 := hsol.2.2.2
  have hmulj : c.x j * 4 = 4 := by
    simpa [hd1eq, hxi] using hmul1
  have hxj : c.x j = 1 := by omega
  exact c.pairwise i j hij (by rw [hxi, hxj])

/-- A positive shortcut cycle cannot contain exactly three odd terms. -/
theorem no_positive_cycle_with_three_odds {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (i j k : Fin L)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : c.x i % 2 = 1) (hj : c.x j % 2 = 1) (hk : c.x k % 2 = 1)
    (honly : ∀ t, c.x t % 2 = 1 → t = i ∨ t = j ∨ t = k) : False := by
  by_cases horder : finDist i j < finDist i k
  · exact no_positive_cycle_with_three_odds_ordered c hpos i j k hij hik hjk hi hj hk honly horder
  · have hlt : finDist i k < finDist i j := by
      have hne : finDist i j ≠ finDist i k := by
        intro h
        have hj : j = cycAdd c.hL i (finDist i j) := (cycAdd_finDist c.hL i j).symm
        have hk' : k = cycAdd c.hL i (finDist i k) := (cycAdd_finDist c.hL i k).symm
        apply hjk
        rw [hj, hk', h]
      omega
    exact no_positive_cycle_with_three_odds_ordered c hpos i k j hik hij (Ne.symm hjk)
      hi hk hj
      (by
        intro t ht
        rcases honly t ht with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h))
      hlt

/-- At most three odd terms still leaves only the cycle `1 → 2 → 1` and its rotation.
    The new content, beyond `only_trivial_positive_cycle_at_most_two_odds`, is that
    exactly three odd terms is impossible. The four-odd exclusion is
    `no_positive_cycle_with_four_odds` in `CycleFour.lean`. Five or more stay open. -/
theorem only_trivial_positive_cycle_at_most_three_odds {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i)
    (hatmost : ∀ i j k p : Fin L,
      c.x i % 2 = 1 → c.x j % 2 = 1 → c.x k % 2 = 1 → c.x p % 2 = 1 →
        i = j ∨ i = k ∨ i = p ∨ j = k ∨ j = p ∨ k = p) :
    L = 2 ∧
      ((c.x ⟨0, c.hL⟩ = 1 ∧ c.x (cycNext c.hL ⟨0, c.hL⟩) = 2) ∨
        (c.x ⟨0, c.hL⟩ = 2 ∧ c.x (cycNext c.hL ⟨0, c.hL⟩) = 1)) := by
  have hatmost2 : ∀ i j k : Fin L,
      c.x i % 2 = 1 → c.x j % 2 = 1 → c.x k % 2 = 1 →
        i = j ∨ i = k ∨ j = k := by
    intro i j k hi hj hk
    exact Classical.byContradiction fun hthree => by
      have hij : i ≠ j := fun h => hthree (Or.inl h)
      have hik : i ≠ k := fun h => hthree (Or.inr (Or.inl h))
      have hjk : j ≠ k := fun h => hthree (Or.inr (Or.inr h))
      have honly : ∀ t, c.x t % 2 = 1 → t = i ∨ t = j ∨ t = k := by
        intro t ht
        exact Classical.byContradiction fun hnot => by
          have hti : t ≠ i := fun h => hnot (Or.inl h)
          have htj : t ≠ j := fun h => hnot (Or.inr (Or.inl h))
          have htk : t ≠ k := fun h => hnot (Or.inr (Or.inr h))
          have hdis := hatmost i j k t hi hj hk ht
          rcases hdis with h | h | h | h | h | h
          · exact hij h
          · exact hik h
          · exact hti h.symm
          · exact hjk h
          · exact htj h.symm
          · exact htk h.symm
      exact no_positive_cycle_with_three_odds c hpos i j k hij hik hjk hi hj hk honly
  exact only_trivial_positive_cycle_at_most_two_odds c hpos hatmost2

/-- Exactly three odd terms is impossible. The four-odd case is outside this file. -/
theorem three_odd_exclusion_leaves_four : ∃ k : Nat, 3 < k :=
  ⟨4, by decide⟩

end CollatzResearch
