import CollatzResearch.Basic

/-!
# 周期闭式右端的大小

记每步估值为自然数函数 `v`，`S = v 0 + … + v (k - 1)`，并且

`cycleRhs k v = ∑_{i < k} 3^(k - 1 - i) * 2^(v 0 + … + v (i - 1))`，

其中 `i = 0` 时 2 的指数和是 `0`。本文件只处理这个右端和正整数种子方程

`a * (2^S - 3^k) = cycleRhs k v`。

这里没有证明 Collatz 猜想，也没有排除 `2^S` 只比 `3^k` 略大的长周期。
-/

namespace CollatzResearch.CycleApproximation

/-- `f 0 + … + f (n - 1)`；`n = 0` 时为 `0`。 -/
def rangeSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => rangeSum n f + f n

/-- `v 0 + … + v (i - 1)`；`i = 0` 时为 `0`。 -/
def valPrefix (v : Nat → Nat) (i : Nat) : Nat :=
  rangeSum i v

/-- `S = v 0 + … + v (k - 1)`。 -/
def valTotal (k : Nat) (v : Nat → Nat) : Nat :=
  rangeSum k v

/-- 右端的第 `i` 项：`3^(k - 1 - i) * 2^(前缀和)`。 -/
def cycleTerm (k : Nat) (v : Nat → Nat) (i : Nat) : Nat :=
  3 ^ (k - 1 - i) * 2 ^ valPrefix v i

/-- `∑_{i < k} 3^(k - 1 - i) * 2^(v 0 + … + v (i - 1))`。 -/
def cycleRhs (k : Nat) (v : Nat → Nat) : Nat :=
  rangeSum k (cycleTerm k v)

theorem rangeSum_zero (f : Nat → Nat) : rangeSum 0 f = 0 := rfl

theorem rangeSum_succ (n : Nat) (f : Nat → Nat) :
    rangeSum (n + 1) f = rangeSum n f + f n := rfl

theorem rangeSum_head (n : Nat) (f : Nat → Nat) :
    rangeSum (n + 1) f = f 0 + rangeSum n (fun i => f (i + 1)) := by
  induction n with
  | zero =>
      rw [rangeSum_succ, rangeSum_zero, Nat.zero_add, rangeSum_zero, Nat.add_zero]
  | succ n ih =>
      rw [rangeSum_succ (n + 1) f, ih, Nat.add_assoc]
      have htail :
          rangeSum n (fun i => f (i + 1)) + f (n + 1) =
            rangeSum (n + 1) (fun i => f (i + 1)) := by
        symm
        simpa using rangeSum_succ n (fun i => f (i + 1))
      rw [htail]

theorem rangeSum_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ j, j < n → f j = g j) : rangeSum n f = rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [rangeSum_succ, rangeSum_succ,
        ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem rangeSum_mul (n c : Nat) (f : Nat → Nat) :
    rangeSum n (fun j => c * f j) = c * rangeSum n f := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
      rw [rangeSum_succ, rangeSum_succ, ih, Nat.mul_add]

theorem rangeSum_le {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : rangeSum n f ≤ rangeSum n g := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
      rw [rangeSum_succ, rangeSum_succ]
      exact Nat.add_le_add
        (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h n (Nat.lt_succ_self n))

theorem rangeSum_append (m n : Nat) (f : Nat → Nat) :
    rangeSum (m + n) f = rangeSum m f + rangeSum n (fun j => f (m + j)) := by
  induction n with
  | zero =>
      rw [Nat.add_zero, rangeSum_zero, Nat.add_zero]
  | succ n ih =>
      rw [Nat.add_succ, rangeSum_succ, ih, rangeSum_succ, Nat.add_assoc]

theorem rangeSum_ge_index {i n : Nat} (hi : i < n) (f : Nat → Nat) :
    f i ≤ rangeSum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [rangeSum_succ]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hlt
      · rw [heq]
        exact Nat.le_add_left (f n) (rangeSum n f)
      · exact Nat.le_trans (ih hlt) (Nat.le_add_right (rangeSum n f) (f n))

theorem valTotal_one (v : Nat → Nat) : valTotal 1 v = v 0 := by
  rw [valTotal, rangeSum_succ, rangeSum_zero, Nat.zero_add]

theorem valTotal_split (k i : Nat) (v : Nat → Nat) (hi : i ≤ k) :
    valTotal k v = valPrefix v i + rangeSum (k - i) (fun j => v (i + j)) := by
  unfold valTotal valPrefix
  have hk : i + (k - i) = k := Nat.add_sub_of_le hi
  have happ := rangeSum_append i (k - i) v
  rw [hk] at happ
  exact happ

theorem valPrefix_add_vi_le (k i : Nat) (v : Nat → Nat) (hi : i < k) :
    valPrefix v i + v i ≤ valTotal k v := by
  have hi' : i ≤ k := Nat.le_of_lt hi
  rw [valTotal_split k i v hi']
  have hsucc : k - i = (k - i - 1) + 1 := by omega
  rw [hsucc, rangeSum_head (k - i - 1) (fun j => v (i + j)), Nat.add_zero]
  refine Nat.add_le_add_left ?_ (valPrefix v i)
  exact Nat.le_add_right (v i) _

theorem valPrefix_le_total_sub (k i : Nat) (v : Nat → Nat) (hi : i < k) :
    valPrefix v i ≤ valTotal k v - v i := by
  have hadd := valPrefix_add_vi_le k i v hi
  have hvle : v i ≤ valTotal k v := by omega
  exact Nat.le_of_add_le_add_right (by
    rw [Nat.sub_add_cancel hvle]
    exact hadd)

/-- `k > 0` 时右端至少是首项 `3^(k - 1) ≥ 1`。 -/
theorem cycleRhs_ge_one (k : Nat) (v : Nat → Nat) (hk : 0 < k) :
    1 ≤ cycleRhs k v := by
  have hterm : 1 ≤ cycleTerm k v 0 := by
    unfold cycleTerm valPrefix
    rw [rangeSum_zero, Nat.pow_zero, Nat.mul_one]
    have hexp : k - 1 - 0 = k - 1 := by omega
    rw [hexp]
    exact Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < 3))
  have hle : cycleTerm k v 0 ≤ cycleRhs k v := by
    unfold cycleRhs
    exact rangeSum_ge_index hk (cycleTerm k v)
  exact Nat.le_trans hterm hle

theorem cycleRhs_at_one (v : Nat → Nat) : cycleRhs 1 v = 1 := by
  unfold cycleRhs cycleTerm valPrefix
  rw [rangeSum_succ, rangeSum_zero, Nat.zero_add, rangeSum_zero]

/-- 若 `a > 0` 且 `2^S > 3^k` 使等式成立，则 `a` 就是精确的商，
并且因为 `a ≥ 1`，右端至少赶上间隙 `2^S - 3^k`。 -/
theorem cycle_seed_eq_div
    (k S a : Nat) (v : Nat → Nat)
    (hS : S = valTotal k v)
    (ha : 0 < a)
    (hgt : 3 ^ k < 2 ^ S)
    (heq : a * (2 ^ S - 3 ^ k) = cycleRhs k v) :
    a = cycleRhs k v / (2 ^ S - 3 ^ k) ∧
      2 ^ S - 3 ^ k ≤ cycleRhs k v := by
  have _hS : valTotal k v = S := hS.symm
  have hpos : 0 < 2 ^ S - 3 ^ k := Nat.sub_pos_of_lt hgt
  refine ⟨?_, ?_⟩
  · exact (Nat.div_eq_of_eq_mul_left hpos heq.symm).symm
  · have hmul : 1 * (2 ^ S - 3 ^ k) ≤ a * (2 ^ S - 3 ^ k) :=
      Nat.mul_le_mul_right (2 ^ S - 3 ^ k) ha
    rwa [Nat.one_mul, heq] at hmul

/-- 第 `i` 项里，前缀和不超过 `S - v i`。 -/
theorem cycleTerm_le_complement
    (k i : Nat) (v : Nat → Nat) (hi : i < k) :
    cycleTerm k v i ≤ 3 ^ (k - 1 - i) * 2 ^ (valTotal k v - v i) := by
  unfold cycleTerm
  have hpow : 2 ^ valPrefix v i ≤ 2 ^ (valTotal k v - v i) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (valPrefix_le_total_sub k i v hi)
  exact Nat.mul_le_mul_left _ hpow

/-- `v i ≥ 1` 时，`S - v i ≤ S - 1`，所以该项不超过 `3^(k-1-i) * 2^(S-1)`。 -/
theorem cycleTerm_le_half_pow
    (k i : Nat) (v : Nat → Nat) (hi : i < k) (hv : 1 ≤ v i) :
    cycleTerm k v i ≤ 3 ^ (k - 1 - i) * 2 ^ (valTotal k v - 1) := by
  refine Nat.le_trans (cycleTerm_le_complement k i v hi) ?_
  have hsub : valTotal k v - v i ≤ valTotal k v - 1 :=
    Nat.sub_le_sub_left hv (valTotal k v)
  have hpow : 2 ^ (valTotal k v - v i) ≤ 2 ^ (valTotal k v - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hsub
  exact Nat.mul_le_mul_left _ hpow

theorem rangeSum_pow3_rev (k : Nat) :
    rangeSum k (fun i => 3 ^ (k - 1 - i)) = rangeSum k (fun j => 3 ^ j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [rangeSum_head k (fun i => 3 ^ ((k + 1) - 1 - i)),
        rangeSum_succ k (fun j => 3 ^ j)]
      have h0 : 3 ^ ((k + 1) - 1 - 0) = 3 ^ k := by
        have hexp : (k + 1) - 1 - 0 = k := by omega
        rw [hexp]
      have htail :
          rangeSum k (fun i => 3 ^ ((k + 1) - 1 - (i + 1))) =
            rangeSum k (fun i => 3 ^ (k - 1 - i)) := by
        apply rangeSum_congr
        intro i _
        have hexp : (k + 1) - 1 - (i + 1) = k - 1 - i := by omega
        rw [hexp]
      rw [h0, htail, ih, Nat.add_comm]

theorem two_mul_pow3_sum (k : Nat) :
    2 * rangeSum k (fun j => 3 ^ j) = 3 ^ k - 1 := by
  induction k with
  | zero => simp [rangeSum]
  | succ k ih =>
      rw [rangeSum_succ, Nat.mul_add, ih]
      have hone : 1 ≤ 3 ^ k :=
        Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < 3))
      have hlin : 3 ^ k + 2 * 3 ^ k = 3 * 3 ^ k := by
        calc
          3 ^ k + 2 * 3 ^ k = 1 * 3 ^ k + 2 * 3 ^ k := by rw [Nat.one_mul]
          _ = (1 + 2) * 3 ^ k := by rw [← Nat.add_mul]
          _ = 3 * 3 ^ k := by rfl
      calc
        (3 ^ k - 1) + 2 * 3 ^ k = 3 ^ k + 2 * 3 ^ k - 1 :=
          (Nat.sub_add_comm hone).symm
        _ = 3 * 3 ^ k - 1 := by rw [hlin]
        _ = 3 ^ (k + 1) - 1 := by rw [← Nat.pow_succ']

theorem pow3_sum_div (k : Nat) :
    rangeSum k (fun j => 3 ^ j) = (3 ^ k - 1) / (3 - 1) := by
  have htwo : 2 * rangeSum k (fun j => 3 ^ j) = 3 ^ k - 1 := two_mul_pow3_sum k
  have hdiv : (3 ^ k - 1) / 2 = rangeSum k (fun j => 3 ^ j) :=
    Nat.div_eq_of_eq_mul_right (by decide : 0 < 2) htwo.symm
  simpa [show (3 - 1 : Nat) = 2 by decide] using hdiv.symm

/-- 把每一项收到 `2^(S - 1)` 后，几何和给出
`cycleRhs ≤ ((3^k - 1) / (3 - 1)) * 2^(S - 1)`。
这里 `k > 0` 且每个 `i < k` 都有 `v i ≥ 1`，所以 `S ≥ 1`，`S - 1` 没有被截断。 -/
theorem cycleRhs_le_geom
    (k S : Nat) (v : Nat → Nat)
    (hk : 0 < k)
    (hv : ∀ i, i < k → 1 ≤ v i)
    (hS : S = valTotal k v) :
    cycleRhs k v ≤ ((3 ^ k - 1) / (3 - 1)) * 2 ^ (S - 1) := by
  have htotal : 1 ≤ valTotal k v := by
    have hv0 : 1 ≤ v 0 := hv 0 hk
    have hle : v 0 ≤ valTotal k v := by
      have : v 0 ≤ rangeSum k v := rangeSum_ge_index hk v
      simpa [valTotal] using this
    omega
  have _hpred : (valTotal k v - 1) + 1 = valTotal k v := Nat.sub_add_cancel htotal
  have hterm : cycleRhs k v ≤
      rangeSum k (fun i => 3 ^ (k - 1 - i) * 2 ^ (valTotal k v - 1)) := by
    unfold cycleRhs
    refine rangeSum_le ?_
    intro i hi
    exact cycleTerm_le_half_pow k i v hi (hv i hi)
  have hcomm :
      rangeSum k (fun i => 3 ^ (k - 1 - i) * 2 ^ (valTotal k v - 1)) =
        rangeSum k (fun i => 2 ^ (valTotal k v - 1) * 3 ^ (k - 1 - i)) := by
    refine rangeSum_congr ?_
    intro i _
    exact Nat.mul_comm _ _
  rw [hcomm, rangeSum_mul, rangeSum_pow3_rev, pow3_sum_div] at hterm
  rw [← hS] at hterm
  simpa [Nat.mul_comm] using hterm

/-- 间隙严格大于右端时，没有正整数 `a` 能配上这个右端。 -/
theorem no_positive_a_of_gap_gt_cycleRhs
    (k S : Nat) (v : Nat → Nat)
    (hS : S = valTotal k v)
    (hge : 3 ^ k ≤ 2 ^ S)
    (hgt : cycleRhs k v < 2 ^ S - 3 ^ k) :
    ¬ ∃ a : Nat, 0 < a ∧ a * (2 ^ S - 3 ^ k) = cycleRhs k v := by
  have _hS : valTotal k v = S := hS.symm
  have _exact : (2 ^ S - 3 ^ k) + 3 ^ k = 2 ^ S := Nat.sub_add_cancel hge
  intro ⟨a, ha, heq⟩
  have hmul : 2 ^ S - 3 ^ k ≤ a * (2 ^ S - 3 ^ k) :=
    Nat.le_mul_of_pos_left (2 ^ S - 3 ^ k) ha
  have hlt : a * (2 ^ S - 3 ^ k) < a * (2 ^ S - 3 ^ k) := by
    calc
      a * (2 ^ S - 3 ^ k) = cycleRhs k v := heq
      _ < 2 ^ S - 3 ^ k := hgt
      _ ≤ a * (2 ^ S - 3 ^ k) := hmul
  exact Nat.lt_irrefl _ hlt

/-- `k = 1` 时 `S = v 0`，右端是 `1`。在 `v 0 ≥ 1` 且 `a > 0` 下，
方程 `a * (2^S - 3) = 1` 只有 `S = 2`、`a = 1`。
`S ≥ 3` 时间隙大于右端，由 `no_positive_a_of_gap_gt_cycleRhs` 排除。 -/
theorem one_step_only_solution
    (v : Nat → Nat) (a : Nat)
    (hv : 1 ≤ v 0)
    (ha : 0 < a)
    (heq : a * (2 ^ valTotal 1 v - 3 ^ 1) = cycleRhs 1 v) :
    v 0 = 2 ∧ valTotal 1 v = 2 ∧ a = 1 := by
  have hSge : 1 ≤ valTotal 1 v := by
    rw [valTotal_one]
    exact hv
  have hSa : valTotal 1 v = 2 ∧ a = 1 := by
    cases hS : valTotal 1 v with
    | zero =>
        omega
    | succ n =>
        cases n with
        | zero =>
            have hone : cycleRhs 1 v = 1 := cycleRhs_at_one v
            have hzero : 2 ^ valTotal 1 v - 3 ^ 1 = 0 := by
              rw [hS]
            rw [hzero, Nat.mul_zero, hone] at heq
            cases heq
        | succ m =>
            cases m with
            | zero =>
                have hone : cycleRhs 1 v = 1 := cycleRhs_at_one v
                have hgap : 2 ^ valTotal 1 v - 3 ^ 1 = 1 := by
                  rw [hS]
                have ha1 : a = 1 := by
                  rw [hgap, Nat.mul_one, hone] at heq
                  exact heq
                exact ⟨rfl, ha1⟩
            | succ _ =>
                have hge3 : 3 ≤ valTotal 1 v := by omega
                have hpow : 2 ^ 3 ≤ 2 ^ valTotal 1 v :=
                  Nat.pow_le_pow_right (by decide : 0 < 2) hge3
                have h8 : 8 ≤ 2 ^ valTotal 1 v := by
                  have h23 : (2 : Nat) ^ 3 = 8 := by decide
                  rwa [h23] at hpow
                have hge : 3 ^ 1 ≤ 2 ^ valTotal 1 v := by
                  have h38 : (3 : Nat) ≤ 8 := by decide
                  simpa [Nat.pow_one] using Nat.le_trans h38 h8
                have hone : cycleRhs 1 v = 1 := cycleRhs_at_one v
                have hgt : cycleRhs 1 v < 2 ^ valTotal 1 v - 3 ^ 1 := by
                  rw [hone, Nat.pow_one]
                  have h3 : 3 ≤ 2 ^ valTotal 1 v :=
                    Nat.le_trans (by decide : (3 : Nat) ≤ 8) h8
                  have hsum := Nat.sub_add_cancel h3
                  omega
                exact False.elim
                  (no_positive_a_of_gap_gt_cycleRhs 1 (valTotal 1 v) v rfl hge hgt
                    ⟨a, ha, heq⟩)
  rcases hSa with ⟨hS2, ha1⟩
  have hv0 : v 0 = 2 := (valTotal_one v).symm.trans hS2
  exact ⟨hv0, hS2, ha1⟩

/-- `S = 2`、`a = 1` 确实满足 `k = 1` 的方程。这里不构造 `1 → 2 → 1` 的轨道。 -/
theorem one_step_solution_holds (v : Nat → Nat) (hv : v 0 = 2) :
    1 * (2 ^ valTotal 1 v - 3 ^ 1) = cycleRhs 1 v := by
  have hS : valTotal 1 v = 2 := by
    rw [valTotal_one, hv]
  rw [hS, cycleRhs_at_one]

end CollatzResearch.CycleApproximation

/-!
这没有排除 `2^S` 仅略大于 `3^k` 的长周期。
-/
