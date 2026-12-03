import CollatzResearch.Basic

/-!
# Shortcut 周期

本文件只讨论 shortcut 映射 `step`（偶数 `n/2`，奇数 `(3*n+1)/2`）的周期。

已证内容没有排除一切非平凡周期，也没有证明 Collatz 猜想：
`EventualDescent` 仍是独立的未证假设。下面只处理奇数步个数 ≤ `oddStepExclusionBound`
的正周期；奇数步更多的正周期完全没有被排除。
-/

namespace CollatzResearch

/-- 本文件用有限检查排除非平凡正周期时，奇数步个数的上界。更大的 `k` 不在此列。 -/
def oddStepExclusionBound : Nat := 2

theorem oddStepExclusionBound_lt_three : oddStepExclusionBound < 3 := by
  decide

/-- 存在比排除上界更大的奇数步个数。本文件没有证明这些个数不能出现在正周期里。 -/
theorem odd_step_exclusion_leaves_larger_counts :
    ∃ k : Nat, oddStepExclusionBound < k :=
  ⟨3, oddStepExclusionBound_lt_three⟩

/-- 全称收敛仍然只等价于未证明的 `EventualDescent`。 -/
theorem collatz_convergence_still_conditional :
    (∀ n : Nat, 0 < n → ReachesOne n) ↔ EventualDescent :=
  convergence_iff_eventual_descent

def cycNext {L : Nat} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩

def cycAdd {L : Nat} (hL : 0 < L) (i : Fin L) (d : Nat) : Fin L :=
  ⟨(i.val + d) % L, Nat.mod_lt _ hL⟩

theorem cycAdd_zero {L : Nat} (hL : 0 < L) (i : Fin L) : cycAdd hL i 0 = i := by
  ext
  simp [cycAdd, Nat.mod_eq_of_lt i.isLt]

theorem cycAdd_succ {L : Nat} (hL : 0 < L) (i : Fin L) (d : Nat) :
    cycAdd hL i (d + 1) = cycNext hL (cycAdd hL i d) := by
  ext
  simp only [cycAdd, cycNext, Nat.add_assoc]
  exact (Nat.mod_add_mod (i.val + d) L 1).symm

theorem cycAdd_add {L : Nat} (hL : 0 < L) (i : Fin L) (a b : Nat) :
    cycAdd hL i (a + b) = cycAdd hL (cycAdd hL i a) b := by
  ext
  simp only [cycAdd]
  have hassoc : i.val + (a + b) = i.val + a + b := by
    rw [Nat.add_assoc]
  rw [hassoc]
  exact (Nat.mod_add_mod (i.val + a) L b).symm

theorem cycAdd_period {L : Nat} (hL : 0 < L) (i : Fin L) : cycAdd hL i L = i := by
  ext
  simp [cycAdd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem mod_eq_sub_two {a L : Nat} (hge : L ≤ a) (hlt : a < L + L) :
    a % L = a - L := by
  have hr : a - L < L := by omega
  have heq : a = L + (a - L) := by omega
  have hm : a % L = (L + (a - L)) % L := congrArg (fun n => n % L) heq
  rw [hm, Nat.add_mod_left, Nat.mod_eq_of_lt hr]

theorem cycAdd_left_cancel {L : Nat} (hL : 0 < L) (i : Fin L) {e d : Nat}
    (he : e < L) (hd : d < L) (h : cycAdd hL i e = cycAdd hL i d) : e = d := by
  have hv : (i.val + e) % L = (i.val + d) % L := by
    have := congrArg (fun x : Fin L => (x : Nat)) h
    simpa [cycAdd] using this
  have hi : i.val < L := i.isLt
  have heU : i.val + e < L + L := by omega
  have hdU : i.val + d < L + L := by omega
  by_cases heL : i.val + e < L
  · by_cases hdL : i.val + d < L
    · rw [Nat.mod_eq_of_lt heL, Nat.mod_eq_of_lt hdL] at hv
      omega
    · have hmod : (i.val + d) % L = i.val + d - L :=
        mod_eq_sub_two (Nat.le_of_not_lt hdL) hdU
      rw [Nat.mod_eq_of_lt heL, hmod] at hv
      omega
  · have hmode : (i.val + e) % L = i.val + e - L :=
      mod_eq_sub_two (Nat.le_of_not_lt heL) heU
    by_cases hdL : i.val + d < L
    · rw [hmode, Nat.mod_eq_of_lt hdL] at hv
      omega
    · have hmodd : (i.val + d) % L = i.val + d - L :=
        mod_eq_sub_two (Nat.le_of_not_lt hdL) hdU
      rw [hmode, hmodd] at hv
      omega

/-- 沿环的正向距离，取值在 `0..L-1`。 -/
def finDist {L : Nat} (i j : Fin L) : Nat :=
  (j.val + L - i.val) % L

theorem finDist_lt {L : Nat} (hL : 0 < L) (i j : Fin L) : finDist i j < L :=
  Nat.mod_lt _ hL

theorem cycAdd_finDist {L : Nat} (hL : 0 < L) (i j : Fin L) :
    cycAdd hL i (finDist i j) = j := by
  ext
  have hi : i.val ≤ j.val + L := by omega
  have hsum : i.val + (j.val + L - i.val) = j.val + L := Nat.add_sub_of_le hi
  simp only [cycAdd, finDist]
  rw [Nat.add_mod_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

theorem finDist_eq_zero_iff {L : Nat} (hL : 0 < L) (i j : Fin L) :
    finDist i j = 0 ↔ i = j := by
  constructor
  · intro h
    have := cycAdd_finDist hL i j
    rw [h, cycAdd_zero] at this
    exact this
  · intro h
    subst h
    simp [finDist, Nat.add_sub_cancel_left, Nat.mod_self]

theorem finDist_pos_of_ne {L : Nat} (hL : 0 < L) (i j : Fin L) (hne : i ≠ j) :
    0 < finDist i j := by
  have hne0 : finDist i j ≠ 0 := by
    intro h
    exact hne ((finDist_eq_zero_iff hL i j).1 h)
  omega

theorem finDist_add_rev {L : Nat} (hL : 0 < L) (i j : Fin L) (hne : i ≠ j) :
    finDist i j + finDist j i = L := by
  have ha : i.val < L := i.isLt
  have hb : j.val < L := j.isLt
  have hnev : i.val ≠ j.val := by
    intro h
    exact hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hnev with hlt | hgt
  · have hle : i.val ≤ j.val := Nat.le_of_lt hlt
    have hd : finDist i j = j.val - i.val := by
      have heq : j.val + L - i.val = L + (j.val - i.val) := by omega
      have hlt2 : j.val - i.val < L := by omega
      simp [finDist, heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
    have he : finDist j i = L - (j.val - i.val) := by
      have heq : i.val + L - j.val = L - (j.val - i.val) := by omega
      have hlt2 : L - (j.val - i.val) < L := by
        have hpos : 0 < j.val - i.val := by omega
        omega
      simp [finDist, heq, Nat.mod_eq_of_lt hlt2]
    omega
  · have hle : j.val ≤ i.val := Nat.le_of_lt hgt
    have hd : finDist j i = i.val - j.val := by
      have heq : i.val + L - j.val = L + (i.val - j.val) := by omega
      have hlt2 : i.val - j.val < L := by omega
      simp [finDist, heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
    have he : finDist i j = L - (i.val - j.val) := by
      have heq : j.val + L - i.val = L - (i.val - j.val) := by omega
      have hlt2 : L - (i.val - j.val) < L := by
        have hpos : 0 < i.val - j.val := by omega
        omega
      simp [finDist, heq, Nat.mod_eq_of_lt hlt2]
    omega

theorem cycle_iter_succ_right (f : Nat → Nat) (k n : Nat) :
    iter f (k + 1) n = f (iter f k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      simpa [iter] using ih (f n)

/-- 两两不同的 shortcut 闭轨，长度 `L ≥ 1`。 -/
structure ShortcutCycle (L : Nat) where
  hL : 0 < L
  x : Fin L → Nat
  stepSucc : ∀ i : Fin L, step (x i) = x (cycNext hL i)
  pairwise : ∀ i j : Fin L, i ≠ j → x i ≠ x j

theorem x_cycAdd {L : Nat} (c : ShortcutCycle L) (i : Fin L) (d : Nat) :
    c.x (cycAdd c.hL i d) = iter step d (c.x i) := by
  induction d with
  | zero =>
      simp [iter, cycAdd_zero]
  | succ d ih =>
      rw [cycAdd_succ, ← c.stepSucc, ih, cycle_iter_succ_right]

theorem ShortcutCycle.iter_period {L : Nat} (c : ShortcutCycle L) (i : Fin L) :
    iter step L (c.x i) = c.x i := by
  rw [← x_cycAdd, cycAdd_period]

theorem step_zero : step 0 = 0 := by
  simp [step]

theorem iter_step_zero (k : Nat) : iter step k 0 = 0 := by
  induction k with
  | zero => simp [iter]
  | succ k ih => simp [iter, ih, step_zero]

theorem ShortcutCycle.zero_of_head_zero {L : Nat} (c : ShortcutCycle L)
    (h : c.x ⟨0, c.hL⟩ = 0) : ∀ i, c.x i = 0 := by
  intro i
  have hi : cycAdd c.hL ⟨0, c.hL⟩ i.val = i := by
    ext
    simp [cycAdd, Nat.mod_eq_of_lt i.isLt]
  rw [← hi, x_cycAdd, h, iter_step_zero]

/-- 起点非 0 的闭轨，每一项都 `> 0`。零轨只有不动点 `(0)`。 -/
theorem ShortcutCycle.terms_pos {L : Nat} (c : ShortcutCycle L)
    (h0 : c.x ⟨0, c.hL⟩ ≠ 0) : ∀ i, 0 < c.x i := by
  intro i
  have hi : cycAdd c.hL ⟨0, c.hL⟩ i.val = i := by
    ext
    simp [cycAdd, Nat.mod_eq_of_lt i.isLt]
  rw [← hi, x_cycAdd]
  exact iter_pos _ _ (Nat.pos_of_ne_zero h0)

theorem ShortcutCycle.head_ne_zero_of_length {L : Nat} (c : ShortcutCycle L)
    (hL : 1 < L) : c.x ⟨0, c.hL⟩ ≠ 0 := by
  intro h0
  have hz := c.zero_of_head_zero h0
  have hne : (⟨0, by omega⟩ : Fin L) ≠ ⟨1, by omega⟩ := by
    intro h
    have hv : (0 : Nat) = 1 := by
      simpa using congrArg (fun z : Fin L => (z : Nat)) h
    omega
  have hdis := c.pairwise ⟨0, by omega⟩ ⟨1, by omega⟩ hne
  rw [hz ⟨0, by omega⟩, hz ⟨1, by omega⟩] at hdis
  exact hdis rfl

/-- 长度至少为 2 的两两不同闭轨自动是正整数轨道。 -/
theorem ShortcutCycle.all_pos {L : Nat} (c : ShortcutCycle L) (hL : 1 < L) :
    ∀ i, 0 < c.x i :=
  c.terms_pos (c.head_ne_zero_of_length hL)

theorem fixed_point_zero {n : Nat} (h : step n = n) : n = 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hs : n / 2 = n := by simpa [step, he] using h
    have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero he
    have hmul : n / 2 * 2 = n := Nat.div_mul_cancel hd
    rw [hs] at hmul
    omega
  · have hne : ¬ n % 2 = 0 := by omega
    have hs : (3 * n + 1) / 2 = n := by simpa [step, hne] using h
    have hdvd : 2 ∣ 3 * n + 1 := by
      have : (3 * n + 1) % 2 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    have hmul : (3 * n + 1) / 2 * 2 = 3 * n + 1 := Nat.div_mul_cancel hdvd
    rw [hs] at hmul
    omega

theorem ShortcutCycle.length_one_zero (c : ShortcutCycle 1) :
    c.x ⟨0, by decide⟩ = 0 := by
  have hn : cycNext c.hL ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
    ext
    simp [cycNext]
  have hfix : step (c.x ⟨0, by decide⟩) = c.x ⟨0, by decide⟩ := by
    simpa [hn] using c.stepSucc ⟨0, by decide⟩
  exact fixed_point_zero hfix

/-!
## 奇数步闭式

设第 `i` 个奇数是 `b i`，它的 shortcut 奇数步之后还有 `t i` 次偶数除法。
记 `s i = t i + 1`，`σ_0 = 0`，`σ_{j+1} = σ_j + s j`，`S = σ_k = k + ∑_{i<k} t i`。

则
`(2^S - 3^k) * b 0 = ∑_{j<k} 3^(k-1-j) * 2^σ_j`。

`k ≥ 1` 时右边至少含首项 `3^(k-1) ≥ 1`，因此严格为正。
-/

def sumBelow : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumBelow n f + f n

def sigma (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => sigma s j + s j

/-- 闭式右边：`∑_{j<k} 3^(k-1-j) * 2^σ_j`。 -/
def cycleRhs (k : Nat) (s : Nat → Nat) : Nat :=
  sumBelow k (fun j => 3 ^ (k - 1 - j) * 2 ^ sigma s j)

theorem sumBelow_succ (n : Nat) (f : Nat → Nat) :
    sumBelow (n + 1) f = sumBelow n f + f n :=
  rfl

theorem sumBelow_zero (f : Nat → Nat) : sumBelow 0 f = 0 :=
  rfl

theorem sumBelow_head (n : Nat) (f : Nat → Nat) :
    sumBelow (n + 1) f = f 0 + sumBelow n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
      calc
        sumBelow (n + 2) f = sumBelow (n + 1) f + f (n + 1) := rfl
        _ = f 0 + sumBelow n (fun i => f (i + 1)) + f (n + 1) := by rw [ih]
        _ = f 0 + (sumBelow n (fun i => f (i + 1)) + f (n + 1)) := by rw [Nat.add_assoc]
        _ = f 0 + sumBelow (n + 1) (fun i => f (i + 1)) := by
              rw [sumBelow_succ]

theorem sumBelow_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ j, j < n → f j = g j) : sumBelow n f = sumBelow n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumBelow_succ, sumBelow_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
        h n (Nat.lt_succ_self n)]

theorem sumBelow_mul (n c : Nat) (f : Nat → Nat) :
    sumBelow n (fun j => c * f j) = c * sumBelow n f := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
      rw [sumBelow_succ, sumBelow_succ, ih, Nat.mul_add]

theorem pow3_pos (n : Nat) : 0 < 3 ^ n :=
  Nat.pow_pos (by decide)

theorem cycleRhs_pos {k : Nat} (hk : 0 < k) (s : Nat → Nat) : 0 < cycleRhs k s := by
  match k with
  | 0 => omega
  | m + 1 =>
      unfold cycleRhs
      rw [sumBelow_head]
      have hexp : (m + 1) - 1 - 0 = m := by omega
      have h0 : 0 < 3 ^ ((m + 1) - 1 - 0) * 2 ^ sigma s 0 := by
        rw [hexp]
        simp [sigma, pow3_pos]
      exact Nat.add_pos_left h0 _

theorem cycleRhs_one (s : Nat → Nat) : cycleRhs 1 s = 1 := by
  unfold cycleRhs
  rw [sumBelow_succ, sumBelow_zero, Nat.zero_add, sigma]

theorem sumBelow_three_pow (n : Nat) (f : Nat → Nat) :
    sumBelow n (fun j => 3 ^ (n - j) * f j) =
      3 * sumBelow n (fun j => 3 ^ (n - 1 - j) * f j) := by
  induction n with
  | zero => simp [sumBelow]
  | succ n _ =>
      rw [sumBelow_succ, sumBelow_succ]
      have hshift :
          sumBelow n (fun j => 3 ^ ((n + 1) - j) * f j) =
            3 * sumBelow n (fun j => 3 ^ (n - j) * f j) := by
        have hfun :
            sumBelow n (fun j => 3 ^ ((n + 1) - j) * f j) =
              sumBelow n (fun j => 3 * (3 ^ (n - j) * f j)) := by
          apply sumBelow_congr
          intro j hj
          have hsub : (n + 1) - j = (n - j) + 1 := by omega
          rw [hsub, Nat.pow_succ', Nat.mul_assoc]
        rw [hfun, sumBelow_mul]
      have hcong :
          sumBelow n (fun j => 3 ^ ((n + 1) - 1 - j) * f j) =
            sumBelow n (fun j => 3 ^ (n - j) * f j) := by
        apply sumBelow_congr
        intro j hj
        have : (n + 1) - 1 - j = n - j := by omega
        rw [this]
      have hlast : 3 ^ ((n + 1) - n) * f n = 3 * f n := by
        have : (n + 1) - n = 1 := by omega
        simp [this]
      have htail : 3 ^ ((n + 1) - 1 - n) * f n = f n := by
        have : (n + 1) - 1 - n = 0 := by omega
        simp [this]
      rw [hshift, hcong, hlast, htail, Nat.mul_add]

theorem unroll (n : Nat) (b s : Nat → Nat)
    (hrel : ∀ i, i < n → b (i + 1) * 2 ^ (s i) = 3 * b i + 1) :
    b n * 2 ^ sigma s n =
      3 ^ n * b 0 +
        sumBelow n (fun j => 3 ^ (n - 1 - j) * 2 ^ sigma s j) := by
  induction n with
  | zero =>
      simp [sigma, sumBelow]
  | succ n ih =>
      have ih := ih (fun i hi => hrel i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have hreln := hrel n (Nat.lt_succ_self n)
      have hσ : sigma s (n + 1) = sigma s n + s n := rfl
      have hpow : 2 ^ (sigma s n + s n) = 2 ^ sigma s n * 2 ^ s n := Nat.pow_add 2 _ _
      have hLHS :
          b (n + 1) * 2 ^ sigma s (n + 1) =
            (3 * b n + 1) * 2 ^ sigma s n := by
        calc
          b (n + 1) * 2 ^ sigma s (n + 1)
              = b (n + 1) * (2 ^ sigma s n * 2 ^ s n) := by rw [hσ, hpow]
          _ = b (n + 1) * (2 ^ s n * 2 ^ sigma s n) := by rw [Nat.mul_comm (2 ^ sigma s n)]
          _ = b (n + 1) * 2 ^ s n * 2 ^ sigma s n := by rw [← Nat.mul_assoc]
          _ = (3 * b n + 1) * 2 ^ sigma s n := by rw [hreln]
      have hdist :
          (3 * b n + 1) * 2 ^ sigma s n =
            3 * (b n * 2 ^ sigma s n) + 2 ^ sigma s n := by
        calc
          (3 * b n + 1) * 2 ^ sigma s n
              = 3 * b n * 2 ^ sigma s n + 1 * 2 ^ sigma s n := by rw [Nat.add_mul]
          _ = 3 * (b n * 2 ^ sigma s n) + 2 ^ sigma s n := by
                rw [Nat.mul_assoc, Nat.one_mul]
      have hsum :
          3 * (b n * 2 ^ sigma s n) =
            3 ^ (n + 1) * b 0 +
              3 * sumBelow n (fun j => 3 ^ (n - 1 - j) * 2 ^ sigma s j) := by
        rw [ih, Nat.mul_add]
        have hpow3 : 3 * (3 ^ n * b 0) = 3 ^ (n + 1) * b 0 := by
          rw [← Nat.mul_assoc, ← Nat.pow_succ']
        rw [hpow3]
      have hRHS :
          sumBelow (n + 1) (fun j => 3 ^ (n + 1 - 1 - j) * 2 ^ sigma s j) =
            3 * sumBelow n (fun j => 3 ^ (n - 1 - j) * 2 ^ sigma s j) +
              2 ^ sigma s n := by
        have hexp : ∀ j, n + 1 - 1 - j = n - j := fun j => by omega
        have hcong :
            sumBelow (n + 1) (fun j => 3 ^ (n + 1 - 1 - j) * 2 ^ sigma s j) =
              sumBelow (n + 1) (fun j => 3 ^ (n - j) * 2 ^ sigma s j) := by
          apply sumBelow_congr
          intro j _
          rw [hexp]
        rw [hcong, sumBelow_succ, sumBelow_three_pow]
        simp
      calc
        b (n + 1) * 2 ^ sigma s (n + 1)
            = 3 * (b n * 2 ^ sigma s n) + 2 ^ sigma s n := by rw [hLHS, hdist]
        _ = 3 ^ (n + 1) * b 0 +
              3 * sumBelow n (fun j => 3 ^ (n - 1 - j) * 2 ^ sigma s j) +
              2 ^ sigma s n := by rw [hsum]
        _ = 3 ^ (n + 1) * b 0 +
              (3 * sumBelow n (fun j => 3 ^ (n - 1 - j) * 2 ^ sigma s j) +
                2 ^ sigma s n) := by rw [Nat.add_assoc]
        _ = 3 ^ (n + 1) * b 0 +
              sumBelow (n + 1) (fun j => 3 ^ (n + 1 - 1 - j) * 2 ^ sigma s j) := by
            rw [← hRHS]

theorem sigma_shift (k : Nat) (t : Nat → Nat) :
    sigma (fun i => t i + 1) k = k + sumBelow k t := by
  induction k with
  | zero => simp [sigma, sumBelow]
  | succ k ih =>
      rw [sigma, sumBelow_succ, ih]
      omega

/-- 奇数步闭式。右边由 `(t i)` 决定，且在 `k ≥ 1` 时严格为正。 -/
theorem odd_run_formula (k : Nat) (hk : 0 < k) (b t : Nat → Nat)
    (hrel : ∀ i, i < k → b (i + 1) * 2 ^ (t i + 1) = 3 * b i + 1)
    (hclose : b k = b 0) (hb : 0 < b 0) :
    (2 ^ (k + sumBelow k t) - 3 ^ k) * b 0 =
      cycleRhs k (fun i => t i + 1) := by
  have _ := hk
  have _ := hb
  have hun := unroll k b (fun i => t i + 1) hrel
  rw [hclose, sigma_shift] at hun
  have hun' :
      b 0 * 2 ^ (k + sumBelow k t) =
        b 0 * 3 ^ k + cycleRhs k (fun i => t i + 1) := by
    rw [Nat.mul_comm (3 ^ k) (b 0)] at hun
    simpa [cycleRhs] using hun
  have hsub :
      b 0 * 2 ^ (k + sumBelow k t) - b 0 * 3 ^ k =
        cycleRhs k (fun i => t i + 1) := by
    rw [hun']
    exact Nat.add_sub_cancel_left _ _
  calc
    (2 ^ (k + sumBelow k t) - 3 ^ k) * b 0
        = b 0 * (2 ^ (k + sumBelow k t) - 3 ^ k) := by rw [Nat.mul_comm]
    _ = b 0 * 2 ^ (k + sumBelow k t) - b 0 * 3 ^ k := by rw [Nat.mul_sub]
    _ = cycleRhs k (fun i => t i + 1) := hsub

theorem odd_run_rhs_pos (k : Nat) (hk : 0 < k) (t : Nat → Nat) :
    0 < cycleRhs k (fun i => t i + 1) :=
  cycleRhs_pos hk _

theorem even_step_eq {n : Nat} (h : n % 2 = 0) : step n = n / 2 := by
  simp [step, h]

theorem iter_halves (t m : Nat) (h : ∀ j, j < t → iter step j m % 2 = 0) :
    iter step t m * 2 ^ t = m := by
  induction t generalizing m with
  | zero => simp [iter]
  | succ t ih =>
      have hm0 : m % 2 = 0 := h 0 (Nat.zero_lt_succ t)
      have hstep : step m = m / 2 := even_step_eq hm0
      have htail : ∀ j, j < t → iter step j (step m) % 2 = 0 := by
        intro j hj
        have hjt : iter step (j + 1) m % 2 = 0 := h (j + 1) (Nat.succ_lt_succ hj)
        simpa [iter] using hjt
      have ih' := ih (step m) htail
      calc
        iter step (t + 1) m * 2 ^ (t + 1)
            = iter step t (step m) * (2 ^ t * 2) := by simp [iter, Nat.pow_succ]
        _ = iter step t (step m) * 2 ^ t * 2 := by rw [← Nat.mul_assoc]
        _ = step m * 2 := by rw [ih']
        _ = m / 2 * 2 := by rw [hstep]
        _ = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm0)

theorem odd_step_double {a : Nat} (ha : a % 2 = 1) : step a * 2 = 3 * a + 1 := by
  have hne : ¬ a % 2 = 0 := by omega
  simp [step, hne]
  have hd : (3 * a + 1) % 2 = 0 := by omega
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)

theorem odd_then_even_mul (a t : Nat) (ha : a % 2 = 1)
    (he : ∀ j, 0 < j → j ≤ t → iter step j a % 2 = 0) :
    iter step (t + 1) a * 2 ^ (t + 1) = 3 * a + 1 := by
  have hhalve : iter step t (step a) * 2 ^ t = step a := by
    apply iter_halves
    intro j hj
    have hjt : iter step (j + 1) a % 2 = 0 := he (j + 1) (by omega) (by omega)
    simpa [iter] using hjt
  calc
    iter step (t + 1) a * 2 ^ (t + 1)
        = iter step t (step a) * (2 ^ t * 2) := by simp [iter, Nat.pow_succ]
    _ = iter step t (step a) * 2 ^ t * 2 := by rw [← Nat.mul_assoc]
    _ = step a * 2 := by rw [hhalve]
    _ = 3 * a + 1 := odd_step_double ha

theorem cyc_run_formula {L : Nat} (c : ShortcutCycle L) (i : Fin L) (d : Nat)
    (hd0 : 0 < d) (ha : c.x i % 2 = 1)
    (hev : ∀ e, 0 < e → e < d → c.x (cycAdd c.hL i e) % 2 = 0) :
    c.x (cycAdd c.hL i d) * 2 ^ d = 3 * c.x i + 1 := by
  have he : ∀ j, 0 < j → j ≤ d - 1 → iter step j (c.x i) % 2 = 0 := by
    intro j hj1 hj2
    have hj : j < d := by omega
    rw [← x_cycAdd]
    exact hev j hj1 hj
  have hmul := odd_then_even_mul (c.x i) (d - 1) ha he
  have hd : (d - 1) + 1 = d := by omega
  simpa [hd, x_cycAdd] using hmul

theorem all_even_head_zero {L : Nat} (c : ShortcutCycle L)
    (he : ∀ i, c.x i % 2 = 0) : c.x ⟨0, c.hL⟩ = 0 := by
  have hev : ∀ j, j < L → iter step j (c.x ⟨0, c.hL⟩) % 2 = 0 := by
    intro j hj
    rw [← x_cycAdd]
    exact he _
  have hmul := iter_halves L (c.x ⟨0, c.hL⟩) hev
  rw [c.iter_period] at hmul
  have hL : 1 ≤ L := c.hL
  have hpow : 2 ≤ 2 ^ L := by
    have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    simpa using this
  have hle : c.x ⟨0, c.hL⟩ * 2 ≤ c.x ⟨0, c.hL⟩ * 2 ^ L :=
    Nat.mul_le_mul_left _ hpow
  rw [hmul] at hle
  omega

/-- 正闭轨必有奇数项。全偶数会在除以 `2^L` 后严格变小，不能闭合。 -/
theorem positive_cycle_has_odd_term {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) : ∃ i, c.x i % 2 = 1 :=
  Classical.byContradiction fun hnone => by
    have he : ∀ i, c.x i % 2 = 0 := by
      intro i
      rcases Nat.mod_two_eq_zero_or_one (c.x i) with h | h
      · exact h
      · exact (hnone ⟨i, h⟩).elim
    have hz := all_even_head_zero c he
    exact (Nat.ne_of_lt (hpos ⟨0, c.hL⟩)).symm hz

theorem mul_eq_one {a b : Nat} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  have ha : a ≠ 0 := by
    intro hz
    simp [hz] at h
  have hb : b ≠ 0 := by
    intro hz
    simp [hz] at h
  have ha1 : a ≤ 1 := by
    have hb1 : 1 ≤ b := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hb)
    have : a * 1 ≤ a * b := Nat.mul_le_mul_left a hb1
    rw [Nat.mul_one, h] at this
    exact this
  have haeq : a = 1 := by omega
  subst haeq
  simp at h
  exact ⟨rfl, h⟩

theorem two_pow_eq_four {L : Nat} (h : 2 ^ L = 4) : L = 2 := by
  have hle : L ≤ 2 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 (by simpa [show (2 ^ 2 = 4) by decide] using Nat.le_of_eq h)
  have hge : 2 ≤ L :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 (by simpa [show (2 ^ 2 = 4) by decide] using Nat.le_of_eq h.symm)
  omega

/-- 恰有一个奇数的正闭轨只能是 `1 → 2 → 1` 或其旋转。 -/
theorem positive_cycle_one_odd {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (i : Fin L) (hi : c.x i % 2 = 1)
    (honly : ∀ k, c.x k % 2 = 1 → k = i) :
    L = 2 ∧ c.x i = 1 ∧ c.x (cycNext c.hL i) = 2 := by
  have hev : ∀ e, 0 < e → e < L → c.x (cycAdd c.hL i e) % 2 = 0 := by
    intro e he0 heL
    rcases Nat.mod_two_eq_zero_or_one (c.x (cycAdd c.hL i e)) with h | h
    · exact h
    · have hk := honly _ h
      have hdist : e = 0 := by
        have hcancel := cycAdd_left_cancel c.hL i heL c.hL
        have hid : cycAdd c.hL i e = cycAdd c.hL i 0 := by
          rw [cycAdd_zero]
          exact hk
        exact hcancel hid
      omega
  have hLpos : 0 < L := c.hL
  have hmul := cyc_run_formula c i L hLpos hi hev
  rw [cycAdd_period] at hmul
  let b : Nat → Nat := fun n => if n = 0 then c.x i else c.x i
  let t : Nat → Nat := fun n => if n = 0 then L - 1 else 0
  have hrel : ∀ r, r < 1 → b (r + 1) * 2 ^ (t r + 1) = 3 * b r + 1 := by
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp [b, t, hmul, show (L - 1) + 1 = L by omega]
  have hclose : b 1 = b 0 := by simp [b]
  have hb : 0 < b 0 := by simpa [b] using hpos i
  have hform := odd_run_formula 1 (by decide) b t hrel hclose hb
  have hsum : 1 + sumBelow 1 t = L := by
    simp [sumBelow, t]
    omega
  have hrhs : cycleRhs 1 (fun n => t n + 1) = 1 := cycleRhs_one _
  rw [hsum, hrhs] at hform
  have hfac := mul_eq_one hform
  have hpow : 2 ^ L = 4 := by omega
  have hL : L = 2 := two_pow_eq_four hpow
  have ha : c.x i = 1 := hfac.2
  have hnext : c.x (cycNext c.hL i) = step (c.x i) := (c.stepSucc i).symm
  rw [ha] at hnext
  have hstep : step 1 = 2 := by decide
  exact ⟨hL, ha, hnext.trans hstep⟩

/-- 长度 4、两段奇数间隙的三种候选都构不成正周期。这是可判定的有限检查。 -/
theorem two_odd_length_four_decide :
    ((3 + 2 ^ 1) % (2 ^ 4 - 9) ≠ 0) ∧
    ((3 + 2 ^ 3) % (2 ^ 4 - 9) ≠ 0) ∧
    (3 + 2 ^ 2) / (2 ^ 4 - 9) = 1 := by
  decide

theorem no_positive_cycle_with_two_odds {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (i j : Fin L) (hij : i ≠ j)
    (hi : c.x i % 2 = 1) (hj : c.x j % 2 = 1)
    (honly : ∀ k, c.x k % 2 = 1 → k = i ∨ k = j) : False := by
  let d := finDist i j
  have hd0 : 0 < d := finDist_pos_of_ne c.hL i j hij
  have hdL : d < L := finDist_lt c.hL i j
  have hjadd : cycAdd c.hL i d = j := cycAdd_finDist c.hL i j
  have hrev : finDist j i = L - d := by
    have hadd := finDist_add_rev c.hL i j hij
    have hle : d ≤ L := Nat.le_of_lt hdL
    omega
  have hev_from_i : ∀ e, 0 < e → e < L → e ≠ d → c.x (cycAdd c.hL i e) % 2 = 0 := by
    intro e he0 heL hned
    rcases Nat.mod_two_eq_zero_or_one (c.x (cycAdd c.hL i e)) with h | h
    · exact h
    · have hk := honly _ h
      rcases hk with hk | hk
      · have he0' : e = 0 := by
          have hid : cycAdd c.hL i e = cycAdd c.hL i 0 := by
            rw [cycAdd_zero]
            exact hk
          exact cycAdd_left_cancel c.hL i heL c.hL hid
        omega
      · have hed : e = d := by
          have hid : cycAdd c.hL i e = cycAdd c.hL i d := by rw [hjadd, hk]
          exact cycAdd_left_cancel c.hL i heL hdL hid
        exact (hned hed).elim
  have hev1 : ∀ e, 0 < e → e < d → c.x (cycAdd c.hL i e) % 2 = 0 := by
    intro e he0 hed
    exact hev_from_i e he0 (Nat.lt_trans hed hdL) (by omega)
  have hmul1 := cyc_run_formula c i d hd0 hi hev1
  rw [hjadd] at hmul1
  have hgap2 : 0 < L - d := by
    have hposd : 0 < finDist j i := finDist_pos_of_ne c.hL j i (Ne.symm hij)
    rw [hrev] at hposd
    exact hposd
  have hev2 : ∀ e, 0 < e → e < L - d → c.x (cycAdd c.hL j e) % 2 = 0 := by
    intro e he0 hegap
    have he' : d + e < L := by omega
    have hne_d : d + e ≠ d := by omega
    have hidx : cycAdd c.hL j e = cycAdd c.hL i (d + e) := by
      simpa [hjadd] using (cycAdd_add c.hL i d e).symm
    rw [hidx]
    exact hev_from_i (d + e) (by omega) he' hne_d
  have hmul2 := cyc_run_formula c j (L - d) hgap2 hj hev2
  have hback : cycAdd c.hL j (L - d) = i := by
    rw [← hrev]
    exact cycAdd_finDist c.hL j i
  rw [hback] at hmul2
  let b : Nat → Nat := fun n => if n = 0 then c.x i else if n = 1 then c.x j else c.x i
  let t : Nat → Nat := fun n => if n = 0 then d - 1 else L - d - 1
  have ht0 : t 0 + 1 = d := by simp [t]; omega
  have ht1 : t 1 + 1 = L - d := by simp [t]; omega
  have hrel : ∀ r, r < 2 → b (r + 1) * 2 ^ (t r + 1) = 3 * b r + 1 := by
    intro r hr
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl
    · simp [b, ht0, hmul1]
    · simp [b, ht1, hmul2]
  have hclose : b 2 = b 0 := by simp [b]
  have hb : 0 < b 0 := by simpa [b] using hpos i
  have hform := odd_run_formula 2 (by decide) b t hrel hclose hb
  have hS : 2 + sumBelow 2 t = L := by
    simp [sumBelow, t]
    omega
  have hrhs : cycleRhs 2 (fun n => t n + 1) = 3 + 2 ^ d := by
    unfold cycleRhs
    rw [sumBelow_succ, sumBelow_succ, sumBelow_zero, Nat.zero_add]
    have hσ0 : sigma (fun n => t n + 1) 0 = 0 := rfl
    have hσ1 : sigma (fun n => t n + 1) 1 = d := by
      rw [sigma, hσ0, ht0, Nat.zero_add]
    rw [hσ0, hσ1]
    have h0 : 3 ^ (2 - 1 - 0) * 2 ^ 0 = 3 := by decide
    have h1 : 3 ^ (2 - 1 - 1) * 2 ^ d = 2 ^ d := by
      have hc : 3 ^ (2 - 1 - 1) = 1 := by decide
      rw [hc, Nat.one_mul]
    rw [h0, h1]
  rw [hS, hrhs] at hform
  have ha : 0 < c.x i := hpos i
  have hcases : L ≤ 3 ∨ L = 4 ∨ 5 ≤ L := by omega
  rcases hcases with hsmall | hfour | hbig
  · have hL2 : L = 2 ∨ L = 3 := by omega
    rcases hL2 with rfl | rfl
    · have hden : 2 ^ 2 - 9 = 0 := by decide
      rw [hden, Nat.zero_mul] at hform
      exact Nat.ne_of_lt (Nat.add_pos_left (by decide : 0 < 3) (2 ^ d)) hform
    · have hden : 2 ^ 3 - 9 = 0 := by decide
      rw [hden, Nat.zero_mul] at hform
      exact Nat.ne_of_lt (Nat.add_pos_left (by decide : 0 < 3) (2 ^ d)) hform
  · have hd3 : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd3 with hd | hd | hd
    · have hdec := two_odd_length_four_decide.1
      have hform' : (2 ^ 4 - 9) * c.x i = 3 + 2 ^ 1 := by
        simpa [hfour, hd] using hform
      have hdiv : (2 ^ 4 - 9) ∣ (3 + 2 ^ 1) :=
        ⟨c.x i, hform'.symm⟩
      exact hdec (Nat.mod_eq_zero_of_dvd hdiv)
    · have hquot := two_odd_length_four_decide.2.2
      have hden : 2 ^ 4 - 9 = 7 := by decide
      have hrhs' : 3 + 2 ^ 2 = 7 := by decide
      have hform' : 7 * c.x i = 7 := by
        simpa [hfour, hd, hden, hrhs'] using hform
      have ha1 : c.x i = 1 := by omega
      have hmulj : c.x j * 4 = 4 := by
        simpa [hd, ha1] using hmul1
      have hj1 : c.x j = 1 := by omega
      exact c.pairwise i j hij (by rw [ha1, hj1])
    · have hdec := two_odd_length_four_decide.2.1
      have hform' : (2 ^ 4 - 9) * c.x i = 3 + 2 ^ 3 := by
        simpa [hfour, hd] using hform
      have hdiv : (2 ^ 4 - 9) ∣ (3 + 2 ^ 3) :=
        ⟨c.x i, hform'.symm⟩
      exact hdec (Nat.mod_eq_zero_of_dvd hdiv)
  · have hdle : d ≤ L - 1 := by omega
    have hpow : 2 ^ d ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) hdle
    have hrhs_le : 3 + 2 ^ d ≤ 3 + 2 ^ (L - 1) := Nat.add_le_add_left hpow 3
    have hbase : 16 ≤ 2 ^ (L - 1) := by
      have h4 : 4 ≤ L - 1 := by omega
      have : 2 ^ 4 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) h4
      simpa using this
    have hdouble : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
      have hL' : (L - 1) + 1 = L := by omega
      calc
        2 ^ L = 2 ^ ((L - 1) + 1) := by rw [hL']
        _ = 2 ^ (L - 1) * 2 := by rw [Nat.pow_succ]
        _ = 2 ^ (L - 1) + 2 ^ (L - 1) := by rw [Nat.mul_two]
    have h13 : 13 ≤ 2 ^ (L - 1) := by omega
    have hsum : 2 ^ (L - 1) + 13 ≤ 2 ^ L := by
      rw [hdouble]
      exact Nat.add_le_add_left h13 _
    have h9 : 9 ≤ 2 ^ L := by
      have : 2 ^ 4 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ L)
      have : (16 : Nat) ≤ 2 ^ L := by simpa using this
      omega
    have hden_ge : 3 + 2 ^ (L - 1) + 1 ≤ 2 ^ L - 9 := by
      have htarget : (3 + 2 ^ (L - 1) + 1) + 9 ≤ 2 ^ L := by omega
      exact (Nat.le_sub_iff_add_le h9).2 htarget
    have hlt : 3 + 2 ^ (L - 1) < 2 ^ L - 9 := hden_ge
    have hrhs_lt : 3 + 2 ^ d < 2 ^ L - 9 := Nat.lt_of_le_of_lt hrhs_le hlt
    have hden_le : 2 ^ L - 9 ≤ c.x i * (2 ^ L - 9) :=
      Nat.le_mul_of_pos_left _ ha
    rw [Nat.mul_comm (c.x i)] at hden_le
    have hform' : (2 ^ L - 9) * c.x i = 3 + 2 ^ d := hform
    rw [hform'] at hden_le
    omega

/-- 存在长度 2 的正周期 `1 → 2 → 1`。 -/
theorem exists_one_two_cycle :
    ∃ c : ShortcutCycle 2,
      c.x ⟨0, by decide⟩ = 1 ∧ c.x ⟨1, by decide⟩ = 2 := by
  refine ⟨{
    hL := by decide
    x := fun i => if i.val = 0 then 1 else 2
    stepSucc := ?_
    pairwise := ?_
  }, ?_, ?_⟩
  · intro i
    have hlt : i.val < 2 := i.isLt
    have hsplit : i.val = 0 ∨ i.val = 1 := by omega
    rcases hsplit with hv | hv
    · have hi : i = ⟨0, by decide⟩ := Fin.ext hv
      subst hi
      simp [step, cycNext]
    · have hi : i = ⟨1, by decide⟩ := Fin.ext hv
      subst hi
      simp [step, cycNext]
  · intro a b hab
    have ha : a.val < 2 := a.isLt
    have hb : b.val < 2 := b.isLt
    have ha' : a.val = 0 ∨ a.val = 1 := by omega
    have hb' : b.val = 0 ∨ b.val = 1 := by omega
    rcases ha' with ha0 | ha1
    · rcases hb' with hb0 | hb1
      · exact (hab (Fin.ext (ha0.trans hb0.symm))).elim
      · simp [ha0, hb1]
    · rcases hb' with hb0 | hb1
      · simp [ha1, hb0]
      · exact (hab (Fin.ext (ha1.trans hb1.symm))).elim
  · rfl
  · rfl

/-- 长度 `L = 2` 的正周期只有 `1 → 2 → 1` 和 `2 → 1 → 2`。 -/
theorem length_two_positive_cycle (c : ShortcutCycle 2) :
    (c.x ⟨0, by decide⟩ = 1 ∧ c.x ⟨1, by decide⟩ = 2) ∨
      (c.x ⟨0, by decide⟩ = 2 ∧ c.x ⟨1, by decide⟩ = 1) := by
  have hpos : ∀ i, 0 < c.x i := c.all_pos (by decide)
  have hodd := positive_cycle_has_odd_term c hpos
  let x := c.x ⟨0, by decide⟩
  let y := c.x ⟨1, by decide⟩
  have hxpos : 0 < x := hpos ⟨0, by decide⟩
  have hypos : 0 < y := hpos ⟨1, by decide⟩
  have hne : x ≠ y := c.pairwise ⟨0, by decide⟩ ⟨1, by decide⟩ (by
    intro h
    have hv : (0 : Nat) = 1 := by
      simpa using congrArg (fun z : Fin 2 => (z : Nat)) h
    omega)
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · have he : ∀ i, c.x i % 2 = 0 := by
        intro i
        have hlt : i.val < 2 := i.isLt
        have hsplit : i.val = 0 ∨ i.val = 1 := by omega
        rcases hsplit with hv | hv
        · have hi : i = ⟨0, by decide⟩ := Fin.ext hv
          simpa [hi, x] using hx
        · have hi : i = ⟨1, by decide⟩ := Fin.ext hv
          simpa [hi, y] using hy
      have hz := all_even_head_zero c he
      have hx0 : x = 0 := hz
      omega
    · have hi : c.x ⟨1, by decide⟩ % 2 = 1 := hy
      have honly : ∀ k, c.x k % 2 = 1 → k = ⟨1, by decide⟩ := by
        intro k hk
        have hlt : k.val < 2 := k.isLt
        have hsplit : k.val = 0 ∨ k.val = 1 := by omega
        rcases hsplit with hv | hv
        · have hk0 : k = ⟨0, by decide⟩ := Fin.ext hv
          rw [hk0] at hk
          omega
        · exact Fin.ext hv
      have htriv := positive_cycle_one_odd c hpos ⟨1, by decide⟩ hi honly
      have hnext : cycNext c.hL ⟨1, by decide⟩ = ⟨0, by decide⟩ := by
        ext
        simp [cycNext]
      have hy1 : y = 1 := by simpa [y] using htriv.2.1
      have hx2 : x = 2 := by simpa [x, hnext] using htriv.2.2
      exact Or.inr ⟨hx2, hy1⟩
  · rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · have honly : ∀ k, c.x k % 2 = 1 → k = ⟨0, by decide⟩ := by
        intro k hk
        have hlt : k.val < 2 := k.isLt
        have hsplit : k.val = 0 ∨ k.val = 1 := by omega
        rcases hsplit with hv | hv
        · exact Fin.ext hv
        · have hk1 : k = ⟨1, by decide⟩ := Fin.ext hv
          rw [hk1] at hk
          omega
      have htriv := positive_cycle_one_odd c hpos ⟨0, by decide⟩ hx honly
      have hnext : cycNext c.hL ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
        ext
        simp [cycNext]
      have hx1 : x = 1 := by simpa [x] using htriv.2.1
      have hy2 : y = 2 := by simpa [y, hnext] using htriv.2.2
      exact Or.inl ⟨hx1, hy2⟩
    · let b : Nat → Nat := fun n => if n % 2 = 0 then x else y
      let t : Nat → Nat := fun _ => 0
      have hstepx : y * 2 = 3 * x + 1 := by
        have hne0 : ¬ x % 2 = 0 := by omega
        have hs : step x = y := by
          have h := c.stepSucc ⟨0, by decide⟩
          have hn : cycNext c.hL ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
            ext
            simp [cycNext]
          simpa [hn, x, y] using h
        have hmul := odd_step_double hx
        rw [hs] at hmul
        exact hmul
      have hstepy : x * 2 = 3 * y + 1 := by
        have hs : step y = x := by
          have h := c.stepSucc ⟨1, by decide⟩
          have hn : cycNext c.hL ⟨1, by decide⟩ = ⟨0, by decide⟩ := by
            ext
            simp [cycNext]
          simpa [hn, x, y] using h
        have hmul := odd_step_double hy
        rw [hs] at hmul
        exact hmul
      have hrel : ∀ r, r < 2 → b (r + 1) * 2 ^ (t r + 1) = 3 * b r + 1 := by
        intro r hr
        have hr' : r = 0 ∨ r = 1 := by omega
        rcases hr' with rfl | rfl
        · simp [b, t, hstepx]
        · simp [b, t, hstepy]
      have hclose : b 2 = b 0 := by simp [b]
      have hb : 0 < b 0 := by simpa [b] using hxpos
      have hform := odd_run_formula 2 (by decide) b t hrel hclose hb
      have hrhs : cycleRhs 2 (fun n => t n + 1) = 5 := by
        unfold cycleRhs
        rw [sumBelow_succ, sumBelow_succ, sumBelow_zero, Nat.zero_add]
        have hσ0 : sigma (fun n => t n + 1) 0 = 0 := rfl
        have hσ1 : sigma (fun n => t n + 1) 1 = 1 := by
          rw [sigma, hσ0]
          simp [t]
        rw [hσ0, hσ1]
      have hS : 2 + sumBelow 2 t = 2 := by
        rw [sumBelow_succ, sumBelow_succ, sumBelow_zero]
        simp [t]
      rw [hS, hrhs] at hform
      have hden : 2 ^ 2 - 9 = 0 := by decide
      have hb0 : b 0 = x := by simp [b]
      rw [hden, hb0, Nat.zero_mul] at hform
      exact (Nat.ne_of_lt (by decide : (0 : Nat) < 5) hform).elim

/-- 奇数步至多两个的正闭轨只有 `1 → 2 → 1` 及其旋转。
    含 3 个或更多奇数步的正周期不在此定理范围内。 -/
theorem only_trivial_positive_cycle_at_most_two_odds {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i)
    (hatmost : ∀ i j k : Fin L,
      c.x i % 2 = 1 → c.x j % 2 = 1 → c.x k % 2 = 1 →
        i = j ∨ i = k ∨ j = k) :
    L = 2 ∧
      ((c.x ⟨0, c.hL⟩ = 1 ∧ c.x (cycNext c.hL ⟨0, c.hL⟩) = 2) ∨
        (c.x ⟨0, c.hL⟩ = 2 ∧ c.x (cycNext c.hL ⟨0, c.hL⟩) = 1)) := by
  obtain ⟨i, hi⟩ := positive_cycle_has_odd_term c hpos
  cases Classical.em (∃ j, j ≠ i ∧ c.x j % 2 = 1) with
  | inl hsecond =>
    obtain ⟨j, hjne, hj⟩ := hsecond
    have honly : ∀ k, c.x k % 2 = 1 → k = i ∨ k = j := by
      intro k hk
      apply Classical.byContradiction
      intro hnot
      have hki : k ≠ i := by
        intro h
        exact hnot (Or.inl h)
      have hkj : k ≠ j := by
        intro h
        exact hnot (Or.inr h)
      have hthree := hatmost i j k hi hj hk
      rcases hthree with h | h | h
      · exact hjne h.symm
      · exact hki h.symm
      · exact hkj h.symm
    exact False.elim (no_positive_cycle_with_two_odds c hpos i j hjne.symm hi hj honly)
  | inr hsecond =>
    have honly : ∀ k, c.x k % 2 = 1 → k = i := by
      intro k hk
      apply Classical.byContradiction
      intro hne
      exact hsecond ⟨k, hne, hk⟩
    have htriv := positive_cycle_one_odd c hpos i hi honly
    have hL : L = 2 := htriv.1
    subst hL
    have hsplit : i.val = 0 ∨ i.val = 1 := by
      have := i.isLt
      omega
    rcases hsplit with hv | hv
    · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hv
      have hnext : cycNext c.hL i = ⟨1, by decide⟩ := by
        rw [hi0]
        ext
        simp [cycNext]
      have hzero : cycNext c.hL ⟨0, c.hL⟩ = ⟨1, by decide⟩ := by
        ext
        simp [cycNext]
      have h0 : c.x ⟨0, c.hL⟩ = 1 := by simpa [hi0] using htriv.2.1
      have h1 : c.x (cycNext c.hL ⟨0, c.hL⟩) = 2 := by
        simpa [hzero, hnext] using htriv.2.2
      exact ⟨rfl, Or.inl ⟨h0, h1⟩⟩
    · have hi1 : i = ⟨1, by decide⟩ := Fin.ext hv
      have hnext : cycNext c.hL i = ⟨0, c.hL⟩ := by
        rw [hi1]
        ext
        simp [cycNext]
      have hzero : cycNext c.hL ⟨0, c.hL⟩ = ⟨1, by decide⟩ := by
        ext
        simp [cycNext]
      have h1 : c.x ⟨1, by decide⟩ = 1 := by simpa [hi1] using htriv.2.1
      have h0 : c.x ⟨0, c.hL⟩ = 2 := by simpa [hnext] using htriv.2.2
      have hnext0 : c.x (cycNext c.hL ⟨0, c.hL⟩) = 1 := by
        simpa [hzero] using h1
      exact ⟨rfl, Or.inr ⟨h0, hnext0⟩⟩

end CollatzResearch
