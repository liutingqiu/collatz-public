import CollatzResearch.Basic

/-!
Elementary Syracuse facts for the shortcut map `step`.

Nothing in this file is a proof of the Collatz conjecture. `EventualDescent`
stays an open hypothesis; the theorems below only record parity, the odd
normal form, the m-step seed identity, one numerical descent test, and the
equivalence of the shortcut with the original Collatz map.
-/

namespace CollatzResearch

/-- The 2-adic valuation. `v2 0 = 0` by convention; lemmas about the odd part
assume a positive argument. -/
def v2 (n : Nat) : Nat :=
  if n = 0 ∨ n % 2 = 1 then
    0
  else
    v2 (n / 2) + 1
decreasing_by
  refine Nat.div_lt_self ?_ (by decide)
  have hne : n ≠ 0 := by
    intro hz
    exact absurd (Or.inl hz) ‹¬ (n = 0 ∨ n % 2 = 1)›
  exact Nat.pos_of_ne_zero hne

theorem v2_zero : v2 0 = 0 := by
  rw [v2.eq_def]
  simp

theorem v2_odd {n : Nat} (h : n % 2 = 1) : v2 n = 0 := by
  rw [v2.eq_def]
  simp [Or.inr h]

theorem v2_even {n : Nat} (hn : 0 < n) (h : n % 2 = 0) : v2 n = v2 (n / 2) + 1 := by
  rw [v2.eq_def]
  have hnot : ¬ (n = 0 ∨ n % 2 = 1) := by
    intro hor
    rcases hor with hz | ho
    · omega
    · omega
  simp [hnot]

theorem pos_of_odd {n : Nat} (h : n % 2 = 1) : 0 < n := by
  omega

theorem mod_two_of_succ_mod_two {n : Nat} (h : (n + 1) % 2 = 0) : n % 2 = 1 := by
  omega

theorem two_pow_v2_dvd (n : Nat) : 2 ^ v2 n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [v2_zero]
      exact Nat.one_dvd 0
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · rw [v2_even hn he, Nat.pow_succ]
        have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
        have ih' : 2 ^ v2 (n / 2) ∣ n / 2 := ih (n / 2) hlt
        have hmul : 2 ^ v2 (n / 2) * 2 ∣ n / 2 * 2 := Nat.mul_dvd_mul_right ih' 2
        rwa [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he)] at hmul
      · rw [v2_odd ho, Nat.pow_zero]
        exact Nat.one_dvd n

theorem two_pow_v2_mul_div (n : Nat) : 2 ^ v2 n * (n / 2 ^ v2 n) = n :=
  Nat.mul_div_cancel' (two_pow_v2_dvd n)

/-- Remove every factor of two. For `n > 0` the result is a positive odd natural. -/
def oddPart (n : Nat) : Nat := n / 2 ^ v2 n

theorem oddPart_pos : ∀ n : Nat, 0 < n → 0 < oddPart n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have h2 : 2 ≤ n := by
        have : n ≠ 1 := by
          intro h1
          simp [h1] at he
        omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hpos : 0 < n / 2 := Nat.div_pos h2 (by decide)
      rw [oddPart, v2_even hn he, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      exact ih (n / 2) hlt hpos
    · rw [oddPart, v2_odd ho, Nat.pow_zero, Nat.div_one]
      exact hn

theorem oddPart_odd : ∀ n : Nat, 0 < n → oddPart n % 2 = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have h2 : 2 ≤ n := by
        have : n ≠ 1 := by
          intro h1
          simp [h1] at he
        omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hpos : 0 < n / 2 := Nat.div_pos h2 (by decide)
      rw [oddPart, v2_even hn he, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      exact ih (n / 2) hlt hpos
    · rw [oddPart, v2_odd ho, Nat.pow_zero, Nat.div_one]
      exact ho

theorem oddPart_spec (n : Nat) : n = 2 ^ v2 n * oddPart n := by
  simp [oddPart, two_pow_v2_mul_div]

/-- `m = v2(n + 1)` in the odd normal form `n = 2^m * q - 1`. -/
def oddShift (n : Nat) : Nat := v2 (n + 1)

/-- `q = (n + 1) / 2^m`, with `m = v2(n + 1)`. -/
def oddCore (n : Nat) : Nat := oddPart (n + 1)

theorem oddCore_odd (n : Nat) : oddCore n % 2 = 1 := by
  simpa [oddCore] using oddPart_odd (n + 1) (by omega)

theorem odd_normal_recover (n : Nat) : n = 2 ^ oddShift n * oddCore n - 1 := by
  have hmul : 2 ^ oddShift n * oddCore n = n + 1 := by
    simpa [oddShift, oddCore, oddPart] using two_pow_v2_mul_div (n + 1)
  calc
    n = (n + 1) - 1 := by omega
    _ = 2 ^ oddShift n * oddCore n - 1 := by rw [hmul]

theorem oddShift_pos {n : Nat} (ho : n % 2 = 1) : 1 ≤ oddShift n := by
  have he : (n + 1) % 2 = 0 := by omega
  have hp : 0 < n + 1 := by omega
  rw [oddShift, v2_even hp he]
  omega

theorem normal_form_positive_odd (m q : Nat) (hm : 1 ≤ m) (hq : q % 2 = 1) :
    0 < 2 ^ m * q - 1 ∧ (2 ^ m * q - 1) % 2 = 1 := by
  have hqpos : 0 < q := pos_of_odd hq
  have h2 : 2 ≤ 2 ^ m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hprod : 2 ≤ 2 ^ m * q := by
    have : 2 ^ m ≤ 2 ^ m * q := Nat.le_mul_of_pos_right (2 ^ m) hqpos
    omega
  have heven : (2 ^ m * q) % 2 = 0 := by
    have hmpos : 0 < m := by omega
    rw [Nat.mul_mod, (Nat.two_pow_mod_two_eq_zero).2 hmpos, Nat.zero_mul, Nat.zero_mod]
  have hsum : (2 ^ m * q - 1) + 1 = 2 ^ m * q := Nat.sub_add_cancel (by omega)
  have hmod : ((2 ^ m * q - 1) + 1) % 2 = 0 := by
    rw [hsum]
    exact heven
  refine ⟨?_, mod_two_of_succ_mod_two hmod⟩
  omega

/-- A positive odd natural is exactly a number of the form `2^m * q - 1`
with `m ≥ 1` and `q` odd. The witness is `m = v2(n + 1)` and
`q = (n + 1) / 2^m`. -/
theorem positive_odd_iff_normal (n : Nat) :
    (0 < n ∧ n % 2 = 1) ↔
      ∃ m, 1 ≤ m ∧ ∃ q, q % 2 = 1 ∧ n = 2 ^ m * q - 1 := by
  constructor
  · intro ⟨_hn, ho⟩
    exact ⟨oddShift n, oddShift_pos ho, oddCore n, oddCore_odd n, odd_normal_recover n⟩
  · intro ⟨m, hm, q, hq, hn⟩
    have ⟨hpos, hodd⟩ := normal_form_positive_odd m q hm hq
    rw [hn]
    exact ⟨hpos, hodd⟩

theorem even_step_lt (n : Nat) (hn : 1 < n) (he : n % 2 = 0) : step n < n := by
  unfold step
  rw [if_pos he]
  exact Nat.div_lt_self (by omega) (by decide)

/-- Eventual descent for every integer above 1 is equivalent to the same
statement restricted to odd integers, because every even `n > 1` drops at once. -/
def OddEventualDescent : Prop :=
  ∀ n : Nat, 1 < n → n % 2 = 1 → ∃ k : Nat, iter step k n < n

theorem eventual_descent_iff_odd : EventualDescent ↔ OddEventualDescent := by
  constructor
  · intro h n hn ho
    exact h n hn
  · intro h n hn
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · exact ⟨1, by simpa [iter] using even_step_lt n hn he⟩
    · exact h n hn ho

theorem syracuse_step (k q : Nat) (hq : 0 < q) :
    step (2 ^ (k + 1) * q - 1) = 2 ^ k * (3 * q) - 1 := by
  have hp : 0 < 2 ^ k * q := Nat.mul_pos (Nat.two_pow_pos k) hq
  have hseed : 2 ^ (k + 1) * q - 1 = 2 * (2 ^ k * q - 1) + 1 := by
    simp only [Nat.pow_succ]
    have hmul2 : 2 ^ k * 2 * q = 2 * (2 ^ k * q) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hmul2]
    omega
  rw [hseed, odd_family_step]
  have hmul : 2 ^ k * (3 * q) = 3 * (2 ^ k * q) := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hmul]
  omega

/-- `m` successive shortcut steps send `2^m * q - 1` to `3^m * q - 1`. -/
theorem syracuse_iter (m q : Nat) (hodd : q % 2 = 1) :
    iter step m (2 ^ m * q - 1) = 3 ^ m * q - 1 := by
  induction m generalizing q with
  | zero =>
    simp [iter, Nat.pow_zero, Nat.one_mul]
  | succ m ih =>
    have hq : 0 < q := pos_of_odd hodd
    simp only [iter]
    rw [syracuse_step m q hq]
    have h3 : (3 * q) % 2 = 1 := by
      rw [Nat.mul_mod, hodd]
    rw [ih (3 * q) h3, Nat.pow_succ, Nat.mul_assoc]

/-- While `k ≤ v2 t`, every shortcut step is division by two. -/
theorem iter_step_pow_div (k t : Nat) (hk : k ≤ v2 t) :
    iter step k t = t / 2 ^ k := by
  induction k generalizing t with
  | zero =>
    simp [iter]
  | succ k ih =>
    have hk1 : 0 < v2 t := by omega
    have ht : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [v2_zero] at hk1
      · exact ht
    have he : t % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one t with he | ho
      · exact he
      · rw [v2_odd ho] at hk1
        omega
    have hv : v2 t = v2 (t / 2) + 1 := v2_even ht he
    have hk' : k ≤ v2 (t / 2) := by omega
    have hstep : step t = t / 2 := by
      unfold step
      rw [if_pos he]
    simp only [iter]
    rw [hstep, ih (t / 2) hk', Nat.div_div_eq_div_mul, ← Nat.pow_add_one']

theorem sub_one_lt_sub {x y z : Nat} (hx : 1 ≤ x) (hz : z ≤ y) (h : x + z < y + 1) :
    x - 1 < y - z := by
  omega

theorem add_lt_of_sub_lt {a b y : Nat} (hb : 1 ≤ b) (ha : a ≤ y) (h : b - 1 < y - a) :
    a + b < y + 1 := by
  omega

/-- One-step descent test. With `ρ = v2(3^m * q - 1)` and
`N = (3^m * q - 1) / 2^ρ`, the two numerical inequalities force `N` to be a
positive odd natural strictly below the seed `2^m * q - 1`. -/
theorem one_descent (m q : Nat) (hq : 0 < q)
    (hpow : 3 ^ m < 2 ^ (m + v2 (3 ^ m * q - 1)))
    (hcoef : 2 ^ v2 (3 ^ m * q - 1) - 1 <
      q * (2 ^ (m + v2 (3 ^ m * q - 1)) - 3 ^ m)) :
    let t := 3 ^ m * q - 1
    let N := oddPart t
    0 < N ∧ N % 2 = 1 ∧ N < 2 ^ m * q - 1 := by
  let t := 3 ^ m * q - 1
  let ρ := v2 t
  change 0 < oddPart t ∧ oddPart t % 2 = 1 ∧ oddPart t < 2 ^ m * q - 1
  have h3 : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have hprodPos : 0 < 3 ^ m * q := Nat.mul_pos h3 hq
  have hdisj : 3 ^ m * q = 1 ∨ 1 < 3 ^ m * q := by omega
  have htpos : 0 < t := by
    rcases hdisj with heq | hlt
    · have hm0 : m = 0 ∧ q = 1 := by
        cases m with
        | zero =>
          simp at heq
          exact ⟨rfl, heq⟩
        | succ m =>
          have hone : 1 ≤ 3 ^ m := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
          have hge : 3 ≤ 3 ^ (m + 1) := by
            have : 1 * 3 ≤ 3 ^ m * 3 := Nat.mul_le_mul_right 3 hone
            simpa [Nat.one_mul, Nat.pow_succ] using this
          have hbig : 3 ≤ 3 ^ (Nat.succ m) * q :=
            Nat.le_trans hge (Nat.le_mul_of_pos_right _ hq)
          simp [heq] at hbig
      rcases hm0 with ⟨rfl, rfl⟩
      simp [v2_zero, Nat.pow_zero] at hpow
    · rw [show t = 3 ^ m * q - 1 from rfl]
      omega
  have hNpos : 0 < oddPart t := oddPart_pos t htpos
  have hNodd : oddPart t % 2 = 1 := oddPart_odd t htpos
  have hAle : 3 ^ m ≤ 2 ^ (m + ρ) := Nat.le_of_lt hpow
  have hsplit : 2 ^ (m + ρ) = 2 ^ m * 2 ^ ρ := Nat.pow_add 2 m ρ
  have hBpos : 1 ≤ 2 ^ ρ := Nat.succ_le_of_lt (Nat.two_pow_pos ρ)
  have hY : 2 ^ ρ ≤ 2 ^ (m + ρ) * q := by
    have hmul : 2 ^ ρ ≤ 2 ^ ρ * (2 ^ m * q) :=
      Nat.le_mul_of_pos_right (2 ^ ρ) (Nat.mul_pos (Nat.two_pow_pos m) hq)
    calc
      2 ^ ρ ≤ 2 ^ ρ * (2 ^ m * q) := hmul
      _ = 2 ^ m * 2 ^ ρ * q := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 2 ^ (m + ρ) * q := by rw [← hsplit]
  have hdiff : q * (2 ^ (m + ρ) - 3 ^ m) = 2 ^ (m + ρ) * q - 3 ^ m * q := by
    rw [Nat.mul_sub, Nat.mul_comm q (2 ^ (m + ρ)), Nat.mul_comm q (3 ^ m)]
  have hAleq : 3 ^ m * q ≤ 2 ^ (m + ρ) * q := Nat.mul_le_mul_right q hAle
  have hcoef' : 2 ^ ρ - 1 < 2 ^ (m + ρ) * q - 3 ^ m * q := by
    rwa [hdiff] at hcoef
  have hadd : 3 ^ m * q + 2 ^ ρ < 2 ^ (m + ρ) * q + 1 :=
    add_lt_of_sub_lt hBpos hAleq hcoef'
  have hx : 1 ≤ 3 ^ m * q := Nat.succ_le_of_lt hprodPos
  have hsub : 3 ^ m * q - 1 < 2 ^ (m + ρ) * q - 2 ^ ρ :=
    sub_one_lt_sub hx hY hadd
  have hmulPow : 2 ^ ρ * (2 ^ m * q) = 2 ^ (m + ρ) * q := by
    calc
      2 ^ ρ * (2 ^ m * q) = 2 ^ ρ * 2 ^ m * q := by rw [← Nat.mul_assoc]
      _ = 2 ^ m * 2 ^ ρ * q := by rw [Nat.mul_comm (2 ^ ρ) (2 ^ m)]
      _ = 2 ^ (m + ρ) * q := by rw [← hsplit]
  have hprod : 2 ^ ρ * (2 ^ m * q - 1) = 2 ^ (m + ρ) * q - 2 ^ ρ := by
    rw [Nat.mul_sub, Nat.mul_one, hmulPow]
  have hlt : t < 2 ^ ρ * (2 ^ m * q - 1) := by
    have : t = 3 ^ m * q - 1 := rfl
    rw [this, hprod]
    exact hsub
  have hdiv : oddPart t < 2 ^ m * q - 1 := by
    rw [oddPart]
    refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos ρ)).2 ?_
    rw [Nat.mul_comm]
    exact hlt
  exact ⟨hNpos, hNodd, hdiv⟩

/-- After the m seed steps, `ρ` further halvings reach the odd part. -/
theorem syracuse_to_oddPart (m q : Nat) (hodd : q % 2 = 1) :
    iter step (m + v2 (3 ^ m * q - 1)) (2 ^ m * q - 1) =
      oddPart (3 ^ m * q - 1) := by
  rw [iter_add, syracuse_iter m q hodd, iter_step_pow_div, oddPart]
  exact Nat.le_refl _

/-- Original Collatz map: halve an even number, and send an odd number to `3n + 1`. -/
def raw (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def rawReachesOne (n : Nat) : Prop := ∃ k : Nat, iter raw k n = 1

theorem raw_pos (n : Nat) (hn : 0 < n) : 0 < raw n := by
  unfold raw
  split <;> omega

theorem raw_eq_step_of_even (n : Nat) (he : n % 2 = 0) : raw n = step n := by
  unfold raw step
  rw [if_pos he, if_pos he]

theorem raw_of_odd (n : Nat) (ho : n % 2 = 1) : raw n = 3 * n + 1 := by
  unfold raw
  rw [if_neg]
  rw [ho]
  decide

theorem raw_odd_even (n : Nat) (ho : n % 2 = 1) : raw n % 2 = 0 := by
  rw [raw_of_odd n ho]
  omega

/-- An odd shortcut step is two raw steps: `3n + 1`, which is even, then one halving. -/
theorem step_eq_iter_raw_of_odd (n : Nat) (ho : n % 2 = 1) : step n = iter raw 2 n := by
  have he : (3 * n + 1) % 2 = 0 := by omega
  simp only [iter, step]
  rw [if_neg]
  · rw [raw_of_odd n ho]
    unfold raw
    rw [if_pos he]
  · rw [ho]
    decide

theorem iter_succ_right (f : Nat → Nat) (k n : Nat) :
    iter f (k + 1) n = f (iter f k n) := by
  rw [iter_add]
  simp [iter]

theorem iter_step_simulated_by_raw (k n : Nat) :
    ∃ t : Nat, iter raw t n = iter step k n := by
  induction k generalizing n with
  | zero =>
    exact ⟨0, by simp [iter]⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih n
    rcases Nat.mod_two_eq_zero_or_one (iter step k n) with he | ho
    · refine ⟨t + 1, ?_⟩
      rw [iter_succ_right step k n, iter_add, ht]
      simp [iter]
      exact raw_eq_step_of_even _ he
    · refine ⟨t + 2, ?_⟩
      rw [iter_succ_right step k n, iter_add, ht]
      exact (step_eq_iter_raw_of_odd _ ho).symm

theorem reachesOne_of_rawReachesOne (n : Nat) (hn : 0 < n) (h : rawReachesOne n) :
    ReachesOne n := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing n with
  | zero =>
    simp [iter] at hk
    exact ⟨0, by simp [iter, hk]⟩
  | succ k ih =>
    have hk' : iter raw k (raw n) = 1 := by
      simpa [iter] using hk
    obtain ⟨j, hj⟩ := ih (raw n) (raw_pos n hn) hk'
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · refine ⟨j + 1, ?_⟩
      change iter step j (step n) = 1
      rw [← raw_eq_step_of_even n he]
      exact hj
    · cases j with
      | zero =>
        simp [iter, raw_of_odd n ho] at hj
        omega
      | succ j =>
        have hstep : step n = step (raw n) := by
          have hraw : raw n = 3 * n + 1 := raw_of_odd n ho
          have heven : (3 * n + 1) % 2 = 0 := by
            rw [← hraw]
            exact raw_odd_even n ho
          unfold step
          rw [if_neg (by rw [ho]; decide), hraw, if_pos heven]
        refine ⟨j + 1, ?_⟩
        change iter step j (step n) = 1
        rw [hstep]
        change iter step (j + 1) (raw n) = 1
        exact hj

theorem rawReachesOne_of_reachesOne (n : Nat) (h : ReachesOne n) : rawReachesOne n := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨t, ht⟩ := iter_step_simulated_by_raw k n
  exact ⟨t, ht.trans hk⟩

/-- Every positive integer reaches 1 under `raw` if and only if it reaches 1 under `step`. -/
theorem rawReachesOne_iff_reachesOne (n : Nat) (hn : 0 < n) :
    rawReachesOne n ↔ ReachesOne n :=
  ⟨reachesOne_of_rawReachesOne n hn, rawReachesOne_of_reachesOne n⟩

end CollatzResearch
