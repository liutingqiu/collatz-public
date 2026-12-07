import CollatzResearch.Syracuse

/-! Exact physical clocks, without an unconditional convergence premise. -/
namespace CollatzResearch.ExactTime

def rawCost (n : Nat) : Nat := if n % 2 = 0 then 1 else 2

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + oddCount k (step n)

def rawClock : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => rawCost n + rawClock k (step n)

theorem rawCost_bounds (n : Nat) : 1 ≤ rawCost n ∧ rawCost n ≤ 2 := by
  unfold rawCost
  split <;> omega

theorem oddCount_le (k n : Nat) : oddCount k n ≤ k := by
  induction k generalizing n with
  | zero => simp [oddCount]
  | succ k ih =>
    have h := ih (step n)
    simp only [oddCount]
    split <;> omega

theorem rawClock_eq (k n : Nat) : rawClock k n = k + oddCount k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [rawClock, oddCount]
    rw [ih]
    unfold rawCost
    split <;> omega

theorem rawClock_bounds (k n : Nat) : k ≤ rawClock k n ∧ rawClock k n ≤ 2 * k := by
  have h := oddCount_le k n
  rw [rawClock_eq]
  omega

theorem step_eq_raw_cost (n : Nat) : step n = iter raw (rawCost n) n := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · simp only [rawCost, he, if_pos rfl]
    change step n = raw n
    exact (raw_eq_step_of_even n he).symm
  · have hn : ¬ n % 2 = 0 := by omega
    simp only [rawCost, if_neg hn]
    exact step_eq_iter_raw_of_odd n ho

theorem exact_clock (k n : Nat) : iter raw (rawClock k n) n = iter step k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change iter raw (rawCost n + rawClock k (step n)) n = iter step k (step n)
    rw [iter_add, ← step_eq_raw_cost n]
    exact ih (step n)

theorem rawClock_add (a b n : Nat) :
    rawClock (a + b) n = rawClock a n + rawClock b (iter step a n) := by
  induction a generalizing n with
  | zero => simp [rawClock, iter]
  | succ a ih =>
    simp only [Nat.succ_add, rawClock, iter]
    rw [ih]
    omega

theorem rawClock_succ (k n : Nat) :
    rawClock (k + 1) n = rawClock k n + rawCost (iter step k n) := by
  rw [rawClock_add]
  simp [rawClock]

theorem rawClock_mono (a b n : Nat) (h : a ≤ b) : rawClock a n ≤ rawClock b n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd, rawClock_add]
  omega

theorem rawClock_strict (a b n : Nat) (h : a < b) : rawClock a n < rawClock b n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  have hdpos : 0 < d := by omega
  have hb := rawClock_bounds d (iter step a n)
  rw [hd, rawClock_add]
  omega

theorem rawClock_lt_reflect (a b n : Nat) (h : rawClock a n < rawClock b n) : a < b := by
  by_cases hba : b ≤ a
  · have hm := rawClock_mono b a n hba
    omega
  · omega

theorem raw_time_decomposition (s n : Nat) :
    ∃ k, s = rawClock k n ∨
      (s = rawClock k n + 1 ∧ iter step k n % 2 = 1) := by
  induction s with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ s ih =>
    obtain ⟨k, hk | ⟨hk, ho⟩⟩ := ih
    · rcases Nat.mod_two_eq_zero_or_one (iter step k n) with he | ho
      · refine ⟨k + 1, Or.inl ?_⟩
        have hc : rawCost (iter step k n) = 1 := by simp [rawCost, he]
        rw [rawClock_succ, hc]
        omega
      · exact ⟨k, Or.inr ⟨by omega, ho⟩⟩
    · refine ⟨k + 1, Or.inl ?_⟩
      have hc : rawCost (iter step k n) = 2 := by
        unfold rawCost
        rw [if_neg (by omega)]
      rw [rawClock_succ, hc]
      omega

theorem inserted_peak (k n : Nat) (ho : iter step k n % 2 = 1) :
    iter raw (rawClock k n + 1) n = 3 * iter step k n + 1 := by
  rw [iter_succ_right, exact_clock]
  exact raw_of_odd _ ho

theorem first_descent_exact (t n : Nat)
    (hbefore : ∀ j, j < t → n ≤ iter step j n)
    (hend : iter step t n < n) :
    (∀ s, s < rawClock t n → n ≤ iter raw s n) ∧
      iter raw (rawClock t n) n < n := by
  constructor
  · intro s hs
    obtain ⟨j, hb | ⟨hp, ho⟩⟩ := raw_time_decomposition s n
    · have hj : j < t := rawClock_lt_reflect j t n (by omega)
      rw [hb, exact_clock]
      exact hbefore j hj
    · have hj : j < t := rawClock_lt_reflect j t n (by omega)
      have hfloor := hbefore j hj
      rw [hp, inserted_peak j n ho]
      omega
  · rw [exact_clock]
    exact hend

theorem first_one_exact (t n : Nat)
    (hbefore : ∀ j, j < t → iter step j n ≠ 1)
    (hend : iter step t n = 1) :
    (∀ s, s < rawClock t n → iter raw s n ≠ 1) ∧
      iter raw (rawClock t n) n = 1 := by
  constructor
  · intro s hs
    obtain ⟨j, hb | ⟨hp, ho⟩⟩ := raw_time_decomposition s n
    · have hj : j < t := rawClock_lt_reflect j t n (by omega)
      rw [hb, exact_clock]
      exact hbefore j hj
    · rw [hp, inserted_peak j n ho]
      omega
  · rw [exact_clock]
    exact hend

theorem raw_convergence_of_descent (h : EventualDescent) :
    ∀ n, 0 < n → rawReachesOne n := by
  intro n hn
  exact rawReachesOne_of_reachesOne n (convergence_of_eventual_descent h n hn)

theorem global_raw_shortcut_equivalence :
    (∀ n, 0 < n → rawReachesOne n) ↔ (∀ n, 0 < n → ReachesOne n) := by
  constructor
  · intro h n hn
    exact (rawReachesOne_iff_reachesOne n hn).mp (h n hn)
  · intro h n hn
    exact (rawReachesOne_iff_reachesOne n hn).mpr (h n hn)

end CollatzResearch.ExactTime
