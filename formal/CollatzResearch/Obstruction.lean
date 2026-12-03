import CollatzResearch.Basic

/-! A kernel-checkable obstruction to any uniform finite descent bound.
    This does not assert that any positive orbit diverges. -/

namespace CollatzResearch

def seed (k q : Nat) : Nat := 2 ^ k * q - 1

theorem seed_step (k q : Nat) (hq : 0 < q) :
    step (seed (k + 1) q) = seed k (3 * q) := by
  have hp : 0 < 2 ^ k * q := Nat.mul_pos (Nat.two_pow_pos k) hq
  have hseed : seed (k + 1) q = 2 * (2 ^ k * q - 1) + 1 := by
    simp only [seed, Nat.pow_succ]
    have hmul2 : 2 ^ k * 2 * q = 2 * (2 ^ k * q) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hmul2]
    omega
  rw [hseed, odd_family_step]
  simp only [seed]
  have hmul : 2 ^ k * (3 * q) = 3 * (2 ^ k * q) := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hmul]
  omega

theorem seed_first_rises (k q : Nat) (hq : 0 < q) :
    seed (k + 1) q < step (seed (k + 1) q) := by
  rw [seed_step k q hq]
  have hp : 0 < 2 ^ k * q := Nat.mul_pos (Nat.two_pow_pos k) hq
  have hmul : 2 ^ k * (3 * q) = 3 * (2 ^ k * q) := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  simp only [seed, Nat.pow_succ]
  have hmul2 : 2 ^ k * 2 * q = 2 * (2 ^ k * q) := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hmul2]
  rw [hmul]
  omega

theorem seed_prefix_nondecreasing (k q : Nat) (hq : 0 < q) :
    ∀ j : Nat, j ≤ k → seed k q ≤ iter step j (seed k q) := by
  induction k generalizing q with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    simp [hj0, iter]
  | succ k ih =>
    intro j hj
    cases j with
    | zero => simp [iter]
    | succ j =>
      have hjk : j ≤ k := by omega
      have hp : 0 < 3 * q := by omega
      have hnext := ih (3 * q) hp j hjk
      have hfirst := seed_first_rises k q hq
      rw [seed_step k q hq] at hfirst
      simp only [iter]
      rw [seed_step k q hq]
      omega

theorem seed_prefix_strictly_above_start (k q j : Nat) (hq : 0 < q)
    (hjpos : 0 < j) (hjk : j ≤ k) :
    seed k q < iter step j (seed k q) := by
  cases k with
  | zero => omega
  | succ k =>
    cases j with
    | zero => omega
    | succ j =>
      have hp : 0 < 3 * q := by omega
      have hnext := seed_prefix_nondecreasing k (3 * q) hp j (by omega)
      have hfirst := seed_first_rises k q hq
      rw [seed_step k q hq] at hfirst
      simp only [iter]
      rw [seed_step k q hq]
      omega

theorem arbitrarily_long_nondescent (K : Nat) :
    ∃ n : Nat, 1 < n ∧ ∀ j : Nat, j ≤ K → n ≤ iter step j n := by
  refine ⟨seed (K + 1) 2, ?_, ?_⟩
  · have hp := Nat.two_pow_pos K
    simp only [seed, Nat.pow_succ]
    omega
  · intro j hj
    exact seed_prefix_nondecreasing (K + 1) 2 (by decide) j (by omega)

theorem no_uniform_descent_bound :
    ¬ ∃ K : Nat, ∀ n : Nat, 1 < n →
      ∃ j : Nat, j ≤ K ∧ iter step j n < n := by
  intro ⟨K, hK⟩
  obtain ⟨n, hn, hprefix⟩ := arbitrarily_long_nondescent K
  obtain ⟨j, hjK, hj⟩ := hK n hn
  have hge := hprefix j hjK
  omega

end CollatzResearch
