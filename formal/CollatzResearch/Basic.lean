import Lean.Elab.Tactic.Omega

/-!
Elementary foundations for Collatz research. No statement here claims the
Collatz conjecture. The convergence theorem is explicitly CONDITIONAL on
the eventual descent property that remains to be proved.
-/

namespace CollatzResearch

def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter f k (f n)

theorem iter_add (f : Nat → Nat) (a b n : Nat) :
    iter f (a + b) n = iter f b (iter f a n) := by
  induction a generalizing n with
  | zero => simp [iter]
  | succ a ih => simpa [Nat.succ_add, iter] using ih (f n)

theorem step_pos (n : Nat) (h : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega

theorem iter_pos (k n : Nat) (h : 0 < n) : 0 < iter step k n := by
  induction k generalizing n with
  | zero => simpa [iter] using h
  | succ k ih => exact ih (step n) (step_pos n h)

def ReachesOne (n : Nat) : Prop := ∃ k : Nat, iter step k n = 1

def EventualDescent : Prop :=
  ∀ n : Nat, 1 < n → ∃ k : Nat, iter step k n < n

theorem convergence_of_eventual_descent (descent : EventualDescent) :
    ∀ n : Nat, 0 < n → ReachesOne n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [iter, hn1]⟩
    · have hbig : 1 < n := by omega
      obtain ⟨k, hk⟩ := descent n hbig
      obtain ⟨j, hj⟩ := ih (iter step k n) hk (iter_pos k n hn)
      exact ⟨k + j, by rw [iter_add]; exact hj⟩

theorem eventual_descent_of_convergence
    (convergence : ∀ n : Nat, 0 < n → ReachesOne n) : EventualDescent := by
  intro n hn
  obtain ⟨k, hk⟩ := convergence n (by omega)
  exact ⟨k, by omega⟩

theorem convergence_iff_eventual_descent :
    (∀ n : Nat, 0 < n → ReachesOne n) ↔ EventualDescent := by
  exact ⟨eventual_descent_of_convergence, convergence_of_eventual_descent⟩

theorem even_family_step (m : Nat) : step (2 * m) = m := by
  simp only [step]
  split <;> omega

theorem odd_family_step (m : Nat) : step (2 * m + 1) = 3 * m + 2 := by
  simp only [step]
  split <;> omega

theorem class_one_mod_four (m : Nat) :
    iter step 2 (4 * m + 1) = 3 * m + 1 := by
  simp only [iter, step]
  split <;> split <;> omega

theorem class_one_mod_four_descends (m : Nat) (hm : 0 < m) :
    iter step 2 (4 * m + 1) < 4 * m + 1 := by
  rw [class_one_mod_four]
  omega

theorem class_three_mod_four_first_rises (m : Nat) :
    4 * m + 3 < step (4 * m + 3) := by
  simp only [step]
  split <;> omega

end CollatzResearch
