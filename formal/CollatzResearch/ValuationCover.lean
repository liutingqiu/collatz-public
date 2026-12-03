import CollatzResearch.Syracuse

/-!
What is actually left of Collatz, in a form Lean can check.

`oddShift n = 1` means `n ≡ 1 [MOD 4]`. Those odd numbers drop in two shortcut
steps. This file proves that, then proves a sufficient numeric test: if the
2-valuation `ρ` of `3^m q - 1` satisfies `2^ρ (2^m - 1) ≥ 3^m`, the odd part
of `3^m q - 1` is already strictly below `2^m q - 1`.

Together with `Basic.convergence_of_eventual_descent`, the original Collatz
map reaches 1 for every positive integer if and only if every odd `n > 1`
with `oddShift n ≥ 2` eventually steps strictly below itself. That remaining
statement is not proved here.
-/

namespace CollatzResearch

theorem odd_shift_one_descends (n : Nat) (hn : 1 < n) (ho : n % 2 = 1)
    (hs : oddShift n = 1) : iter step 2 n < n := by
  have hrec : n = 2 * oddCore n - 1 := by
    simpa [hs, Nat.pow_one] using odd_normal_recover n
  have hqodd : oddCore n % 2 = 1 := oddCore_odd n
  have hq : oddCore n = 2 * ((oddCore n - 1) / 2) + 1 := by omega
  let k : Nat := (oddCore n - 1) / 2
  have hn4 : n = 4 * k + 1 := by omega
  have hk : 0 < k := by omega
  rw [hn4]
  exact class_one_mod_four_descends k hk

/-- Odd eventual descent above shift 1 is the whole shortcut conjecture. -/
def ShiftAtLeastTwoDescent : Prop :=
  ∀ n : Nat, 1 < n → n % 2 = 1 → 2 ≤ oddShift n → ∃ k : Nat, iter step k n < n

theorem shift_at_least_two_of_eventual (h : EventualDescent) : ShiftAtLeastTwoDescent := by
  intro n hn _ _
  exact h n hn

theorem eventual_descent_of_shift_at_least_two (h : ShiftAtLeastTwoDescent) :
    EventualDescent := by
  rw [eventual_descent_iff_odd]
  intro n hn ho
  have hpos : 1 ≤ oddShift n := oddShift_pos ho
  by_cases hs : oddShift n = 1
  · exact ⟨2, odd_shift_one_descends n hn ho hs⟩
  · exact h n hn ho (by omega)

theorem eventual_descent_iff_shift_at_least_two :
    EventualDescent ↔ ShiftAtLeastTwoDescent :=
  ⟨shift_at_least_two_of_eventual, eventual_descent_of_shift_at_least_two⟩

/-- Original Collatz (`raw`) is the same remaining statement. -/
theorem raw_convergence_iff_shift_at_least_two :
    (∀ n : Nat, 0 < n → rawReachesOne n) ↔ ShiftAtLeastTwoDescent := by
  constructor
  · intro h
    refine shift_at_least_two_of_eventual ?_
    refine convergence_iff_eventual_descent.mp ?_
    intro n hn
    exact reachesOne_of_rawReachesOne n hn (h n hn)
  · intro h n hn
    have hconv : ∀ m : Nat, 0 < m → ReachesOne m :=
      convergence_of_eventual_descent (eventual_descent_of_shift_at_least_two h)
    exact rawReachesOne_of_reachesOne n (hconv n hn)

theorem pow_mul_sub_one_split (m ρ : Nat) :
    2 ^ ρ * (2 ^ m - 1) = 2 ^ (m + ρ) - 2 ^ ρ := by
  have hle : 1 ≤ 2 ^ m := Nat.succ_le_of_lt (Nat.two_pow_pos m)
  calc
    2 ^ ρ * (2 ^ m - 1) = 2 ^ ρ * 2 ^ m - 2 ^ ρ := by
      rw [Nat.mul_sub, Nat.mul_one]
    _ = 2 ^ (ρ + m) - 2 ^ ρ := by rw [Nat.pow_add]
    _ = 2 ^ (m + ρ) - 2 ^ ρ := by rw [Nat.add_comm ρ m]

theorem large_rho_descent (m q : Nat) (hm : 1 ≤ m) (hq : 0 < q)
    (hρ : 2 ^ v2 (3 ^ m * q - 1) * (2 ^ m - 1) ≥ 3 ^ m) :
    oddPart (3 ^ m * q - 1) < 2 ^ m * q - 1 := by
  have _hm : 1 ≤ m := hm
  let ρ : Nat := v2 (3 ^ m * q - 1)
  have hsplit : 2 ^ ρ * (2 ^ m - 1) = 2 ^ (m + ρ) - 2 ^ ρ := pow_mul_sub_one_split m ρ
  have hgap : 2 ^ (m + ρ) - 2 ^ ρ ≥ 3 ^ m := by
    rw [← hsplit]
    exact hρ
  have htwo : 1 ≤ 2 ^ ρ := Nat.succ_le_of_lt (Nat.two_pow_pos ρ)
  have hsum : 3 ^ m + 2 ^ ρ ≤ 2 ^ (m + ρ) := by
    have hle : 2 ^ ρ ≤ 2 ^ (m + ρ) := by
      have : 2 ^ ρ * 1 ≤ 2 ^ ρ * 2 ^ m :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.two_pow_pos m))
      simpa [Nat.mul_one, Nat.pow_add, Nat.mul_comm, Nat.add_comm] using this
    have := Nat.add_le_of_le_sub hle hgap
    simpa [Nat.add_comm] using this
  have hpow : 3 ^ m < 2 ^ (m + ρ) := by omega
  have hdiff : 2 ^ ρ ≤ 2 ^ (m + ρ) - 3 ^ m := by
    have hle3 : 3 ^ m ≤ 2 ^ (m + ρ) := Nat.le_of_lt hpow
    have : 2 ^ (m + ρ) - 2 ^ ρ ≤ 2 ^ (m + ρ) - 3 ^ m → 3 ^ m ≤ 2 ^ ρ := by
      intro _
      omega
    omega
  have hcoef : 2 ^ ρ - 1 < q * (2 ^ (m + ρ) - 3 ^ m) := by
    have hpos : 0 < 2 ^ (m + ρ) - 3 ^ m := by omega
    have hle : 2 ^ (m + ρ) - 3 ^ m ≤ q * (2 ^ (m + ρ) - 3 ^ m) :=
      Nat.le_mul_of_pos_left _ hq
    have hstrict : 2 ^ ρ - 1 < 2 ^ ρ := by omega
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hstrict hdiff) hle
  simpa [ρ] using (one_descent m q hq hpow hcoef).2.2

theorem large_rho_iter_lt (m q : Nat) (hm : 1 ≤ m) (hodd : q % 2 = 1)
    (hρ : 2 ^ v2 (3 ^ m * q - 1) * (2 ^ m - 1) ≥ 3 ^ m) :
    iter step (m + v2 (3 ^ m * q - 1)) (2 ^ m * q - 1) < 2 ^ m * q - 1 := by
  have hq : 0 < q := pos_of_odd hodd
  rw [syracuse_to_oddPart m q hodd]
  exact large_rho_descent m q hm hq hρ

/-- The odd core need not drop on the first return to an odd value.
This kills induction on `oddCore` for the shift-`≥ 2` case.
`n = 2^2 * 3 - 1 = 11` goes to `13`, whose core is `7 > 3`. -/
theorem oddCore_not_monotone_on_first_return :
    oddCore (2 ^ 2 * 3 - 1) = 3 ∧
      oddCore (oddPart (3 ^ 2 * 3 - 1)) = 7 := by
  native_decide

end CollatzResearch
