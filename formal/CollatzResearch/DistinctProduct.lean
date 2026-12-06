import Lean.Elab.Tactic.Omega

/-!
All-parameter arithmetic for a SORTED PRODUCT INTERFACE.
This file does not formalize the adapter from `ShortcutCycle` to this interface.
It does not prove the Collatz conjecture or exclude every nontrivial cycle.
Only the standard Lean 4.19.0 library is imported.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace DistinctOddProduct

def prod (k : Nat) (f : Nat → Nat) : Nat :=
  match k with
  | 0 => 1
  | k+1 => prod k f * f k

def den (k : Nat) : Nat := prod k (fun i => 7+2*i)
def num (k : Nat) : Nat := prod k (fun i => 22+6*i)
def lengthBound (k : Nat) : Nat := (8*k+4)/5

theorem prod_pos {k : Nat} {f : Nat → Nat}
    (h : ∀ i, i < k → 0 < f i) : 0 < prod k f := by
  induction k with
  | zero => simp [prod]
  | succ k ih =>
    exact Nat.mul_pos (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem prod_mul (k : Nat) (f g : Nat → Nat) :
    prod k (fun i => f i*g i) = prod k f * prod k g := by
  induction k with
  | zero => simp [prod]
  | succ k ih => simp only [prod, ih]; ac_rfl

theorem prod_mono {k : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < k → f i ≤ g i) : prod k f ≤ prod k g := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    exact Nat.mul_le_mul (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem prod_scale (k a : Nat) (f : Nat → Nat) :
    prod k (fun i => a*f i) = a^k * prod k f := by
  induction k with
  | zero => simp [prod]
  | succ k ih => simp only [prod, ih, Nat.pow_succ]; ac_rfl

theorem rank_of_gaps {k : Nat} (x : Nat → Nat)
    (hfirst : 7 ≤ x 0)
    (hgap : ∀ i, i+1 < k → x i+2 ≤ x (i+1)) :
    ∀ i, i < k → 7+2*i ≤ x i := by
  intro i hi
  induction i with
  | zero => simpa using hfirst
  | succ i ih =>
    have hp := ih (by omega)
    have hg := hgap i hi
    omega

theorem factor_bound (b x : Nat) (h : b ≤ x) :
    b*(3*x+1) ≤ (3*b+1)*x := by
  calc
    b*(3*x+1) = 3*(b*x)+b := by
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ 3*(b*x)+x := Nat.add_le_add_left h _
    _ = (3*b+1)*x := by
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem sorted_product_bound {k : Nat} (x : Nat → Nat)
    (hrank : ∀ i, i < k → 7+2*i ≤ x i) :
    den k * prod k (fun i => 3*x i+1) ≤ num k * prod k x := by
  have h := prod_mono (fun i hi => factor_bound (7+2*i) (x i) (hrank i hi))
  rw [prod_mul, prod_mul] at h
  have hn : (fun i : Nat => 3*(7+2*i)+1) = (fun i => 22+6*i) := by
    funext i
    omega
  simpa only [den, num, hn] using h

/-- The cycle product equality is an EXPLICIT input, not proved here. -/
theorem interface_power_bound {k L : Nat} (x : Nat → Nat)
    (hrank : ∀ i, i < k → 7+2*i ≤ x i)
    (hprod : 2^L * prod k x = prod k (fun i => 3*x i+1)) :
    2^L * den k ≤ num k := by
  have hp : 0 < prod k x := prod_pos (fun i hi => by
    have := hrank i hi
    omega)
  have h := sorted_product_bound x hrank
  rw [← hprod] at h
  have h' : (2^L * den k) * prod k x ≤ num k * prod k x := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  exact Nat.le_of_mul_le_mul_right h' hp

theorem prod_add (k r : Nat) (f : Nat → Nat) :
    prod (k+r) f = prod k f * prod r (fun i => f (k+i)) := by
  induction r with
  | zero => simp [prod]
  | succ r ih =>
    rw [show k+(r+1) = (k+r)+1 by omega, prod, prod, ih]
    ac_rfl

theorem block_factor (k i : Nat) (hk : 45 ≤ k) :
    97*(22+6*(k+i)) ≤ 292*(7+2*(k+i)) := by omega

theorem five_block_bound (k : Nat) (hk : 45 ≤ k) :
    97^5 * prod 5 (fun i => 22+6*(k+i)) ≤
      292^5 * prod 5 (fun i => 7+2*(k+i)) := by
  have h := prod_mono (k := 5) (fun i _ => block_factor k i hk)
  simpa only [prod_scale] using h

theorem lengthBound_add_five (k : Nat) :
    lengthBound (k+5) = lengthBound k+8 := by
  unfold lengthBound
  omega

theorem cone_step (k : Nat) (hk : 45 ≤ k)
    (hbase : num k < 2^(lengthBound k) * den k) :
    num (k+5) < 2^(lengthBound (k+5)) * den (k+5) := by
  let A := prod 5 (fun i => 22+6*(k+i))
  let D := prod 5 (fun i => 7+2*(k+i))
  have hD : 0 < D := prod_pos (fun i _ => by omega)
  have hblock : 97^5*A ≤ 292^5*D := five_block_bound k hk
  have hconst : (292:Nat)^5 < 2^8*97^5 := by decide
  have hA : A < 2^8*D := by
    have hstrict := Nat.mul_lt_mul_of_pos_right hconst hD
    have hscaled : 97^5*A < 97^5*(2^8*D) := by
      calc
        97^5*A ≤ 292^5*D := hblock
        _ < (2^8*97^5)*D := hstrict
        _ = 97^5*(2^8*D) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hscaled
  have hN : num (k+5) = num k * A := prod_add k 5 _
  have hden : den (k+5) = den k * D := prod_add k 5 _
  have hmul := Nat.mul_lt_mul_of_lt_of_lt hbase hA
  rw [hN, hden, lengthBound_add_five, Nat.pow_add]
  calc
    num k*A < (2^(lengthBound k)*den k)*(2^8*D) := hmul
    _ = (2^(lengthBound k)*2^8)*(den k*D) := by ac_rfl

theorem cone_bound (k : Nat) (hk : 45 ≤ k) :
    num k < 2^(lengthBound k) * den k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hsmall : k < 50
    · have hcases : k=45 ∨ k=46 ∨ k=47 ∨ k=48 ∨ k=49 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
    · have hprev : 45 ≤ k-5 := by omega
      have h := cone_step (k-5) hprev (ih (k-5) (by omega) hprev)
      have heq : k-5+5=k := by omega
      simpa only [heq] using h

/-- An infinite (unbounded k and L) exclusion family at the product interface. -/
theorem no_sorted_product_in_cone {k L : Nat} (x : Nat → Nat)
    (hk : 45 ≤ k) (hL : 8*k ≤ 5*L)
    (hrank : ∀ i, i < k → 7+2*i ≤ x i)
    (hprod : 2^L * prod k x = prod k (fun i => 3*x i+1)) : False := by
  have hlen : lengthBound k ≤ L := by unfold lengthBound; omega
  have hpow : 2^(lengthBound k) ≤ 2^L := Nat.pow_le_pow_right (by decide) hlen
  have hle := interface_power_bound x hrank hprod
  have hlt := cone_bound k hk
  have hmono := Nat.mul_le_mul_right (den k) hpow
  omega

theorem strict_lower {k L : Nat} (x : Nat → Nat) (hk : 0 < k)
    (hpos : ∀ i, i < k → 0 < x i)
    (hprod : 2^L * prod k x = prod k (fun i => 3*x i+1)) : 3^k < 2^L := by
  have hstrict : ∀ n, 0 < n → n ≤ k →
      prod n (fun i => 3*x i) < prod n (fun i => 3*x i+1) := by
    intro n hn hnk
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n=0
      · subst n
        simp only [prod, Nat.one_mul]
        omega
      · have hi := ih (by omega) (by omega)
        have hx := hpos n (by omega)
        have hf : 3*x n < 3*x n+1 := by omega
        exact Nat.mul_lt_mul_of_lt_of_lt hi hf
  have h := hstrict k hk (Nat.le_refl k)
  rw [prod_scale, ← hprod] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem no_sorted_product_six_to_nine {k L : Nat} (x : Nat → Nat)
    (hk : k=6 ∨ k=7 ∨ k=8 ∨ k=9)
    (hrank : ∀ i, i < k → 7+2*i ≤ x i)
    (hprod : 2^L * prod k x = prod k (fun i => 3*x i+1)) : False := by
  have hpos : ∀ i, i < k → 0 < x i := by
    intro i hi
    have := hrank i hi
    omega
  have hlo := strict_lower x (by omega) hpos hprod
  have hhi := interface_power_bound x hrank hprod
  rcases hk with rfl | rfl | rfl | rfl
  · have hlen : 10 ≤ L := by
      by_cases h : 10 ≤ L
      · exact h
      · have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show L ≤ 9 by omega)
        omega
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hlen
    have hbound : num 6 < 2^10*den 6 := by decide
    have hmul := Nat.mul_le_mul_right (den 6) hpow
    omega
  · have hlen : 12 ≤ L := by
      by_cases h : 12 ≤ L
      · exact h
      · have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show L ≤ 11 by omega)
        omega
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hlen
    have hbound : num 7 < 2^12*den 7 := by decide
    have hmul := Nat.mul_le_mul_right (den 7) hpow
    omega
  · have hlen : 13 ≤ L := by
      by_cases h : 13 ≤ L
      · exact h
      · have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show L ≤ 12 by omega)
        omega
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hlen
    have hbound : num 8 < 2^13*den 8 := by decide
    have hmul := Nat.mul_le_mul_right (den 8) hpow
    omega
  · have hlen : 15 ≤ L := by
      by_cases h : 15 ≤ L
      · exact h
      · have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show L ≤ 14 by omega)
        omega
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hlen
    have hbound : num 9 < 2^15*den 9 := by decide
    have hmul := Nat.mul_le_mul_right (den 9) hpow
    omega

/-- Exact scalar-envelope saturation; this is not a cycle existence claim. -/
theorem envelope_saturated (k : Nat) (hk : 196 ≤ k) :
    2 * (3^k * den k) ≤ num k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hbase : k=196
    · subst k
      decide
    · have hprev : 196 ≤ k-1 := by omega
      have hp := ih (k-1) (by omega) hprev
      have hfactor : 3*(7+2*(k-1)) ≤ 22+6*(k-1) := by omega
      have hmul := Nat.mul_le_mul hp hfactor
      have hnext : 2*(3^(k-1+1)*den (k-1+1)) ≤ num (k-1+1) := by
        simpa [num, den, prod, Nat.pow_succ, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm] using hmul
      have heq : k-1+1=k := by omega
      simpa only [heq] using hnext

#print axioms sorted_product_bound
#print axioms interface_power_bound
#print axioms cone_bound
#print axioms no_sorted_product_in_cone
#print axioms no_sorted_product_six_to_nine
#print axioms envelope_saturated

end DistinctOddProduct
