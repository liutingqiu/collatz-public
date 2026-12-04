import CollatzResearch.Cycle
import CollatzResearch.FiveSumEight

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FiveProductConstruction
open CollatzResearch

def prod5 (a b c d e : Nat) : Nat := a * b * c * d * e

theorem prod5_pos {a b c d e : Nat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    0 < prod5 a b c d e :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd) he

theorem prod5_le {a b c d e A B C D E : Nat}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) (he : e ≤ E) :
    prod5 a b c d e ≤ prod5 A B C D E :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd) he

theorem prod5_lt {a b c d e A B C D E : Nat}
    (ha : a < A) (hb : b < B) (hc : c < C) (hd : d < D) (he : e < E) :
    prod5 a b c d e < prod5 A B C D E :=
  Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt ha hb) hc) hd) he

theorem product_identity
    (a b c d e p q r s u : Nat)
    (h0 : 2^p * b = 3*a+1) (h1 : 2^q * c = 3*b+1)
    (h2 : 2^r * d = 3*c+1) (h3 : 2^s * e = 3*d+1)
    (h4 : 2^u * a = 3*e+1) :
    2^(p+q+r+s+u) * prod5 a b c d e =
      prod5 (3*a+1) (3*b+1) (3*c+1) (3*d+1) (3*e+1) := by
  calc
    _ = prod5 (2^p*b) (2^q*c) (2^r*d) (2^s*e) (2^u*a) := by
      simp only [prod5, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = _ := by rw [h0, h1, h2, h3, h4]

theorem product_power_bounds
    (a b c d e p q r s u : Nat)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d) (he : 3 ≤ e)
    (h0 : 2^p * b = 3*a+1) (h1 : 2^q * c = 3*b+1)
    (h2 : 2^r * d = 3*c+1) (h3 : 2^s * e = 3*d+1)
    (h4 : 2^u * a = 3*e+1) :
    243 < 2^(p+q+r+s+u) ∧ 243 * 2^(p+q+r+s+u) ≤ 100000 := by
  have hP : 0 < prod5 a b c d e := prod5_pos (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hid := product_identity a b c d e p q r s u h0 h1 h2 h3 h4
  have hlo := prod5_lt (a := 3*a) (A := 3*a+1)
    (b := 3*b) (B := 3*b+1) (c := 3*c) (C := 3*c+1)
    (d := 3*d) (D := 3*d+1) (e := 3*e) (E := 3*e+1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhi := prod5_le (a := 3*(3*a+1)) (A := 10*a)
    (b := 3*(3*b+1)) (B := 10*b) (c := 3*(3*c+1)) (C := 10*c)
    (d := 3*(3*d+1)) (D := 10*d) (e := 3*(3*e+1)) (E := 10*e)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hscale (k a b c d e : Nat) :
      prod5 (k*a) (k*b) (k*c) (k*d) (k*e) = k^5 * prod5 a b c d e := by
    simp only [prod5, Nat.pow_succ, Nat.pow_zero, Nat.mul_one,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hscale, ← hid] at hlo
  rw [hscale, hscale, ← hid] at hhi
  have hlow : 243 * prod5 a b c d e <
      2^(p+q+r+s+u) * prod5 a b c d e := by simpa using hlo
  have hupp : (243 * 2^(p+q+r+s+u)) * prod5 a b c d e ≤
      100000 * prod5 a b c d e := by simpa [Nat.mul_assoc] using hhi
  exact ⟨(Nat.mul_lt_mul_right hP).mp hlow, Nat.le_of_mul_le_mul_right hupp hP⟩

theorem exponent_sum_eight
    (a b c d e p q r s u : Nat)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d) (he : 3 ≤ e)
    (h0 : 2^p * b = 3*a+1) (h1 : 2^q * c = 3*b+1)
    (h2 : 2^r * d = 3*c+1) (h3 : 2^s * e = 3*d+1)
    (h4 : 2^u * a = 3*e+1) : p+q+r+s+u = 8 := by
  obtain ⟨hlo, hhi⟩ := product_power_bounds a b c d e p q r s u
    ha hb hc hd he h0 h1 h2 h3 h4
  have hle : p+q+r+s+u ≤ 8 := by
    by_cases h : p+q+r+s+u ≤ 8
    · exact h
    · have hexp : 9 ≤ p+q+r+s+u := by omega
      have hp : (2:Nat)^9 ≤ 2^(p+q+r+s+u) := Nat.pow_le_pow_right (by decide) hexp
      omega
  have hge : 8 ≤ p+q+r+s+u := by
    by_cases h : 8 ≤ p+q+r+s+u
    · exact h
    · have hexp : p+q+r+s+u ≤ 7 := by omega
      have hp : 2^(p+q+r+s+u) ≤ (2:Nat)^7 := Nat.pow_le_pow_right (by decide) hexp
      omega
  omega

theorem affine_closing
    (a b c d e p q r s u : Nat)
    (h0 : 2^p * b = 3*a+1) (h1 : 2^q * c = 3*b+1)
    (h2 : 2^r * d = 3*c+1) (h3 : 2^s * e = 3*d+1)
    (h4 : 2^u * a = 3*e+1) :
    a * (2^(p+q+r+s+u)-243) = FiveProductPreflight.coefficient p q r s := by
  let states : Nat → Nat := fun i => match i with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => a
  let runs : Nat → Nat := fun i => match i with
    | 0 => p | 1 => q | 2 => r | 3 => s | _ => u
  have hrel : ∀ i, i < 5 → states (i+1) * 2^(runs i) = 3*states i+1 := by
    intro i hi
    have hi5 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hi5 with rfl | rfl | rfl | rfl | rfl
    · simpa [states, runs, Nat.mul_comm] using h0
    · simpa [states, runs, Nat.mul_comm] using h1
    · simpa [states, runs, Nat.mul_comm] using h2
    · simpa [states, runs, Nat.mul_comm] using h3
    · simpa [states, runs, Nat.mul_comm] using h4
  have hun := unroll 5 states runs hrel
  have hlin : a * 2^(p+q+r+s+u) =
      a*243 + FiveProductPreflight.coefficient p q r s := by
    simpa [states, runs, sigma, sumBelow, FiveProductPreflight.coefficient,
      Nat.add_assoc, Nat.mul_comm] using hun
  rw [Nat.mul_sub, hlin, Nat.add_sub_cancel_left]

theorem no_closed_chain_ge_three
    (a b c d e p q r s u : Nat)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d) (he : 3 ≤ e)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : 1 ≤ u)
    (h0 : 2^p * b = 3*a+1) (h1 : 2^q * c = 3*b+1)
    (h2 : 2^r * d = 3*c+1) (h3 : 2^s * e = 3*d+1)
    (h4 : 2^u * a = 3*e+1) : False := by
  exact FiveProductPreflight.no_positive_composition_sum_eight p q r s u a
    hp hq hr hs hu
    (exponent_sum_eight a b c d e p q r s u ha hb hc hd he h0 h1 h2 h3 h4)
    (affine_closing a b c d e p q r s u h0 h1 h2 h3 h4)

theorem positive_odd_closed_chain_contains_one
    (a b c d e p q r s u : Nat)
    (hpos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e)
    (hodd : a%2=1 ∧ b%2=1 ∧ c%2=1 ∧ d%2=1 ∧ e%2=1)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : 1 ≤ u)
    (h0 : 2^p * b = 3*a+1) (h1 : 2^q * c = 3*b+1)
    (h2 : 2^r * d = 3*c+1) (h3 : 2^s * e = 3*d+1)
    (h4 : 2^u * a = 3*e+1) : a=1 ∨ b=1 ∨ c=1 ∨ d=1 ∨ e=1 := by
  by_cases h : a=1 ∨ b=1 ∨ c=1 ∨ d=1 ∨ e=1
  · exact h
  · exact False.elim (no_closed_chain_ge_three a b c d e p q r s u
      (by omega) (by omega) (by omega) (by omega) (by omega)
      hp hq hr hs hu h0 h1 h2 h3 h4)

#print axioms product_power_bounds
#print axioms exponent_sum_eight
#print axioms affine_closing
#print axioms no_closed_chain_ge_three
#print axioms positive_odd_closed_chain_contains_one

end FiveProductConstruction
