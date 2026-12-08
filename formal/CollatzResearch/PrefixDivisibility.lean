import CollatzResearch.Cycle
import Init.Data.Nat.Lcm
import Init.Data.Int.DivMod.Lemmas

/-! Divisibility helpers for the fixed-denominator prefix theorem. -/

namespace CollatzResearch.JointSpacing

theorem nat_dvd_int_iff (m : Nat) (z : Int) :
    (m : Int) ∣ z ↔ m ∣ z.natAbs := by
  simpa only [Int.natAbs_ofNat] using
    (Int.natAbs_dvd_natAbs (a := (m : Int)) (b := z)).symm

theorem cancel_coprime_nat {m k z : Nat} (hcop : Nat.gcd m k = 1)
    (hdvd : m ∣ k * z) : m ∣ z := by
  have h := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hdvd
  simpa only [hcop, Nat.one_mul] using h

theorem cancel_coprime_int {m k : Nat} {z : Int} (hcop : Nat.gcd m k = 1)
    (hdvd : (m : Int) ∣ (k : Int) * z) : (m : Int) ∣ z := by
  apply (nat_dvd_int_iff m z).mpr
  apply cancel_coprime_nat hcop
  have h := (nat_dvd_int_iff m ((k : Int) * z)).mp hdvd
  simpa only [Int.natAbs_mul, Int.natAbs_ofNat] using h

end CollatzResearch.JointSpacing
