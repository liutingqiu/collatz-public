import CollatzResearch.CycleMod3Adapter

/-!
Formalization of the independently reviewed non-three envelope exclusions.
The actual-cycle adapter is imported unchanged, not reconstructed here.
All finite arithmetic is reduced by Lean's kernel through `decide`.
L is shortcut length; k is the number of odd source positions.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 4096

namespace NonThreeExclusions
open CollatzResearch FiveProductConstruction CycleMod3Adapter DistinctOddProduct

theorem rank_pos (i : Nat) : 0 < nonThreeRank i := by
  unfold nonThreeRank
  omega

theorem den_pos (k : Nat) : 0 < nonThreeDen k :=
  prod_pos (fun i _ => rank_pos i)

theorem num_add (k q : Nat) :
    nonThreeNum (k+q) =
      nonThreeNum k * prod q (fun i => 3*nonThreeRank (k+i)+1) :=
  prod_add k q _

theorem den_add (k q : Nat) :
    nonThreeDen (k+q) = nonThreeDen k * prod q (fun i => nonThreeRank (k+i)) :=
  prod_add k q _

/-- Every new factor is bounded by (3*a+1)/a, in integer form. -/
theorem block_bound (a k q : Nat)
    (hmin : ∀ i, i < q → a ≤ nonThreeRank (k+i)) :
    a^q * prod q (fun i => 3*nonThreeRank (k+i)+1) ≤
      (3*a+1)^q * prod q (fun i => nonThreeRank (k+i)) := by
  have h := prod_mono (fun i hi => factor_bound a (nonThreeRank (k+i)) (hmin i hi))
  simpa only [prod_scale] using h

theorem block_strict (a k q p : Nat)
    (hmin : ∀ i, i < q → a ≤ nonThreeRank (k+i))
    (hconst : (3*a+1)^q < 2^p*a^q) :
    prod q (fun i => 3*nonThreeRank (k+i)+1) <
      2^p * prod q (fun i => nonThreeRank (k+i)) := by
  have hD : 0 < prod q (fun i => nonThreeRank (k+i)) :=
    prod_pos (fun i _ => rank_pos (k+i))
  have h := block_bound a k q hmin
  have hs := Nat.mul_lt_mul_of_pos_right hconst hD
  have hc : a^q * prod q (fun i => 3*nonThreeRank (k+i)+1) <
      a^q * (2^p * prod q (fun i => nonThreeRank (k+i))) := by
    calc
      _ ≤ (3*a+1)^q * prod q (fun i => nonThreeRank (k+i)) := h
      _ < (2^p*a^q) * prod q (fun i => nonThreeRank (k+i)) := hs
      _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hc

/-- A single block step, before any choice of slope or threshold. -/
theorem envelope_step (a k q p : Nat) (E : Nat → Nat)
    (hmin : ∀ i, i < q → a ≤ nonThreeRank (k+i))
    (hconst : (3*a+1)^q < 2^p*a^q)
    (hE : E (k+q) = E k+p)
    (hbase : nonThreeNum k < 2^(E k)*nonThreeDen k) :
    nonThreeNum (k+q) < 2^(E (k+q))*nonThreeDen (k+q) := by
  have hb := block_strict a k q p hmin hconst
  have hm := Nat.mul_lt_mul_of_lt_of_lt hbase hb
  rw [num_add, den_add, hE, Nat.pow_add]
  calc
    _ < (2^(E k)*nonThreeDen k) *
        (2^p * prod q (fun i => nonThreeRank (k+i))) := hm
    _ = _ := by ac_rfl

def coneAExponent (k : Nat) : Nat := (8*k+4)/5
def coneBExponent (k : Nat) : Nat := (27*k+16)/17

theorem coneAExponent_step (k : Nat) :
    coneAExponent (k+5) = coneAExponent k+8 := by
  unfold coneAExponent
  omega

theorem coneBExponent_step (k : Nat) :
    coneBExponent (k+17) = coneBExponent k+27 := by
  unfold coneBExponent
  omega

theorem multiplierA : (256:Nat)^5 < 2^8*85^5 := by decide
theorem multiplierB : (2020:Nat)^17 < 2^27*673^17 := by decide

theorem coneA_step (k : Nat) (hk : 26 ≤ k)
    (h : nonThreeNum k < 2^(coneAExponent k)*nonThreeDen k) :
    nonThreeNum (k+5) < 2^(coneAExponent (k+5))*nonThreeDen (k+5) := by
  apply envelope_step 85 k 5 8 coneAExponent _ multiplierA (coneAExponent_step k) h
  intro i _
  unfold nonThreeRank
  omega

theorem coneB_step (k : Nat) (hk : 222 ≤ k)
    (h : nonThreeNum k < 2^(coneBExponent k)*nonThreeDen k) :
    nonThreeNum (k+17) < 2^(coneBExponent (k+17))*nonThreeDen (k+17) := by
  apply envelope_step 673 k 17 27 coneBExponent _ multiplierB (coneBExponent_step k) h
  intro i _
  unfold nonThreeRank
  omega

/-- The five contiguous bases cover every residue class modulo five. -/
theorem coneA_base (k : Nat) (hk : 26 ≤ k) (hsmall : k < 31) :
    nonThreeNum k < 2^(coneAExponent k)*nonThreeDen k := by
  have hc : k=26 ∨ k=27 ∨ k=28 ∨ k=29 ∨ k=30 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The seventeen contiguous bases cover every residue class modulo seventeen. -/
theorem coneB_base (k : Nat) (hk : 222 ≤ k) (hsmall : k < 239) :
    nonThreeNum k < 2^(coneBExponent k)*nonThreeDen k := by
  have hc : k=222 ∨ k=223 ∨ k=224 ∨ k=225 ∨ k=226 ∨ k=227 ∨
      k=228 ∨ k=229 ∨ k=230 ∨ k=231 ∨ k=232 ∨ k=233 ∨ k=234 ∨
      k=235 ∨ k=236 ∨ k=237 ∨ k=238 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem coneA_bound (k : Nat) (hk : 26 ≤ k) :
    nonThreeNum k < 2^(coneAExponent k)*nonThreeDen k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hs : k < 31
    · exact coneA_base k hk hs
    · have hp : 26 ≤ k-5 := by omega
      have h := coneA_step (k-5) hp (ih (k-5) (by omega) hp)
      simpa only [show k-5+5=k by omega] using h

theorem coneB_bound (k : Nat) (hk : 222 ≤ k) :
    nonThreeNum k < 2^(coneBExponent k)*nonThreeDen k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hs : k < 239
    · exact coneB_base k hk hs
    · have hp : 222 ≤ k-17 := by omega
      have h := coneB_step (k-17) hp (ih (k-17) (by omega) hp)
      simpa only [show k-17+17=k by omega] using h

theorem no_actual_cycle_coneA {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : 26 ≤ (oddPositions c).length)
    (hcone : 8*(oddPositions c).length ≤ 5*L) : False := by
  have hE : coneAExponent (oddPositions c).length ≤ L := by
    unfold coneAExponent
    omega
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hE
  have hu := actual_non_three_power_bound c hL
  have hb := coneA_bound (oddPositions c).length hk
  have hm := Nat.mul_le_mul_right (nonThreeDen (oddPositions c).length) hpow
  omega

theorem no_actual_cycle_coneB {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : 222 ≤ (oddPositions c).length)
    (hcone : 27*(oddPositions c).length ≤ 17*L) : False := by
  have hE : coneBExponent (oddPositions c).length ≤ L := by
    unfold coneBExponent
    omega
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hE
  have hu := actual_non_three_power_bound c hL
  have hb := coneB_bound (oddPositions c).length hk
  have hm := Nat.mul_le_mul_right (nonThreeDen (oddPositions c).length) hpow
  omega

/-- Strict lower bound using the actual cycle product, not an extra input. -/
theorem actual_strict_lower {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : 0 < (oddPositions c).length) : 3^(oddPositions c).length < 2^L := by
  apply strict_lower (nth (sortedOddValues c)) hk _
    (actual_sorted_product c (c.all_pos (by omega)))
  intro i hi
  have hr := sorted_non_three_rank c hL i (by rwa [sorted_length])
  have hp := rank_pos i
  omega

/-- General fixed-count contradiction; the final statements instantiate all
arithmetic certificates, so they do not assume them of an actual cycle. -/
theorem no_actual_cycle_fixed {L k e : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hcount : (oddPositions c).length = k) (hk : 0 < k) (he : 0 < e)
    (hlower : 2^(e-1) ≤ 3^k)
    (hupper : nonThreeNum k < 2^e*nonThreeDen k) : False := by
  have hlo : 3^k < 2^L := by
    simpa only [hcount] using actual_strict_lower c hL (by omega)
  have hlen : e ≤ L := by
    by_cases h : e ≤ L
    · exact h
    · have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show L ≤ e-1 by omega)
      omega
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) hlen
  have hu := actual_non_three_power_bound c hL
  rw [hcount] at hu
  have hm := Nat.mul_le_mul_right (nonThreeDen k) hp
  omega

theorem no_actual_cycle_thirteen {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : (oddPositions c).length = 13) : False := by
  exact no_actual_cycle_fixed (e := 21) c hL hk (by decide) (by decide)
    (by decide) (by decide)

theorem no_actual_cycle_thirty {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : (oddPositions c).length = 30) : False := by
  exact no_actual_cycle_fixed (e := 48) c hL hk (by decide) (by decide)
    (by decide) (by decide)

theorem no_actual_cycle_thirty_five {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : (oddPositions c).length = 35) : False := by
  exact no_actual_cycle_fixed (e := 56) c hL hk (by decide) (by decide)
    (by decide) (by decide)

theorem no_actual_cycle_forty {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : (oddPositions c).length = 40) : False := by
  exact no_actual_cycle_fixed (e := 64) c hL hk (by decide) (by decide)
    (by decide) (by decide)

end NonThreeExclusions
