import CollatzResearch.FiveShortcut
import CollatzResearch.DistinctProduct
import Init.Data.List.Sort
import Init.Data.List.Nat.Pairwise

/-!
Actual-cycle adapter. The only cycle input is the frozen ShortcutCycle structure;
no product identity, ordering, or rank bound is assumed of the cycle.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CycleMod3Adapter
open CollatzResearch FiveProductConstruction

theorem odd_state_ge_seven {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (i : Fin L) (ho : c.x i % 2 = 1) : 7 ≤ c.x i := by
  have hp := c.all_pos (by omega) i
  have hn1 := no_one_at_length_gt_two c hL i
  have hn3 : c.x i ≠ 3 := by
    intro h
    have hx : c.x (cycAdd c.hL i 5) = 1 := by
      rw [x_cycAdd, h]
      decide
    exact no_one_at_length_gt_two c hL _ hx
  have hn5 : c.x i ≠ 5 := by
    intro h
    have hx : c.x (cycAdd c.hL i 4) = 1 := by
      rw [x_cycAdd, h]
      decide
    exact no_one_at_length_gt_two c hL _ hx
  omega

theorem odd_step_non_three {x : Nat} (ho : x % 2 = 1) : step x % 3 ≠ 0 := by
  have he : x % 2 ≠ 0 := by omega
  simp only [step, if_neg he]
  omega

theorem step_preserves_non_three {x : Nat} (h : x % 3 ≠ 0) :
    step x % 3 ≠ 0 := by
  unfold step
  split <;> omega

theorem iter_preserves_non_three (t x : Nat) (h : x % 3 ≠ 0) :
    iter step t x % 3 ≠ 0 := by
  induction t generalizing x with
  | zero => exact h
  | succ t ih => exact ih (step x) (step_preserves_non_three h)

/-- A closed positive cycle has NO state divisible by three, including the head.
The possible first-source exception of a finite open prefix disappears on closure. -/
theorem cycle_non_three {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (j : Fin L) : c.x j % 3 ≠ 0 := by
  obtain ⟨i, hi⟩ := positive_cycle_has_odd_term c hpos
  let a := cycNext c.hL i
  have ha : c.x a % 3 ≠ 0 := by
    rw [show c.x a = step (c.x i) from (c.stepSucc i).symm]
    exact odd_step_non_three hi
  have h := iter_preserves_non_three (finDist a j) (c.x a) ha
  rw [← x_cycAdd, cycAdd_finDist] at h
  exact h

theorem odd_sources_after_first_non_three (x t s : Nat)
    (ht : iter step t x % 2 = 1) (h : t < s) :
    iter step s x % 3 ≠ 0 := by
  have ha : iter step (t+1) x % 3 ≠ 0 := by
    rw [CollatzResearch.cycle_iter_succ_right]
    exact odd_step_non_three ht
  have hs : s = (t+1)+(s-(t+1)) := by omega
  rw [hs, iter_add]
  exact iter_preserves_non_three _ _ ha

def lprod (xs : List Nat) (f : Nat → Nat) : Nat :=
  match xs with
  | [] => 1
  | a :: xs => f a * lprod xs f

theorem lprod_append (xs ys : List Nat) (f : Nat → Nat) :
    lprod (xs++ys) f = lprod xs f * lprod ys f := by
  induction xs with
  | nil => simp [lprod]
  | cons a xs ih => simp [lprod, ih, Nat.mul_assoc]

theorem lprod_map (xs : List Nat) (g f : Nat → Nat) :
    lprod (xs.map g) f = lprod xs (fun i => f (g i)) := by
  induction xs <;> simp [lprod, *]

theorem lprod_perm {xs ys : List Nat} (h : xs.Perm ys) (f : Nat → Nat) :
    lprod xs f = lprod ys f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [lprod, ih]
  | swap a b xs => simp [lprod, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def oddValuesUpTo {L : Nat} (c : ShortcutCycle L) (t : Nat) : List Nat :=
  ((List.range t).filter (fun i => valueAt c i % 2 == 1)).map (valueAt c)

def orbitOddValues {L : Nat} (c : ShortcutCycle L) : List Nat :=
  (oddPositions c).map (valueAt c)

theorem valueAt_succ {L : Nat} (c : ShortcutCycle L) (t : Nat) :
    valueAt c (t+1) = step (valueAt c t) := by
  have h := x_cycAdd c (indexAt c t) 1
  rw [cycAdd_indexAt] at h
  simpa [valueAt, iter] using h

theorem oddValuesUpTo_succ {L : Nat} (c : ShortcutCycle L) (t : Nat) :
    oddValuesUpTo c (t+1) = oddValuesUpTo c t ++
      (if valueAt c t % 2 = 1 then [valueAt c t] else []) := by
  unfold oddValuesUpTo
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases ho : valueAt c t % 2 = 1 <;> simp [ho]

/-- Telescoping the actual one-step interval equations in ORBIT order.
Only odd source values remain after cancelling the even-source factors. -/
theorem parity_interval_product {L : Nat} (c : ShortcutCycle L) (t : Nat) :
    2^t * valueAt c t * lprod (oddValuesUpTo c t) id =
      valueAt c 0 * lprod (oddValuesUpTo c t) (fun x => 3*x+1) := by
  induction t with
  | zero => simp [oddValuesUpTo, lprod]
  | succ t ih =>
    rw [oddValuesUpTo_succ, lprod_append, lprod_append]
    by_cases ho : valueAt c t % 2 = 1
    · simp only [if_pos ho, lprod, id_eq, Nat.mul_one]
      have hs : 2 * valueAt c (t+1) = 3*valueAt c t+1 := by
        rw [valueAt_succ, Nat.mul_comm]
        exact odd_step_double ho
      calc
        _ = (2^t * valueAt c t * lprod (oddValuesUpTo c t) id) *
              (2 * valueAt c (t+1)) := by rw [Nat.pow_succ]; ac_rfl
        _ = _ := by rw [ih, hs]; ac_rfl
    · have he : valueAt c t % 2 = 0 := by omega
      have hs : 2 * valueAt c (t+1) = valueAt c t := by
        rw [valueAt_succ, even_step_eq he]
        omega
      simp only [if_neg ho, lprod, Nat.mul_one]
      calc
        _ = 2^t * (2 * valueAt c (t+1)) * lprod (oddValuesUpTo c t) id := by
          rw [Nat.pow_succ]; ac_rfl
        _ = _ := by rw [hs]; exact ih

theorem actual_orbit_product {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) :
    2^L * lprod (orbitOddValues c) id =
      lprod (orbitOddValues c) (fun x => 3*x+1) := by
  have h := parity_interval_product c L
  have hv : valueAt c L = valueAt c 0 := by
    simpa using valueAt_add_period c 0
  rw [hv] at h
  have heq : (2^L * lprod (orbitOddValues c) id) * valueAt c 0 =
      lprod (orbitOddValues c) (fun x => 3*x+1) * valueAt c 0 := by
    simpa [orbitOddValues, oddValuesUpTo, oddPositions, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc] using h
  exact Nat.eq_of_mul_eq_mul_right (hpos _) heq

theorem orbit_odd_mem {L : Nat} (c : ShortcutCycle L) {x : Nat}
    (hx : x ∈ orbitOddValues c) : ∃ i : Fin L, c.x i = x ∧ c.x i % 2 = 1 := by
  obtain ⟨a, ha, hax⟩ := List.mem_map.mp hx
  exact ⟨indexAt c a, hax, ((mem_oddPositions c a).mp ha).2⟩

theorem orbit_odd_nodup {L : Nat} (c : ShortcutCycle L) :
    (orbitOddValues c).Nodup := by
  have hp : List.Pairwise (fun a b : Nat => a < b) (oddPositions c) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  apply List.pairwise_map.mpr
  apply hp.imp_of_mem
  intro a b ha hb hab
  have haL := ((mem_oddPositions c a).mp ha).1
  have hbL := ((mem_oddPositions c b).mp hb).1
  apply c.pairwise
  intro h
  have hv := congrArg Fin.val h
  simp only [indexAt, Nat.mod_eq_of_lt haL, Nat.mod_eq_of_lt hbL] at hv
  omega

def sortedOddValues {L : Nat} (c : ShortcutCycle L) : List Nat :=
  (orbitOddValues c).mergeSort (fun a b => decide (a ≤ b))

theorem sorted_perm {L : Nat} (c : ShortcutCycle L) :
    (sortedOddValues c).Perm (orbitOddValues c) := List.mergeSort_perm _ _

theorem sorted_strict {L : Nat} (c : ShortcutCycle L) :
    (sortedOddValues c).Pairwise (fun a b => a < b) := by
  have hp : (sortedOddValues c).Pairwise (fun a b => a ≤ b) := by
    have h := List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intro a b d hab hbd; simp only [decide_eq_true_eq] at *; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (orbitOddValues c)
    simpa only [sortedOddValues, decide_eq_true_eq] using h
  have hn : (sortedOddValues c).Nodup :=
    (sorted_perm c).nodup_iff.mpr (orbit_odd_nodup c)
  exact (hp.and hn).imp (by intro a b h; omega)

def nth (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

theorem nth_eq (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    nth xs i = xs[i] := by simp [nth, List.getElem?_eq_getElem hi]

theorem nth_mem (xs : List Nat) (i : Nat) (hi : i < xs.length) : nth xs i ∈ xs := by
  rw [nth_eq xs i hi]
  exact List.getElem_mem hi

theorem sorted_length {L : Nat} (c : ShortcutCycle L) :
    (sortedOddValues c).length = (oddPositions c).length := by
  rw [(sorted_perm c).length_eq]
  simp [orbitOddValues]

theorem sorted_terms {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (i : Nat) (hi : i < (sortedOddValues c).length) :
    7 ≤ nth (sortedOddValues c) i ∧
    nth (sortedOddValues c) i % 2 = 1 ∧ nth (sortedOddValues c) i % 3 ≠ 0 := by
  have hm := (sorted_perm c).mem_iff.mp (nth_mem _ i hi)
  obtain ⟨a, ha, ho⟩ := orbit_odd_mem c hm
  rw [← ha]
  exact ⟨odd_state_ge_seven c hL a ho, ho, cycle_non_three c (c.all_pos (by omega)) a⟩

theorem sorted_rank {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (i : Nat) (hi : i < (sortedOddValues c).length) :
    7+2*i ≤ nth (sortedOddValues c) i := by
  induction i with
  | zero => simpa using (sorted_terms c hL 0 hi).1
  | succ i ih =>
    have hip : i < (sortedOddValues c).length := by omega
    have hp := ih hip
    have h := List.pairwise_iff_getElem.mp (sorted_strict c) i (i+1) hip hi (by omega)
    rw [← nth_eq _ i hip, ← nth_eq _ (i+1) hi] at h
    have ha := (sorted_terms c hL i hip).2.1
    have hb := (sorted_terms c hL (i+1) hi).2.1
    omega

/-- The exact minimal sequence of odd nonmultiples of three starting at 7:
7, 11, 13, 17, 19, 23, ... . There is no first-state exception on a cycle. -/
def nonThreeRank (i : Nat) : Nat := 7+3*i+i%2

theorem sorted_non_three_rank {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (i : Nat) (hi : i < (sortedOddValues c).length) :
    nonThreeRank i ≤ nth (sortedOddValues c) i := by
  induction i with
  | zero => simpa [nonThreeRank] using (sorted_terms c hL 0 hi).1
  | succ i ih =>
    have hip : i < (sortedOddValues c).length := by omega
    have hp := ih hip
    have h := List.pairwise_iff_getElem.mp (sorted_strict c) i (i+1) hip hi (by omega)
    rw [← nth_eq _ i hip, ← nth_eq _ (i+1) hi] at h
    have hb := sorted_terms c hL (i+1) hi
    unfold nonThreeRank at *
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1 <;> omega

theorem prod_head (k : Nat) (f : Nat → Nat) :
    DistinctOddProduct.prod (k+1) f =
      f 0 * DistinctOddProduct.prod k (fun i => f (i+1)) := by
  induction k with
  | zero => simp [DistinctOddProduct.prod]
  | succ k ih =>
    change DistinctOddProduct.prod (k+1) f * f (k+1) =
      f 0 * (DistinctOddProduct.prod k (fun i => f (i+1)) * f (k+1))
    rw [ih]
    ac_rfl

theorem lprod_to_prod (xs : List Nat) (f : Nat → Nat) :
    lprod xs f = DistinctOddProduct.prod xs.length (fun i => f (nth xs i)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [lprod, List.length_cons, prod_head, nth, List.getElem?_cons_zero,
      Option.getD_some]
    rw [ih]
    rfl

theorem actual_sorted_product {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) :
    2^L * DistinctOddProduct.prod (oddPositions c).length (nth (sortedOddValues c)) =
      DistinctOddProduct.prod (oddPositions c).length
        (fun i => 3*nth (sortedOddValues c) i+1) := by
  have h := actual_orbit_product c hpos
  rw [← lprod_perm (sorted_perm c) id,
    ← lprod_perm (sorted_perm c) (fun x => 3*x+1)] at h
  simpa only [lprod_to_prod, sorted_length, id_eq] using h

theorem actual_sorted_power_bound {L : Nat} (c : ShortcutCycle L) (hL : 2 < L) :
    2^L * DistinctOddProduct.den (oddPositions c).length ≤
      DistinctOddProduct.num (oddPositions c).length := by
  exact DistinctOddProduct.interface_power_bound (nth (sortedOddValues c))
    (fun i hi => sorted_rank c hL i (by rwa [sorted_length]))
    (actual_sorted_product c (c.all_pos (by omega)))

def nonThreeDen (k : Nat) : Nat := DistinctOddProduct.prod k nonThreeRank
def nonThreeNum (k : Nat) : Nat :=
  DistinctOddProduct.prod k (fun i => 3*nonThreeRank i+1)

/-- The stronger non-3 rank envelope is a theorem about actual cycles. -/
theorem actual_non_three_power_bound {L : Nat} (c : ShortcutCycle L) (hL : 2 < L) :
    2^L * nonThreeDen (oddPositions c).length ≤
      nonThreeNum (oddPositions c).length := by
  let k := (oddPositions c).length
  let x := nth (sortedOddValues c)
  have hrank : ∀ i, i < k → nonThreeRank i ≤ x i := by
    intro i hi
    exact sorted_non_three_rank c hL i (by rwa [sorted_length])
  have hp : 0 < DistinctOddProduct.prod k x :=
    DistinctOddProduct.prod_pos (fun i hi => by
      have h := hrank i hi
      unfold nonThreeRank at h
      omega)
  have h := DistinctOddProduct.prod_mono (fun i hi =>
    DistinctOddProduct.factor_bound (nonThreeRank i) (x i) (hrank i hi))
  rw [DistinctOddProduct.prod_mul, DistinctOddProduct.prod_mul] at h
  have heq : 2^L * DistinctOddProduct.prod k x =
      DistinctOddProduct.prod k (fun i => 3*x i+1) :=
    actual_sorted_product c (c.all_pos (by omega))
  rw [← heq] at h
  have hc : (2^L * nonThreeDen k) * DistinctOddProduct.prod k x ≤
      nonThreeNum k * DistinctOddProduct.prod k x := by
    simpa [nonThreeDen, nonThreeNum, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using h
  exact Nat.le_of_mul_le_mul_right hc hp

theorem no_actual_cycle_in_cone {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : 45 ≤ (oddPositions c).length)
    (hcone : 8*(oddPositions c).length ≤ 5*L) : False := by
  exact DistinctOddProduct.no_sorted_product_in_cone (nth (sortedOddValues c)) hk hcone
    (fun i hi => sorted_rank c hL i (by rwa [sorted_length]))
    (actual_sorted_product c (c.all_pos (by omega)))

theorem no_actual_cycle_six_to_nine {L : Nat} (c : ShortcutCycle L) (hL : 2 < L)
    (hk : (oddPositions c).length=6 ∨ (oddPositions c).length=7 ∨
      (oddPositions c).length=8 ∨ (oddPositions c).length=9) : False := by
  exact DistinctOddProduct.no_sorted_product_six_to_nine (nth (sortedOddValues c)) hk
    (fun i hi => sorted_rank c hL i (by rwa [sorted_length]))
    (actual_sorted_product c (c.all_pos (by omega)))

end CycleMod3Adapter
