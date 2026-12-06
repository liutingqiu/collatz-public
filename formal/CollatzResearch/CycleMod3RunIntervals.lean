import CollatzResearch.CycleMod3Adapter

/-! A second derivation of the product identity, using the frozen
shortcut_run_interval theorem at every consecutive odd source, including wrap.
All interval, coverage, telescoping, and endpoint hypotheses are constructed here
from the actual cycle. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CycleMod3Adapter
open CollatzResearch FiveProductConstruction

theorem nth_strict {xs : List Nat} (hs : xs.Pairwise (fun a b => a < b))
    (i j : Nat) (hi : i < xs.length) (hj : j < xs.length) (hij : i < j) :
    nth xs i < nth xs j := by
  rw [nth_eq _ i hi, nth_eq _ j hj]
  exact List.pairwise_iff_getElem.mp hs i j hi hj hij

theorem nth_mono {xs : List Nat} (hs : xs.Pairwise (fun a b => a < b))
    (i j : Nat) (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    nth xs i ≤ nth xs j := by
  by_cases he : i=j
  · subst j; exact Nat.le_refl _
  · exact Nat.le_of_lt (nth_strict hs i j hi hj (by omega))

theorem odd_positions_strict {L : Nat} (c : ShortcutCycle L) :
    (oddPositions c).Pairwise (fun a b => a < b) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem odd_positions_nonempty {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) : 0 < (oddPositions c).length := by
  obtain ⟨i, hi⟩ := positive_cycle_has_odd_term c hpos
  have hm : i.val ∈ oddPositions c := by
    apply (mem_oddPositions c _).mpr
    refine ⟨i.isLt, ?_⟩
    have heq : indexAt c i.val = i := by
      ext
      exact Nat.mod_eq_of_lt i.isLt
    simpa only [valueAt, heq] using hi
  exact List.length_pos_of_mem hm

def runCut {L : Nat} (c : ShortcutCycle L) (i : Nat) : Nat :=
  if i < (oddPositions c).length then nth (oddPositions c) i
  else nth (oddPositions c) 0+L

def runGap {L : Nat} (c : ShortcutCycle L) (i : Nat) : Nat :=
  runCut c (i+1) - runCut c i

theorem cut_is_odd_position {L : Nat} (c : ShortcutCycle L) (i : Nat)
    (hi : i < (oddPositions c).length) :
    runCut c i < L ∧ valueAt c (runCut c i) % 2 = 1 := by
  unfold runCut
  rw [if_pos hi]
  exact (mem_oddPositions c _).mp (nth_mem _ i hi)

theorem runCut_increases {L : Nat} (c : ShortcutCycle L) (i : Nat)
    (hi : i < (oddPositions c).length) : runCut c i < runCut c (i+1) := by
  by_cases hn : i+1 < (oddPositions c).length
  · simp only [runCut, if_pos hi, if_pos hn]
    exact nth_strict (odd_positions_strict c) i (i+1) hi hn (by omega)
  · have h := (cut_is_odd_position c i hi).1
    simp only [runCut, if_neg hn, if_pos hi] at h ⊢
    omega

theorem interval_no_odd {L : Nat} (c : ShortcutCycle L) (i : Nat)
    (hi : i < (oddPositions c).length) (n : Nat)
    (hn0 : runCut c i < n) (hn1 : n < runCut c (i+1)) :
    valueAt c n % 2 = 0 := by
  have hfirst : 0 < (oddPositions c).length := by omega
  have hp := odd_positions_strict c
  by_cases ho : valueAt c n % 2 = 1
  · by_cases hnext : i+1 < (oddPositions c).length
    · have hbound := (cut_is_odd_position c (i+1) hnext).1
      have hnL : n < L := by omega
      have hm := (mem_oddPositions c n).mpr ⟨hnL, ho⟩
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hm
      have hx : nth (oddPositions c) j = n := by rwa [nth_eq _ j hj]
      have hs : runCut c i = nth (oddPositions c) i := if_pos hi
      have ht : runCut c (i+1) = nth (oddPositions c) (i+1) := if_pos hnext
      by_cases hji : j ≤ i
      · have h := nth_mono hp j i hj hi hji
        omega
      · have h := nth_mono hp (i+1) j hnext hj (by omega)
        omega
    · have hs : runCut c i = nth (oddPositions c) i := if_pos hi
      have ht : runCut c (i+1) = nth (oddPositions c) 0+L := if_neg hnext
      by_cases hnL : n < L
      · have hm := (mem_oddPositions c n).mpr ⟨hnL, ho⟩
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hm
        have hx : nth (oddPositions c) j = n := by rwa [nth_eq _ j hj]
        have h := nth_mono hp j i hj hi (by omega)
        omega
      · have hnf : n-L < nth (oddPositions c) 0 := by omega
        have hfL : nth (oddPositions c) 0 < L :=
          ((mem_oddPositions c _).mp (nth_mem _ 0 hfirst)).1
        have hv : valueAt c (n-L) = valueAt c n := by
          have h := valueAt_add_period c (n-L)
          have heq : n-L+L=n := by omega
          rw [heq] at h
          exact h.symm
        have hm := (mem_oddPositions c (n-L)).mpr ⟨by omega, by rw [hv]; exact ho⟩
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hm
        have hx : nth (oddPositions c) j = n-L := by rwa [nth_eq _ j hj]
        have h := nth_mono hp 0 j hfirst hj (by omega)
        omega
  · omega

/-- Every run equation is obtained from the frozen actual-cycle interval theorem. -/
theorem actual_run_equation {L : Nat} (c : ShortcutCycle L) (i : Nat)
    (hi : i < (oddPositions c).length) :
    2^(runGap c i) * valueAt c (runCut c (i+1)) =
      3*valueAt c (runCut c i)+1 := by
  exact shortcut_run_interval c _ _ (runCut_increases c i hi)
    (cut_is_odd_position c i hi).2 (interval_no_odd c i hi)

theorem runCut_close {L : Nat} (c : ShortcutCycle L)
    (hk : 0 < (oddPositions c).length) :
    runCut c (oddPositions c).length = runCut c 0+L := by
  simp [runCut, hk]

theorem actual_run_total {L : Nat} (c : ShortcutCycle L)
    (hk : 0 < (oddPositions c).length) :
    sumBelow (oddPositions c).length (runGap c) = L := by
  have hpartial (t : Nat) (ht : t ≤ (oddPositions c).length) :
      sumBelow t (runGap c) + runCut c 0 = runCut c t := by
    induction t with
    | zero => simp [sumBelow]
    | succ t ih =>
      have ih := ih (by omega)
      have hinc := runCut_increases c t (by omega)
      simp only [sumBelow, runGap]
      omega
  have h := hpartial (oddPositions c).length (Nat.le_refl _)
  rw [runCut_close c hk] at h
  omega

theorem prod_congr {k : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < k → f i = g i) :
    DistinctOddProduct.prod k f = DistinctOddProduct.prod k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [DistinctOddProduct.prod, DistinctOddProduct.prod,
      ih (fun i hi => h i (by omega)), h k (by omega)]

theorem prod_pow_sum (k : Nat) (g : Nat → Nat) :
    DistinctOddProduct.prod k (fun i => 2^(g i)) = 2^(sumBelow k g) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [DistinctOddProduct.prod, sumBelow, ih, Nat.pow_add]

theorem prod_shift_close (k : Nat) (b : Nat → Nat) (hc : b k = b 0) :
    DistinctOddProduct.prod k (fun i => b (i+1)) = DistinctOddProduct.prod k b := by
  cases k with
  | zero => rfl
  | succ k =>
    change DistinctOddProduct.prod k (fun i => b (i+1)) * b (k+1) = _
    rw [hc, prod_head]
    exact Nat.mul_comm _ _

theorem product_of_run_equations (k : Nat) (g b : Nat → Nat)
    (heq : ∀ i, i < k → 2^(g i)*b (i+1) = 3*b i+1)
    (hclose : b k = b 0) :
    2^(sumBelow k g) * DistinctOddProduct.prod k b =
      DistinctOddProduct.prod k (fun i => 3*b i+1) := by
  have h := prod_congr heq
  rw [DistinctOddProduct.prod_mul, prod_pow_sum,
    prod_shift_close k b hclose] at h
  exact h

/-- Product equality from the actual odd-run equations, not an interface premise. -/
theorem actual_run_product {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) :
    2^L * lprod (orbitOddValues c) id =
      lprod (orbitOddValues c) (fun x => 3*x+1) := by
  let k := (oddPositions c).length
  let b := fun i => valueAt c (runCut c i)
  have hk := odd_positions_nonempty c hpos
  have hc : b k = b 0 := by
    dsimp [b, k]
    rw [runCut_close c hk, valueAt_add_period]
  have h := product_of_run_equations k (runGap c) b (actual_run_equation c) hc
  rw [actual_run_total c hk] at h
  have hprod (f : Nat → Nat) :
      lprod (orbitOddValues c) f = DistinctOddProduct.prod k (fun i => f (b i)) := by
    rw [orbitOddValues, lprod_map, lprod_to_prod]
    apply prod_congr
    intro i hi
    simp only [b, runCut, if_pos hi]
  simpa only [hprod, id_eq] using h

/-- The independent run-interval derivation also feeds the same sorted interface. -/
theorem actual_sorted_product_from_runs {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) :
    2^L * DistinctOddProduct.prod (oddPositions c).length (nth (sortedOddValues c)) =
      DistinctOddProduct.prod (oddPositions c).length
        (fun i => 3*nth (sortedOddValues c) i+1) := by
  have h := actual_run_product c hpos
  rw [← lprod_perm (sorted_perm c) id,
    ← lprod_perm (sorted_perm c) (fun x => 3*x+1)] at h
  simpa only [lprod_to_prod, sorted_length, id_eq] using h

end CycleMod3Adapter
