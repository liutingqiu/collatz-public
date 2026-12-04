import CollatzResearch.FiveProduct
import Init.Data.List.Nat.Range

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FiveProductConstruction
open CollatzResearch

def indexAt {L : Nat} (c : ShortcutCycle L) (n : Nat) : Fin L :=
  ⟨n % L, Nat.mod_lt _ c.hL⟩

def valueAt {L : Nat} (c : ShortcutCycle L) (n : Nat) : Nat := c.x (indexAt c n)

theorem cycAdd_indexAt {L : Nat} (c : ShortcutCycle L) (a d : Nat) :
    cycAdd c.hL (indexAt c a) d = indexAt c (a+d) := by
  ext
  exact (Nat.mod_add_mod a L d)

theorem valueAt_add_period {L : Nat} (c : ShortcutCycle L) (n : Nat) :
    valueAt c (n+L) = valueAt c n := by
  simp [valueAt, indexAt]

theorem shortcut_run_interval {L : Nat} (c : ShortcutCycle L) (a b : Nat)
    (hab : a < b) (ho : valueAt c a % 2 = 1)
    (hev : ∀ n, a < n → n < b → valueAt c n % 2 = 0) :
    2^(b-a) * valueAt c b = 3*valueAt c a+1 := by
  have hrun := cyc_run_formula c (indexAt c a) (b-a) (by omega) ho
    (by
      intro e he0 hed
      rw [cycAdd_indexAt]
      exact hev (a+e) (by omega) (by omega))
  rw [cycAdd_indexAt, Nat.add_sub_of_le (Nat.le_of_lt hab)] at hrun
  simpa [valueAt, Nat.mul_comm] using hrun

theorem no_one_at_length_gt_two {L : Nat} (c : ShortcutCycle L)
    (hL : 2 < L) (i : Fin L) : c.x i ≠ 1 := by
  intro hi
  have hx : c.x (cycAdd c.hL i 2) = c.x i := by
    rw [x_cycAdd, hi]
    decide
  have heq : cycAdd c.hL i 2 = i := by
    by_cases h : cycAdd c.hL i 2 = i
    · exact h
    · exact False.elim (c.pairwise _ _ h hx)
  have h20 : (2:Nat)=0 := cycAdd_left_cancel c.hL i hL c.hL
    (heq.trans (cycAdd_zero c.hL i).symm)
  omega

theorem no_five_odds_ordered {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (a b d e f : Nat)
    (hab : a < b) (hbd : b < d) (hde : d < e) (hef : e < f) (hfL : f < L)
    (ha : valueAt c a % 2 = 1) (hb : valueAt c b % 2 = 1)
    (hd : valueAt c d % 2 = 1) (he : valueAt c e % 2 = 1)
    (hf : valueAt c f % 2 = 1)
    (honly : ∀ n, n < L → valueAt c n % 2 = 1 →
      n=a ∨ n=b ∨ n=d ∨ n=e ∨ n=f) : False := by
  have hL : 2 < L := by omega
  have lower (n : Nat) (ho : valueAt c n % 2 = 1) : 3 ≤ valueAt c n := by
    have hp := hpos (indexAt c n)
    have hn := no_one_at_length_gt_two c hL (indexAt c n)
    change 0 < valueAt c n at hp
    change valueAt c n ≠ 1 at hn
    omega
  have even_gap (v w : Nat) (hvw : v < w)
      (hgap : ∀ n, v < n → n < w →
        n≠a ∧ n≠b ∧ n≠d ∧ n≠e ∧ n≠f) (hwL : w ≤ L) :
      ∀ n, v < n → n < w → valueAt c n % 2 = 0 := by
    intro n hvn hnw
    by_cases ho : valueAt c n % 2 = 1
    · have hn := honly n (by omega) ho
      have hg := hgap n hvn hnw
      omega
    · have hm := Nat.mod_two_eq_zero_or_one (valueAt c n)
      omega
  have h0 := shortcut_run_interval c a b hab ha
    (even_gap a b hab (by intro n hn1 hn2; omega) (by omega))
  have h1 := shortcut_run_interval c b d hbd hb
    (even_gap b d hbd (by intro n hn1 hn2; omega) (by omega))
  have h2 := shortcut_run_interval c d e hde hd
    (even_gap d e hde (by intro n hn1 hn2; omega) (by omega))
  have h3 := shortcut_run_interval c e f hef he
    (even_gap e f hef (by intro n hn1 hn2; omega) (by omega))
  have hevwrap : ∀ n, f < n → n < a+L → valueAt c n % 2 = 0 := by
    intro n hfn hna
    by_cases hnL : n < L
    · by_cases ho : valueAt c n % 2 = 1
      · have hn := honly n hnL ho
        omega
      · have hm := Nat.mod_two_eq_zero_or_one (valueAt c n)
        omega
    · have heq : n = (n-L)+L := by omega
      have hv : valueAt c n = valueAt c (n-L) := by
        calc
          valueAt c n = valueAt c ((n-L)+L) := congrArg (valueAt c) heq
          _ = valueAt c (n-L) := valueAt_add_period c (n-L)
      rw [hv]
      by_cases ho : valueAt c (n-L) % 2 = 1
      · have hn := honly (n-L) (by omega) ho
        omega
      · have hm := Nat.mod_two_eq_zero_or_one (valueAt c (n-L))
        omega
  have h4 := shortcut_run_interval c f (a+L) (by omega) hf hevwrap
  rw [valueAt_add_period] at h4
  exact no_closed_chain_ge_three
    (valueAt c a) (valueAt c b) (valueAt c d) (valueAt c e) (valueAt c f)
    (b-a) (d-b) (e-d) (f-e) (a+L-f)
    (lower a ha) (lower b hb) (lower d hd) (lower e he) (lower f hf)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    h0 h1 h2 h3 h4

def oddPositions {L : Nat} (c : ShortcutCycle L) : List Nat :=
  (List.range L).filter (fun n => valueAt c n % 2 == 1)

theorem mem_oddPositions {L : Nat} (c : ShortcutCycle L) (n : Nat) :
    n ∈ oddPositions c ↔ n < L ∧ valueAt c n % 2 = 1 := by
  simp [oddPositions, List.mem_filter, List.mem_range]

theorem list_length_five {α : Type} (xs : List α) (h : xs.length = 5) :
    ∃ a b c d e, xs = [a,b,c,d,e] := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => simp at h
    | cons b xs =>
      cases xs with
      | nil => simp at h
      | cons c xs =>
        cases xs with
        | nil => simp at h
        | cons d xs =>
          cases xs with
          | nil => simp at h
          | cons e xs =>
            cases xs with
            | nil => exact ⟨a,b,c,d,e,rfl⟩
            | cons f xs => simp at h

/-- Exactly five odd positions in a positive pairwise-distinct shortcut cycle
    are impossible. L is arbitrary; it is not assumed to be five. -/
theorem no_shortcut_cycle_five_odds {L : Nat} (c : ShortcutCycle L)
    (hpos : ∀ i, 0 < c.x i) (hfive : (oddPositions c).length = 5) : False := by
  obtain ⟨a,b,d,e,f,hlist⟩ := list_length_five (oddPositions c) hfive
  have hsorted : List.Pairwise (fun x y : Nat => x<y) [a,b,d,e,f] := by
    rw [← hlist]
    exact List.Pairwise.filter _ List.pairwise_lt_range
  obtain ⟨haball, htail1⟩ := List.pairwise_cons.mp hsorted
  obtain ⟨hbdall, htail2⟩ := List.pairwise_cons.mp htail1
  obtain ⟨hdeall, htail3⟩ := List.pairwise_cons.mp htail2
  obtain ⟨hefall, _⟩ := List.pairwise_cons.mp htail3
  have hab : a < b := haball b (by simp)
  have hbd : b < d := hbdall d (by simp)
  have hde : d < e := hdeall e (by simp)
  have hef : e < f := hefall f (by simp)
  have hmem (n : Nat) (hn : n ∈ [a,b,d,e,f]) :
      n < L ∧ valueAt c n % 2 = 1 := by
    apply (mem_oddPositions c n).mp
    rw [hlist]
    exact hn
  have ha := hmem a (by simp)
  have hb := hmem b (by simp)
  have hd := hmem d (by simp)
  have he := hmem e (by simp)
  have hf := hmem f (by simp)
  apply no_five_odds_ordered c hpos a b d e f
    hab hbd hde hef hf.1 ha.2 hb.2 hd.2 he.2 hf.2
  intro n hn ho
  have hm := (mem_oddPositions c n).mpr ⟨hn,ho⟩
  rw [hlist] at hm
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm

#print axioms shortcut_run_interval
#print axioms no_one_at_length_gt_two
#print axioms no_five_odds_ordered
#print axioms no_shortcut_cycle_five_odds

end FiveProductConstruction
