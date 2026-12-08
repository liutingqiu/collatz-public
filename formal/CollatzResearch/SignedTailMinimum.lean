import Lean.Elab.Tactic.Omega

/-!
Signed actual shortcut iterates on a fixed odd-denominator lattice.
The full-scale tail-minimum argument is elementary.  No theorem here proves
orbit injectivity, the paper's finite complexity theorem, or Collatz.
-/

set_option autoImplicit false

namespace CollatzResearch.SignedTailMinimum

/-- Euclidean integer remainder and division are used, including at negative a. -/
def signedStep (d : Nat) (a : Int) : Int :=
  if a % 2 = 0 then a / 2 else (3 * a + (d : Int)) / 2

/-- Actual iterates: time zero is a, and time t+1 takes the actual next branch. -/
def orbit (d : Nat) (a : Int) : Nat → Int
  | 0 => a
  | t + 1 => signedStep d (orbit d a t)

def signedShortcut (a : Int) : Int :=
  if a % 2 = 0 then a / 2 else (3 * a + 1) / 2

theorem signedStep_one (a : Int) : signedStep 1 a = signedShortcut a := rfl

theorem orbit_zero (d : Nat) (a : Int) : orbit d a 0 = a := rfl

theorem orbit_succ (d : Nat) (a : Int) (t : Nat) :
    orbit d a (t + 1) = signedStep d (orbit d a t) := rfl

theorem orbit_add (d : Nat) (a : Int) (s t : Nat) :
    orbit d a (s + t) = orbit d (orbit d a s) t := by
  induction t with
  | zero => simp [orbit]
  | succ t ih => simp [Nat.add_succ, orbit, ih]

theorem even_branch_exact {d : Nat} {a : Int} (ha : a % 2 = 0) :
    2 * signedStep d a = a := by
  simp only [signedStep, if_pos ha]
  omega

theorem odd_branch_divisible {d : Nat} {a : Int}
    (hd : d % 2 = 1) (ha : a % 2 ≠ 0) :
    (3 * a + (d : Int)) % 2 = 0 := by omega

theorem odd_branch_exact {d : Nat} {a : Int}
    (hd : d % 2 = 1) (ha : a % 2 ≠ 0) :
    2 * signedStep d a = 3 * a + (d : Int) := by
  have heven := odd_branch_divisible hd ha
  simp only [signedStep, if_neg ha]
  omega

/-- Both actual branches have exact division by two; no rounding error remains. -/
theorem signed_branch_semantics (d : Nat) (a : Int) (hd : d % 2 = 1) :
    (a % 2 = 0 → (2 : Int) ∣ a) ∧
    (a % 2 ≠ 0 → (2 : Int) ∣ 3 * a + (d : Int)) ∧
    2 * signedStep d a =
      (if a % 2 = 0 then a else 3 * a + (d : Int)) := by
  constructor
  · intro ha
    exact ⟨signedStep d a, (even_branch_exact ha).symm⟩
  constructor
  · intro ha
    exact ⟨signedStep d a, (odd_branch_exact hd ha).symm⟩
  · by_cases ha : a % 2 = 0
    · simpa only [if_pos ha] using even_branch_exact (d := d) ha
    · simpa only [if_neg ha] using odd_branch_exact hd ha

theorem signedStep_magnitude (d : Nat) (a : Int) (hd : d % 2 = 1) :
    2 * (signedStep d a).natAbs ≤ 3 * a.natAbs + d := by
  by_cases ha : a % 2 = 0
  · have h := congrArg Int.natAbs (even_branch_exact (d := d) ha)
    simp only [Int.natAbs_mul] at h
    change 2 * (signedStep d a).natAbs = a.natAbs at h
    omega
  · have h := congrArg Int.natAbs (odd_branch_exact hd ha)
    have hb := Int.natAbs_add_le (3 * a) (d : Int)
    simp only [Int.natAbs_mul, Int.natAbs_ofNat] at h hb
    change 2 * (signedStep d a).natAbs = (3 * a + (d : Int)).natAbs at h
    change (3 * a + (d : Int)).natAbs ≤ 3 * a.natAbs + d at hb
    omega

/-- Root 1: exact signed actual recursion and its cleared magnitude bound. -/
theorem actual_orbit_recursion_and_bound (d : Nat) (a : Int)
    (hdpos : 0 < d) (hdodd : d % 2 = 1) (t : Nat) :
    0 < d ∧
    (2 * orbit d a (t + 1) =
      if orbit d a t % 2 = 0 then orbit d a t
      else 3 * orbit d a t + (d : Int)) ∧
    2 * (orbit d a (t + 1)).natAbs ≤ 3 * (orbit d a t).natAbs + d := by
  refine ⟨hdpos, ?_, ?_⟩
  · exact (signed_branch_semantics d (orbit d a t) hdodd).2.2
  · exact signedStep_magnitude d (orbit d a t) hdodd

theorem signedShortcut_recursion_and_bound (a : Int) (t : Nat) :
    orbit 1 a (t + 1) = signedShortcut (orbit 1 a t) ∧
    2 * (orbit 1 a (t + 1)).natAbs ≤ 3 * (orbit 1 a t).natAbs + 1 := by
  exact ⟨rfl, (actual_orbit_recursion_and_bound 1 a (by decide) (by decide) t).2.2⟩

/-- The restriction to a natural input at d=1 is exactly the natural shortcut. -/
theorem signedStep_one_nat (p : Nat) :
    signedStep 1 (p : Int) =
      ((if p % 2 = 0 then p / 2 else (3 * p + 1) / 2 : Nat) : Int) := by
  unfold signedStep
  by_cases hp : p % 2 = 0
  · have hip : (p : Int) % 2 = 0 := by omega
    simp only [if_pos hp, if_pos hip]
    rfl
  · have hip : (p : Int) % 2 ≠ 0 := by omega
    simp only [if_neg hp, if_neg hip]
    rfl

/-- A tail started at an actual state is the same actual path with shifted time. -/
theorem tail_minimum_restart (d : Nat) (a : Int) (s : Nat)
    (hmin : ∀ t : Nat, s ≤ t → (orbit d a s).natAbs ≤ (orbit d a t).natAbs) :
    ∀ k : Nat, (orbit d a s).natAbs ≤ (orbit d (orbit d a s) k).natAbs := by
  intro k
  rw [← orbit_add]
  exact hmin (s + k) (by omega)

/-- Multiplication by an odd common factor preserves the actual signed map.
This makes the absence of a reduced-fraction hypothesis explicit. -/
theorem signedStep_odd_rescale (d c : Nat) (a : Int) (hdodd : d % 2 = 1)
    (hcodd : c % 2 = 1) :
    signedStep (c * d) ((c : Int) * a) = (c : Int) * signedStep d a := by
  have hcdodd : (c * d) % 2 = 1 := by
    rw [Nat.mul_mod, hcodd, hdodd]
  have hpar : ((c : Int) * a) % 2 = a % 2 := by
    rw [Int.mul_emod]
    have hc : (c : Int) % 2 = 1 := by omega
    rw [hc, Int.one_mul, Int.emod_emod]
  by_cases ha : a % 2 = 0
  · have hca : ((c : Int) * a) % 2 = 0 := hpar.trans ha
    have hleft := even_branch_exact (d := c * d) hca
    have hright := even_branch_exact (d := d) ha
    have hm := congrArg (fun z : Int => (c : Int) * z) hright
    have hdouble : 2 * signedStep (c * d) ((c : Int) * a) =
        2 * ((c : Int) * signedStep d a) := by
      calc
        2 * signedStep (c * d) ((c : Int) * a) = (c : Int) * a := hleft
        _ = (c : Int) * (2 * signedStep d a) := hm.symm
        _ = 2 * ((c : Int) * signedStep d a) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  · have hca : ((c : Int) * a) % 2 ≠ 0 := by omega
    have hleft := odd_branch_exact hcdodd hca
    have hright := odd_branch_exact hdodd ha
    have hm := congrArg (fun z : Int => (c : Int) * z) hright
    have hdouble : 2 * signedStep (c * d) ((c : Int) * a) =
        2 * ((c : Int) * signedStep d a) := by
      calc
        2 * signedStep (c * d) ((c : Int) * a) =
            3 * ((c : Int) * a) + ((c * d : Nat) : Int) := hleft
        _ = (c : Int) * (3 * a + (d : Int)) := by
          simp only [Int.mul_add, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = (c : Int) * (2 * signedStep d a) := hm.symm
        _ = 2 * ((c : Int) * signedStep d a) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega

theorem orbit_odd_rescale (d c : Nat) (a : Int) (hdodd : d % 2 = 1)
    (hcodd : c % 2 = 1) (t : Nat) :
    orbit (c * d) ((c : Int) * a) t = (c : Int) * orbit d a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit_succ, orbit_succ, ih, signedStep_odd_rescale d c _ hdodd hcodd]

/- No orbit-injectivity theorem is assumed globally below. -/

/-
The following proof of escape uses only integer discreteness and injectivity.
-/

/-- An injective sequence can visit each fixed integer at most once. -/
theorem eventually_avoids_integer (f : Nat → Int)
    (hinj : ∀ i j, f i = f j → i = j) (z : Int) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t → f t ≠ z := by
  classical
  by_cases hz : ∃ s, f s = z
  · obtain ⟨s, hs⟩ := hz
    refine ⟨s + 1, ?_⟩
    intro t ht heq
    have hts := hinj t s (heq.trans hs.symm)
    omega
  · refine ⟨0, ?_⟩
    intro t _ heq
    exact hz ⟨t, heq⟩

/-- Discreteness matters: this assertion is about integer-valued sequences. -/
theorem injective_integer_escape (f : Nat → Int)
    (hinj : ∀ i j, f i = f j → i = j) (B : Nat) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t → B ≤ (f t).natAbs := by
  induction B with
  | zero => exact ⟨0, by intro t _; omega⟩
  | succ B ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨U, hU⟩ := eventually_avoids_integer f hinj (B : Int)
    obtain ⟨V, hV⟩ := eventually_avoids_integer f hinj (-(B : Int))
    refine ⟨T + U + V, ?_⟩
    intro t ht
    have hbase := hT t (by omega)
    have hpos := hU t (by omega)
    have hneg := hV t (by omega)
    rcases Int.natAbs_eq (f t) with h | h <;> omega

/-- Root 2: no-repeat actual signed numerators eventually leave every bounded set. -/
theorem actual_orbit_escape (d : Nat) (a : Int)
    (hinj : ∀ i j, orbit d a i = orbit d a j → i = j) :
    ∀ B : Nat, ∃ T : Nat, ∀ t : Nat, T ≤ t → B ≤ (orbit d a t).natAbs := by
  exact injective_integer_escape (orbit d a) hinj

/-- Least natural satisfying P, proved without an added choice/leastness axiom. -/
theorem exists_least_nat (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  obtain ⟨n, hn⟩ := hex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmall : ∃ k, k < n ∧ P k
    · obtain ⟨k, hkn, hk⟩ := hsmall
      exact ih k hkn hk
    · refine ⟨n, hn, ?_⟩
      intro k hk
      by_cases hlt : k < n
      · exact False.elim (hsmall ⟨k, hlt, hk⟩)
      · omega

/-- The least always-high suffix starts just after the last low time. -/
theorem last_low_time (m : Nat → Nat) (H : Nat)
    (hstart : m 0 < H)
    (heventual : ∃ T, ∀ t, T ≤ t → H ≤ m t) :
    ∃ u, m u < H ∧ ∀ t, u + 1 ≤ t → H ≤ m t := by
  classical
  obtain ⟨T, hT, hleast⟩ :=
    exists_least_nat (fun T => ∀ t, T ≤ t → H ≤ m t) heventual
  have hTpos : 0 < T := by
    by_cases hn : 0 < T
    · exact hn
    · have hh := hT 0 (by omega)
      omega
  obtain ⟨u, hu⟩ : ∃ u, T = u + 1 := ⟨T - 1, by omega⟩
  subst T
  refine ⟨u, ?_, hT⟩
  by_cases hn : m u < H
  · exact hn
  · have hsafe : ∀ t, u ≤ t → H ≤ m t := by
      intro t ht
      by_cases heq : t = u
      · subst t; omega
      · exact hT t (by omega)
    have hh := hleast u hsafe
    omega

/-- The minimum magnitude on any nonempty suffix is attained at an actual time. -/
theorem suffix_minimum (m : Nat → Nat) (T : Nat) :
    ∃ s, T ≤ s ∧ m s ≤ m T ∧ ∀ t, T ≤ t → m s ≤ m t := by
  obtain ⟨v, hv, hmin⟩ := exists_least_nat
    (fun v => ∃ s, T ≤ s ∧ m s = v) ⟨m T, T, Nat.le_refl T, rfl⟩
  obtain ⟨s, hs, hvalue⟩ := hv
  refine ⟨s, hs, ?_, ?_⟩
  · have hh := hmin (m T) ⟨T, Nat.le_refl T, rfl⟩
    omega
  · intro t ht
    have hh := hmin (m t) ⟨t, ht, rfl⟩
    omega

theorem pow_two_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Root 3a: every scale strictly above the initial magnitude has a genuine
    tail-minimum state in precisely that dyadic bin. -/
theorem actual_orbit_tail_minimum_at_scale (d : Nat) (a : Int)
    (hdpos : 0 < d) (hdodd : d % 2 = 1)
    (hinj : ∀ i j, orbit d a i = orbit d a j → i = j)
    (n : Nat) (hstart : a.natAbs < d * 2 ^ n) :
    ∃ s : Nat,
      d * 2 ^ n ≤ (orbit d a s).natAbs ∧
      (orbit d a s).natAbs < d * 2 ^ (n + 1) ∧
      ∀ t : Nat, s ≤ t → (orbit d a s).natAbs ≤ (orbit d a t).natAbs := by
  let H := d * 2 ^ n
  have hdH : d ≤ H := by
    have hp : 1 ≤ 2 ^ n := pow_two_pos n
    have hmul := Nat.mul_le_mul_left d hp
    simpa only [Nat.mul_one] using hmul
  obtain ⟨u, hu, hafter⟩ := last_low_time
    (fun t => (orbit d a t).natAbs) H hstart (actual_orbit_escape d a hinj H)
  have hbound := (actual_orbit_recursion_and_bound d a hdpos hdodd u).2.2
  have hfirst : (orbit d a (u + 1)).natAbs < 2 * H := by omega
  obtain ⟨s, hs, hfirstmin, hmin⟩ :=
    suffix_minimum (fun t => (orbit d a t).natAbs) (u + 1)
  refine ⟨s, hafter s hs, ?_, ?_⟩
  · have heq : d * 2 ^ (n + 1) = 2 * H := by
      simp only [H, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  · intro t ht
    exact hmin t (by omega)

theorem index_lt_pow_two (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem pow_two_mono {m n : Nat} (hmn : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, Nat.pow_succ]; omega

/-- Root 3b: all sufficiently large integer scales, not merely a subsequence. -/
theorem actual_orbit_tail_minimum_all_large_scales (d : Nat) (a : Int)
    (hdpos : 0 < d) (hdodd : d % 2 = 1)
    (hinj : ∀ i j, orbit d a i = orbit d a j → i = j) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      ∃ s : Nat,
        d * 2 ^ n ≤ (orbit d a s).natAbs ∧
        (orbit d a s).natAbs < d * 2 ^ (n + 1) ∧
        ∀ t : Nat, s ≤ t → (orbit d a s).natAbs ≤ (orbit d a t).natAbs := by
  refine ⟨a.natAbs, ?_⟩
  intro n hn
  apply actual_orbit_tail_minimum_at_scale d a hdpos hdodd hinj n
  have hp := pow_two_mono hn
  have hindex := index_lt_pow_two a.natAbs
  have hd : 1 ≤ d := hdpos
  have hmul := Nat.mul_le_mul_right (2 ^ n) hd
  omega

end CollatzResearch.SignedTailMinimum
