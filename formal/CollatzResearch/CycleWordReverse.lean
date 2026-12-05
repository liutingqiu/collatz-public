import CollatzResearch.Cycle

namespace CollatzWordReverse

open CollatzResearch

def OddNat (n : Nat) : Prop := n % 2 = 1

theorem oddNat_pos {n : Nat} (h : OddNat n) : 0 < n := by
  unfold OddNat at h
  omega

theorem pow_two_mod_two_of_pos {n : Nat} (hn : 0 < n) :
    2 ^ n % 2 = 0 := by
  cases n with
  | zero => omega
  | succ n => simp [Nat.pow_succ, Nat.mul_mod]

@[simp] theorem odd_three_pow (r : Nat) : OddNat (3 ^ r) := by
  induction r with
  | zero => simp [OddNat]
  | succ r ih =>
      change (3 ^ r * 3) % 2 = 1
      rw [Nat.mul_mod, ih]

theorem even_of_odd_mul_even {m z : Nat} (hm : OddNat m)
    (hprod : (m * z) % 2 = 0) : z % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · exact hz
  · have hbad : m % 2 = 0 := by
      simpa [hz, Nat.mul_mod] using hprod
    have hodd : m % 2 = 1 := hm
    omega

theorem pow_two_dvd_odd_mul_cancel :
    ∀ (n m z : Nat), OddNat m → 2 ^ n ∣ m * z → 2 ^ n ∣ z
  | 0, m, z, hm, hdiv => by
      exact ⟨z, by simp⟩
  | n + 1, m, z, hm, hdiv => by
      have htwo_pow : 2 ∣ 2 ^ (n + 1) := by
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_left 2 (2 ^ n)
      have htwo_prod : 2 ∣ m * z := Nat.dvd_trans htwo_pow hdiv
      have hprod_mod : (m * z) % 2 = 0 := Nat.mod_eq_zero_of_dvd htwo_prod
      have hzmod : z % 2 = 0 := even_of_odd_mul_even hm hprod_mod
      obtain ⟨z', hz'⟩ := Nat.dvd_of_mod_eq_zero hzmod
      have hz_eq : z = 2 * z' := hz'
      rcases hdiv with ⟨q, hq⟩
      have hq' : m * z' = 2 ^ n * q := by
        apply Nat.mul_right_cancel (m := 2) (by decide)
        calc
          m * z' * 2 = m * (2 * z') := by
            rw [Nat.mul_assoc, Nat.mul_comm z' 2]
          _ = m * z := by rw [hz_eq]
          _ = 2 ^ (n + 1) * q := hq
          _ = (2 ^ n * q) * 2 := by
            rw [Nat.pow_succ]
            simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hdiv' : 2 ^ n ∣ m * z' := ⟨q, hq'⟩
      have hcancel := pow_two_dvd_odd_mul_cancel n m z' hm hdiv'
      rcases hcancel with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      calc
        z = 2 * z' := hz_eq
        _ = 2 * (2 ^ n * r) := by rw [hr]
        _ = 2 ^ (n + 1) * r := by
          rw [Nat.pow_succ]
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prefix_odd_from_closed {u S m A K x : Nat}
    (hS : u + 1 ≤ S) (hm : OddNat m) (hK : OddNat K)
    (hclosed : 2 ^ S * x = m * A + 2 ^ u * K) :
    ∃ q : Nat, A = 2 ^ u * q ∧ OddNat q := by
  have hpow_uS : 2 ^ u ∣ 2 ^ S := Nat.pow_dvd_pow 2 (by omega)
  have hleft : 2 ^ u ∣ 2 ^ S * x :=
    Nat.dvd_trans hpow_uS (Nat.dvd_mul_right (2 ^ S) x)
  have htail : 2 ^ u ∣ 2 ^ u * K := Nat.dvd_mul_right (2 ^ u) K
  have hprod : 2 ^ u ∣ m * A := by
    apply (Nat.dvd_add_iff_left htail).2
    rw [← hclosed]
    exact hleft
  have hA : 2 ^ u ∣ A := pow_two_dvd_odd_mul_cancel u m A hm hprod
  have hnot : ¬ 2 ^ (u + 1) ∣ A := by
    intro hbad
    rcases hbad with ⟨r, hr⟩
    have hprod1 : 2 ^ (u + 1) ∣ m * A := by
      refine ⟨m * r, ?_⟩
      calc
        m * A = m * (2 ^ (u + 1) * r) := by rw [hr]
        _ = 2 ^ (u + 1) * (m * r) := by
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hpow1 : 2 ^ (u + 1) ∣ 2 ^ S := Nat.pow_dvd_pow 2 hS
    have hleft1 : 2 ^ (u + 1) ∣ 2 ^ S * x :=
      Nat.dvd_trans hpow1 (Nat.dvd_mul_right (2 ^ S) x)
    have htail1 : 2 ^ (u + 1) ∣ 2 ^ u * K := by
      apply (Nat.dvd_add_iff_right hprod1).2
      rw [← hclosed]
      exact hleft1
    rcases htail1 with ⟨q, hq⟩
    have hK_eq : K = 2 * q := by
      apply Nat.mul_left_cancel (n := 2 ^ u) (Nat.pow_pos (by decide))
      calc
        2 ^ u * K = 2 ^ (u + 1) * q := hq
        _ = 2 ^ u * (2 * q) := by
          rw [Nat.pow_succ]
          simp [Nat.mul_assoc]
    have hK_eq0 : K % 2 = 0 := by rw [hK_eq]; simp
    have hK_eq1 : K % 2 = 1 := hK
    omega
  rcases hA with ⟨q, hq⟩
  refine ⟨q, hq, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · have hqdiv : 2 ∣ q := Nat.dvd_of_mod_eq_zero hq0
    rcases hqdiv with ⟨r, hr⟩
    exfalso
    apply hnot
    refine ⟨r, ?_⟩
    calc
      A = 2 ^ u * q := hq
      _ = 2 ^ u * (2 * r) := by rw [hr]
      _ = 2 ^ (u + 1) * r := by
        rw [Nat.pow_add, show 2 ^ 1 = 2 by decide]
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  · exact hq1

def sigmaDelta (s : Nat → Nat) (j n : Nat) : Nat :=
  sumBelow n (fun h => s (j + h))

theorem sigma_add_delta (s : Nat → Nat) (j n : Nat) :
    sigma s (j + n) = sigma s j + sigmaDelta s j n := by
  induction n with
  | zero => simp [sigmaDelta, sigma, sumBelow]
  | succ n ih =>
      rw [show j + (n + 1) = (j + n) + 1 by omega, sigma, ih]
      simp only [sigmaDelta, sumBelow_succ]
      omega

def prefixCoeff (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 3 * prefixCoeff s n + 2 ^ sigma s n

theorem sigma_pos {s : Nat → Nat} (hs : ∀ i, 0 < s i) {n : Nat}
    (hn : 0 < n) : 0 < sigma s n := by
  cases n with
  | zero => omega
  | succ n =>
      simp only [sigma]
      exact Nat.add_pos_right _ (hs n)

theorem prefixCoeff_odd {s : Nat → Nat} (hs : ∀ i, 0 < s i)
    : ∀ k, OddNat (prefixCoeff s (k + 1)) := by
  intro k
  induction k with
  | zero => simp [prefixCoeff, OddNat, sigma]
  | succ k ih =>
      have hprev : OddNat (prefixCoeff s (k + 1)) := ih
      have hsigma : 0 < sigma s (k + 1) := sigma_pos hs (by omega)
      unfold prefixCoeff
      change (3 * prefixCoeff s (k + 1) +
        2 ^ sigma s (k + 1)) % 2 = 1
      rw [Nat.add_mod, Nat.mul_mod, hprev]
      have hpow : 2 ^ sigma s (k + 1) % 2 = 0 := by
        exact pow_two_mod_two_of_pos hsigma
      rw [hpow]

def tailCoeff (s : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 3 * tailCoeff s j n + 2 ^ sigmaDelta s j n

theorem prefix_factorization (s : Nat → Nat) (j n : Nat) :
    prefixCoeff s (j + n) =
      3 ^ n * prefixCoeff s j + 2 ^ sigma s j * tailCoeff s j n := by
  induction n with
  | zero => simp [tailCoeff]
  | succ n ih =>
      rw [show j + (n + 1) = (j + n) + 1 by omega, prefixCoeff, ih]
      have hpow : 2 ^ sigma s (j + n) =
          2 ^ sigma s j * 2 ^ sigmaDelta s j n := by
        rw [sigma_add_delta, Nat.pow_add]
      rw [hpow]
      simp [tailCoeff, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc,
        Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

theorem tailCoeff_odd {s : Nat → Nat} (hs : ∀ i, 0 < s i)
    (j : Nat) : ∀ n, OddNat (tailCoeff s j (n + 1)) := by
  intro n
  induction n with
  | zero => simp [tailCoeff, OddNat, sigmaDelta, sumBelow]
  | succ n ih =>
      have hdelta : 0 < sigmaDelta s j (n + 1) := by
        unfold sigmaDelta
        rw [sumBelow_succ]
        have hterm := hs (j + n)
        omega
      have hodd := ih
      unfold tailCoeff
      change (3 * tailCoeff s j (n + 1) +
        2 ^ sigmaDelta s j (n + 1)) % 2 = 1
      rw [Nat.add_mod, Nat.mul_mod, hodd]
      have hpow : 2 ^ sigmaDelta s j (n + 1) % 2 = 0 := by
        exact pow_two_mod_two_of_pos hdelta
      rw [hpow]

theorem closed_affine_from_divisibility
    (s : Nat → Nat) (k : Nat) (x : Nat)
    (hD : 0 < 2 ^ sigma s k - 3 ^ k)
    (hquot : prefixCoeff s k = (2 ^ sigma s k - 3 ^ k) * x) :
    2 ^ sigma s k * x = 3 ^ k * x + prefixCoeff s k := by
  have hlt : 3 ^ k < 2 ^ sigma s k :=
    (Nat.sub_pos_iff_lt.mp hD)
  have hle : 3 ^ k ≤ 2 ^ sigma s k := Nat.le_of_lt hlt
  have hmul : 3 ^ k * x ≤ 2 ^ sigma s k * x :=
    Nat.mul_le_mul_right _ hle
  have hsub : 2 ^ sigma s k * x - 3 ^ k * x = prefixCoeff s k := by
    rw [← Nat.mul_sub_right_distrib]
    exact hquot.symm
  calc
    2 ^ sigma s k * x =
        (2 ^ sigma s k * x - 3 ^ k * x) + 3 ^ k * x :=
      (Nat.sub_add_cancel hmul).symm
    _ = prefixCoeff s k + 3 ^ k * x := by rw [hsub]
    _ = 3 ^ k * x + prefixCoeff s k := Nat.add_comm _ _

theorem prefix_oddity_from_divisibility
    (s : Nat → Nat) (hs : ∀ i, 0 < s i) (k : Nat)
    (x : Nat) (hD : 0 < 2 ^ sigma s k - 3 ^ k)
    (hquot : prefixCoeff s k =
      (2 ^ sigma s k - 3 ^ k) * x)
    (j : Nat) (hjk : j < k) :
    ∃ q : Nat,
      3 ^ j * x + prefixCoeff s j = 2 ^ sigma s j * q ∧
        OddNat q := by
  have htail_len : 0 < k - j := by omega
  have htail : OddNat (tailCoeff s j (k - j)) :=
    by
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt htail_len)
      rw [hr]
      exact tailCoeff_odd hs j r
  have hfac := prefix_factorization s j (k - j)
  have hfac' : prefixCoeff s k =
      3 ^ (k - j) * prefixCoeff s j +
        2 ^ sigma s j * tailCoeff s j (k - j) := by
    rw [← hfac]
    congr 1
    omega
  have hclosed := closed_affine_from_divisibility s k x hD hquot
  have hrewrite : 2 ^ sigma s k * x =
      3 ^ (k - j) * (3 ^ j * x + prefixCoeff s j) +
        2 ^ sigma s j * tailCoeff s j (k - j) := by
    rw [hclosed, hfac']
    rw [Nat.mul_add]
    have hp : 3 ^ (k - j) * (3 ^ j * x) = 3 ^ k * x := by
      calc
        3 ^ (k - j) * (3 ^ j * x) =
            (3 ^ (k - j) * 3 ^ j) * x := by
              rw [Nat.mul_assoc]
        _ = 3 ^ ((k - j) + j) * x := by
              rw [← Nat.pow_add]
        _ = 3 ^ k * x := by
              congr 2
              omega
    rw [hp]
    simp [Nat.add_assoc]
  have hprefix := prefix_odd_from_closed
    (u := sigma s j) (S := sigma s k) (m := 3 ^ (k - j))
    (A := 3 ^ j * x + prefixCoeff s j)
    (K := tailCoeff s j (k - j)) (x := x)
    (by
      have hsum := sigma_add_delta s j (k - j)
      have hpos : 0 < sigmaDelta s j (k - j) := by
        cases hlen : k - j with
        | zero => omega
        | succ r =>
          change 0 < sigmaDelta s j (r + 1)
          unfold sigmaDelta
          rw [sumBelow_succ]
          exact Nat.add_pos_right _ (hs (j + r))
      have hjk_eq : j + (k - j) = k := by omega
      rw [hjk_eq] at hsum
      omega)
    (odd_three_pow (k - j)) htail hrewrite
  exact hprefix

theorem prefix_oddity_from_divisibility_le
    (s : Nat → Nat) (hs : ∀ i, 0 < s i) (k : Nat) (hk : 0 < k)
    (x : Nat) (hD : 0 < 2 ^ sigma s k - 3 ^ k)
    (hquot : prefixCoeff s k =
      (2 ^ sigma s k - 3 ^ k) * x)
    (j : Nat) (hjk : j ≤ k) :
    ∃ q : Nat,
      3 ^ j * x + prefixCoeff s j = 2 ^ sigma s j * q ∧ OddNat q := by
  by_cases hlt : j < k
  · exact prefix_oddity_from_divisibility s hs k x hD hquot j hlt
  · have hjk' : j = k := by omega
    subst j
    have hclosed := closed_affine_from_divisibility s k x hD hquot
    have hxodd : OddNat x := by
      have hsigma : 0 < sigma s k := sigma_pos hs hk
      have hpow : 2 ^ sigma s k % 2 = 0 := by
        exact pow_two_mod_two_of_pos hsigma
      have hleft := congrArg (fun n : Nat => n % 2) hclosed
      change (2 ^ sigma s k * x) % 2 =
        (3 ^ k * x + prefixCoeff s k) % 2 at hleft
      rw [Nat.mul_mod, hpow] at hleft
      simp only [Nat.zero_mul, Nat.zero_mod] at hleft
      have hthree : (3 ^ k * x) % 2 = x % 2 := by
        rw [Nat.mul_mod, (odd_three_pow k), Nat.one_mul, Nat.mod_mod]
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      have hleft' : 0 =
          (3 ^ (r + 1) * x + prefixCoeff s (r + 1)) % 2 := by
        simpa [hr] using hleft
      have hthree' : (3 ^ (r + 1) * x) % 2 = x % 2 := by
        rw [Nat.mul_mod, (odd_three_pow (r + 1)), Nat.one_mul, Nat.mod_mod]
      rw [Nat.add_mod, hthree', (prefixCoeff_odd hs r)] at hleft'
      have hleft := hleft'
      unfold OddNat
      omega
    refine ⟨x, ?_, hxodd⟩
    simpa [Nat.mul_comm] using hclosed.symm

def prefixState (s : Nat → Nat) (x j : Nat) : Nat :=
  (3 ^ j * x + prefixCoeff s j) / 2 ^ sigma s j

theorem prefixState_spec
    (s : Nat → Nat) (hs : ∀ i, 0 < s i) (k : Nat) (hk : 0 < k)
    (x : Nat) (hD : 0 < 2 ^ sigma s k - 3 ^ k)
    (hquot : prefixCoeff s k =
      (2 ^ sigma s k - 3 ^ k) * x)
    (j : Nat) (hjk : j ≤ k) :
    2 ^ sigma s j * prefixState s x j =
      3 ^ j * x + prefixCoeff s j := by
  obtain ⟨q, hq, hqodd⟩ :=
    prefix_oddity_from_divisibility_le s hs k hk x hD hquot j hjk
  have hdiv : 2 ^ sigma s j ∣ 3 ^ j * x + prefixCoeff s j :=
    ⟨q, hq⟩
  have hmul :
      2 ^ sigma s j * prefixState s x j =
        3 ^ j * x + prefixCoeff s j := by
    unfold prefixState
    calc
      2 ^ sigma s j *
          ((3 ^ j * x + prefixCoeff s j) / 2 ^ sigma s j) =
          ((3 ^ j * x + prefixCoeff s j) / 2 ^ sigma s j) *
            2 ^ sigma s j := Nat.mul_comm _ _
      _ = 3 ^ j * x + prefixCoeff s j := Nat.div_mul_cancel hdiv
  have hqstate : prefixState s x j = q := by
    apply Nat.mul_left_cancel (n := 2 ^ sigma s j)
      (Nat.pow_pos (by decide))
    calc
      2 ^ sigma s j * prefixState s x j =
          3 ^ j * x + prefixCoeff s j := hmul
      _ = 2 ^ sigma s j * q := hq
  rw [hqstate]
  exact hq.symm

theorem prefixState_odd
    (s : Nat → Nat) (hs : ∀ i, 0 < s i) (k : Nat) (hk : 0 < k)
    (x : Nat) (hD : 0 < 2 ^ sigma s k - 3 ^ k)
    (hquot : prefixCoeff s k =
      (2 ^ sigma s k - 3 ^ k) * x)
    (j : Nat) (hjk : j ≤ k) : OddNat (prefixState s x j) := by
  obtain ⟨q, hq, hqodd⟩ :=
    prefix_oddity_from_divisibility_le s hs k hk x hD hquot j hjk
  have hstate := prefixState_spec s hs k hk x hD hquot j hjk
  have hqstate : prefixState s x j = q := by
    apply Nat.mul_left_cancel (n := 2 ^ sigma s j)
      (Nat.pow_pos (by decide))
    calc
      2 ^ sigma s j * prefixState s x j =
          3 ^ j * x + prefixCoeff s j := hstate
      _ = 2 ^ sigma s j * q := hq
  rw [hqstate]
  exact hqodd

theorem prefixState_zero (s : Nat → Nat) (x : Nat) :
    prefixState s x 0 = x := by
  simp [prefixState, sigma, prefixCoeff]

theorem prefixState_terminal
    (s : Nat → Nat) (k : Nat)
    (x : Nat) (hD : 0 < 2 ^ sigma s k - 3 ^ k)
    (hquot : prefixCoeff s k =
      (2 ^ sigma s k - 3 ^ k) * x) :
    prefixState s x k = x := by
  have hclosed := closed_affine_from_divisibility s k x hD hquot
  unfold prefixState
  rw [← hclosed]
  exact Nat.mul_div_cancel_left x (Nat.pow_pos (by decide))

theorem prefixState_transition
    (s : Nat → Nat) (hs : ∀ i, 0 < s i) (k : Nat) (hk : 0 < k)
    (x : Nat) (hD : 0 < 2 ^ sigma s k - 3 ^ k)
    (hquot : prefixCoeff s k =
      (2 ^ sigma s k - 3 ^ k) * x)
    (i : Nat) (hi : i < k) :
    prefixState s x (i + 1) * 2 ^ s i =
      3 * prefixState s x i + 1 := by
  have hprev := prefixState_spec s hs k hk x hD hquot i (by omega)
  have hnext := prefixState_spec s hs k hk x hD hquot (i + 1) (by omega)
  have hsum : sigma s (i + 1) = sigma s i + s i := rfl
  have hcoeff : prefixCoeff s (i + 1) =
      3 * prefixCoeff s i + 2 ^ sigma s i := rfl
  have hnumerator :
      3 ^ (i + 1) * x + prefixCoeff s (i + 1) =
        3 * (3 ^ i * x + prefixCoeff s i) + 2 ^ sigma s i := by
    rw [Nat.pow_succ']
    rw [hcoeff, Nat.mul_add]
    simp [Nat.mul_assoc, Nat.add_assoc]
  have hleft :
      2 ^ sigma s i * (2 ^ s i * prefixState s x (i + 1)) =
        3 ^ (i + 1) * x + prefixCoeff s (i + 1) := by
    calc
      2 ^ sigma s i * (2 ^ s i * prefixState s x (i + 1)) =
          2 ^ (sigma s i + s i) * prefixState s x (i + 1) := by
            rw [Nat.pow_add]
            simp [Nat.mul_assoc]
      _ = 2 ^ sigma s (i + 1) * prefixState s x (i + 1) := by
            rw [← hsum]
      _ = 3 ^ (i + 1) * x + prefixCoeff s (i + 1) := hnext
  have hright :
      2 ^ sigma s i * (3 * prefixState s x i + 1) =
        3 ^ (i + 1) * x + prefixCoeff s (i + 1) := by
    rw [hnumerator]
    calc
      2 ^ sigma s i * (3 * prefixState s x i + 1) =
          2 ^ sigma s i * (3 * prefixState s x i) + 2 ^ sigma s i := by
            rw [Nat.mul_add]
            simp
      _ = 3 * (2 ^ sigma s i * prefixState s x i) + 2 ^ sigma s i := by
            congr 1
            calc
              2 ^ sigma s i * (3 * prefixState s x i) =
                  (2 ^ sigma s i * 3) * prefixState s x i := by
                    rw [Nat.mul_assoc]
              _ = (3 * 2 ^ sigma s i) * prefixState s x i := by
                    rw [Nat.mul_comm (2 ^ sigma s i) 3]
              _ = 3 * (2 ^ sigma s i * prefixState s x i) := by
                    rw [Nat.mul_assoc]
      _ = 3 * (3 ^ i * x + prefixCoeff s i) + 2 ^ sigma s i := by
            rw [hprev]
  have heq :
      2 ^ sigma s i * (2 ^ s i * prefixState s x (i + 1)) =
        2 ^ sigma s i * (3 * prefixState s x i + 1) :=
    hleft.trans hright.symm
  have hcancel := Nat.mul_left_cancel
    (n := 2 ^ sigma s i) (Nat.pow_pos (by decide)) heq
  exact (Nat.mul_comm _ _).trans hcancel

theorem reverse_closed_word_from_divisibility
    (s : Nat → Nat) (hs : ∀ i, 0 < s i) (k : Nat) (hk : 0 < k)
    (x : Nat) (hD : 0 < 2 ^ sigma s k - 3 ^ k)
    (hquot : prefixCoeff s k =
      (2 ^ sigma s k - 3 ^ k) * x) :
    ∃ b : Nat → Nat,
      b 0 = x ∧ b k = x ∧
      (∀ i, i < k → b (i + 1) * 2 ^ s i = 3 * b i + 1) ∧
      (∀ j, j ≤ k → OddNat (b j)) ∧
      (∀ j, j ≤ k → 0 < b j) := by
  let b := prefixState s x
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [b] using prefixState_zero s x
  · simpa [b] using prefixState_terminal s k x hD hquot
  · intro i hi
    simpa [b] using prefixState_transition s hs k hk x hD hquot i hi
  · intro j hj
    exact prefixState_odd s hs k hk x hD hquot j hj
  · intro j hj
    exact oddNat_pos (prefixState_odd s hs k hk x hD hquot j hj)

theorem reverse_closed_word_from_dvd
    (s : Nat → Nat) (hs : ∀ i, 0 < s i) (k : Nat) (hk : 0 < k)
    (hD : 0 < 2 ^ sigma s k - 3 ^ k)
    (hdiv : 2 ^ sigma s k - 3 ^ k ∣ prefixCoeff s k) :
    ∃ x : Nat, ∃ b : Nat → Nat,
      b 0 = x ∧ b k = x ∧
        (∀ i, i < k → b (i + 1) * 2 ^ s i = 3 * b i + 1) ∧
        (∀ j, j ≤ k → OddNat (b j)) ∧
        (∀ j, j ≤ k → 0 < b j) := by
  rcases hdiv with ⟨x, hq⟩
  exact ⟨x, reverse_closed_word_from_divisibility s hs k hk x hD hq⟩

theorem exact_word_step {a b r : Nat} (hb : OddNat b)
    (hrel : b * 2 ^ r = 3 * a + 1) :
    2 ^ r ∣ 3 * a + 1 ∧ ¬ 2 ^ (r + 1) ∣ 3 * a + 1 := by
  constructor
  · refine ⟨b, ?_⟩
    calc
      3 * a + 1 = b * 2 ^ r := hrel.symm
      _ = 2 ^ r * b := Nat.mul_comm _ _
  · intro hbad
    rcases hbad with ⟨q, hq⟩
    have hprod : 2 ^ r * b = 2 ^ (r + 1) * q := by
      calc
        2 ^ r * b = b * 2 ^ r := Nat.mul_comm _ _
        _ = 3 * a + 1 := hrel
        _ = 2 ^ (r + 1) * q := hq
    have hprod' : 2 ^ r * b = 2 ^ r * (2 * q) := by
      calc
        2 ^ r * b = 2 ^ (r + 1) * q := hprod
        _ = (2 ^ r * 2) * q := by rw [Nat.pow_succ]
        _ = 2 ^ r * (2 * q) := by simp [Nat.mul_assoc]
    have hb_eq : b = 2 * q :=
      Nat.mul_left_cancel (n := 2 ^ r) (Nat.pow_pos (by decide)) hprod'
    have hb_even : b % 2 = 0 := by rw [hb_eq]; simp
    have hb_odd : b % 2 = 1 := hb
    omega

theorem reverse_closed_word_exact
    (s : Nat → Nat) (hs : ∀ i, 0 < s i) (k : Nat) (hk : 0 < k)
    (x : Nat) (hD : 0 < 2 ^ sigma s k - 3 ^ k)
    (hquot : prefixCoeff s k =
      (2 ^ sigma s k - 3 ^ k) * x) :
    ∃ b : Nat → Nat,
      b 0 = x ∧ b k = x ∧
      (∀ i, i < k → b (i + 1) * 2 ^ s i = 3 * b i + 1) ∧
      (∀ i, i < k →
        2 ^ s i ∣ 3 * b i + 1 ∧
          ¬ 2 ^ (s i + 1) ∣ 3 * b i + 1) ∧
      (∀ j, j ≤ k → OddNat (b j)) ∧
      (∀ j, j ≤ k → 0 < b j) := by
  rcases reverse_closed_word_from_divisibility s hs k hk x hD hquot with
    ⟨b, hb0, hbk, hrel, hodd, hpos⟩
  refine ⟨b, hb0, hbk, hrel, ?_, hodd, hpos⟩
  intro i hi
  exact exact_word_step (hodd (i + 1) (by omega)) (hrel i hi)

end CollatzWordReverse
