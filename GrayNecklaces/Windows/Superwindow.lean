module

public import GrayNecklaces.Windows.NoCrossing

/-!
# Good superwindows

Paper Lemma 4.1: every admissible window lies in a good window of no larger period. By induction on
the period `j`. A window `(b, j)` that is not good has a smaller period `i` (then `W(b, j) ⊆ W(b',
i)` with `b' = b (2^i - 1)/(2^j - 1)`), or an antipodal rotation (then it lies in `W(1, 2)` or in
`W(b/(2^(j/2) - 1), j/2)`), or its orbit first drops below `b` at some time `q < j` (then the
nearest-integer window `(N, q)` contains it).
-/

@[expose] public section

namespace GrayNecklaces

lemma wT_eq_div {x k : ℕ} (hk : 1 ≤ k) :
    wT x k = x * ((2 : ℝ) ^ k - 2) / (((2 : ℝ) ^ k - 1) * 2 ^ k) := by
  have h1 := two_pow_sub_one_pos hk
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  unfold wT wR
  field_simp

lemma sd_congr {M x y : ℕ} (h : x % M = y % M) : sd M x = sd M y := by unfold sd; rw [h]

lemma pow_mod_period {j b q : ℕ} (hjq : j ≤ q) :
    (2 ^ q * b) % (2 ^ j - 1) = (2 ^ (q - j) * b) % (2 ^ j - 1) := by
  have e : 2 ^ q = 2 ^ (q - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
  have h := ((Nat.modEq_sub (Nat.one_le_two_pow (n := j))).mul_left (2 ^ (q - j))).mul_right b
  rw [e]; exact (by simpa using h : 2 ^ (q - j) * 2 ^ j * b ≡ 2 ^ (q - j) * b [MOD 2 ^ j - 1])

/-- `sd` is at most the distance to any representative `n M + r`. -/
lemma sd_le_of_eq {M x : ℕ} {n r : ℤ} (hM : 0 < M) (hx : (x : ℤ) = n * M + r) (hr : |r| < M) :
    (sd M x : ℤ) ≤ |r| := by
  have hxm : x % M < M := Nat.mod_lt _ hM
  have h1 : (sd M x : ℤ) ≤ ((x % M : ℕ) : ℤ) := by exact_mod_cast sd_le_mod M x
  have h2 : (sd M x : ℤ) ≤ ((M - x % M : ℕ) : ℤ) := by exact_mod_cast sd_le_sub M x
  rw [Nat.cast_sub hxm.le] at h2
  have hmod : ((x % M : ℕ) : ℤ) = (x : ℤ) % (M : ℤ) := Int.natCast_mod x M
  rw [hmod] at h1 h2
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h] at hr ⊢
    have : (x : ℤ) % M = r := by
      rw [hx, show n * M + r = r + n * M by ring, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt h hr]
    rw [this] at h1; exact h1
  · rw [abs_of_neg h] at hr ⊢
    have : (x : ℤ) % M = r + M := by
      rw [hx, show n * M + r = (r + M) + (n - 1) * M by ring, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by linarith) (by linarith)]
    rw [this] at h2; linarith

/-- Case 1: a smaller period. -/
lemma case_period {j b i : ℕ} (hb : Odd b) (h3 : 3 * b < 2 ^ j) (hi0 : 0 < i) (hij : i < j)
    (hd : (2 ^ j - 1) ∣ (2 ^ i - 1) * b) :
    ∃ b', 2 ≤ i ∧ Odd b' ∧ 3 * b' < 2 ^ i ∧ WinLE b j b' i := by
  obtain ⟨b', hb'⟩ := hd
  have hI : 2 ≤ 2 ^ i := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi0
  have hIodd : Odd (2 ^ i - 1) :=
    Nat.Even.sub_odd (by omega) (Nat.even_pow.mpr ⟨even_two, by omega⟩) odd_one
  have hodd' : Odd ((2 ^ i - 1) * b) := hIodd.mul hb
  rw [hb'] at hodd'
  have hb'o : Odd b' := (Nat.odd_mul.mp hodd').2
  have hb0 := hb.pos
  have hb'0 := hb'o.pos
  have hi2 : 2 ≤ i := by
    by_contra h
    have : i = 1 := by omega
    subst this
    simp only [pow_one, Nat.add_one_sub_one, one_mul] at hb'
    have : 2 ^ j - 1 ≤ b := by rw [hb']; exact Nat.le_mul_of_pos_right _ hb'0
    omega
  have h3b : 3 * b ≤ 2 ^ j - 1 := by omega
  have h3' : 3 * b' < 2 ^ i := by
    have : 3 * b' * (2 ^ j - 1) ≤ (2 ^ i - 1) * (2 ^ j - 1) := by
      calc 3 * b' * (2 ^ j - 1) = (2 ^ i - 1) * (3 * b) := by
            rw [show 3 * b' * (2 ^ j - 1) = 3 * ((2 ^ j - 1) * b') by ring, ← hb']; ring
        _ ≤ (2 ^ i - 1) * (2 ^ j - 1) := Nat.mul_le_mul_left _ h3b
    have := Nat.le_of_mul_le_mul_right this (by omega)
    omega
  refine ⟨b', hi2, hb'o, h3', ?_⟩
  have hX1 := two_pow_sub_one_pos (by omega : 1 ≤ i)
  have hJ1 := two_pow_sub_one_pos (by omega : 1 ≤ j)
  have hR : wR b' i = wR b j := by
    unfold wR
    rw [div_eq_div_iff hX1.ne' hJ1.ne']
    have := congrArg (fun n : ℕ => (n : ℝ)) hb'
    simp only [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at this
    linarith
  have hRnn : 0 ≤ wR b j := (wR_pos' (by omega) hb0).le
  refine ⟨?_, hR.symm.le⟩
  unfold wT; rw [hR]
  apply mul_le_mul_of_nonneg_left _ hRnn
  have hij' : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij.le
  have : (2 : ℝ) / 2 ^ j ≤ 2 / 2 ^ i := div_le_div_of_nonneg_left (by norm_num) (by positivity) hij'
  linarith

/-- The key inequality for the left ends, in integers. -/
lemma drop_key {j b q M N : ℕ} {e : ℤ} (hq2 : 2 ≤ q) (hqj : q < j) (hb0 : 0 < b) (hM0 : 0 < M)
    (hMz : (M : ℤ) = 2 ^ j - 1) (hx : (2 : ℤ) ^ q * b = N * M + e) (he1 : -(b : ℤ) < e)
    (_he2 : e < b) (hmin : ∀ q', q' < q → b ≤ sd M (2 ^ q' * b)) :
    (0 : ℤ) ≤ 2 ^ q * b * (2 ^ j - 2 * 2 ^ q + 2) + (2 ^ q - 2) * 2 ^ j * e := by
  have hQ4 : (4 : ℤ) ≤ 2 ^ q := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq2
  have hJQ : (2 : ℤ) * 2 ^ q ≤ 2 ^ j := by
    calc (2 : ℤ) * 2 ^ q = 2 ^ (q + 1) := by ring
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
  have hJ0 : (0 : ℤ) ≤ 2 ^ j := by positivity
  have hb0z : (0 : ℤ) < b := by exact_mod_cast hb0
  rcases le_or_gt 0 e with he | he
  · have : (0 : ℤ) ≤ (2 ^ q - 2) * 2 ^ j * e :=
      mul_nonneg (mul_nonneg (by linarith) hJ0) he
    have : (0 : ℤ) ≤ 2 ^ q * b * (2 ^ j - 2 * 2 ^ q + 2) :=
      mul_nonneg (mul_nonneg (by positivity) hb0z.le) (by linarith)
    linarith
  by_cases hE : 2 * q ≤ j
  · have hQQ : (2 : ℤ) ^ q * 2 ^ q ≤ 2 ^ j := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hQJ : (0 : ℤ) ≤ (2 ^ q - 2) * 2 ^ j := mul_nonneg (by linarith) hJ0
    have hA := mul_le_mul_of_nonneg_left (show -e ≤ b by omega) hQJ
    have hB := mul_nonneg hb0z.le
      (show (0 : ℤ) ≤ 2 * 2 ^ j - 2 * (2 ^ q * 2 ^ q) + 2 * 2 ^ q by linarith)
    clear hx hmin hMz
    generalize (2 : ℤ) ^ q = Q at *
    generalize (2 : ℤ) ^ j = J at *
    nlinarith
  -- no drop at time `E = j - q`
  obtain ⟨E, hEd⟩ : ∃ E, E = j - q := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by omega
  have hEq : E < q := by omega
  have hJ : (2 : ℤ) ^ j = 2 ^ q * 2 ^ E := by rw [← pow_add]; congr 1; omega
  have hnd := hmin E hEq
  have hdm := Nat.div_add_mod (2 ^ E * b) M
  have hgM := Nat.mod_lt (2 ^ E * b) hM0
  unfold sd at hnd
  generalize (2 ^ E * b) % M = g at hdm hgM hnd
  generalize (2 ^ E * b) / M = P at hdm
  have hg1 : b ≤ g := le_trans hnd (min_le_left _ _)
  have hg2 : b ≤ M - g := le_trans hnd (min_le_right _ _)
  have hdmz : (M : ℤ) * P + g = 2 ^ E * b := by exact_mod_cast hdm
  have hg1z : (b : ℤ) ≤ g := by exact_mod_cast hg1
  have hg2z : (b : ℤ) + g ≤ M := by omega
  have hK1 : (1 : ℤ) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
  have ht : ((2 : ℤ) ^ E * N - b) * M = b - 2 ^ E * e := by
    have : (2 : ℤ) ^ E * (2 ^ q * b) = 2 ^ j * b := by rw [hJ]; ring
    rw [hx] at this; rw [hMz] at this ⊢; linarith
  obtain ⟨t, htd⟩ : ∃ t, t = (2 : ℤ) ^ E * N - b := ⟨_, rfl⟩
  rw [← htd] at ht
  have hM0z : (0 : ℤ) < M := by exact_mod_cast hM0
  have hKe : (2 : ℤ) ^ E * (-e) < 2 ^ E * b :=
    mul_lt_mul_of_pos_left (show -e < b by omega) (by positivity)
  have htP : t < P + 1 := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_right hc hM0z.le
    nlinarith
  have hS : t * M ≤ 2 ^ E * b - b := by
    rcases (show t ≤ P - 1 ∨ t = P by omega) with h | h
    · have := mul_le_mul_of_nonneg_right h hM0z.le
      nlinarith
    · rw [h]; linarith
  have hS' : (2 : ℤ) ^ E * (-e) + 2 * b ≤ 2 ^ E * b := by linarith
  rw [hJ]
  have hQ2 : (0 : ℤ) ≤ (2 ^ q - 2) * 2 ^ q := mul_nonneg (by linarith) (by positivity)
  have hA := mul_le_mul_of_nonneg_left hS' hQ2
  have hB := mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ 2 ^ q by positivity) hb0z.le)
      (show (0 : ℤ) ≤ 2 ^ E - 1 by linarith)
  clear hdmz ht htP hS hS' hmin hx hMz hdm hnd hJ hKe htd
  generalize (2 : ℤ) ^ q = Q at *
  generalize (2 : ℤ) ^ E = K at *
  linarith

/-- The containment `W(b, j) ⊆ W(N, q)` from the key inequality. -/
lemma winLE_of_key {j b q M N : ℕ} {e : ℤ} (hq : 1 ≤ q) (hj : 1 ≤ j)
    (key : (0 : ℤ) ≤ 2 ^ q * b * (2 ^ j - 2 * 2 ^ q + 2) + (2 ^ q - 2) * 2 ^ j * e)
    (hx : (2 : ℤ) ^ q * b = N * M + e) (hMz : (M : ℤ) = 2 ^ j - 1) (he2 : e < b) :
    WinLE b j N q := by
  have hNM : (N : ℝ) * ((2 : ℝ) ^ j - 1) = (2 : ℝ) ^ q * b - e := by
    have h1 : ((N : ℤ) : ℝ) * ((M : ℤ) : ℝ) = (((2 : ℤ) ^ q * b : ℤ) : ℝ) - (e : ℝ) := by
      rw [hx]; push_cast; ring
    rw [hMz] at h1; push_cast at h1; exact h1
  have keyR : (0 : ℝ) ≤ 2 ^ q * b * (2 ^ j - 2 * 2 ^ q + 2) + (2 ^ q - 2) * 2 ^ j * e := by
    exact_mod_cast key
  have he2R : (e : ℝ) < b := by exact_mod_cast he2
  have hQ1 := two_pow_sub_one_pos hq
  have hJ1 := two_pow_sub_one_pos hj
  constructor
  · rw [wT_eq_div hq, wT_eq_div hj, div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : (b : ℝ) * (2 ^ j - 2) * ((2 ^ q - 1) * 2 ^ q) - N * (2 ^ q - 2) * ((2 ^ j - 1) *
        2 ^ j)
        = 2 ^ q * b * (2 ^ j - 2 * 2 ^ q + 2) + (2 ^ q - 2) * 2 ^ j * e := by
      linear_combination (-((2 : ℝ) ^ q - 2) * 2 ^ j) * hNM
    linarith
  · unfold wR
    rw [div_le_div_iff₀ hJ1 hQ1]
    linarith

/-- Case 2: the orbit drops below `b` at time `q`; the nearest-integer window `(N, q)` contains
`W(b, j)`. -/
lemma case_drop {j b : ℕ} (hj : 2 ≤ j) (hb : Odd b) (h3 : 3 * b < 2 ^ j)
    (hnl : ¬ IsLeader (2 ^ j - 1) b) :
    ∃ N q, 2 ≤ q ∧ q < j ∧ Odd N ∧ 3 * N < 2 ^ q ∧ WinLE b j N q := by
  classical
  have hb0 := hb.pos
  have hex : ∃ q, sd (2 ^ j - 1) (2 ^ q * b) < b := by
    by_contra h; push Not at h; exact hnl ⟨hb0, h⟩
  obtain ⟨q, hq, hmin⟩ : ∃ q, sd (2 ^ j - 1) (2 ^ q * b) < b ∧
      ∀ q', q' < q → b ≤ sd (2 ^ j - 1) (2 ^ q' * b) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun q' h => not_lt.mp (Nat.find_min hex h)⟩
  clear hex
  have hJ4 : 4 ≤ 2 ^ j := four_le_two_pow hj
  have h3b : 3 * b ≤ 2 ^ j - 1 := by omega
  generalize hMd : 2 ^ j - 1 = M at hq hmin h3b
  have hM0 : 0 < M := by omega
  have hq2 : 2 ≤ q := by
    by_contra h
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · unfold sd at hq; rw [pow_zero, one_mul, Nat.mod_eq_of_lt (by omega)] at hq; omega
    · unfold sd at hq; rw [pow_one, Nat.mod_eq_of_lt (by omega)] at hq; omega
  have hqj : q < j := by
    by_contra h
    have := hmin (q - j) (by omega)
    rw [sd_congr (M := M) (y := 2 ^ (q - j) * b) (by rw [← hMd]; exact pow_mod_period (by omega))]
      at hq
    omega
  -- the nearest integer `N` and the signed error `e`
  obtain ⟨N, e, hx, he1, he2⟩ : ∃ (N : ℕ) (e : ℤ),
      ((2 ^ q * b : ℕ) : ℤ) = N * M + e ∧ -(b : ℤ) < e ∧ e < b := by
    have hdm := Nat.div_add_mod (2 ^ q * b) M
    have hcM := Nat.mod_lt (2 ^ q * b) hM0
    generalize (2 ^ q * b) % M = c at hdm hcM hq
    generalize (2 ^ q * b) / M = Qt at hdm
    unfold sd at hq
    rw [← hdm]
    by_cases hc : 2 * c ≤ M
    · have : c < b := by
        have : min (((M * Qt + c) % M)) (M - (M * Qt + c) % M) < b := by
          rw [← hdm] at hq; exact hq
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hcM] at this; omega
      exact ⟨Qt, c, by push_cast; ring, by omega, by omega⟩
    · have : M - c < b := by
        have : min (((M * Qt + c) % M)) (M - (M * Qt + c) % M) < b := by
          rw [← hdm] at hq; exact hq
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hcM] at this; omega
      exact ⟨Qt + 1, (c : ℤ) - M, by push_cast; ring, by omega, by omega⟩
  have hxz : ((2 ^ q * b : ℕ) : ℤ) = (2 : ℤ) ^ q * b := by push_cast; ring
  rw [hxz] at hx
  have hMz : (M : ℤ) = (2 : ℤ) ^ j - 1 := by rw [← hMd]; push_cast [Nat.one_le_two_pow]; ring
  have hQ4 : (4 : ℤ) ≤ 2 ^ q := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq2
  have hJQ : (2 : ℤ) * 2 ^ q ≤ 2 ^ j := by
    calc (2 : ℤ) * 2 ^ q = 2 ^ (q + 1) := by ring
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
  -- `N` is odd
  have hNodd : Odd N := by
    by_contra hN
    obtain ⟨N', hN'⟩ := Nat.not_odd_iff_even.mp hN
    have hy : ((2 ^ (q - 1) * b : ℕ) : ℤ) = N' * M + ((2 : ℤ) ^ (q - 1) * b - N' * M) := by
      push_cast; ring
    have h2q : (2 : ℤ) ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
    have he' : e = 2 * ((2 : ℤ) ^ (q - 1) * b - N' * M) := by
      rw [hN'] at hx; push_cast at hx; rw [h2q] at hx; linarith
    have hsd := sd_le_of_eq hM0 hy (by rw [abs_lt]; constructor <;> omega)
    have := hmin (q - 1) (by omega)
    have : |(2 : ℤ) ^ (q - 1) * b - N' * M| < b := by rw [abs_lt]; constructor <;> omega
    omega
  -- `3N < 2^q`
  have hN3 : 3 * N < 2 ^ q := by
    have hQ0 : (0 : ℤ) ≤ 2 ^ q := by positivity
    have hlt : (3 * N : ℤ) < 2 ^ q + 1 := by
      by_contra hc; push Not at hc
      have h3bz : (3 * b : ℤ) ≤ M := by exact_mod_cast h3b
      nlinarith [mul_le_mul_of_nonneg_right hc (show (0 : ℤ) ≤ M by positivity),
          mul_le_mul_of_nonneg_left h3bz hQ0]
    have hne : 3 * N ≠ 2 ^ q := by
      intro h
      have : 3 ∣ 2 ^ q := ⟨N, h.symm⟩
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three this
      omega
    have : 3 * N ≤ 2 ^ q := by exact_mod_cast (show (3 * N : ℤ) ≤ 2 ^ q by omega)
    omega
  refine ⟨N, q, hq2, hqj, hNodd, hN3, ?_⟩
  exact winLE_of_key (by omega) (by omega) (drop_key hq2 hqj hb0 hM0 hMz hx he1 he2 hmin) hx hMz he2

/-- Case 3: an antipodal rotation. If `b` is a leader with exact period `j` but its block word is
periodic, then `j = 2g`, `b = (2^g - 1) u`, and `W(b, j)` lies in `W(1, 2)` or in `W(u, g)`. -/
lemma case_antipodal {j b : ℕ} (hj : 2 ≤ j) (hb : Odd b) (h3 : 3 * b < 2 ^ j)
    (hlead : IsLeader (2 ^ j - 1) b)
    (hprim : ∀ i, 0 < i → i < j → ¬ (2 ^ j - 1) ∣ (2 ^ i - 1) * b)
    (hnp : ¬ IsPrime (blockRank b j)) :
    WinLE b j 1 2 ∨ ∃ u i, 2 ≤ i ∧ i < j ∧ Odd u ∧ 3 * u < 2 ^ i ∧ WinLE b j u i := by
  have hj1 : 1 ≤ j := by omega
  have hB4 : 4 ≤ 2 ^ j := four_le_two_pow hj
  set D := 2 ^ j - 1 with hDdef
  have hD : 0 < D := by omega
  obtain ⟨bb, hbb⟩ := id hb
  obtain ⟨v, hv⟩ : ∃ v, 2 ^ j - 1 - b = 2 * v := by
    have e : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    exact ⟨2 ^ (j - 1) - 1 - bb, by omega⟩
  have hrep : IsRepresentativeRank (blockRank b j) := by
    rw [isRep_iff hj1]
    right; left
    refine ⟨⟨v, by simp only [blockRank]; omega⟩, by simp only [blockRank]; omega, ?_⟩
    simp only [blockRank]
    rwa [show 2 ^ j - 1 - (2 ^ j - 1 - b) = b by omega]
  obtain ⟨g, hg0, hfixw⟩ : ∃ g : Fin j, g.val ≠ 0 ∧
      rotate g (grayWord (blockRank b j)) = grayWord (blockRank b j) := by
    by_contra h; push Not at h; exact hnp ⟨hrep, fun k hk => h k hk⟩
  rw [rotate_eq_iff hj1] at hfixw
  have hgj := g.isLt
  set G := g.val with hGdef
  have hfix : sd D (2 ^ G * v) = v := by
    have := hfixw
    simp only [blockRank] at this
    rw [hv, rot1_iterate_even hj1 (by omega), ← hDdef] at this
    omega
  have hsd : 2 ^ G * v % D = v ∨ 2 ^ G * v % D = D - v := by
    unfold sd at hfix
    have := Nat.mod_lt (2 ^ G * v) hD
    rcases le_total (2 ^ G * v % D) (D - 2 ^ G * v % D) with h | h
    · left; rw [min_eq_left h] at hfix; exact hfix
    · right; rw [min_eq_right h] at hfix; omega
  have h2v : 2 * v + b = D := by omega
  rcases hsd with h | h
  · -- `D ∣ (2^G - 1) b`, against the exact period
    exfalso
    apply hprim G (by omega) hgj
    have h1 : D ∣ 2 ^ G * v - v := (Nat.modEq_iff_dvd' (by
        have := Nat.mod_le (2 ^ G * v) D; omega)).mp (by
      change v % D = 2 ^ G * v % D; rw [h, Nat.mod_eq_of_lt (by omega)])
    have h1' : D ∣ (2 ^ G - 1) * (2 * v) := by
      rw [Nat.sub_mul, one_mul, show 2 ^ G * (2 * v) - 2 * v = 2 * (2 ^ G * v - v) by
        rw [Nat.mul_sub, ← mul_assoc, mul_comm (2 ^ G) 2, mul_assoc]]
      exact Dvd.dvd.mul_left h1 2
    have h2 : D ∣ (2 ^ G - 1) * D := dvd_mul_left D _
    have : (2 ^ G - 1) * b = (2 ^ G - 1) * D - (2 ^ G - 1) * (2 * v) := by
      rw [← Nat.mul_sub, show D - 2 * v = b by omega]
    rw [this]; exact Nat.dvd_sub h2 h1'
  -- `D ∣ (2^G + 1) b`
  have h1 : D ∣ (2 ^ G + 1) * v := by
    have := Nat.div_add_mod (2 ^ G * v) D
    rw [h] at this
    exact ⟨2 ^ G * v / D + 1, by rw [Nat.add_mul, one_mul, Nat.mul_add, mul_one]; omega⟩
  have hcD : D ∣ (2 ^ G + 1) * b := by
    have h1' : D ∣ (2 ^ G + 1) * (2 * v) := by
      rw [show (2 ^ G + 1) * (2 * v) = 2 * ((2 ^ G + 1) * v) by ring]
      exact Dvd.dvd.mul_left h1 2
    have h2 : D ∣ (2 ^ G + 1) * D := dvd_mul_left D _
    have : (2 ^ G + 1) * b = (2 ^ G + 1) * D - (2 ^ G + 1) * (2 * v) := by
      rw [← Nat.mul_sub, show D - 2 * v = b by omega]
    rw [this]; exact Nat.dvd_sub h2 h1'
  obtain ⟨c, hc⟩ := hcD
  -- the exact period forces `j = 2G`
  have hGpos : 1 ≤ 2 ^ G := Nat.one_le_two_pow
  have hsq : 2 ^ (2 * G) - 1 = (2 ^ G - 1) * (2 ^ G + 1) := by
    rw [show 2 * G = G + G by ring, pow_add]
    obtain ⟨Y, hY⟩ : ∃ Y, 2 ^ G = Y + 1 := ⟨2 ^ G - 1, by omega⟩
    rw [hY, show (Y + 1) * (Y + 1) = Y * (Y + 1 + 1) + 1 by ring, Nat.add_sub_cancel,
      Nat.add_sub_cancel]
  have hdd : D ∣ (2 ^ (2 * G) - 1) * b := by
    rw [hsq, mul_assoc]; exact Dvd.dvd.mul_left ⟨c, hc⟩ _
  have hj2G : j = 2 * G := by
    rcases lt_trichotomy (2 * G) j with hl | hl | hl
    · exact absurd hdd (hprim _ (by omega) hl)
    · exact hl.symm
    · exfalso
      apply hprim (2 * G - j) (by omega) (by omega)
      have e : 2 ^ (2 * G) = 2 ^ (2 * G - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
      have hx : 1 ≤ 2 ^ (2 * G - j) := Nat.one_le_two_pow
      have e2 : (2 ^ (2 * G) - 1) * b = (2 ^ (2 * G - j) - 1) * b + 2 ^ (2 * G - j) * b * D := by
        rw [e, hDdef]
        have : 2 ^ (2 * G - j) * 2 ^ j - 1 = (2 ^ (2 * G - j) - 1) + 2 ^ (2 * G - j) * (2 ^ j -
            1) := by
          have : 2 ^ (2 * G - j) ≤ 2 ^ (2 * G - j) * 2 ^ j :=
              Nat.le_mul_of_pos_right _ (by positivity)
          rw [Nat.mul_sub, mul_one]; omega
        rw [this, Nat.add_mul]; ring
      rw [e2] at hdd
      exact (Nat.dvd_add_left (Dvd.intro_left _ rfl)).mp hdd
  -- `b = (2^G - 1) c`
  set C := 2 ^ G with hCdef
  have hC4 : 2 ≤ C := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ G := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDC : D = (C - 1) * (C + 1) := by rw [hDdef, hj2G, ← hsq]
  have hbc : b = (C - 1) * c := by
    have : (C + 1) * b = (C + 1) * ((C - 1) * c) := by rw [hc, hDC]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hbc; omega
    · exact h0
  have hcodd : Odd c := by rw [hbc] at hb; exact (Nat.odd_mul.mp hb).2
  have hjR : (2 : ℝ) ^ j = (C : ℝ) ^ 2 := by
    rw [hj2G, pow_mul', hCdef]; push_cast; ring
  have hCr : (4 : ℝ) ≤ (C : ℝ) ^ 2 := by rw [← hjR]; exact two_pow_ge_four hj
  have hCr2 : (2 : ℝ) ≤ C := by exact_mod_cast hC4
  have hbr : (b : ℝ) = ((C : ℝ) - 1) * c := by
    rw [hbc]; push_cast [show 1 ≤ C by omega]; ring
  have hRc : wR b j = c / (C + 1) := by
    unfold wR; rw [hjR, hbr]
    have : (C : ℝ) ^ 2 - 1 = ((C : ℝ) - 1) * (C + 1) := by ring
    have hC1 : (C : ℝ) - 1 ≠ 0 := by linarith
    rw [this]; field_simp
  have h3c : 3 * c ≤ C + 1 := by
    have : 3 * ((C - 1) * c) < (C - 1) * (C + 1) + 1 := by
      rw [← hbc, ← hDC]; omega
    have h' : (C - 1) * (3 * c) < (C - 1) * (C + 1) + 1 := by linarith
    by_contra hh; push Not at hh
    have : (C - 1) * (C + 2) ≤ (C - 1) * (3 * c) := Nat.mul_le_mul_left _ (by omega)
    have : (C - 1) * (C + 2) = (C - 1) * (C + 1) + (C - 1) := by ring
    omega
  rcases eq_or_lt_of_le h3c with h3' | h3'
  · -- `R = 1/3`
    left
    have hR3 : wR b j = 1 / 3 := by
      rw [hRc]
      have : (3 : ℝ) * c = C + 1 := by exact_mod_cast h3'
      field_simp; linarith
    have h12 : wR 1 2 = 1 / 3 := by unfold wR; norm_num
    constructor
    · show wT 1 2 ≤ wT b j
      unfold wT; rw [hR3, h12]
      have h4 : (4 : ℝ) ≤ 2 ^ j := two_pow_ge_four hj
      have : 2 / (2 : ℝ) ^ j ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      norm_num; linarith
    · show wR b j ≤ wR 1 2
      rw [hR3, h12]
  · right
    have hc3 : 3 * c < C := by
      have : 3 * c ≠ C := fun h => three_not_dvd_two_pow G ⟨c, h.symm⟩
      omega
    have hG2 : 2 ≤ G := by
      by_contra hh; push Not at hh
      have : G = 1 := by omega
      rw [hCdef, this] at hc3; omega
    refine ⟨c, G, hG2, by omega, hcodd, hc3, ?_, ?_⟩
    · -- left ends
      show wT c G ≤ wT b j
      have hCG : ((2 : ℝ) ^ G) = C := by rw [hCdef]; push_cast; ring
      unfold wT
      rw [hRc]
      unfold wR
      rw [hCG, hjR]
      have hcr : (0 : ℝ) ≤ c := by positivity
      have hC1 : (0 : ℝ) < C - 1 := by linarith
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hC1 (by linarith)]
      have hk : (1 - 2 / (C : ℝ)) * (C + 1) ≤ (1 - 2 / (C : ℝ) ^ 2) * (C - 1) := by
        have hCp : (0 : ℝ) < C := by linarith
        rw [← sub_nonneg]
        have : (1 - 2 / (C : ℝ) ^ 2) * (C - 1) - (1 - 2 / C) * (C + 1) = 2 / (C : ℝ) ^ 2 := by
          field_simp; ring
        rw [this]; positivity
      nlinarith [mul_le_mul_of_nonneg_left hk hcr]
    · -- right ends
      show wR b j ≤ wR c G
      rw [hRc]; unfold wR
      have hCG : ((2 : ℝ) ^ G) = C := by rw [hCdef]; push_cast; ring
      rw [hCG]
      have hC1 : (0 : ℝ) < C - 1 := by linarith
      apply div_le_div_of_nonneg_left (by positivity) hC1 (by linarith)

/-- **(A)** Every admissible window lies in a good window of no larger period. -/
theorem exists_good_super : ∀ j b, 2 ≤ j → Odd b → 3 * b < 2 ^ j →
    ∃ b' j', j' ≤ j ∧ IsGood b' j' ∧ WinLE b j b' j' := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro b hj hb h3
  by_cases hprim : ∀ i, 0 < i → i < j → ¬ (2 ^ j - 1) ∣ (2 ^ i - 1) * b
  · by_cases hlead : IsLeader (2 ^ j - 1) b
    · by_cases hgood : IsPrime (blockRank b j) ∨ (b = 1 ∧ j = 2)
      · exact ⟨b, j, le_rfl, ⟨hj, hb, h3, hgood⟩, WinLE.refl b j⟩
      · push Not at hgood
        rcases case_antipodal hj hb h3 hlead hprim hgood.1 with hle | ⟨u, i, hi2, hij, hu, hu3, hle⟩
        · refine ⟨1, 2, by omega, ⟨le_rfl, odd_one, by norm_num, Or.inr ⟨rfl, rfl⟩⟩, hle⟩
        · obtain ⟨b'', j'', hj'', hg, hle'⟩ := ih i hij u hi2 hu hu3
          exact ⟨b'', j'', by omega, hg, hle.trans hle'⟩
    · obtain ⟨N, q, hq2, hqj, hN, hN3, hle⟩ := case_drop hj hb h3 hlead
      obtain ⟨b'', j'', hj'', hg, hle'⟩ := ih q hqj N hq2 hN hN3
      exact ⟨b'', j'', by omega, hg, hle.trans hle'⟩
  · push Not at hprim
    obtain ⟨i, hi0, hij, hdvd⟩ := hprim
    obtain ⟨b', hi2, hb', h3', hle⟩ := case_period hb h3 hi0 hij hdvd
    obtain ⟨b'', j'', hj'', hg, hle'⟩ := ih i hij b' hi2 hb' h3'
    exact ⟨b'', j'', by omega, hg, hle.trans hle'⟩

end GrayNecklaces
