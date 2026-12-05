module

public import GrayNecklaces.Windows.Basic

/-!
# Deletion

Paper Sections 3 and 5: deletion in integer form (`del_iff_nat`), enlarged-radius deletion, which
agrees with deletion for good windows (`del_of_enlDel_good`), and the first half of Lemma 5.1: an
odd non-leader below `2^p / 3` is deleted with enlarged radius by an admissible window
(`enlDel_of_not_leader`).
-/

@[expose] public section

namespace GrayNecklaces

/-- Integer core of the deletion criterion for a non-leader. -/
lemma enl_core {D q s c ε : ℝ} (_hD : 1 ≤ D) (hc : 0 ≤ c) (hε : ε = 1 ∨ ε = -1)
    (h : |D * s - c * (D * q - ε)| < s) : |s - c * q| * (D - 1) < c * (q + 1) := by
  set δ := s - c * q with hδ
  have hs : s = c * q + δ := by rw [hδ]; ring
  have key : D * s - c * (D * q - ε) = D * δ + ε * c := by rw [hs]; ring
  rw [key, abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  rcases le_or_gt 0 δ with hd | hd
  · rw [abs_of_nonneg hd]
    rcases hε with rfl | rfl <;> nlinarith
  · rw [abs_of_neg hd]
    rcases hε with rfl | rfl <;> nlinarith

/-- Reducing a dyadic only enlarges its deletion radius. -/
lemma enl_reduce {δ D' q c' E : ℝ} (_hD' : 1 ≤ D') (hq : 0 ≤ q) (hc' : 0 ≤ c') (hE : 1 ≤ E)
    (h : |δ| * (E * D' - 1) < E * c' * (q + 1)) : |δ| * (D' - 1) < c' * (E * q + 1) := by
  have hδ := abs_nonneg δ
  have h1 : E * (|δ| * (D' - 1)) ≤ |δ| * (E * D' - 1) := by nlinarith
  have h2 : |δ| * (D' - 1) < c' * (q + 1) := by
    have : E * (|δ| * (D' - 1)) < E * (c' * (q + 1)) := by nlinarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  have : c' * (q + 1) ≤ c' * (E * q + 1) := mul_le_mul_of_nonneg_left (by nlinarith) hc'
  linarith

lemma three_not_dvd_two_pow (j : ℕ) : ¬ 3 ∣ 2 ^ j := by
  intro h
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h)
  omega

/-- A non-leader for `2^p - 1` or `2^p + 1` is enlarged-deleted by an admissible window. -/
theorem enlDel_of_not_leader {p s M : ℕ} (hp : 2 ≤ p) (hs : Odd s) (h3 : 3 * s < 2 ^ p)
    (hM : M = 2 ^ p - 1 ∨ M = 2 ^ p + 1)
    (hnl : ¬ IsLeader M s) : ∃ b j, IsWin p b j ∧ EnlDel p b j s := by
  have hspos : 0 < s := hs.pos
  have hN4 : 4 ≤ 2 ^ p := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  obtain ⟨ε, hε, hMr⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (M : ℝ) = 2 ^ p - ε := by
    rcases hM with rfl | rfl
    · exact ⟨1, Or.inl rfl, by push_cast [show 1 ≤ 2 ^ p by omega]; ring⟩
    · exact ⟨-1, Or.inr rfl, by push_cast; ring⟩
  have hMpos : 0 < M := by omega
  have hsM : 3 * s ≤ M := by
    rcases hM with rfl | rfl
    · have : 3 * s ≠ 2 ^ p - 1 + 1 := by
        intro h; exact three_not_dvd_two_pow p ⟨s, by omega⟩
      omega
    · omega
  -- a failing shift
  unfold IsLeader at hnl
  push Not at hnl
  obtain ⟨j0, hj0⟩ := hnl hspos
  have hper : sd M (2 ^ j0 * s) = sd M (2 ^ (j0 % p) * s) := by
    rcases hM with rfl | rfl
    · exact sd_pow_mod_sub p j0 s
    · exact sd_pow_mod_add p j0 s
  rw [hper] at hj0
  set j := j0 % p
  have hjp : j < p := Nat.mod_lt _ (by omega)
  have hj1 : 1 ≤ j := by
    by_contra hj; have : j = 0 := by omega
    rw [this, pow_zero, one_mul, sd_eq_self (by omega)] at hj0; omega
  obtain ⟨c, hc⟩ := exists_near_of_sd_lt hMpos hj0
  -- real form of the nearness
  have hcR : |(2 : ℝ) ^ j * s - c * (2 ^ j * 2 ^ (p - j) - ε)| < s := by
    have : ((((2 ^ j * s : ℕ) : ℤ) - c * M).natAbs : ℝ) < s := by exact_mod_cast hc
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    rw [← pow_split hjp.le, ← hMr]
    convert this using 2
    push_cast; ring
  have hD1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hc0 : 1 ≤ c := by
    by_contra hc0; have : c = 0 := by omega
    subst this
    simp only [CharP.cast_eq_zero, zero_mul, sub_zero, abs_mul, abs_pow, Nat.abs_ofNat,
      Nat.abs_cast] at hcR
    have : (s : ℝ) ≤ 2 ^ j * s := le_mul_of_one_le_left (by positivity) hD1
    linarith
  -- `3c < 2^j`
  have h3c : 3 * c < 2 ^ j := by
    have hlt : (c : ℝ) * M < (2 ^ j + 1) * s := by
      have := (abs_lt.mp hcR).1
      rw [← pow_split hjp.le, ← hMr] at this; linarith
    have hsM' : (3 : ℝ) * s ≤ M := by exact_mod_cast hsM
    have hMr0 : (0 : ℝ) < M := by exact_mod_cast hMpos
    have : (3 * c : ℝ) < 2 ^ j + 1 := by
      by_contra hh; push Not at hh
      nlinarith
    have : 3 * c < 2 ^ j + 1 := by exact_mod_cast this
    have : 3 * c ≠ 2 ^ j := fun h => three_not_dvd_two_pow j ⟨c, h.symm⟩
    omega
  -- reduce `c`
  obtain ⟨e, c', hc'odd, hce⟩ := Nat.exists_eq_two_pow_mul_odd (show c ≠ 0 by omega)
  have hej : e < j := by
    have : 2 ^ e ≤ c := by rw [hce]; exact Nat.le_mul_of_pos_right _ hc'odd.pos
    have : 2 ^ e < 2 ^ j := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  set j' := j - e
  have hjj : j = e + j' := by omega
  have h3c' : 3 * c' < 2 ^ j' := by
    have : 2 ^ e * (3 * c') < 2 ^ e * 2 ^ j' := by
      rw [← pow_add, ← hjj]; rw [hce] at h3c; linarith
    exact Nat.lt_of_mul_lt_mul_left this
  have hj'2 : 2 ≤ j' := by
    by_contra hh
    have : 2 ^ j' ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hc'odd.pos; omega
  refine ⟨c', j', ⟨hj'2, by omega, hc'odd, h3c'⟩, ?_⟩
  rw [enlDel_iff (by omega) (by omega)]
  refine ⟨hs, ?_⟩
  -- unreduced bound
  have hcore := enl_core (D := (2:ℝ) ^ j) (q := 2 ^ (p - j)) (s := s) (c := c) (ε := ε) hD1
    (by positivity) (by rcases hε with rfl | rfl <;> simp) hcR
  have hpj : p - j' = (p - j) + e := by omega
  have hcenter : (c : ℝ) * 2 ^ (p - j) = c' * 2 ^ (p - j') := by
    rw [hce, hpj, pow_add]; push_cast; ring
  rw [← hcenter]
  have hD'1 : (1 : ℝ) ≤ 2 ^ j' := one_le_pow₀ (by norm_num)
  have hred := enl_reduce (δ := (s : ℝ) - c * 2 ^ (p - j)) (D' := 2 ^ j') (q := 2 ^ (p - j))
    (c' := c') (E := 2 ^ e) hD'1 (by positivity) (by positivity) (one_le_pow₀ (by norm_num))
    (by
      have : (2:ℝ) ^ e * 2 ^ j' = 2 ^ j := by rw [← pow_add, ← hjj]
      rw [this]
      have : (c : ℝ) * (2 ^ (p - j) + 1) = 2 ^ e * c' * (2 ^ (p - j) + 1) := by
        rw [hce]; push_cast; ring
      linarith)
  unfold wR
  rw [hpj, pow_add]
  have hpos : (0 : ℝ) < 2 ^ j' - 1 := by
    have := two_pow_ge_four hj'2; linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hpos]
  nlinarith [hred]

/-! ### Renormalization -/

lemma three_wR_le {a k : ℕ} (hk : 1 ≤ k) (h3 : 3 * a < 2 ^ k) : 3 * wR a k ≤ 1 := by
  unfold wR
  have h3' : 3 * a + 1 ≤ 2 ^ k := h3
  have : (3 : ℝ) * a + 1 ≤ 2 ^ k := by exact_mod_cast h3'
  have hpos : (0 : ℝ) < 2 ^ k - 1 := by
    have : (2:ℝ) ≤ 2 ^ k := by
      have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk; simpa using this
    linarith
  rw [mul_div_assoc', div_le_one hpos]; linarith

lemma wR_le_third {a k : ℕ} (hk : 1 ≤ k) (h3 : 3 * a < 2 ^ k) : wR a k ≤ 1 / 3 := by
  have := three_wR_le hk h3; linarith

/-! ### Deletion by a primitive signed-leader window -/

lemma sd_le_of_good {p a k : ℕ} (h : GoodWin p a k) : a ≤ sd (2 ^ k - 1) (a * 2 ^ (p - k)) := by
  have := h.2.1.2 (p - k); rwa [mul_comm] at this

/-- Multiples of `M` avoid `[A - sd + 1, A + a)` when `a ≤ sd M A`. -/
lemma mult_le {M A a m : ℕ} (hM : 0 < M) (hsd : a ≤ sd M A) (hlt : m * M < A + a) :
    m * M ≤ A - A % M := by
  have h1 := Nat.div_add_mod' A M
  have h2 : a ≤ M - A % M := le_trans hsd (sd_le_sub M A)
  have h3 := Nat.mod_lt A hM
  have : m ≤ A / M := by
    by_contra hh; push Not at hh
    have : (A / M + 1) * M ≤ m * M := Nat.mul_le_mul_right _ hh
    rw [add_mul, one_mul] at this
    omega
  have := Nat.mul_le_mul_right M this
  omega

lemma abs_sub_natCast (s c : ℕ) : |(s : ℝ) - c| = (((s : ℤ) - c).natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring_nf

lemma two_pow_sub_one_cast (k : ℕ) : (((2 ^ k - 1 : ℕ)) : ℝ) = 2 ^ k - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring

lemma good_center_even {p a k : ℕ} (h : GoodWin p a k) : Even (a * 2 ^ (p - k)) := by
  have : 1 ≤ p - k := by have := h.1.2.1; omega
  exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_left a

/-- The deletion test in natural numbers. -/
lemma del_iff_nat {p a k s : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) :
    Del p a k s ↔ Odd s ∧
      ((s : ℤ) - (a * 2 ^ (p - k) : ℕ)).natAbs * (2 ^ k - 1) < a * 2 ^ (p - k) := by
  rw [del_iff hk hkp]
  refine and_congr Iff.rfl ?_
  have hpos : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) := by
    rw [two_pow_sub_one_cast]
    have : (2:ℝ) ≤ 2 ^ k := by
      have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk; simpa using this
    linarith
  have hc : (((a * 2 ^ (p - k) : ℕ)) : ℝ) = a * 2 ^ (p - k) := by push_cast; ring
  have habs : |(s : ℝ) - a * 2 ^ (p - k)| =
      ((((s : ℤ) - (a * 2 ^ (p - k) : ℕ)).natAbs : ℕ) : ℝ) := by
    rw [← hc]; exact abs_sub_natCast s _
  have hw : wR a k * 2 ^ (p - k) = ((a * 2 ^ (p - k) : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) := by
    unfold wR; rw [hc, two_pow_sub_one_cast]; ring
  rw [habs, hw, lt_div_iff₀ hpos, ← Nat.cast_mul, Nat.cast_lt]

lemma enlDel_iff_nat {p a k s : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) :
    EnlDel p a k s ↔ Odd s ∧
      ((s : ℤ) - (a * 2 ^ (p - k) : ℕ)).natAbs * (2 ^ k - 1) < a * 2 ^ (p - k) + a := by
  rw [enlDel_iff hk hkp]
  refine and_congr Iff.rfl ?_
  have hpos : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) := by
    rw [two_pow_sub_one_cast]
    have : (2:ℝ) ≤ 2 ^ k := by
      have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk; simpa using this
    linarith
  have hc : (((a * 2 ^ (p - k) : ℕ)) : ℝ) = a * 2 ^ (p - k) := by push_cast; ring
  have habs : |(s : ℝ) - a * 2 ^ (p - k)| =
      ((((s : ℤ) - (a * 2 ^ (p - k) : ℕ)).natAbs : ℕ) : ℝ) := by
    rw [← hc]; exact abs_sub_natCast s _
  have hw : wR a k * (2 ^ (p - k) + 1) =
      ((a * 2 ^ (p - k) + a : ℕ) : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) := by
    unfold wR; rw [two_pow_sub_one_cast]; push_cast; ring
  rw [habs, hw, lt_div_iff₀ hpos, ← Nat.cast_mul, Nat.cast_lt]

/-- For a primitive signed-leader window both radii delete the same odd ranks. -/
theorem del_of_enlDel_good {p a k s : ℕ} (h : GoodWin p a k) (he : EnlDel p a k s) :
    Del p a k s := by
  have hk : 1 ≤ k := by have := h.1.1; omega
  have hkp : k ≤ p := h.1.2.1.le
  rw [enlDel_iff_nat hk hkp] at he
  rw [del_iff_nat hk hkp]
  refine ⟨he.1, ?_⟩
  have hM : 0 < 2 ^ k - 1 := by have := two_le_two_pow hk; omega
  have hsd := sd_le_of_good h
  have hm := mult_le hM hsd he.2
  have ha := h.1.2.2.1.pos
  have hρ : a ≤ a * 2 ^ (p - k) % (2 ^ k - 1) := le_trans hsd (sd_le_mod _ _)
  have hml := Nat.mod_le (a * 2 ^ (p - k)) (2 ^ k - 1)
  generalize a * 2 ^ (p - k) % (2 ^ k - 1) = ρ at hρ hm hml
  generalize ((s : ℤ) - (a * 2 ^ (p - k) : ℕ)).natAbs * (2 ^ k - 1) = X at hm ⊢
  omega

end GrayNecklaces
