module

public import GrayNecklaces.Tent.Covering
public import GrayNecklaces.Reflection.Mask
public import GrayNecklaces.Windows.Facts

/-!
# Consecutive survivors, their dyadic split, and the central window

Paper Sections 5 and 6: survivors (`Surv`), consecutive survivors (`Consec`), the dyadic split of a
deleted run and its central window.
-/

@[expose] public section

namespace GrayNecklaces

/-- Height-1 survivors at length `p`: odd ranks below `2^p/3` that no maximal window deletes. -/
def Surv (p s : ℕ) : Prop := Odd s ∧ 3 * s < 2 ^ p ∧ ¬ ∃ b j, IsMaxWin p b j ∧ Del p b j s

/-- Consecutive survivors at a length `p ≥ 3` (no primality, any parity). -/
structure Consec (p σ τ : ℕ) : Prop where
  hp3 : 3 ≤ p
  hσ : Surv p σ
  hτ : Surv p τ
  hlt : σ < τ
  hnone : ∀ t, σ < t → t < τ → ¬ Surv p t

/-- The dyadic split of `σ < τ`: the multiple of the largest power of two strictly between. -/
lemma exists_split {σ τ p : ℕ} (hlt : σ + 1 < τ) (hτ : τ < 2 ^ p) :
    ∃ e c : ℕ, e < p ∧ σ < c * 2 ^ e ∧ c * 2 ^ e < τ ∧ (c - 1) * 2 ^ e ≤ σ ∧
      τ ≤ (c + 1) * 2 ^ e ∧ Odd c ∧
      ∀ e' c' : ℕ, σ < c' * 2 ^ e' → c' * 2 ^ e' < τ → e' ≤ e := by
  classical
  let P : ℕ → Prop := fun e => ∃ c, σ < c * 2 ^ e ∧ c * 2 ^ e < τ
  have hP0 : P 0 := ⟨σ + 1, by simp, by simp; omega⟩
  have hPbig : ∀ e', p ≤ e' → ¬ P e' := by
    rintro e' he' ⟨c', h1, h2⟩
    have : 2 ^ p ≤ 2 ^ e' := Nat.pow_le_pow_right (by norm_num) he'
    rcases Nat.eq_zero_or_pos c' with hc | hc
    · subst hc; simp at h1
    · have : 2 ^ e' ≤ c' * 2 ^ e' := Nat.le_mul_of_pos_left _ hc
      omega
  set e := Nat.findGreatest P p
  have hPe : P e := Nat.findGreatest_spec (Nat.zero_le p) hP0
  have hep : e < p := by
    rcases Nat.lt_or_ge e p with h | h
    · exact h
    · exact absurd hPe (hPbig e h)
  have hmax : ∀ e' c' : ℕ, σ < c' * 2 ^ e' → c' * 2 ^ e' < τ → e' ≤ e := by
    intro e' c' h1 h2
    rcases Nat.lt_or_ge e' p with h | h
    · exact Nat.le_findGreatest h.le ⟨c', h1, h2⟩
    · exact absurd ⟨c', h1, h2⟩ (hPbig e' h)
  obtain ⟨c, hc1, hc2⟩ := hPe
  have hpow : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
  have hcodd : Odd c := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨r, hr⟩ := hev
    have := hmax (e + 1) r (by rw [hpow]; rw [hr] at hc1; linarith)
      (by rw [hpow]; rw [hr] at hc2; linarith)
    omega
  obtain ⟨β, hβ⟩ := hcodd
  refine ⟨e, c, hep, hc1, hc2, ?_, ?_, ⟨β, hβ⟩, hmax⟩
  · by_contra hh
    push Not at hh
    have := hmax (e + 1) β (by rw [hpow]; rw [hβ] at hh; simp at hh; nlinarith)
      (by rw [hpow]; rw [hβ] at hc2; nlinarith)
    omega
  · by_contra hh
    push Not at hh
    have := hmax (e + 1) (β + 1) (by rw [hpow]; rw [hβ] at hc1; nlinarith)
      (by rw [hpow]; rw [hβ] at hh; nlinarith)
    omega

/-- An odd rank below `N/3` is a survivor exactly when no maximal window deletes it. -/
lemma surv_iff {p s : ℕ} (hs : Odd s) (h3 : 3 * s < 2 ^ p) :
    Surv p s ↔ ¬ ∃ b j, IsMaxWin p b j ∧ Del p b j s :=
  ⟨fun h => h.2.2, fun h => ⟨hs, h3, h⟩⟩

/-- An odd rank deleted by an admissible window is deleted by a maximal one, and hence is not a
survivor. -/
lemma not_surv_of_del {p b j s : ℕ} (hw : IsWin p b j) (hd : Del p b j s)
    (h3 : 3 * s < 2 ^ p) : ¬ Surv p s := by
  obtain ⟨b', j', hm, hd'⟩ := del_maximal hw hd
  exact fun hL => (surv_iff hd.1 h3).mp hL ⟨b', j', hm, hd'⟩

namespace Consec

variable {p σ τ : ℕ} (hc : Consec p σ τ)
include hc

lemma M_odd : Odd (2 ^ p - 1) := by
  have : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; have := hc.hp3; omega
  have : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  exact ⟨2 ^ (p - 1) - 1, by omega⟩

lemma σ_odd : Odd σ := hc.hσ.1
lemma τ_odd : Odd τ := hc.hτ.1

lemma τ_le : 6 * τ ≤ 2 ^ p - 2 := by
  obtain ⟨hτodd, hτ3, hnd⟩ := hc.hτ
  have hev : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; have := hc.hp3; omega
  have h3 : ¬ 3 ∣ 2 ^ p := three_not_dvd_two_pow p
  by_contra hh
  push Not at hh
  have h6 : 2 ^ p < 6 * τ := by
    have : 6 * τ ≠ 2 ^ p - 1 := by obtain ⟨t, ht⟩ := hτodd; omega
    have : 6 * τ ≠ 2 ^ p := fun h => h3 ⟨2 * τ, by omega⟩
    omega
  have hdel : Del p 1 2 τ := by
    refine ⟨hτodd, ?_, ?_⟩
    · unfold wT wR; norm_num
      have : ((2 ^ p : ℕ) : ℝ) < 6 * τ := by exact_mod_cast h6
      push_cast at this; linarith
    · unfold wR; norm_num
      have : ((3 * τ : ℕ) : ℝ) < ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast hτ3
      push_cast at this; linarith
  exact hnd (del_maximal (window_one_two hc.hp3) hdel)

lemma N_ge : 8 ≤ 2 ^ p := by
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hc.hp3

/-- Every odd rank strictly between `σ` and `τ` is deleted by a maximal window. -/
lemma gap_deleted {s : ℕ} (hs : Odd s) (h1 : σ < s) (h2 : s < τ) :
    ∃ b j, IsMaxWin p b j ∧ Del p b j s := by
  have := hc.τ_le
  by_contra hh
  exact hc.hnone s h1 h2 ((surv_iff hs (by omega)).mpr hh)

end Consec

/-! ### Deletion in center–radius form -/

/-- The deletion test as `|s - cen| (N - q) < cen q`. -/
lemma del_iff_cen {p b j s : ℕ} (hj : 1 ≤ j) (hjp : j < p) :
    Del p b j s ↔ Odd s ∧
      |(s : ℝ) - b * 2 ^ (p - j)| * (2 ^ p - 2 ^ (p - j)) < (b * 2 ^ (p - j)) * 2 ^ (p - j) := by
  rw [del_iff hj hjp.le]
  refine and_congr Iff.rfl ?_
  have hD : (2 : ℝ) ≤ 2 ^ j := by
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hj; simpa using this
  have hq : (0 : ℝ) < 2 ^ (p - j) := by positivity
  have hN : (2 : ℝ) ^ p - 2 ^ (p - j) = (2 ^ j - 1) * 2 ^ (p - j) := by
    rw [pow_split hjp.le]; ring
  rw [hN]
  unfold wR
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

namespace Consec

variable {p σ τ : ℕ} (hc : Consec p σ τ)
include hc

/-- A maximal window deleting a point between the survivors is centered between them. -/
lemma center_between {b j s : ℕ} (hm : IsMaxWin p b j) (hd : Del p b j s)
    (h1 : σ < s) (h2 : s < τ) : σ < b * 2 ^ (p - j) ∧ b * 2 ^ (p - j) < τ := by
  have hj : 1 ≤ j := by have := hm.1.1; omega
  have hjp := hm.1.2.1
  have hτ6 := hc.τ_le
  have hdel := (del_iff hj hjp.le).mp hd
  constructor
  · by_contra hh
    push Not at hh
    apply (surv_iff hc.σ_odd (by omega)).mp hc.hσ
    refine ⟨b, j, hm, (del_iff hj hjp.le).mpr ⟨hc.σ_odd, ?_⟩⟩
    have hh' : ((b * 2 ^ (p - j) : ℕ) : ℝ) ≤ σ := by exact_mod_cast hh
    push_cast at hh'
    have h1' : (σ : ℝ) < s := by exact_mod_cast h1
    have := hdel.2
    rw [abs_lt] at this ⊢
    constructor <;> linarith [this.1, this.2]
  · by_contra hh
    push Not at hh
    apply (surv_iff hc.τ_odd (by omega)).mp hc.hτ
    refine ⟨b, j, hm, (del_iff hj hjp.le).mpr ⟨hc.τ_odd, ?_⟩⟩
    have hh' : (τ : ℝ) ≤ ((b * 2 ^ (p - j) : ℕ) : ℝ) := by exact_mod_cast hh
    push_cast at hh'
    have h2' : (s : ℝ) < τ := by exact_mod_cast h2
    have := hdel.2
    rw [abs_lt] at this ⊢
    constructor <;> linarith [this.1, this.2]

end Consec

end GrayNecklaces
