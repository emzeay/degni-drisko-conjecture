module

public import GrayNecklaces.Windows.Superwindow
public import GrayNecklaces.Windows.Maximal

/-!
# The window facts

Paper Theorem 4.4: the facts about maximal windows that the rest of the proof uses.

* `IsMaxWin.isGood`, `IsMaxWin.goodWin` (F1): a maximal window is good. From Lemma 4.1.
* `IsMaxWin.eq_of_overlap` (F2): distinct maximal windows have disjoint interiors. From
  Lemmas 4.1 and 4.3.
* `IsMaxWin.not_interior` (F3): the right end of a maximal window is not interior to an admissible
  window. From F2.
-/

@[expose] public section

namespace GrayNecklaces

/-- **(F1)** A maximal window is good: its block word is prime, or it is `(1, 2)`. -/
theorem IsMaxWin.isGood {p b j : ℕ} (hm : IsMaxWin p b j) : IsGood b j := by
  obtain ⟨b', j', hj', hg, hle⟩ := exists_good_super j b hm.1.1 hm.1.2.2.1 hm.1.2.2.2
  have hw : IsWin p b' j' := ⟨hg.1, by have := hm.1.2.1; omega, hg.2.1, hg.2.2.1⟩
  obtain ⟨rfl, rfl⟩ := hm.2 b' j' hw hle
  exact hg

/-- **(F1)**, arithmetic form: a maximal window is a primitive leader window. -/
theorem IsMaxWin.goodWin {p b j : ℕ} (hm : IsMaxWin p b j) : GoodWin p b j :=
  hm.isGood.goodWin hm.1.2.1

/-- Two good windows with a common interior point are nested. -/
theorem nested_of_overlap {b j b' j' : ℕ} (g : IsGood b j) (g' : IsGood b' j') {y : ℝ}
    (h1 : wT b j < y) (h2 : y < wR b j) (h1' : wT b' j' < y) (h2' : y < wR b' j') :
    WinLE b j b' j' ∨ WinLE b' j' b j := by
  rcases lt_trichotomy (wR b j) (wR b' j') with hR | hR | hR
  · by_cases hT : wT b' j' ≤ wT b j
    · exact Or.inl ⟨hT, hR.le⟩
    · exact (no_cross g g' (lt_of_not_ge hT) (by linarith) hR).elim
  · by_cases hT : wT b' j' ≤ wT b j
    · exact Or.inl ⟨hT, hR.le⟩
    · exact Or.inr ⟨(lt_of_not_ge hT).le, hR.ge⟩
  · by_cases hT : wT b j ≤ wT b' j'
    · exact Or.inr ⟨hT, hR.le⟩
    · exact (no_cross g' g (lt_of_not_ge hT) (by linarith) hR).elim

/-- **(F2)** Distinct maximal windows have disjoint interiors. -/
theorem IsMaxWin.eq_of_overlap {p b j b' j' : ℕ}
    (hm : IsMaxWin p b j) (hm' : IsMaxWin p b' j') {y : ℝ} (h1 : wT b j < y) (h2 : y < wR b j)
    (h1' : wT b' j' < y) (h2' : y < wR b' j') : b' = b ∧ j' = j := by
  rcases nested_of_overlap hm.isGood hm'.isGood h1 h2 h1' h2' with h | h
  · exact hm.2 b' j' hm'.1 h
  · obtain ⟨e1, e2⟩ := hm'.2 b j hm.1 h
    exact ⟨e1.symm, e2.symm⟩

/-- The right endpoint of a maximal window is never interior to another admissible window. -/
theorem IsMaxWin.not_interior {p a k u d : ℕ}
    (hm : IsMaxWin p a k) (hw : IsWin p u d) (h1 : wT u d < wR a k) (h2 : wR a k < wR u d) :
    False := by
  obtain ⟨u', d', hm', hle⟩ := exists_maxWin hw
  have hT : wT a k < wR a k := by
    have := wT_lt_center (b := a) (j := k) hm.1.2.2.1.pos (by have := hm.1.1; omega)
    have := center_lt_wR (b := a) (j := k) hm.1.2.2.1.pos (by have := hm.1.1; omega)
    linarith
  set y := (max (wT a k) (wT u' d') + wR a k) / 2
  have hmx : max (wT a k) (wT u' d') < wR a k :=
    max_lt hT (lt_of_le_of_lt hle.1 h1)
  have hy1 : wT a k < y := by
    have := le_max_left (wT a k) (wT u' d'); simp only [y]; linarith
  have hy2 : y < wR a k := by simp only [y]; linarith
  have hy1' : wT u' d' < y := by
    have := le_max_right (wT a k) (wT u' d'); simp only [y]; linarith
  have hy2' : y < wR u' d' := by linarith [hle.2]
  obtain ⟨rfl, rfl⟩ := hm.eq_of_overlap hm' hy1 hy2 hy1' hy2'
  linarith [hle.2]

end GrayNecklaces
