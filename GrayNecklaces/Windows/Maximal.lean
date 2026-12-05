module

public import GrayNecklaces.Windows.Deletion

/-!
# Maximal windows

Paper Section 3: every admissible window lies in a maximal one (`exists_maxWin`), and deletion
passes to it (`del_maximal`).
-/

@[expose] public section

namespace GrayNecklaces

/-- A window not properly contained in another admissible window at length `p`. -/
def IsMaxWin (p b j : ℕ) : Prop :=
  IsWin p b j ∧ ∀ b' j', IsWin p b' j' → WinLE b j b' j' → b' = b ∧ j' = j

theorem exists_maxWin {p b j : ℕ} (h : IsWin p b j) :
    ∃ b' j', IsMaxWin p b' j' ∧ WinLE b j b' j' := by
  classical
  have hex : ∃ j', ∃ b', IsWin p b' j' ∧ WinLE b j b' j' := ⟨j, b, h, WinLE.refl b j⟩
  set j' := Nat.find hex
  obtain ⟨b', hw', hle'⟩ := Nat.find_spec hex
  refine ⟨b', j', ⟨hw', fun b'' j'' hw'' hle'' => ?_⟩, hle'⟩
  have hmin : j' ≤ j'' := Nat.find_min' hex ⟨b'', hw'', hle'.trans hle''⟩
  rcases hle''.le_exp hw'.2.2.1.pos hw'.1 (by have := hw''.1; omega) with h1 | h1
  · omega
  · exact ⟨h1.2, h1.1⟩

/-- Deletion by any admissible window implies deletion by a maximal one. -/
theorem del_maximal {p b j s : ℕ} (hw : IsWin p b j) (hd : Del p b j s) :
    ∃ b' j', IsMaxWin p b' j' ∧ Del p b' j' s := by
  obtain ⟨b', j', hm, hle⟩ := exists_maxWin hw
  exact ⟨b', j', hm, hd.mono hle⟩

end GrayNecklaces
