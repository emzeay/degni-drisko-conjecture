module

public import GrayNecklaces.Blocks.Blocks

/-!
# Our height-1 list is Degni and Drisko's

`isHeight1_iff` (paper Theorem 12.2): at every `n ≥ 3`, a rank is a Degni–Drisko height-1 prime
exactly when it is one of our height-1 representatives (`IsH1Rep`) other than the constant words
`0^n` and `1^n`. With height-1 adjacency this gives `conjecture76` (paper Theorem 12.3).
-/

@[expose] public section

namespace GrayNecklaces

/-- **Theorem 12.2: our height-1 list is Degni and Drisko's** (`n ≥ 3`): a rank is a height-1
prime exactly when it is a height-1 representative other than the constant words. -/
theorem isHeight1_iff {n : ℕ} (hn3 : 3 ≤ n) (r : Rank n) :
    IsHeight1 r ↔ IsH1Rep r ∧ r.val ≠ 0 ∧ 3 * (2 ^ n - r.val) ≠ 2 ^ n + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  constructor
  · rintro ⟨hpr, -, hno⟩
    obtain ⟨h0, h1⟩ := prime_nonconst hn2 r hpr
    obtain ⟨c, w, M, hc, hMdef, hrank, hw1, hw, hL, hrot, hpos⟩ := rank_data hn2 r hpr.1 h0
    obtain ⟨hσo, hσ3⟩ := leader_bounds hn1 r hc hMdef hrank hw h1 hL
    refine ⟨h1rep_of_surv r hc hMdef hrank hw1 hw ⟨hσo, hσ3, ?_⟩, h0, h1⟩
    -- a deleting maximal window puts `r` in `⟨λ̄, λ⟩` with `λ̄` prime (paper (F1))
    rintro ⟨b, j, hm, hd⟩
    obtain ⟨_, _, hsem⟩ := block_of_del r hc hMdef hrank hw hL hrot hpos hm hd
    obtain ⟨⟨hj2, hjn, -, -⟩, -, -⟩ := hm.goodWin
    have hsem' := (inSemigroup_bar_iff _ _).mpr hsem
    rw [bar_grayWord (by omega)] at hsem'
    exact hno j hj2 hjn _ hm.isGood.barPrime hsem'
  · rintro ⟨hrep, h0, h1⟩
    refine ⟨⟨hrep.isRep hn3, h1rep_aperiodic hn3 r hrep h0 h1⟩, hn2, ?_⟩
    intro d hd2 hdn ρ hρ hsem
    obtain ⟨hρ0, hρ1⟩ := prime_nonconst hd2 ρ hρ
    obtain ⟨a, ha, h3, hab⟩ := window_of_rep hd2 ρ hρ.1 hρ0 hρ1
    exact not_h1_of_mem hn3 r hrep h0 h1 hd2 hdn ha h3 (hab _ hsem)

/-- Nonconstant height-1 representatives rank above the constant word `1^n`. -/
lemma const_below {n : ℕ} (s t : Rank n) (hs : IsH1Rep s) (h0 : s.val ≠ 0)
    (h1 : 3 * (2 ^ n - s.val) ≠ 2 ^ n + 1) (ht : 3 * (2 ^ n - t.val) = 2 ^ n + 1) :
    t.val < s.val := by
  have hmod : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by have := three_not_dvd_two_pow n; omega
  have hsl := s.isLt
  have htl := t.isLt
  rcases hs with h | ⟨⟨v, hv⟩, _, hS⟩ | ⟨⟨u, hu⟩, h3 | hS⟩
  · exact absurd h h0
  · have := hS.2.1; omega
  · exact absurd h3 h1
  · have := hS.2.1; omega

/-- **Degni–Drisko Conjecture 7.6 at every length** `n ≥ 3`. -/
theorem conjecture76 {n : ℕ} (hn3 : 3 ≤ n) :
    Conjecture76 n := by
  intro r s hr hs hlt hnone
  obtain ⟨hr', hr0, hr1⟩ := (isHeight1_iff hn3 r).mp hr
  obtain ⟨hs', hs0, hs1⟩ := (isHeight1_iff hn3 s).mp hs
  have hcons : H1Consecutive r s := by
    refine ⟨hlt, hr', hs', fun t h1 h2 ht => ?_⟩
    have ht0 : t.val ≠ 0 := by
      have : s.val < t.val := h1; omega
    by_cases htc : 3 * (2 ^ n - t.val) = 2 ^ n + 1
    · have := const_below s t hs' hs0 hs1 htc
      have : s.val < t.val := h1; omega
    · exact hnone t h1 h2 ((isHeight1_iff hn3 t).mpr ⟨ht, ht0, htc⟩)
  exact h1Adjacent_nonconst hn3 r s hcons hs0 hs1

end GrayNecklaces
