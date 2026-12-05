module

public import GrayNecklaces.Blocks.Adjacency

/-!
# The conjecture at odd prime lengths

Paper Section 12, "Odd prime lengths". At prime length every maximal window has period not dividing
`p`, so by the deletion lemma (paper Lemma 3.3) every odd leader below `2^p / 3` is a survivor
(`leader_surv`). So every representative is a height-1 representative, and height-1 adjacency gives
`OddPrimeDegniDrisko`.
-/

@[expose] public section

namespace GrayNecklaces

/-- At prime length, an odd leader below `2^p / 3` survives every maximal window. -/
lemma leader_surv {p s : ℕ} (hp : p.Prime) (hs : Odd s) (h3 : 3 * s < 2 ^ p)
    (hL : IsLeader (2 ^ p - 1) s ∨ IsLeader (2 ^ p + 1) s) : Surv p s := by
  refine ⟨hs, h3, ?_⟩
  rintro ⟨b, j, hm, hd⟩
  have hjp : ¬ j ∣ p := fun h => by
    have := hm.1.1; have := hm.1.2.1
    rcases hp.eq_one_or_self_of_dvd j h with h | h <;> omega
  have := not_leader_of_del hjp hm.isGood hm.1.2.1 hd
  rcases hL with h | h
  exacts [this.1 h, this.2 h]

/-- At odd prime length, every representative is a height-1 representative. -/
lemma isH1Rep_of_isRep {p : ℕ} (hp : p.Prime) (hodd : Odd p) (x : Rank p)
    (hx : IsRepresentativeRank x) : IsH1Rep x := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hmod := two_pow_odd_mod_three hodd
  have hev : Even (2 ^ p) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hMsub : Odd (2 ^ p - 1) := Nat.Even.sub_odd Nat.one_le_two_pow hev odd_one
  have hMadd : Odd (2 ^ p + 1) := hev.add_one
  have hxl := x.isLt
  rcases (isRep_iff hp1 x).mp hx with h0 | ⟨hev', h2, hL⟩ | ⟨ho, hL⟩
  · exact Or.inl h0
  · obtain ⟨hσo, hσ3⟩ := hL.bounds hMsub
    exact Or.inr (Or.inl ⟨hev', h2, leader_surv hp hσo (by omega) (Or.inl hL)⟩)
  · obtain ⟨hσo, hσ3⟩ := hL.bounds hMadd
    by_cases h : 3 * (2 ^ p - x.val) = 2 ^ p + 1
    · exact Or.inr (Or.inr ⟨ho, Or.inl h⟩)
    · have : 3 * (2 ^ p - x.val) ≠ 2 ^ p := by omega
      exact Or.inr (Or.inr ⟨ho, Or.inr (leader_surv hp hσo (by omega) (Or.inr hL))⟩)

/-- **Conjecture 3.12 at every odd prime length**: consecutive representatives differ in one bit,
except for the step `1^p → 0^p`. -/
theorem oddPrimeDegniDrisko : OddPrimeDegniDrisko := by
  intro p hp hodd r s hcons
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨hlt, hr, hs, hnone⟩ := hcons
  exact h1Adjacent hp3 hodd r s ⟨hlt, isH1Rep_of_isRep hp hodd r hr, isH1Rep_of_isRep hp hodd s hs,
    fun t h1 h2 ht => hnone t h1 h2 (ht.isRep hp3)⟩

end GrayNecklaces
