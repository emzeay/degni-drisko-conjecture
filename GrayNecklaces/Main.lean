module

public import GrayNecklaces.Boundary.PeriodTwo

/-!
# The proof of Conjecture 3.12

Paper Section 11: the induction on `n` that assembles `conjecture312`, Degni–Drisko Conjecture 3.12
at every length, from height-1 adjacency, the blocks and the boundary lemma.
-/

@[expose] public section

namespace GrayNecklaces

/-! ### Glue for the final assembly of Conjecture 3.12 -/

/-- The substitute of the all-`0` word is the power `λ^{n/j}`. -/
lemma isPowerOf_of_substitute_false {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (lam : Word j) (w : Word n)
    (h : w = substitute hj hjd lam (fun _ => false)) : IsPowerOf w lam (n / j) :=
  ⟨hj, (Nat.mul_div_cancel' hjd).symm, fun i => by rw [h]; simp [substitute]⟩

/-- The substitute of `1 0^{m-1}` is `λ̄ λ^{m-1}`. -/
lemma substitute_first_eq_barPower {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (lam : Word j) :
    substitute hj hjd lam (fun q => decide (q.val = 0)) = barPowerThen hj lam lam := by
  funext i
  unfold substitute barPowerThen
  by_cases h : i.val < j
  · have : i.val / j = 0 := Nat.div_eq_of_lt h
    simp only [this, decide_true, ite_true, h]
  · have : i.val / j ≠ 0 := by
      intro h0; rw [Nat.div_eq_zero_iff] at h0; omega
    simp only [this, decide_false, Bool.false_eq_true, ite_false, h]
    split_ifs <;> rfl

/-- A prime word is not a proper power. -/
lemma prime_not_power {j : ℕ} (lamR : Rank j) (hlam : IsPrime lamR) :
    ¬ ∃ (d k : ℕ) (π : Rank d), 2 ≤ k ∧ IsPrime π ∧ OddWeight (grayWord π) ∧
      IsPowerOf (grayWord lamR) (grayWord π) k := by
  rintro ⟨d, k, π, hk2, -, -, hd, hjk, hpow⟩
  have hdj : d < j := by
    have : d * 2 ≤ d * k := Nat.mul_le_mul_left d hk2
    omega
  apply hlam.2 ⟨d, hdj⟩ (by simp only; omega)
  funext i
  change grayWord lamR ⟨(i.val + d) % j, _⟩ = grayWord lamR i
  rw [hpow, hpow]
  congr 1; ext; simp only
  have hdvd : d ∣ j := ⟨k, hjk⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]

/-- `10 1^a 0 1^c` and `10 1^{n-2}` differ only at position `a + 2`. -/
lemma periodTwoEntry_oneBit {n : ℕ} (a : ℕ) (ha : a + 2 < n) :
    DifferInOneBit (periodTwoEntry (n := n) a) (fun i : Fin n => decide (i.val ≠ 1)) := by
  refine ⟨⟨a + 2, ha⟩, ?_, fun i hi => ?_⟩
  · unfold periodTwoEntry; simp
  · unfold periodTwoEntry
    have : i.val ≠ a + 2 := fun h => hi (Fin.ext h)
    by_cases h1 : i.val = 1 <;> simp [h1, this]

/-- **The step into `1^n` at odd `n`.** The representative just before `1^n` is `10 1^{n-2}`. -/
theorem allOnes_pred {n : ℕ} (hodd : n % 2 = 1) (hn3 : 3 ≤ n) (r s : Rank n)
    (hs : ∀ i : Fin n, grayWord s i = true) (hcons : ConsecutiveInReverseOrder r s) :
    ∀ i : Fin n, grayWord r i = decide (i.val ≠ 1) := by
  obtain ⟨hsr, hrrep, -, hbetween⟩ := hcons
  have hn2 : 2 ≤ n := by omega
  obtain ⟨w0, hw0⟩ := (grayWord_bijective n).2 (fun i : Fin n => decide (i.val ≠ 1))
  have hW : ∀ x (hx : x < n), grayWord w0 ⟨x, hx⟩ = decide (x ≠ 1) := fun x hx => by rw [hw0]
  have hS : ∀ x (hx : x < n), grayWord s ⟨x, hx⟩ = true := fun x hx => hs ⟨x, hx⟩
  have hmod2 : ∀ y, y < 2 * n → y % n = if y < n then y else y - n := fun y hy => by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsw : s < w0 := lt_of_start_0_or_11 s w0 hn2 (by rw [hW]; simp) (by rw [hW]; simp)
    (Or.inr ⟨hS 0 (by omega), hS 1 (by omega)⟩)
  have hw0rep : IsRepresentativeRank w0 := by
    intro s' ⟨d, hd⟩
    have hdl := d.isLt
    have hR : ∀ x (hx : x < n), grayWord s' ⟨x, hx⟩ =
        decide ((if x + d.val < n then x + d.val else x + d.val - n) ≠ 1) := fun x hx => by
      rw [hd]; change grayWord w0 ⟨(x + d.val) % n, _⟩ = _
      rw [word_congr (grayWord w0) _ (show (if x + d.val < n then x + d.val else x + d.val - n) <
          n by
        split_ifs <;> omega) (hmod2 (x + d.val) (by omega)), hW]
    by_cases hd0 : d.val = 0
    · apply le_of_eq; apply grayWord_injective n; funext ⟨x, hx⟩
      rw [hR x hx, hW x hx]; congr 1; apply propext; split_ifs <;> omega
    · apply le_of_lt
      apply lt_of_start_0_or_11 s' w0 hn2 (by rw [hW]; simp) (by rw [hW]; simp)
      rw [hR 0 (by omega), hR 1 (by omega)]
      by_cases hz : d.val = 1
      · left; simp only [decide_eq_false_iff_not]; split_ifs <;> omega
      · right; constructor
        · simp only [decide_eq_true_eq]; split_ifs <;> omega
        · simp only [decide_eq_true_eq]; split_ifs <;> omega
  have hgap : ∀ t : Rank n, s < t → t < w0 → ¬ IsRepresentativeRank t := by
    intro t h1 h2 hrep
    have hsw1 : ∀ x (hx : x < 1), grayWord s ⟨x, by omega⟩ = grayWord w0 ⟨x, by omega⟩ := by
      intro x hx; rw [hS, hW]; simp; omega
    have ht0 : grayWord t ⟨0, by omega⟩ = true := by
      rw [letters_of_between (L := 1) (by omega) s t w0 hsw1 h1.le h2.le 0 (by omega), hW]; simp
    -- a zero at a position `≥ 1`
    have hexz : ∃ x, 1 ≤ x ∧ ∃ hx : x < n, grayWord t ⟨x, hx⟩ = false := by
      by_contra hc; push Not at hc
      apply (ne_of_lt h1)
      apply grayWord_injective n; funext ⟨x, hx⟩
      rw [hS]
      rcases Nat.lt_or_ge x 1 with h | h
      · interval_cases x; rw [ht0]
      · have := hc x h hx; revert this; cases grayWord t ⟨x, hx⟩ <;> simp
    have hzex : ∃ z, (1 ≤ z ∧ ∃ hx : z < n, grayWord t ⟨z, hx⟩ = false) ∧
        ∀ x, x < z → ¬ (1 ≤ x ∧ ∃ hx : x < n, grayWord t ⟨x, hx⟩ = false) :=
      ⟨Nat.find hexz, Nat.find_spec hexz, fun x h => Nat.find_min hexz h⟩
    obtain ⟨z1, ⟨hz1, hz1n, hz10⟩, hz1min0⟩ := hzex
    clear hexz
    have hz1min : ∀ x (hx : x < n), 1 ≤ x → x < z1 → grayWord t ⟨x, hx⟩ = true := by
      intro x hx h1x hxz
      by_contra hc
      exact hz1min0 x hxz ⟨h1x, hx, by simpa using hc⟩
    by_cases ht1 : grayWord t ⟨1, by omega⟩ = true
    · -- `t` begins `1 1`: the rotation at the `1` before its first zero begins `1 0`
      have hz2 : 2 ≤ z1 := by
        by_contra hc; have : z1 = 1 := by omega
        subst this; rw [ht1] at hz10; exact absurd hz10 (by simp)
      let R := rk (rotate ⟨z1 - 1, by omega⟩ (grayWord t))
      have hRt : ∀ x (hx : x < n), grayWord R ⟨x, hx⟩ =
          grayWord t ⟨(x + (z1 - 1)) % n, Nat.mod_lt _ (by omega)⟩ := fun x hx => by
        simp only [R, grayWord_rk]; rfl
      have hlt : t < R := lt_of_start_0_or_11 t R hn2
        (by rw [hRt, word_congr (grayWord t) _ (by omega : z1 - 1 < n) (by
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])]; exact hz1min _ _ (by omega) (by omega))
        (by rw [hRt, word_congr (grayWord t) _ hz1n (by
          rw [Nat.mod_eq_of_lt (by omega)]; omega)]; exact hz10)
        (Or.inr ⟨ht0, ht1⟩)
      exact absurd (hrep R ⟨⟨z1 - 1, by omega⟩, grayWord_rk _⟩) (not_le.mpr hlt)
    · have ht1' : grayWord t ⟨1, by omega⟩ = false := by simpa using ht1
      -- the first zero `z ≥ 2`
      have hexz : ∃ x, 2 ≤ x ∧ ∃ hx : x < n, grayWord t ⟨x, hx⟩ = false := by
        by_contra hc; push Not at hc
        apply (ne_of_lt h2)
        apply grayWord_injective n; funext ⟨x, hx⟩
        rw [hW]
        rcases Nat.lt_or_ge x 2 with h | h
        · interval_cases x
          · rw [ht0]; simp
          · rw [ht1']; simp
        · have := hc x h hx; revert this; cases grayWord t ⟨x, hx⟩ <;> simp; omega
      have hzex : ∃ z, (2 ≤ z ∧ ∃ hx : z < n, grayWord t ⟨z, hx⟩ = false) ∧
          ∀ x, x < z → ¬ (2 ≤ x ∧ ∃ hx : x < n, grayWord t ⟨x, hx⟩ = false) :=
        ⟨Nat.find hexz, Nat.find_spec hexz, fun x h => Nat.find_min hexz h⟩
      obtain ⟨z, ⟨hz2, hzn, hz0⟩, hzmin0⟩ := hzex
      clear hexz
      have hzmin : ∀ x (hx : x < n), 2 ≤ x → x < z → grayWord t ⟨x, hx⟩ = true := by
        intro x hx h2x hxz
        by_contra hc
        exact hzmin0 x hxz ⟨h2x, hx, by simpa using hc⟩
      have hbit1 : t.val.testBit (n - 1 - 1) = true := bit_one_of_10 t hn2 ht0 ht1'
      -- `t < w0` forces `z` odd, and the rank bit at `z` is `0`
      have hbitz : t.val.testBit (n - 1 - z) = false :=
        (lt_iff_bit_of_first_diff t w0 z hzn
          (fun x hx => by
            rw [hW]
            rcases Nat.lt_or_ge x 2 with h | h
            · interval_cases x
              · rw [ht0]; simp
              · rw [ht1']; simp
            · rw [hzmin x (by omega) h hx]; simp; omega)
          (by rw [hW, hz0]; simp; omega)).mp h2
      have hzodd : z % 2 = 1 := by
        have e := bit_zero_step t (z - 1) (by omega)
          (by
            rw [show (⟨z - 1 + 1, by omega⟩ : Fin n) = ⟨z, hzn⟩ from Fin.ext (by simp; omega)]
            exact hz0)
        have e2 := bit_ones t 1 (z - 2) (by omega) (fun x hx1 hx2 =>
            hzmin x (by omega) (by omega) (by omega))
        rw [show 1 + (z - 2) = z - 1 by omega, hbit1] at e2
        rw [show z - 1 + 1 = z by omega, e2, hbitz] at e
        rcases Nat.mod_two_eq_zero_or_one (z - 2) with h | h <;> simp [h] at e; omega
      -- cyclic letters and the next zero (as in `boundaryPeriodTwo`)
      let g : ℕ → Bool := fun y => grayWord t ⟨y % n, Nat.mod_lt _ (by omega)⟩
      have hg : ∀ y (hy : y < n), g y = grayWord t ⟨y, hy⟩ := fun y hy => by
        change grayWord t ⟨y % n, _⟩ = _
        exact word_congr (grayWord t) _ _ (Nat.mod_eq_of_lt hy)
      have hgn : ∀ y (hy : y < n), g (n + y) = grayWord t ⟨y, hy⟩ := fun y hy => by
        change grayWord t ⟨(n + y) % n, _⟩ = _
        exact word_congr (grayWord t) _ _ (by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hy])
      have hnzE : ∀ k, ∃ y, k < y ∧ g y = false := fun k =>
        ⟨1 + n * (k + 1), by nlinarith, by
          change grayWord t ⟨(1 + n * (k + 1)) % n, _⟩ = false
          rw [word_congr (grayWord t) _ (by omega : 1 < n)
            (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)])]
          exact ht1'⟩
      let nz : ℕ → ℕ := fun k => Nat.find (hnzE k)
      have hnz1 : ∀ k, k < nz k ∧ g (nz k) = false := fun k => Nat.find_spec (hnzE k)
      have hnz2 : ∀ k y, k < y → y < nz k → g y = true := fun k y h1 h2 => by
        have := Nat.find_min (hnzE k) h2; simp only [not_and, Bool.not_eq_false] at this
        exact this h1
      have hnzle : ∀ k, k < n → nz k ≤ n + 1 := fun k hk =>
        Nat.find_min' (hnzE k) ⟨by omega, by rw [hgn 1 (by omega)]; exact ht1'⟩
      let Zp : ℕ → Prop := fun x => 2 ≤ x ∧ ∃ hx : x < n, grayWord t ⟨x, hx⟩ = false
      have hZz : Zp z := ⟨hz2, hzn, hz0⟩
      have hZge : ∀ x, Zp x → z ≤ x := fun x ⟨h2x, hx, h0⟩ => by
        by_contra hc; have := hzmin x hx h2x (by omega); rw [this] at h0; exact absurd h0 (by simp)
      have hprev : ∀ k, Zp k → z < k →
          ∃ k', Zp k' ∧ k' < k ∧ nz k' = k ∧
            ∀ x (hx : x < n), k' < x → x < k → grayWord t ⟨x, hx⟩ = true := by
        intro k hk hzk
        let k' := Nat.findGreatest Zp (k - 1)
        have hk' : Zp k' := Nat.findGreatest_spec (P := Zp) (show z ≤ k - 1 by omega) hZz
        have hk'le : k' ≤ k - 1 := Nat.findGreatest_le _
        have hnone : ∀ x (hx : x < n), k' < x → x < k → grayWord t ⟨x, hx⟩ = true := by
          intro x hx h1x h2x
          by_contra hc
          exact Nat.findGreatest_is_greatest (P := Zp) h1x (by omega)
            ⟨by have := hk'.1; omega, hx, by simpa using hc⟩
        refine ⟨k', hk', by omega, ?_, hnone⟩
        apply le_antisymm
        · exact Nat.find_min' (hnzE k')
            ⟨by omega, by obtain ⟨-, hkn, hk0⟩ := hk; rw [hg k hkn]; exact hk0⟩
        · by_contra hc; push Not at hc
          have h1' := (hnz1 k').2
          rw [hg _ (by have := hk.2.1; omega),
              hnone _ (by have := hk.2.1; omega) (hnz1 k').1 hc] at h1'
          exact absurd h1' (by simp)
      let E : ℕ → Prop := fun k => Zp k ∧ (nz k - k - 1) % 2 = 0
      have hexE : ∃ k, E k := by
        by_contra hnone0
        have hnone : ∀ k, ¬ E k := fun k hk => hnone0 ⟨k, hk⟩
        have hall : ∀ k, Zp k → k % 2 = 1 := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
            intro hk
            by_cases hkz : k = z
            · rw [hkz]; exact hzodd
            · obtain ⟨k', hk', hk'k, hnzk', -⟩ := hprev k hk (by have := hZge k hk; omega)
              have hodd' : (nz k' - k' - 1) % 2 ≠ 0 := fun h => hnone k' ⟨hk', h⟩
              have := ih k' hk'k hk'
              rw [hnzk'] at hodd'; omega
        let kL := Nat.findGreatest Zp (n - 1)
        have hkL : Zp kL := Nat.findGreatest_spec (P := Zp) (show z ≤ n - 1 by omega) hZz
        have hkLle : kL ≤ n - 1 := Nat.findGreatest_le _
        have hnzL : nz kL = n + 1 := by
          apply le_antisymm (hnzle kL (by omega))
          by_contra hc; push Not at hc
          have h1' := (hnz1 kL).2
          rcases Nat.lt_or_ge (nz kL) n with hlt | hge
          · exact Nat.findGreatest_is_greatest (P := Zp) (hnz1 kL).1 (by omega)
              ⟨by have := hkL.1; have := (hnz1 kL).1; omega, hlt,
                by rw [hg _ hlt] at h1'; exact h1'⟩
          · rw [show nz kL = n + 0 by omega, hgn 0 (by omega), ht0] at h1'; exact absurd h1'
              (by simp)
        have hev2 := hall kL hkL
        exact hnone kL ⟨hkL, by rw [hnzL]; omega⟩
      have hkex : ∃ k, E k ∧ ∀ k', k' < k → ¬ E k' :=
        ⟨Nat.find hexE, Nat.find_spec hexE, fun k' h => Nat.find_min hexE h⟩
      obtain ⟨k, ⟨hkZ, hkrun⟩, hkmin⟩ := hkex
      clear hexE
      obtain ⟨hk2, hkn, hk0⟩ := hkZ
      have hzk : z ≤ k := hZge k ⟨hk2, hkn, hk0⟩
      have hkm1 : grayWord t ⟨k - 1, by omega⟩ = true := by
        by_cases hkz : k = z
        · subst hkz
          -- `k = z` would make the run after `z` even; but then `k - 1 ≥ 2` unless `z = 2`
          rcases Nat.lt_or_ge 2 (k - 1 + 1) with h | h
          · by_cases hk3 : k = 2
            · omega
            · exact hzmin (k - 1) (by omega) (by omega) (by omega)
          · omega
        · obtain ⟨k', hk', hk'k, hnzk', hnone⟩ := hprev k ⟨hk2, hkn, hk0⟩ (by omega)
          have hodd' : ¬ (nz k' - k' - 1) % 2 = 0 := fun h => hkmin k' hk'k ⟨hk', h⟩
          rw [hnzk'] at hodd'
          exact hnone (k - 1) (by omega) (by omega) (by omega)
      have hrrex : ∃ rr, rr = nz k - k - 1 := ⟨_, rfl⟩
      obtain ⟨rr, hrr⟩ := hrrex
      rw [← hrr] at hkrun
      have hnzk := hnzle k hkn
      have hnzk1 := hnz1 k
      let R := rk (rotate ⟨k - 1, by omega⟩ (grayWord t))
      have hRt : ∀ x (hx : x < n), grayWord R ⟨x, hx⟩ = g (x + (k - 1)) := fun x hx => by
        simp only [R, grayWord_rk]; rfl
      have hRle : R ≤ t := hrep R ⟨⟨k - 1, by omega⟩, grayWord_rk _⟩
      have hR0 : grayWord R ⟨0, by omega⟩ = true :=
          by rw [hRt, Nat.zero_add, hg _ (by omega)]; exact hkm1
      have hR1 : grayWord R ⟨1, by omega⟩ = false := by
        rw [hRt, show 1 + (k - 1) = k by omega, hg _ hkn]; exact hk0
      have hRones : ∀ x (hx : x < n), 2 ≤ x → x < 2 + rr → grayWord R ⟨x, hx⟩ = true := by
        intro x hx h1x h2x
        rw [hRt]; exact hnz2 k _ (by omega) (by omega)
      rcases Nat.lt_or_ge rr (z - 2) with hlt | hge
      · have htR : t < R := lt_of_run t R rr (by omega) hkrun ht0 ht1' hR0 hR1
          (fun x hx1 hx2 => ⟨hzmin x (by omega) hx1 (by omega), hRones x (by omega) hx1 hx2⟩)
          (hzmin _ _ (by omega) (by omega))
          (by rw [hRt, show 2 + rr + (k - 1) = nz k by omega]; exact hnzk1.2)
        exact absurd hRle (not_le.mpr htR)
      · -- `t`'s run `z - 2` is odd and shorter: `t < R` at position `z`
        have hne : rr ≠ z - 2 := by omega
        have htR : t < R := by
          apply lt_of_first_diff t R z hzn
          · intro x hx
            rcases Nat.lt_or_ge x 2 with h | h
            · interval_cases x
              · rw [ht0, hR0]
              · rw [ht1', hR1]
            · rw [hzmin x (by omega) h hx, hRones x (by omega) h (by omega)]
          · rw [hz0, hRones z hzn hz2 (by omega)]; simp
          · exact hbitz
        exact absurd hRle (not_le.mpr htR)
  intro i
  rcases lt_trichotomy r w0 with h | h | h
  · exact absurd hrrep (hgap r hsr h)
  · rw [h, hw0]
  · exact absurd hw0rep (hbetween w0 hsw h)

/-! ### The final assembly: Conjecture 3.12 -/

/-- The odd-rank constant is `1^n`, and then `n` is odd. -/
lemma allOnes_of_rank {n : ℕ} (hn : 2 ≤ n) (s : Rank n) (hs0 : s.val ≠ 0)
    (h : 3 * (2 ^ n - s.val) = 2 ^ n + 1) : (∀ i, grayWord s i = true) ∧ n % 2 = 1 := by
  have hn1 : 1 ≤ n := by omega
  have hfix := rot1_fixed_of s.isLt (Or.inr h)
  have hall : ∀ i, grayWord s i = true := by
    intro i
    rw [grayWord_const_of_rot1_fixed hn1 s hfix i]
    by_contra hb
    have he : grayWord s = grayWord (⟨0, by positivity⟩ : Rank n) := by
      funext i'
      rw [grayWord_const_of_rot1_fixed hn1 s hfix i', grayWord_zero hn1]
      simpa using hb
    exact hs0 (congrArg Fin.val (grayWord_injective n he))
  refine ⟨hall, ?_⟩
  have hodd : s.val % 2 = 1 := by
    have : 2 ^ n % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hk, pow_succ]; simp
    have hle : s.val ≤ 2 ^ n := s.isLt.le
    omega
  have hw := (oddWeight_iff (by omega) s).mpr hodd
  unfold OddWeight at hw
  have : List.ofFn (grayWord s) = List.replicate n true := by
    rw [show grayWord s = fun _ => true from funext hall, List.ofFn_const]
  rw [this, List.count_replicate_self] at hw
  exact Nat.odd_iff.mp hw

/-- A height-1 representative lies in no block of a maximal window. -/
lemma h1_not_block {n : ℕ} (hn3 : 3 ≤ n) (r : Rank n)
    (hr : IsH1Rep r) (hr0 : r.val ≠ 0) (hr1 : 3 * (2 ^ n - r.val) ≠ 2 ^ n + 1) {b j : ℕ}
    (hm : IsMaxWin n b j) (hjn : j < n) (hb : b < 2 ^ j) :
    ¬ InSemigroup (grayWord r) (grayWord (⟨2 ^ j - 1 - b, by omega⟩ : Rank j)) := by
  obtain ⟨⟨hj2, -, hbo, hb3⟩, -, -⟩ := hm.goodWin
  exact not_h1_of_mem hn3 r hr hr0 hr1 hj2 hjn hbo hb3

lemma grayWord_eleven : ∀ t : Fin 2, grayWord (⟨2, by norm_num⟩ : Rank 2) t = true := by decide

/-- **One step of Conjecture 3.12 at length `n ≥ 3`**, given 3.12 at every shorter length. -/
theorem conjecture312_step {n : ℕ} (hn3 : 3 ≤ n)
    (ih : ∀ m, m < n → Conjecture312 m) : Conjecture312 n := by
  intro r s hr hs hsr hbet hnex
  have hcons : ConsecutiveInReverseOrder r s := ⟨hsr, hr, hs, hbet⟩
  have hnex' : ¬ IsException (grayWord r) := fun h => hnex h
  have hn2 : 2 ≤ n := by omega
  have hsrv : s.val < r.val := hsr
  -- constant words
  by_cases hc : s.val = 0 ∨ 3 * (2 ^ n - r.val) = 2 ^ n + 1
  · exact absurd (constant_step_exception hn2 r s hcons hc) hnex'
  push Not at hc
  obtain ⟨hs0, hr1⟩ := hc
  have hr0 : r.val ≠ 0 := by omega
  by_cases hs1 : 3 * (2 ^ n - s.val) = 2 ^ n + 1
  · obtain ⟨hall, hodd⟩ := allOnes_of_rank hn2 s hs0 hs1
    have hrw := allOnes_pred hodd hn3 r s hall hcons
    refine ⟨⟨1, by omega⟩, by rw [hrw, hall]; simp, fun i hi => ?_⟩
    rw [hrw, hall]
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    exact fun h => hi (Fin.ext h)
  -- the general case
  rcases rep_classify hn3 r hr hr0 hr1 with hrh | ⟨b, j, hjd, hm, hb, hrin⟩
  · rcases rep_classify hn3 s hs hs0 hs1 with hsh | ⟨b, j, hjd, hm, hb, hsin⟩
    · exact step_both_h1 hn3 r s hcons hrh hsh hs0 hs1
    · -- entering a block
      obtain ⟨hj2, hjn, hbo, hb3⟩ := hm.1
      have hb1 : 1 ≤ b := by obtain ⟨k, hk⟩ := hbo; omega
      have hrout := h1_not_block hn3 r hrh hr0 hr1 hm hjn hb
      have hsval := block_entry hn3 hm hjd hjn r s hcons hsin hrout
      have hj1 : 1 ≤ j := by omega
      set ρ : Rank j := ⟨2 ^ j - 1 - b, by omega⟩ with hρ
      have hρev : Even ρ.val := by
        obtain ⟨k, hk⟩ := hbo
        have : 2 ^ j % 2 = 0 := by
          obtain ⟨t, ht⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
          rw [ht, pow_succ]; simp
        exact Nat.even_iff.mpr (by change (2 ^ j - 1 - b) % 2 = 0; omega)
      have hR : 2 ^ (n - j) * (ρ.val + 1) + repeatBlock j (2 ^ j - 1 - ρ.val) (n / j - 1) <
          2 ^ n := by
        have : s.val = 2 ^ (n - j) * (ρ.val + 1) + repeatBlock j (2 ^ j - 1 - ρ.val) (n / j - 1) :=
            by
          rw [hsval]; simp only [hρ]
          rw [show 2 ^ j - 1 - b + 1 = 2 ^ j - b by omega,
            show 2 ^ j - 1 - (2 ^ j - 1 - b) = b by omega]
        rw [← this]; exact s.isLt
      have hsw : grayWord s = barPowerThen (by omega) (grayWord ρ) (grayWord ρ) := by
        have e : s = ⟨_, hR⟩ := Fin.ext (by
          rw [hsval]; simp only [hρ]
          rw [show 2 ^ j - 1 - b + 1 = 2 ^ j - b by omega,
            show 2 ^ j - 1 - (2 ^ j - 1 - b) = b by omega])
        rw [e, grayWord_first hj1 hjd hjn ρ hρev hR, substitute_first_eq_barPower]
      by_cases h12 : b = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := h12
        have hn4 : 4 ≤ n := by obtain ⟨k, hk⟩ := hjd; omega
        have hev : n % 2 = 0 := by obtain ⟨k, hk⟩ := hjd; omega
        have hsF : ∀ i : Fin n, grayWord s i = decide (i.val ≠ 1) := by
          intro i
          have hlam11 : ∀ t : Fin 2, grayWord ρ t = true := fun t => by
            have e : ρ = ⟨2, by norm_num⟩ := Fin.ext (by simp [hρ])
            rw [e]; exact grayWord_eleven t
          rw [hsw]; unfold barPowerThen bar
          simp only [hlam11]
          split_ifs with h1 h2 <;> simp <;> omega
        have hrw := boundaryPeriodTwo hev hn4 r s hsF hcons
        rw [hrw]
        have := periodTwoEntry_oneBit (n := n) (if n % 4 = 0 then n / 2 - 2 else n / 2 - 1)
          (by split_ifs <;> omega)
        obtain ⟨q, hq1, hq2⟩ := this
        exact ⟨q, by rw [hsF]; exact hq1, fun i hi => by rw [hsF]; exact hq2 i hi⟩
      · obtain ⟨ν, hν, hνlt, hνnext⟩ := exists_succ_rep hj1 ρ (by simp only [hρ]; omega)
        obtain ⟨-, -, hprime, -⟩ := maxWin_blocks_prime hm h12
        exact step_into_block (by omega) hjd hjn hm hb h12 ν hν hνlt
          (fun t h1 h2 => hνnext t h1 h2) hprime.1 (prime_not_power _ hprime)
          (ih j hjn) r s hsw hcons
  · -- `r` lies in the block of the window `(b, j)`
    obtain ⟨hj2, hjn, hbo, hb3⟩ := hm.1
    have hb1 : 1 ≤ b := by obtain ⟨k, hk⟩ := hbo; omega
    have hj0 : 0 < j := by omega
    set ρ : Rank j := ⟨2 ^ j - 1 - b, by omega⟩ with hρ
    by_cases hsin : InSemigroup (grayWord s) (grayWord ρ)
    · -- both in the block
      obtain ⟨u, hu⟩ := (inSemigroup_iff_substitute hj0 hjd _ _).mp hrin
      obtain ⟨u', hu'⟩ := (inSemigroup_iff_substitute hj0 hjd _ _).mp hsin
      have hmj : n / j < n := Nat.div_lt_self (by omega) (by omega)
      exact step_in_block hm hjd hjn r s (rk u) (rk u')
        (by rw [grayWord_rk]; exact hu) (by rw [grayWord_rk]; exact hu') hcons (ih _ hmj) hnex'
    · -- leaving the block
      have hrval := block_exit hn3 hm hjd hjn r s hcons hrin hsin
      have hj1 : 1 ≤ j := by omega
      have hρev : Even ρ.val := by
        obtain ⟨k, hk⟩ := hbo
        have : 2 ^ j % 2 = 0 := by
          obtain ⟨t, ht⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
          rw [ht, pow_succ]; simp
        exact Nat.even_iff.mpr (by change (2 ^ j - 1 - b) % 2 = 0; omega)
      have hR : repeatBlock j ρ.val (n / j) < 2 ^ n := by rw [← hrval]; exact r.isLt
      have hrw : grayWord r = substitute hj0 hjd (grayWord ρ) (fun _ => false) := by
        have e : r = ⟨_, hR⟩ := Fin.ext hrval
        rw [e, grayWord_repeat hj1 hjd ρ hρev hR]
      have hpow := isPowerOf_of_substitute_false hj0 hjd (grayWord ρ) (grayWord r) hrw
      by_cases h12 : b = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := h12
        exfalso; apply hnex'
        apply allOnes_exception hn2 r
        intro i
        rw [hrw]; unfold substitute; simp only [Bool.false_eq_true, ite_false]
        have e : ρ = ⟨2, by norm_num⟩ := Fin.ext (by simp [hρ])
        rw [e]; exact grayWord_eleven _
      · obtain ⟨ν, hν, hνlt, hνnext⟩ := exists_succ_rep hj1 ρ (by simp only [hρ]; omega)
        obtain ⟨-, -, hprime, -⟩ := maxWin_blocks_prime hm h12
        exact step_out_of_block hj0 hjd hjn hm hb h12 ν hν hνlt
          (fun t h1 h2 => hνnext t h1 h2) hprime.1 (prime_not_power _ hprime)
          (ih j hjn) r s hpow hcons

/-- **Degni–Drisko Conjecture 3.12, at every length.** -/
theorem conjecture312 : ∀ n, Conjecture312 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn3 : 3 ≤ n
    · exact conjecture312_step hn3 ih
    · intro r s hr hs hsr hbet hnex
      have hsrv : s.val < r.val := hsr
      have hrl := r.isLt
      interval_cases n
      · simp at hrl; omega
      · have er : r = ⟨1, by norm_num⟩ := Fin.ext (by change r.val = 1; simp at hrl; omega)
        have es : s = ⟨0, by norm_num⟩ := Fin.ext (by change s.val = 0; omega)
        subst er es; exact ⟨⟨0, by norm_num⟩, by decide, by decide⟩
      · by_cases hs0 : s.val = 0
        · exact absurd (constant_step_exception le_rfl r s ⟨hsr, hr, hs, hbet⟩ (Or.inl hs0)) hnex
        · have hs1 : s.val ≠ 1 := by
            intro h1
            have e : s = ⟨1, by norm_num⟩ := Fin.ext h1
            have := hs ⟨3, by norm_num⟩ ⟨⟨1, by norm_num⟩, by rw [e]; decide⟩
            rw [e] at this; exact absurd this (by decide)
          have er : r = ⟨3, by norm_num⟩ := Fin.ext (by change r.val = 3; simp at hrl; omega)
          have es : s = ⟨2, by norm_num⟩ := Fin.ext (by change s.val = 2; simp at hrl; omega)
          subst er es; exact ⟨⟨1, by norm_num⟩, by decide, by decide⟩

end GrayNecklaces
