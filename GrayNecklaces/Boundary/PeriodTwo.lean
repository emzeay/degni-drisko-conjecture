module

public import GrayNecklaces.Boundary.In

/-!
# Boundary lemma: the period-2 window

Paper Theorem 10.8: the step into the block of the window `(1, 2)` at even `n ≥ 4`
(`boundaryPeriodTwo`).
-/

@[expose] public section

namespace GrayNecklaces

/-! ### The period-2 window -/

section PeriodTwo

variable {n : ℕ}

/-- Rank bits across a run of `1`s: each `1` flips the bit. -/
lemma bit_ones (a : Rank n) (s t : ℕ) (hst : s + t < n)
    (h1 : ∀ x (_hx1 : s < x) (hx2 : x ≤ s + t), grayWord a ⟨x, by omega⟩ = true) :
    a.val.testBit (n - 1 - (s + t)) = (a.val.testBit (n - 1 - s) ^^ decide (t % 2 = 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih (by omega) (fun x hx1 hx2 => h1 x hx1 (by omega))
    have h := rank_bit_succ a (s + t) (by omega)
    rw [show s + (t + 1) = s + t + 1 by omega, h, ih',
      show (⟨s + t + 1, by omega⟩ : Fin n) = ⟨s + (t + 1), by omega⟩ from Fin.ext (by simp; omega),
      h1 (s + (t + 1)) (by omega) (by omega)]
    cases a.val.testBit (n - 1 - s) <;> rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;>
      simp [ht, Nat.add_mod]

/-- A `0` keeps the rank bit. -/
lemma bit_zero_step (a : Rank n) (x : ℕ) (hx : x + 1 < n) (h0 : grayWord a ⟨x + 1, hx⟩ = false) :
    a.val.testBit (n - 1 - (x + 1)) = a.val.testBit (n - 1 - x) := by
  rw [rank_bit_succ a x hx, h0]; simp

/-- After a prefix `1 0`, the rank bit is `1`. -/
lemma bit_one_of_10 (a : Rank n) (hn : 2 ≤ n) (h0 : grayWord a ⟨0, by omega⟩ = true)
    (h1 : grayWord a ⟨1, by omega⟩ = false) : a.val.testBit (n - 1 - 1) = true := by
  rw [bit_zero_step a 0 (by omega) h1]
  have := rank_bit_top a (by omega)
  simp only [Nat.sub_zero] at this ⊢
  rw [this, h0]

/-- **The run rule** (proof of paper Theorem 10.8). Two words beginning `1 0 1^r`, `r` even, the
first continuing with `1` and the second with `0`: the first is smaller. -/
lemma lt_of_run (a b : Rank n) (r : ℕ) (hr : 2 + r < n) (heven : r % 2 = 0)
    (ha0 : grayWord a ⟨0, by omega⟩ = true) (ha1 : grayWord a ⟨1, by omega⟩ = false)
    (hb0 : grayWord b ⟨0, by omega⟩ = true) (hb1 : grayWord b ⟨1, by omega⟩ = false)
    (hones : ∀ x (_hx1 : 2 ≤ x) (hx2 : x < 2 + r),
      grayWord a ⟨x, by omega⟩ = true ∧ grayWord b ⟨x, by omega⟩ = true)
    (ha2 : grayWord a ⟨2 + r, hr⟩ = true) (hb2 : grayWord b ⟨2 + r, hr⟩ = false) : a < b := by
  apply lt_of_first_diff a b (2 + r) hr
  · intro x hx
    rcases Nat.lt_or_ge x 2 with h | h
    · interval_cases x
      · rw [ha0, hb0]
      · rw [ha1, hb1]
    · rw [(hones x h hx).1, (hones x h hx).2]
  · rw [ha2, hb2]; simp
  · have := bit_ones a 1 (r + 1) (by omega) (fun x hx1 hx2 => by
      rcases Nat.lt_or_ge x (2 + r) with h | h
      · exact (hones x (by omega) h).1
      · rw [show (⟨x, by omega⟩ : Fin n) = ⟨2 + r, hr⟩ from Fin.ext (by simp; omega)]; exact ha2)
    rw [show 1 + (r + 1) = 2 + r by omega, bit_one_of_10 a (by omega) ha0 ha1] at this
    rw [this]; simp [Nat.add_mod, heven]

/-- Letters of `10 1^a 0 1^c`. -/
lemma periodTwoEntry_apply (a x : ℕ) (hx : x < n) :
    periodTwoEntry (n := n) a ⟨x, hx⟩ = decide (x ≠ 1 ∧ x ≠ a + 2) := by
  unfold periodTwoEntry
  by_cases h1 : x = 1 <;> by_cases h2 : x = a + 2 <;> simp [h1, h2]

/-- A rotation of a word beginning `1 0` that begins with `0`, or with `1 1`, is smaller. -/
lemma lt_of_start_0_or_11 (a b : Rank n) (hn : 2 ≤ n) (hb0 : grayWord b ⟨0, by omega⟩ = true)
    (hb1 : grayWord b ⟨1, by omega⟩ = false)
    (h : grayWord a ⟨0, by omega⟩ = false ∨
      (grayWord a ⟨0, by omega⟩ = true ∧ grayWord a ⟨1, by omega⟩ = true)) : a < b := by
  rcases h with h | ⟨h0, h1⟩
  · apply lt_of_first_diff a b 0 (by omega) (fun t ht => by omega) (by rw [h, hb0]; simp)
    have := rank_bit_top a (by omega); simp only [Nat.sub_zero] at this ⊢; rw [this, h]
  · apply lt_of_first_diff a b 1 (by omega)
      (fun t ht => by
        rw [show (⟨t, by omega⟩ : Fin n) = ⟨0, by omega⟩ from Fin.ext (by simp; omega), h0, hb0])
      (by rw [h1, hb1]; simp)
    rw [rank_bit_succ a 0 (by omega)]
    have := rank_bit_top a (by omega); simp only [Nat.sub_zero] at this ⊢
    rw [this, h0, show (⟨0 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ from Fin.ext (by simp), h1]; rfl

/-- **The step into the block of the period-2 window** (paper Theorem 10.8). At even `n ≥ 4`, the
representative just before `10 1^{n-2}` (the first word of the block of the window `(1, 2)`) is
`10 1^a 0 1^c`, with `(a, c) = (n/2 - 2, n/2 - 1)` if `4 ∣ n` and `(n/2 - 1, n/2 - 2)` otherwise. -/
theorem boundaryPeriodTwo (hev : n % 2 = 0) (hn4 : 4 ≤ n) (r s : Rank n)
    (hs : ∀ i : Fin n, grayWord s i = decide (i.val ≠ 1)) (hcons : ConsecutiveInReverseOrder r s) :
    grayWord r = periodTwoEntry (if n % 4 = 0 then n / 2 - 2 else n / 2 - 1) := by
  obtain ⟨hsr, hrrep, -, hbetween⟩ := hcons
  have ha0ex : ∃ a0, a0 = (if n % 4 = 0 then n / 2 - 2 else n / 2 - 1) := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ := ha0ex
  rw [← ha0]
  have hafacts : a0 % 2 = 0 ∧ a0 + 4 ≤ n ∧ n - 3 - a0 ≤ a0 + 1 ∧
      (n - 3 - a0 = a0 + 1 ∨ n - 3 - a0 + 1 = a0) := by
    rw [ha0]; split_ifs <;> omega
  obtain ⟨haev, han, hca, hcase⟩ := hafacts
  have hn2 : 2 ≤ n := by omega
  have hP : ∀ x (hx : x < n), periodTwoEntry (n := n) a0 ⟨x, hx⟩ = decide (x ≠ 1 ∧ x ≠ a0 + 2) :=
    fun x hx => periodTwoEntry_apply a0 x hx
  obtain ⟨w0, hw0⟩ := (grayWord_bijective n).2 (periodTwoEntry (n := n) a0)
  have hW : ∀ x (hx : x < n), grayWord w0 ⟨x, hx⟩ = decide (x ≠ 1 ∧ x ≠ a0 + 2) :=
    fun x hx => by rw [hw0, hP]
  have hS : ∀ x (hx : x < n), grayWord s ⟨x, hx⟩ = decide (x ≠ 1) := fun x hx => hs ⟨x, hx⟩
  have hmod2 : ∀ y, y < 2 * n → y % n = if y < n then y else y - n := fun y hy => by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  -- `F < P`
  have hsw : s < w0 := by
    apply lt_of_first_diff s w0 (a0 + 2) (by omega)
    · intro x hx; rw [hS, hW]; congr 1; apply propext; omega
    · rw [hS, hW]; simp
    · have := bit_ones s 1 (a0 + 1) (by omega) (fun x hx1 hx2 => by rw [hS]; simp; omega)
      rw [show 1 + (a0 + 1) = a0 + 2 by omega, bit_one_of_10 s hn2 (by rw [hS]; simp)
        (by rw [hS]; simp)] at this
      rw [this]; simp [Nat.add_mod, haev]
  -- `P` is a representative
  have hw0rep : IsRepresentativeRank w0 := by
    intro s' ⟨d, hd⟩
    have hdl := d.isLt
    have hR : ∀ x (hx : x < n), grayWord s' ⟨x, hx⟩ =
        decide ((if x + d.val < n then x + d.val else x + d.val - n) ≠ 1 ∧
          (if x + d.val < n then x + d.val else x + d.val - n) ≠ a0 + 2) := fun x hx => by
      rw [hd]; change grayWord w0 ⟨(x + d.val) % n, _⟩ = _
      rw [word_congr (grayWord w0) _ (show (if x + d.val < n then x + d.val else x + d.val - n) <
          n by
        split_ifs <;> omega) (hmod2 (x + d.val) (by omega)), hW]
    by_cases hd0 : d.val = 0
    · apply le_of_eq; apply grayWord_injective n; funext ⟨x, hx⟩
      rw [hR x hx, hW x hx]; congr 1; apply propext; split_ifs <;> omega
    by_cases hda : d.val = a0 + 1 ∧ 2 ≤ a0
    · rcases hcase with hc | hc
      · apply le_of_lt
        apply lt_of_run s' w0 a0 (by omega) haev
        · rw [hR]; simp only [decide_eq_true_eq]; split_ifs <;> omega
        · rw [hR]; simp only [decide_eq_false_iff_not]; split_ifs <;> omega
        · rw [hW]; simp
        · rw [hW]; simp
        · intro x hx1 hx2
          rw [hR, hW]; simp only [decide_eq_true_eq]; constructor
          · split_ifs <;> omega
          · omega
        · rw [hR]; simp only [decide_eq_true_eq]; split_ifs <;> omega
        · rw [hW]; simp only [decide_eq_false_iff_not]; omega
      · apply le_of_eq; apply grayWord_injective n; funext ⟨x, hx⟩
        rw [hR x hx, hW x hx]; congr 1; apply propext; split_ifs <;> omega
    · apply le_of_lt
      apply lt_of_start_0_or_11 s' w0 hn2 (by rw [hW]; simp) (by rw [hW]; simp)
      rw [hR 0 (by omega), hR 1 (by omega)]
      by_cases hz : d.val = 1 ∨ d.val = a0 + 2
      · left; simp only [decide_eq_false_iff_not]; split_ifs <;> omega
      · right; constructor
        · simp only [decide_eq_true_eq]; split_ifs <;> omega
        · simp only [decide_eq_true_eq]; split_ifs <;> omega
  -- nothing strictly between `F` and `P` is a representative
  have hgap : ∀ t : Rank n, s < t → t < w0 → ¬ IsRepresentativeRank t := by
    intro t h1 h2 hrep
    have hsw2 : ∀ x (hx : x < 2), grayWord s ⟨x, by omega⟩ = grayWord w0 ⟨x, by omega⟩ := by
      intro x hx; rw [hS, hW]; congr 1; apply propext; omega
    have ht0 : grayWord t ⟨0, by omega⟩ = true := by
      rw [letters_of_between (L := 2) (by omega) s t w0 hsw2 h1.le h2.le 0 (by omega), hW]; simp
    have ht1 : grayWord t ⟨1, by omega⟩ = false := by
      rw [letters_of_between (L := 2) (by omega) s t w0 hsw2 h1.le h2.le 1 (by omega), hW]; simp
    -- the first zero `z ≥ 2`
    have hexz : ∃ x, 2 ≤ x ∧ ∃ hx : x < n, grayWord t ⟨x, hx⟩ = false := by
      by_contra hc; push Not at hc
      apply (ne_of_lt h1)
      apply grayWord_injective n; funext ⟨x, hx⟩
      rw [hS]
      rcases Nat.lt_or_ge x 2 with h | h
      · interval_cases x
        · rw [ht0]; simp
        · rw [ht1]; simp
      · have := hc x h hx; revert this; cases grayWord t ⟨x, hx⟩ <;> simp; omega
    classical
    have hzex : ∃ z, (2 ≤ z ∧ ∃ hx : z < n, grayWord t ⟨z, hx⟩ = false) ∧
        ∀ x, x < z → ¬ (2 ≤ x ∧ ∃ hx : x < n, grayWord t ⟨x, hx⟩ = false) :=
      ⟨Nat.find hexz, Nat.find_spec hexz, fun x h => Nat.find_min hexz h⟩
    obtain ⟨z, ⟨hz2, hzn, hz0⟩, hzmin0⟩ := hzex
    clear hexz
    have hzmin : ∀ x (hx : x < n), 2 ≤ x → x < z → grayWord t ⟨x, hx⟩ = true := by
      intro x hx h2x hxz
      by_contra hc
      exact hzmin0 x hxz ⟨h2x, hx, by simpa using hc⟩
    have hbit1 : t.val.testBit (n - 1 - 1) = true := bit_one_of_10 t hn2 ht0 ht1
    have hbitrun : ∀ m, 2 ≤ m + 1 → m < z → t.val.testBit (n - 1 - m) = decide ((m - 1) % 2 = 0) :=
        by
      intro m hm hmz
      have := bit_ones t 1 (m - 1) (by omega) (fun x hx1 hx2 =>
          hzmin x (by omega) (by omega) (by omega))
      rw [show 1 + (m - 1) = m by omega, hbit1] at this
      rw [this]; rcases Nat.mod_two_eq_zero_or_one (m - 1) with h | h <;> simp [h]
    -- (i) `z` is even
    have hzev : z % 2 = 0 := by
      have hlt := (lt_iff_bit_of_first_diff s t z hzn
        (fun x hx => by
          rw [hS]
          rcases Nat.lt_or_ge x 2 with h | h
          · interval_cases x
            · rw [ht0]; simp
            · rw [ht1]; simp
          · rw [hzmin x (by omega) h hx]; simp; omega)
        (by rw [hS, hz0]; simp; omega)).mp h1
      have := bit_ones s 1 (z - 1) (by omega) (fun x hx1 hx2 => by rw [hS]; simp; omega)
      rw [show 1 + (z - 1) = z by omega, bit_one_of_10 s hn2 (by rw [hS]; simp) (by rw [hS]; simp),
        hlt] at this
      rcases Nat.mod_two_eq_zero_or_one (z - 1) with h | h <;> simp [h] at this; omega
    have hbitz : t.val.testBit (n - 1 - z) = true := by
      rw [show z = (z - 1) + 1 by omega, bit_zero_step t (z - 1) (by omega)
        (by
          rw [show (⟨z - 1 + 1, by omega⟩ : Fin n) = ⟨z, hzn⟩ from Fin.ext (by simp; omega)]
          exact hz0),
        hbitrun (z - 1) (by omega) (by omega)]
      simp; omega
    -- (ii) `z ≥ a0 + 2`
    have hza : a0 + 2 ≤ z := by
      by_contra hc
      have hlt := (lt_iff_bit_of_first_diff t w0 z hzn
        (fun x hx => by
          rw [hW]
          rcases Nat.lt_or_ge x 2 with h | h
          · interval_cases x
            · rw [ht0]; simp
            · rw [ht1]; simp
          · rw [hzmin x (by omega) h hx]; simp; omega)
        (by rw [hW, hz0]; simp; omega)).mp h2
      rw [hbitz] at hlt; exact absurd hlt (by simp)
    -- (iii) if `z = a0 + 2`, the next zero `y` is even
    have hy : z = a0 + 2 → ∃ y, z < y ∧ ∃ hy : y < n, grayWord t ⟨y, hy⟩ = false ∧ y % 2 = 0 ∧
        ∀ x (hx : x < n), z < x → x < y → grayWord t ⟨x, hx⟩ = true := by
      intro hza2
      have hexy : ∃ y, z < y ∧ ∃ hy : y < n, grayWord t ⟨y, hy⟩ = false := by
        by_contra hc; push Not at hc
        apply (ne_of_lt h2)
        apply grayWord_injective n; funext ⟨x, hx⟩
        rw [hW]
        rcases Nat.lt_or_ge x 2 with h | h
        · interval_cases x
          · rw [ht0]; simp
          · rw [ht1]; simp
        · rcases lt_trichotomy x z with hxz | hxz | hxz
          · rw [hzmin x hx h hxz]; simp; omega
          · subst hxz; rw [hz0]; simp; omega
          · have := hc x hxz hx; revert this; cases grayWord t ⟨x, hx⟩ <;> simp; omega
      let y := Nat.find hexy
      obtain ⟨hzy, hyn, hy0⟩ := Nat.find_spec hexy
      have hymin : ∀ x (hx : x < n), z < x → x < y → grayWord t ⟨x, hx⟩ = true := by
        intro x hx hzx hxy
        by_contra hc
        exact Nat.find_min hexy hxy ⟨hzx, hx, by simpa using hc⟩
      refine ⟨y, hzy, hyn, hy0, ?_, hymin⟩
      have hlt := (lt_iff_bit_of_first_diff t w0 y hyn
        (fun x hx => by
          rw [hW]
          rcases Nat.lt_or_ge x 2 with h | h
          · interval_cases x
            · rw [ht0]; simp
            · rw [ht1]; simp
          · rcases lt_trichotomy x z with hxz | hxz | hxz
            · rw [hzmin x (by omega) h hxz]; simp; omega
            · rw [show (⟨x, by omega⟩ : Fin n) = ⟨z, hzn⟩ from Fin.ext (by simp; omega), hz0]
              simp; omega
            · rw [hymin x (by omega) hxz hx]; simp; omega)
        (by rw [hW, hy0]; simp; omega)).mp h2
      have hbz : t.val.testBit (n - 1 - z) = true := hbitz
      have := bit_ones t z (y - 1 - z) (by omega) (fun x hx1 hx2 =>
          hymin x (by omega) hx1 (by omega))
      rw [show z + (y - 1 - z) = y - 1 by omega, hbz] at this
      have hy' := bit_zero_step t (y - 1) (by omega)
        (by
          rw [show (⟨y - 1 + 1, by omega⟩ : Fin n) = ⟨y, hyn⟩ from Fin.ext (by simp; omega)]
          exact hy0)
      rw [show y - 1 + 1 = y by omega, this, hlt] at hy'
      rcases Nat.mod_two_eq_zero_or_one (y - 1 - z) with h | h <;> simp [h] at hy'; omega
    -- `a0 ≥ 2` (for `n = 4` there is no gap word)
    have ha2 : 2 ≤ a0 := by
      by_contra hc
      have hz' : z = a0 + 2 := by omega
      obtain ⟨y, hzy, hyn, -, hyev, -⟩ := hy hz'
      omega
    -- cyclic letters and the next zero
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
        exact ht1⟩
    let nz : ℕ → ℕ := fun k => Nat.find (hnzE k)
    have hnz1 : ∀ k, k < nz k ∧ g (nz k) = false := fun k => Nat.find_spec (hnzE k)
    have hnz2 : ∀ k y, k < y → y < nz k → g y = true := fun k y h1 h2 => by
      have := Nat.find_min (hnzE k) h2; simp only [not_and, Bool.not_eq_false] at this
      exact this h1
    have hnzle : ∀ k, k < n → nz k ≤ n + 1 := fun k hk =>
      Nat.find_min' (hnzE k) ⟨by omega, by rw [hgn 1 (by omega)]; exact ht1⟩
    -- zeros at positions ≥ 2
    let Zp : ℕ → Prop := fun x => 2 ≤ x ∧ ∃ hx : x < n, grayWord t ⟨x, hx⟩ = false
    have hZz : Zp z := ⟨hz2, hzn, hz0⟩
    have hZge : ∀ x, Zp x → z ≤ x := fun x ⟨h2x, hx, h0⟩ => by
      by_contra hc; have := hzmin x hx h2x (by omega); rw [this] at h0; exact absurd h0 (by simp)
    -- the zero before a later zero `k`, and its next zero
    have hprev : ∀ k, Zp k → z < k →
        ∃ k', Zp k' ∧ k' < k ∧ nz k' = k ∧ ∀ x (hx : x < n), k' < x → x < k → grayWord t ⟨x,
            hx⟩ = true := by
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
    -- a zero with an even run after it exists
    let E : ℕ → Prop := fun k => Zp k ∧ (nz k - k - 1) % 2 = 0
    have hexE : ∃ k, E k := by
      by_contra hnone0
      have hnone : ∀ k, ¬ E k := fun k hk => hnone0 ⟨k, hk⟩
      have hall : ∀ k, Zp k → k % 2 = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk
          by_cases hkz : k = z
          · rw [hkz]; exact hzev
          · obtain ⟨k', hk', hk'k, hnzk', -⟩ := hprev k hk (by have := hZge k hk; omega)
            have hodd : (nz k' - k' - 1) % 2 ≠ 0 := fun h => hnone k' ⟨hk', h⟩
            have := ih k' hk'k hk'
            rw [hnzk'] at hodd; omega
      let kL := Nat.findGreatest Zp (n - 1)
      have hkL : Zp kL := Nat.findGreatest_spec (P := Zp) (show z ≤ n - 1 by omega) hZz
      have hkLle : kL ≤ n - 1 := Nat.findGreatest_le _
      have hnzL : nz kL = n + 1 := by
        apply le_antisymm (hnzle kL (by omega))
        by_contra hc; push Not at hc
        have h1' := (hnz1 kL).2
        rcases Nat.lt_or_ge (nz kL) n with hlt | hge
        · exact Nat.findGreatest_is_greatest (P := Zp) (hnz1 kL).1 (by omega)
            ⟨by have := hkL.1; have := (hnz1 kL).1; omega, hlt, by rw [hg _ hlt] at h1'; exact h1'⟩
        · rw [show nz kL = n + 0 by omega, hgn 0 (by omega), ht0] at h1'; exact absurd h1' (by simp)
      have hev2 := hall kL hkL
      exact hnone kL ⟨hkL, by rw [hnzL]; omega⟩
    have hkex : ∃ k, E k ∧ ∀ k', k' < k → ¬ E k' :=
      ⟨Nat.find hexE, Nat.find_spec hexE, fun k' h => Nat.find_min hexE h⟩
    obtain ⟨k, ⟨hkZ, hkrun⟩, hkmin⟩ := hkex
    clear hexE
    obtain ⟨hk2, hkn, hk0⟩ := hkZ
    have hzk : z ≤ k := hZge k ⟨hk2, hkn, hk0⟩
    -- the letter before `k` is `1`
    have hkm1 : grayWord t ⟨k - 1, by omega⟩ = true := by
      by_cases hkz : k = z
      · exact hzmin (k - 1) (by omega) (by omega) (by omega)
      · obtain ⟨k', hk', hk'k, hnzk', hnone⟩ := hprev k ⟨hk2, hkn, hk0⟩ (by omega)
        have hodd : ¬ (nz k' - k' - 1) % 2 = 0 := fun h => hkmin k' hk'k ⟨hk', h⟩
        rw [hnzk'] at hodd
        exact hnone (k - 1) (by omega) (by omega) (by omega)
    have hrrex : ∃ rr, rr = nz k - k - 1 := ⟨_, rfl⟩
    obtain ⟨rr, hrr⟩ := hrrex
    rw [← hrr] at hkrun
    have hnzk := hnzle k hkn
    have hnzk1 := hnz1 k
    -- the rotation starting at `k - 1`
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
    have hRend : ∀ hx : 2 + rr < n, grayWord R ⟨2 + rr, hx⟩ = false := by
      intro hx; rw [hRt, show 2 + rr + (k - 1) = nz k by omega]; exact hnzk1.2
    -- bound the run
    have hcases : rr < z - 2 ∨ (z = a0 + 2 ∧ rr = a0 ∧ k = a0 + 4 ∧ nz k = n + 1 ∧
        grayWord t ⟨a0 + 3, by omega⟩ = true) := by
      by_cases hzz : z = a0 + 2
      · obtain ⟨y, hzy, hyn, hy0, hyev, hymin⟩ := hy hzz
        have hnzz : nz z = y := by
          apply le_antisymm
          · exact Nat.find_min' (hnzE z) ⟨hzy, by rw [hg y hyn]; exact hy0⟩
          · by_contra hc; push Not at hc
            have h1' := (hnz1 z).2
            rw [hg _ (by omega), hymin _ (by omega) (hnz1 z).1 hc] at h1'
            exact absurd h1' (by simp)
        have hkz : k ≠ z := by
          intro hkz
          have : (nz z - z - 1) % 2 = 0 := by rw [← hkz, ← hrr]; exact hkrun
          rw [hnzz] at this; omega
        have hky : y ≤ k := by
          by_contra hc
          have := hymin k hkn (by omega) (by omega); rw [this] at hk0; exact absurd hk0 (by simp)
        rcases Nat.lt_or_ge rr (z - 2) with h | h
        · left; exact h
        · right
          refine ⟨hzz, by omega, by omega, by omega, hymin _ _ (by omega) (by omega)⟩
      · left; omega
    rcases hcases with hlt | ⟨hzz, hra, hka, hnzn, hta3⟩
    · -- the run rule: `t < R`
      have htR : t < R := lt_of_run t R rr (by omega) hkrun ht0 ht1 hR0 hR1
        (fun x hx1 hx2 => ⟨hzmin x (by omega) hx1 (by omega), hRones x (by omega) hx1 hx2⟩)
        (hzmin _ _ (by omega) (by omega)) (hRend _)
      exact absurd hRle (not_le.mpr htR)
    · -- the tie `T = 10 1^a 0 1 0 1^{a-1}`: `t < R` at position `a0 + 4`
      have htR : t < R := by
        apply lt_of_first_diff t R (a0 + 4) (by omega)
        · intro x hx
          rw [hRt]
          rcases Nat.lt_or_ge x 2 with h | h
          · interval_cases x
            · rw [ht0, Nat.zero_add, hg _ (by omega)]; exact hkm1.symm
            · rw [ht1, show 1 + (k - 1) = k by omega, hg _ hkn]; exact hk0.symm
          · by_cases hx1 : x < a0 + 2
            · rw [hzmin x (by omega) h (by omega)]; exact (hnz2 k _ (by omega) (by omega)).symm
            · by_cases hx2 : x = a0 + 2
              · subst hx2
                rw [show (⟨a0 + 2, by omega⟩ : Fin n) = ⟨z, hzn⟩ from Fin.ext (by simp; omega), hz0,
                  show a0 + 2 + (k - 1) = nz k by omega]
                exact hnzk1.2.symm
              · have hx3 : x = a0 + 3 := by omega
                subst hx3
                rw [hta3, show a0 + 3 + (k - 1) = n + 2 by omega, hgn 2 (by omega),
                  hzmin 2 (by omega) le_rfl (by omega)]
        · rw [hRt, show a0 + 4 + (k - 1) = n + 3 by omega, hgn 3 (by omega),
            hzmin 3 (by omega) (by omega) (by omega),
            show (⟨a0 + 4, by omega⟩ : Fin n) = ⟨k, hkn⟩ from Fin.ext (by simp; omega), hk0]
          simp
        · have e1 := bit_zero_step t (a0 + 3) (by omega)
            (by rw [show (⟨a0 + 3 + 1, by omega⟩ : Fin n) = ⟨k, hkn⟩ from Fin.ext (by simp; omega)]
                exact hk0)
          have e2 := rank_bit_succ t (a0 + 2) (by omega)
          rw [show (⟨a0 + 2 + 1, by omega⟩ : Fin n) = ⟨a0 + 3, by omega⟩ from Fin.ext (by simp),
            hta3, show a0 + 2 = z by omega, hbitz] at e2
          rw [show a0 + 4 = a0 + 3 + 1 by omega, e1, show a0 + 3 = z + 1 by omega, e2]; rfl
      exact absurd hRle (not_le.mpr htR)
  rcases lt_trichotomy r w0 with h | h | h
  · exact absurd hrrep (hgap r hsr h)
  · rw [h, hw0]
  · exact absurd hw0rep (hbetween w0 hsw h)

end PeriodTwo

end GrayNecklaces
