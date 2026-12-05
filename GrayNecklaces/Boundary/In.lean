module

public import GrayNecklaces.Boundary.Out

/-!
# Boundary lemma: the step into a block

Paper Theorem 10.1, the step into a block, for every `m ≥ 2` (for `m = 2`, Lemmas 10.5–10.7): the
representative before `λ̄ λ^{m-1}` is `λ̄ λ^{m-2} ν` (`boundaryIn`), and the step is one bit
(`step_into_block`).
-/

@[expose] public section

namespace GrayNecklaces

/-! ### The step into a block for `m ≥ 3` -/

/-- Rank bits stay put across whole blocks `λ` of even rank. -/
lemma rank_bit_blocks_from {n j : ℕ} (a : Rank n) (lamR : Rank j) (hev : Even lamR.val) (hj : 0 < j)
    (L0 : ℕ) (hL0 : 0 < L0) :
    ∀ k, ∀ _hkn : L0 + k * j ≤ n,
      (∀ x (hx : x < k * j), grayWord a ⟨L0 + x, by omega⟩ = grayWord lamR ⟨x % j,
          Nat.mod_lt _ hj⟩) →
      a.val.testBit (n - 1 - (L0 + k * j - 1)) = a.val.testBit (n - 1 - (L0 - 1)) := by
  intro k
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro hkn hw
    have hkn' : L0 + k * j + j ≤ n := by rw [Nat.succ_mul] at hkn; omega
    have hsh := rank_bit_shift (L0 + k * j) (by omega) a lamR
      (fun t ht => by
        refine (word_congr (grayWord a) _ (by omega : L0 + (k * j + t) < n) (by omega)).trans ?_
        rw [hw (k * j + t) (by rw [Nat.succ_mul]; omega)]
        congr 1; ext; simp only
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]) (j - 1) (by omega)
    rw [show L0 + k * j + (j - 1) = L0 + (k + 1) * j - 1 by rw [Nat.succ_mul]; omega] at hsh
    rw [hsh, show j - 1 - (j - 1) = 0 by omega, Nat.testBit_zero, Nat.even_iff.mp hev,
      ite_eq_right (by omega)]
    have := ih (by rw [Nat.succ_mul] at hkn; omega) (fun x hx => hw x (by rw [Nat.succ_mul]; omega))
    rw [show L0 + k * j - 1 = L0 + k * j - 1 by rfl] at this
    simpa using this

section Into

variable {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (h3 : 3 * j ≤ n)
  (lamR nuR lbarR : Rank j) (p : Fin j)
  (hp : grayWord lamR p ≠ grayWord nuR p)
  (hpu : ∀ q : Fin j, q ≠ p → grayWord lamR q = grayWord nuR q)
  (hnu : IsRepresentativeRank nuR) (hlt : nuR < lamR)
  (hlam : IsPrime lamR) (hev : Even lamR.val)
  (hlbar : grayWord lbarR = bar (grayWord lamR)) (hlbv : lbarR.val = lamR.val + 1)
  (hlbp : IsPrime lbarR)

include hlbar hlbv hp hpu hlt in
lemma p_lt_last : p.val + 1 < j := by
  by_contra hc
  have hpj : p.val = j - 1 := by have := p.isLt; omega
  have : grayWord nuR = grayWord lbarR := by
    funext t; rw [hlbar]; unfold bar
    by_cases ht : t = p
    · subst ht; rw [ite_eq_left (by omega)]
      have := hp; revert this; cases grayWord lamR t <;> cases grayWord nuR t <;> simp
    · rw [ite_eq_right (fun h => ht (Fin.ext (by omega)))]; exact (hpu t ht).symm
  have := grayWord_injective j this
  have h1 : nuR.val < lamR.val := hlt
  rw [this] at h1; omega

include hjd h3 in
/-- Letters of `λ̄ λ^{m-2} y`. -/
lemma barPower_letter (lam y : Word j) (x : ℕ) (hx : x < n) :
    barPowerThen (n := n) hj lam y ⟨x, hx⟩ =
      if h : x < j then bar lam ⟨x, h⟩ else if x + j < n then lam ⟨x % j, Nat.mod_lt _ hj⟩
      else y ⟨x - (n - j), by omega⟩ := by
  unfold barPowerThen; dsimp only
  by_cases h1 : x < j
  · rw [ite_eq_left h1, dite_eq_left h1]; congr 1; ext; exact Nat.mod_eq_of_lt h1
  · rw [ite_eq_right h1, dite_eq_right h1]
    by_cases h2 : x + j < n
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]; congr 1; ext; simp only
      exact mod_last_block hjd (by omega) (by omega) hx

include hjd h3 hlbar hlbv hp hpu hlt in
/-- `λ̄ λ^{m-2} ν` is `λ^m` with the letters at `j - 1` and `n - j + p` changed. -/
lemma barPower_nu_apply (x : ℕ) (hx : x < n) :
    barPowerThen (n := n) hj (grayWord lamR) (grayWord nuR) ⟨x, hx⟩ =
      if x = j - 1 then !grayWord lamR ⟨j - 1, by omega⟩
      else if x = n - j + p.val then grayWord nuR p
      else grayWord lamR ⟨x % j, Nat.mod_lt _ hj⟩ := by
  have hpl := p_lt_last lamR nuR lbarR p hp hpu hlt hlbar hlbv
  rw [barPower_letter hj hjd h3 lamR lbarR]
  by_cases h1 : x < j
  · rw [dite_eq_left h1, ite_eq_right (show x ≠ n - j + p.val by omega)]
    unfold bar
    by_cases h2 : x = j - 1
    · rw [ite_eq_left (by simp only; omega), ite_eq_left h2]; congr 2; ext; simp only; omega
    · rw [ite_eq_right (by simp only; omega), ite_eq_right h2]; congr 1; ext; simp only
      exact (Nat.mod_eq_of_lt h1).symm
  · rw [dite_eq_right h1, ite_eq_right (show x ≠ j - 1 by omega)]
    by_cases h2 : x + j < n
    · rw [ite_eq_left h2, ite_eq_right (show x ≠ n - j + p.val by omega)]
    · rw [ite_eq_right h2]
      have hm := mod_last_block hjd (by omega) (by omega) hx
      by_cases h4 : x = n - j + p.val
      · rw [ite_eq_left h4]; congr 1; ext; simp only; omega
      · rw [ite_eq_right h4]
        refine (hpu ⟨x - (n - j), by omega⟩ (fun he => h4 (by
          have := congrArg Fin.val he; simp only at this; omega))).symm.trans ?_
        congr 1; ext; simp only; omega

include hjd h3 hlbar hlbv hp hpu hlt hnu hlam hlbp in
/-- **(In-a), `m ≥ 3`.** Every nontrivial rotation of `λ̄ λ^{m-2} ν` has smaller rank. -/
theorem barPower_rot_lt (w0 : Rank n)
    (hw0 : grayWord w0 = barPowerThen hj (grayWord lamR) (grayWord nuR))
    (s : Rank n) (c : Fin n) (hc : grayWord s = rotate c (grayWord w0)) (hc0 : c.val ≠ 0) :
    s < w0 := by
  have hpl := p_lt_last lamR nuR lbarR p hp hpu hlt hlbar hlbv
  have hcl := c.isLt
  have hW : ∀ x (hx : x < n), grayWord w0 ⟨x, hx⟩ =
      if x = j - 1 then !grayWord lamR ⟨j - 1, by omega⟩
      else if x = n - j + p.val then grayWord nuR p
      else grayWord lamR ⟨x % j, Nat.mod_lt _ hj⟩ := fun x hx => by
    rw [hw0]; exact barPower_nu_apply hj hjd h3 lamR nuR lbarR p hp hpu hlt hlbar hlbv x hx
  have hs : ∀ t (ht : t < j), grayWord s ⟨t, by omega⟩ =
      grayWord w0 ⟨(t + c.val) % n, Nat.mod_lt _ (by omega)⟩ := fun t ht => by rw [hc]; rfl
  set i := c.val % j with hi
  have hmodi : ∀ t, (t + c.val) % n % j = (t + i) % j := fun t => by
    rw [Nat.mod_mod_of_dvd _ hjd, hi, Nat.add_mod_mod]
  have hbar : ∀ k (hk : k < j), grayWord lbarR ⟨k, hk⟩ =
      if k = j - 1 then !grayWord lamR ⟨k, hk⟩ else grayWord lamR ⟨k, hk⟩ := fun k hk => by
    rw [hlbar]; unfold bar; simp only; split_ifs <;> first | rfl | omega
  have hmod2 : ∀ y, y < 2 * n → y % n = if y < n then y else y - n := fun y hy => by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨v, hv⟩ := (grayWord_bijective j).2 (fun t : Fin j => grayWord s ⟨t.val, by omega⟩)
  have hvt : ∀ t (ht : t < j), grayWord v ⟨t, ht⟩ = grayWord s ⟨t,
      by omega⟩ := fun t ht => by rw [hv]
  have hvl : v < lbarR := by
    have hll : lamR < lbarR := by change lamR.val < lbarR.val; omega
    by_cases hA : ∃ t, t < j ∧ (t + c.val) % n = j - 1
    · obtain ⟨t1, ht1, ht1e⟩ := hA
      have hnB : ∀ t, t < j → (t + c.val) % n ≠ n - j + p.val := by
        intro t ht he
        have e1 := hmod2 (t1 + c.val) (by omega)
        have e2 := hmod2 (t + c.val) (by omega)
        split_ifs at e1 e2 <;> omega
      have hi0 : i ≠ 0 := by
        intro h0
        have : (t1 + i) % j = j - 1 := by rw [← hmodi, ht1e, Nat.mod_eq_of_lt (by omega)]
        rw [h0, Nat.add_zero, Nat.mod_eq_of_lt ht1] at this
        have e1 := hmod2 (t1 + c.val) (by omega)
        split_ifs at e1 <;> omega
      have hrot : grayWord v = rotate ⟨i, Nat.mod_lt _ hj⟩ (grayWord lbarR) := by
        funext ⟨t, ht⟩
        rw [hvt t ht, hs t ht, hW _ (Nat.mod_lt _ (by omega))]
        change _ = grayWord lbarR ⟨(t + i) % j, _⟩
        rw [hbar _ (Nat.mod_lt _ hj)]
        have ht1m : (t1 + i) % j = j - 1 := by rw [← hmodi, ht1e, Nat.mod_eq_of_lt (by omega)]
        by_cases hpos : (t + c.val) % n = j - 1
        · rw [ite_eq_left hpos, ite_eq_left (by rw [← hmodi, hpos, Nat.mod_eq_of_lt (by omega)])]
          congr 2; ext; simp only; rw [← hmodi, hpos, Nat.mod_eq_of_lt (by omega)]
        · rw [ite_eq_right hpos, ite_eq_right (hnB t ht), ite_eq_right (fun h => hpos (by
            have := mod_cancel_lt ht ht1 (h.trans ht1m.symm); rw [this]; exact ht1e))]
          congr 1; ext; exact hmodi t
      have hle := hlbp.1 v ⟨⟨i, Nat.mod_lt _ hj⟩, hrot⟩
      refine lt_of_le_of_ne hle (fun heq => hlbp.2 ⟨i, Nat.mod_lt _ hj⟩ (by simp only; omega) ?_)
      rw [← hrot, heq]
    · push Not at hA
      by_cases hB : ∃ t, t < j ∧ (t + c.val) % n = n - j + p.val
      · obtain ⟨t2, ht2, ht2e⟩ := hB
        have ht2m : (t2 + i) % j = p.val := by
          rw [← hmodi, ht2e, mod_last_block hjd (by omega) (by omega) (by omega)]; omega
        have hrot : grayWord v = rotate ⟨i, Nat.mod_lt _ hj⟩ (grayWord nuR) := by
          funext ⟨t, ht⟩
          rw [hvt t ht, hs t ht, hW _ (Nat.mod_lt _ (by omega)), ite_eq_right (hA t ht)]
          change _ = grayWord nuR ⟨(t + i) % j, _⟩
          by_cases hpos : (t + c.val) % n = n - j + p.val
          · rw [ite_eq_left hpos]; congr 1; ext; simp only
            rw [← hmodi, hpos, mod_last_block hjd (by omega) (by omega) (by omega)]; omega
          · rw [ite_eq_right hpos]
            rw [show (⟨(t + c.val) % n % j, Nat.mod_lt _ hj⟩ : Fin j) = ⟨(t + i) % j,
                Nat.mod_lt _ hj⟩
              from Fin.ext (hmodi t)]
            apply hpu
            intro he
            apply hpos
            have h1 : (t + i) % j = p.val := congrArg Fin.val he
            have := mod_cancel_lt ht ht2 (h1.trans ht2m.symm); rw [this]; exact ht2e
        exact lt_of_le_of_lt (hnu v ⟨⟨i, Nat.mod_lt _ hj⟩, hrot⟩) (lt_trans hlt hll)
      · push Not at hB
        have hrot : grayWord v = rotate ⟨i, Nat.mod_lt _ hj⟩ (grayWord lamR) := by
          funext ⟨t, ht⟩
          rw [hvt t ht, hs t ht, hW _ (Nat.mod_lt _ (by omega)), ite_eq_right (hA t ht),
              ite_eq_right (hB t ht)]
          congr 1; ext; exact hmodi t
        exact lt_of_le_of_lt (hlam.1 v ⟨⟨i, Nat.mod_lt _ hj⟩, hrot⟩) hll
  apply lt_of_prefix_lt (by omega) s w0 v lbarR (fun t ht => (hvt t ht).symm)
  · intro t ht
    rw [hW t (by omega), hbar t ht, ite_eq_right (show t ≠ n - j + p.val by omega)]
    by_cases h : t = j - 1
    · rw [ite_eq_left h, ite_eq_left h]; congr 2; ext; simp only; omega
    · rw [ite_eq_right h, ite_eq_right h]; congr 1; ext; exact Nat.mod_eq_of_lt ht
  · exact hvl

include hjd h3 hlbar hlbv hp hpu hlt hnu hlam hlbp hev in
/-- **(In-b), `m ≥ 3`.** For `y` strictly between `ν` and `λ`, `λ̄ λ^{m-2} y` is not a
representative. -/
theorem barPower_not_rep (hnext : ∀ t : Rank j, nuR < t → t < lamR → ¬ IsRepresentativeRank t)
    (y : Rank j) (hny : nuR < y) (hyl : y < lamR) (r0 : Rank n)
    (hr0 : grayWord r0 = barPowerThen hj (grayWord lamR) (grayWord y)) :
    ¬ IsRepresentativeRank r0 := by
  intro hrep
  have hpl := p_lt_last lamR nuR lbarR p hp hpu hlt hlbar hlbv
  have hbar : ∀ k (hk : k < j), grayWord lbarR ⟨k, hk⟩ =
      if k = j - 1 then !grayWord lamR ⟨k, hk⟩ else grayWord lamR ⟨k, hk⟩ := fun k hk => by
    rw [hlbar]; unfold bar; simp only; split_ifs <;> first | rfl | omega
  have hR : ∀ x (hx : x < n), grayWord r0 ⟨x, hx⟩ =
      if h : x < j then grayWord lbarR ⟨x, h⟩ else if x + j < n then grayWord lamR ⟨x % j,
          Nat.mod_lt _ hj⟩
      else grayWord y ⟨x - (n - j), by omega⟩ := fun x hx => by
    rw [hr0, barPower_letter hj hjd h3 lamR lbarR, hlbar]
  obtain ⟨i, hi, hi0, hz⟩ := p2Core j lamR nuR hlam hev hnu hlt ⟨p, hp, hpu⟩ hnext y hny hyl
  let c : Fin n := ⟨n - j + i, by omega⟩
  let s0 := rk (rotate c (grayWord r0))
  have hs0 : ∀ t (ht : t < n), grayWord s0 ⟨t, ht⟩ =
      grayWord r0 ⟨(t + (n - j + i)) % n, Nat.mod_lt _ (by omega)⟩ := fun t ht => by
    simp only [s0, grayWord_rk]; rfl
  let z := rk (fun t : Fin j => grayWord s0 ⟨t.val, by omega⟩)
  have hzt : ∀ t (ht : t < j), grayWord z ⟨t, ht⟩ = grayWord s0 ⟨t, by omega⟩ := fun t ht => by
    simp only [z, grayWord_rk]
  have hzlam : lamR < z := hz z (fun t ht => by
    rw [hzt t ht, hs0 t (by omega)]
    by_cases h : t + i < j
    · rw [dite_eq_left h]
      refine (word_congr (grayWord r0) _ (by omega : n - j + (t + i) < n)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)).trans ?_
      rw [hR _ (by omega), dite_eq_right (by omega), ite_eq_right (by omega)]
      exact word_congr _ _ _ (by omega)
    · rw [dite_eq_right h]
      refine (word_congr (grayWord r0) _ (by omega : t + i - j < n)
        (by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)).trans ?_
      rw [hR _ (by omega), dite_eq_left (by omega), hbar _ (by omega), ite_eq_right (by omega)])
  have hrs : r0 < s0 := by
    have hpre : ∀ t (ht : t < j), grayWord r0 ⟨t, by omega⟩ = grayWord lbarR ⟨t, ht⟩ :=
      fun t ht => by rw [hR t (by omega), dite_eq_left ht]
    by_cases hzb : z = lbarR
    · -- the first blocks agree; compare the next ones after the odd prefix `λ̄`
      let u := rk (fun t : Fin (n - j) => grayWord r0 ⟨j + t.val, by omega⟩)
      let v := rk (fun t : Fin (n - j) => grayWord s0 ⟨j + t.val, by omega⟩)
      have hcmp := lt_iff_suffix (L := j) (ℓ := n - j) (by omega) r0 s0
        (fun t ht => by rw [hpre t ht, ← hzb, hzt t ht]) u v
        (fun t ht => by simp only [u, grayWord_rk]) (fun t ht => by simp only [v, grayWord_rk])
      have hpb : preBit r0 j = true := by
        unfold preBit; rw [ite_eq_right (by omega),
            rank_bit_prefix (by omega) r0 lbarR hpre (j - 1) (by omega),
          show j - 1 - (j - 1) = 0 by omega, Nat.testBit_zero, hlbv]
        have := Nat.even_iff.mp hev; simp; omega
      rw [hpb, ite_eq_left rfl] at hcmp
      apply hcmp.mpr
      -- `v` begins with `rot_i λ̄`, `u` with `λ`
      let w := rk (rotate ⟨i, hi⟩ (grayWord lbarR))
      have hwl : w < lamR := by
        have hle := hlbp.1 w ⟨⟨i, hi⟩, grayWord_rk _⟩
        have hne : w ≠ lbarR := fun h => hlbp.2 ⟨i, hi⟩ (by simp only; omega) (by
          have e := congrArg grayWord h; rw [grayWord_rk] at e; exact e)
        have hlt' : w.val < lbarR.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
        have hne2 : w ≠ lamR := by
          intro h
          have e : grayWord lamR = rotate ⟨i, hi⟩ (grayWord lbarR) := by rw [← h, grayWord_rk]
          have e2 : rotate ⟨j - i, by omega⟩ (grayWord lamR) = grayWord lbarR := by
            rw [e, rotate_rotate, show (⟨(j - i + i) % j, Nat.mod_lt _ hj⟩ : Fin j) = ⟨0, hj⟩ from
              Fin.ext (by simp only; rw [show j - i + i = j by omega, Nat.mod_self]), rotate_zero]
          have := hlam.1 lbarR ⟨⟨j - i, by omega⟩, e2.symm⟩
          have : lbarR.val ≤ lamR.val := this
          omega
        change w.val < lamR.val
        have : w.val ≠ lamR.val := fun h => hne2 (Fin.ext h)
        omega
      apply lt_of_prefix_lt (j := j) (by omega) v u w lamR
      · intro t ht
        simp only [v, grayWord_rk, w]
        rw [hs0 _ (by omega)]
        refine (word_congr (grayWord r0) _ (by omega : t + i < n)
          (by rw [show j + t + (n - j + i) = t + i + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)])).trans ?_
        change _ = grayWord lbarR ⟨(t + i) % j, _⟩
        by_cases h : t + i < j
        · rw [hR _ (by omega), dite_eq_left h]; exact word_congr _ _ _ (Nat.mod_eq_of_lt h).symm
        · rw [hR _ (by omega), dite_eq_right h, ite_eq_left (by omega), hbar _ (Nat.mod_lt _ hj),
            ite_eq_right
                (by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
      · intro t ht
        simp only [u, grayWord_rk]
        rw [hR _ (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
        exact word_congr _ _ _ (by
          rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt ht])
      · exact hwl
    · have hlbz : lbarR < z := by
        change lbarR.val < z.val
        have h1 : lamR.val < z.val := hzlam
        have : z.val ≠ lbarR.val := fun h => hzb (Fin.ext h)
        omega
      exact lt_of_prefix_lt (by omega) r0 s0 lbarR z hpre (fun t ht => (hzt t ht).symm) hlbz
  exact absurd (hrep s0 ⟨c, by simp only [s0, grayWord_rk]⟩) (not_le.mpr hrs)

include hjd h3 hlbar hlbv hp hpu hlt hnu hlam hlbp hev in
/-- **The step into a block for `m ≥ 3`.** The representative just before `λ̄ λ^{m-1}` is
`λ̄ λ^{m-2} ν`. -/
theorem boundaryIn3 (hnext : ∀ t : Rank j, nuR < t → t < lamR → ¬ IsRepresentativeRank t)
    (r s : Rank n) (hs : grayWord s = barPowerThen hj (grayWord lamR) (grayWord lamR))
    (hcons : ConsecutiveInReverseOrder r s) :
    grayWord r = barPowerThen hj (grayWord lamR) (grayWord nuR) := by
  obtain ⟨hsr, hrrep, -, hbetween⟩ := hcons
  have hpl := p_lt_last lamR nuR lbarR p hp hpu hlt hlbar hlbv
  obtain ⟨w0, hw0⟩ := (grayWord_bijective n).2 (barPowerThen hj (grayWord lamR) (grayWord nuR))
  -- the common prefix `λ̄ λ^{m-2}` and its (odd) prefix bit
  let Pre : Fin (n - j) → Bool := fun t =>
    if h : t.val < j then grayWord lbarR ⟨t.val, h⟩ else grayWord lamR ⟨t.val % j, Nat.mod_lt _ hj⟩
  have hBP : ∀ y : Word j, ∀ x (hx : x < n - j),
      barPowerThen (n := n) hj (grayWord lamR) y ⟨x, by omega⟩ = Pre ⟨x, hx⟩ := by
    intro y x hx
    rw [barPower_letter hj hjd h3 lamR lbarR]; simp only [Pre]
    by_cases h : x < j
    · rw [dite_eq_left h, dite_eq_left h, hlbar]
    · rw [dite_eq_right h, dite_eq_right h, ite_eq_left (by omega)]
  have hBL : ∀ y : Word j, ∀ t (ht : t < j),
      barPowerThen (n := n) hj (grayWord lamR) y ⟨n - j + t, by omega⟩ = y ⟨t, ht⟩ := by
    intro y t ht
    rw [barPower_letter hj hjd h3 lamR lbarR, dite_eq_right (by omega), ite_eq_right (by omega)]
    exact word_congr _ _ _ (by omega)
  have hpreBit : ∀ a : Rank n, (∀ x (hx : x < n - j), grayWord a ⟨x, by omega⟩ = Pre ⟨x, hx⟩) →
      preBit a (n - j) = true := by
    intro a ha
    unfold preBit; rw [ite_eq_right (by omega)]
    obtain ⟨m, hm⟩ := hjd
    have hm3 : 3 ≤ m := by
      by_contra hc
      have : j * m ≤ j * 2 := Nat.mul_le_mul_left j (by omega)
      omega
    have hk := rank_bit_blocks_from a lamR hev hj j hj (m - 2)
      (by rw [Nat.sub_mul]; have : 2 * j ≤ m * j := Nat.mul_le_mul_right j (by omega)
          rw [Nat.mul_comm m j, ← hm]; omega)
      (fun x hx => by
        have hx' : x < n - 2 * j := by
          rw [Nat.sub_mul, Nat.mul_comm m j, ← hm] at hx; omega
        rw [ha (j + x) (by omega)]; simp only [Pre]
        rw [dite_eq_right (by omega)]; congr 1; ext; simp only
        rw [Nat.add_comm, Nat.add_mod_right])
    rw [show j + (m - 2) * j - 1 = n - j - 1 by
      rw [Nat.sub_mul, Nat.mul_comm m j, ← hm]; have : 2 * j ≤ n := by omega
      omega] at hk
    rw [hk, rank_bit_prefix (j := j) (by omega) a lbarR (fun t ht => by
        rw [ha t (by omega)]; simp only [Pre]; rw [dite_eq_left ht]) (j - 1) (by omega),
      show j - 1 - (j - 1) = 0 by omega, Nat.testBit_zero, hlbv]
    have := Nat.even_iff.mp hev; simp; omega
  have hcmp : ∀ a b : Rank n, ∀ u v : Rank j,
      (∀ x (hx : x < n - j), grayWord a ⟨x, by omega⟩ = Pre ⟨x, hx⟩) →
      (∀ x (hx : x < n - j), grayWord b ⟨x, by omega⟩ = Pre ⟨x, hx⟩) →
      (∀ t (ht : t < j), grayWord a ⟨n - j + t, by omega⟩ = grayWord u ⟨t, ht⟩) →
      (∀ t (ht : t < j), grayWord b ⟨n - j + t, by omega⟩ = grayWord v ⟨t, ht⟩) →
      (a < b ↔ v < u) := by
    intro a b u v ha hb hu hv
    have := lt_iff_suffix (L := n - j) (ℓ := j) (by omega) a b
      (fun t ht => (ha t ht).trans (hb t ht).symm) u v hu hv
    rwa [hpreBit a ha, ite_eq_left rfl] at this
  have hsP : ∀ x (hx : x < n - j), grayWord s ⟨x, by omega⟩ = Pre ⟨x, hx⟩ :=
    fun x hx => by rw [hs, hBP]
  have hsL : ∀ t (ht : t < j), grayWord s ⟨n - j + t, by omega⟩ = grayWord lamR ⟨t, ht⟩ :=
    fun t ht => by rw [hs, hBL]
  have hwP : ∀ x (hx : x < n - j), grayWord w0 ⟨x, by omega⟩ = Pre ⟨x, hx⟩ :=
    fun x hx => by rw [hw0, hBP]
  have hwL : ∀ t (ht : t < j), grayWord w0 ⟨n - j + t, by omega⟩ = grayWord nuR ⟨t, ht⟩ :=
    fun t ht => by rw [hw0, hBL]
  have hsw : s < w0 := (hcmp s w0 lamR nuR hsP hwP hsL hwL).mpr hlt
  have hw0rep : IsRepresentativeRank w0 := by
    intro s' ⟨c, hc⟩
    by_cases hc0 : c.val = 0
    · have : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [this, rotate_zero] at hc
      exact le_of_eq (grayWord_injective n hc)
    · exact (barPower_rot_lt hj hjd h3 lamR nuR lbarR p hp hpu hnu hlt hlam hlbar hlbv hlbp
        w0 hw0 s' c hc hc0).le
  have hgap : ∀ t : Rank n, s < t → t < w0 → ¬ IsRepresentativeRank t := by
    intro t h1 h2
    have hmono : ∀ a b : Rank n, a ≤ b → a.val >>> (n - (n - j)) ≤ b.val >>> (n - (n - j)) := by
      intro a b hab
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right hab
    have htop0 := shiftRight_eq_of_letters (L := n - j) (by omega) s w0
      (fun x hx => (hsP x hx).trans (hwP x hx).symm)
    have htop : t.val >>> (n - (n - j)) = w0.val >>> (n - (n - j)) := by
      have := hmono s t h1.le; have := hmono t w0 h2.le; omega
    have htP : ∀ x (hx : x < n - j), grayWord t ⟨x, by omega⟩ = Pre ⟨x, hx⟩ :=
      fun x hx => (letters_of_shiftRight_eq (by omega) t w0 htop x hx).trans (hwP x hx)
    obtain ⟨y, hy⟩ := (grayWord_bijective j).2 (fun q : Fin j => grayWord t ⟨n - j + q.val,
        by omega⟩)
    have htL : ∀ q (hq : q < j), grayWord t ⟨n - j + q, by omega⟩ = grayWord y ⟨q, hq⟩ :=
      fun q hq => by rw [hy]
    have hyl : y < lamR := (hcmp s t lamR y hsP htP hsL htL).mp h1
    have hny : nuR < y := (hcmp t w0 y nuR htP hwP htL hwL).mp h2
    apply barPower_not_rep hj hjd h3 lamR nuR lbarR p hp hpu hnu hlt hlam hev hlbar hlbv hlbp
      hnext y hny hyl t
    funext ⟨qv, hqv⟩
    by_cases hq : qv < n - j
    · rw [htP qv hq, ← hBP (grayWord y) qv hq]
    · obtain ⟨t', rfl⟩ : ∃ t', qv = n - j + t' := ⟨qv - (n - j), by omega⟩
      rw [htL t' (by omega), hBL]
  rcases lt_trichotomy r w0 with h | h | h
  · exact absurd hrrep (hgap r hsr h)
  · rw [h, hw0]
  · exact absurd hw0rep (hbetween w0 hsw h)

end Into

/-! ### The step into a block for `m = 2` (paper Lemmas 10.5–10.7) -/

section Into2

variable {n j : ℕ} (hj : 0 < j) (hn2 : n = 2 * j)
  (lamR nuR lbarR : Rank j) (p : Fin j)
  (hp : grayWord lamR p ≠ grayWord nuR p)
  (hpu : ∀ q : Fin j, q ≠ p → grayWord lamR q = grayWord nuR q)
  (hnu : IsRepresentativeRank nuR) (hlt : nuR < lamR)
  (hlam : IsPrime lamR) (hev : Even lamR.val)
  (hlbar : grayWord lbarR = bar (grayWord lamR)) (hlbv : lbarR.val = lamR.val + 1)
  (hlbp : IsPrime lbarR)

include hn2 in
lemma bp2_letter (lam y : Word j) (x : ℕ) (hx : x < n) :
    barPowerThen (n := n) hj lam y ⟨x, hx⟩ =
      if h : x < j then bar lam ⟨x, h⟩ else y ⟨x - j, by omega⟩ := by
  unfold barPowerThen; dsimp only
  by_cases h1 : x < j
  · rw [ite_eq_left h1, dite_eq_left h1]; congr 1; ext; exact Nat.mod_eq_of_lt h1
  · rw [ite_eq_right h1, dite_eq_right h1, ite_eq_right (by omega)]; congr 1; ext; simp only
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

include hlbar in
lemma lbar_letter (k : ℕ) (hk : k < j) :
    grayWord lbarR ⟨k, hk⟩ = if k = j - 1 then !grayWord lamR ⟨k, hk⟩ else grayWord lamR ⟨k,
        hk⟩ := by
  rw [hlbar]; unfold bar; simp only; split_ifs <;> first | rfl | omega

include hp hpu hnu hlt hlbar hlbv hlbp in
/-- **Paper Lemma 10.6.** For `p < i < j`, the word `λ̄[i:] ν[:i]` has smaller rank than `λ̄`. -/
lemma zeta_lt_lbar (i : ℕ) (hpi : p.val < i) (hij : i < j) (ζ : Rank j)
    (hζ : ∀ t (ht : t < j), grayWord ζ ⟨t, ht⟩ =
      if h : t < j - i then grayWord lbarR ⟨i + t, by omega⟩ else grayWord nuR ⟨t - (j - i),
          by omega⟩) :
    ζ < lbarR := by
  have hpl := p_lt_last lamR nuR lbarR p hp hpu hlt hlbar hlbv
  have hj' : 0 < j := by omega
  set l := j - i with hl
  let R1 := rk (rotate ⟨i, hij⟩ (grayWord lbarR))
  have hR1 : ∀ t (ht : t < j), grayWord R1 ⟨t, ht⟩ =
      grayWord lbarR ⟨(t + i) % j, Nat.mod_lt _ hj'⟩ := fun t ht =>
          by simp only [R1, grayWord_rk]; rfl
  have hR1lt : R1 < lbarR := by
    have hle := hlbp.1 R1 ⟨⟨i, hij⟩, grayWord_rk _⟩
    refine lt_of_le_of_ne hle (fun h => hlbp.2 ⟨i, hij⟩ (by simp only; omega) ?_)
    have e := congrArg grayWord h; rw [grayWord_rk] at e; exact e
  have hR1a : ∀ t (ht : t < l), grayWord R1 ⟨t, by omega⟩ = grayWord lbarR ⟨i + t, by omega⟩ :=
    fun t ht => by
      rw [hR1 t (by omega)]
      exact word_congr _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hR1b : ∀ t (ht : t < i), grayWord R1 ⟨l + t, by omega⟩ = grayWord lamR ⟨t, by omega⟩ := by
    intro t ht
    rw [hR1 _ (by omega), word_congr (grayWord lbarR) _ (by omega : t < j)
      (by rw [show l + t + i = t + j by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]),
      lbar_letter lamR lbarR hlbar t (by omega), ite_eq_right (by omega)]
  -- `ζ` and `R1` agree on the first `l + p` letters
  have hagree : ∀ t (ht : t < l + p.val), grayWord ζ ⟨t, by omega⟩ = grayWord R1 ⟨t, by omega⟩ := by
    intro t ht
    rw [hζ t (by omega)]
    by_cases h : t < l
    · rw [dite_eq_left h, hR1a t h]
    · rw [dite_eq_right h]
      have := hR1b (t - l) (by omega)
      rw [show (⟨l + (t - l), by omega⟩ : Fin j) = ⟨t,
          by omega⟩ from Fin.ext (by simp; omega)] at this
      rw [this, ← hpu ⟨t - l, by omega⟩ (fun he =>
          by have := congrArg Fin.val he; simp only at this; omega)]
  let u1 := rk (fun t : Fin (l + p.val) => grayWord R1 ⟨t.val, by omega⟩)
  let v1 := rk (fun t : Fin (l + p.val) => grayWord lbarR ⟨t.val, by omega⟩)
  have huv : u1 ≤ v1 := prefix_le_of_lt (L := l + p.val) (by omega) R1 lbarR u1 v1
    (fun t ht => by simp only [u1, grayWord_rk]) (fun t ht => by simp only [v1, grayWord_rk]) hR1lt
  rcases lt_or_eq_of_le huv with h | heq
  · exact lt_of_prefix_lt (j := l + p.val) (by omega) ζ lbarR u1 v1
      (fun t ht => by rw [hagree t ht]; simp only [u1, grayWord_rk])
      (fun t ht => by simp only [v1, grayWord_rk]) h
  · have hP : ∀ t (ht : t < l + p.val), grayWord R1 ⟨t, by omega⟩ = grayWord lbarR ⟨t,
      by omega⟩ := by
      intro t ht
      have := congrArg (fun w => grayWord w ⟨t, ht⟩) heq
      simpa [u1, v1, grayWord_rk] using this
    -- (a) border of length `l`, (b) `λ̄[l : l+p] = c`
    have ha : ∀ t (ht : t < l), grayWord lbarR ⟨i + t, by omega⟩ = grayWord lbarR ⟨t, by omega⟩ :=
      fun t ht => (hR1a t ht).symm.trans (hP t (by omega))
    have hb : ∀ t (ht : t < p.val), grayWord lbarR ⟨l + t, by omega⟩ = grayWord lamR ⟨t,
        by omega⟩ :=
      fun t ht => (hP (l + t) (by omega)).symm.trans (hR1b t (by omega))
    have hlam_lbar : ∀ t (ht : t + 1 < j), grayWord lbarR ⟨t, by omega⟩ = grayWord lamR ⟨t,
        by omega⟩ :=
      fun t ht => by rw [lbar_letter lamR lbarR hlbar t (by omega), ite_eq_right (by omega)]
    rcases lt_trichotomy l (p.val + 1) with hl1 | hl1 | hl1
    · -- `l ≤ p`: period `l` with odd `λ[:l]`
      exfalso
      have hper : ∀ t (htr : t + l ≤ p.val),
          grayWord lamR ⟨t + l, by omega⟩ = grayWord lamR ⟨t, by omega⟩ := by
        intro t htr
        rw [← hlam_lbar (t + l) (by omega), ← hb t (by omega)]
        exact word_congr _ _ _ (by omega)
      have hodd := border_odd lbarR hlbp l (by omega) (by omega)
        (fun t ht => by rw [← ha t ht]; exact word_congr _ _ _ (by omega))
      have hodd' : lamR.val.testBit (j - 1 - (l - 1)) = true := by
        rw [← rank_bits_agree lbarR lamR (l - 1) (by omega)
          (fun t ht => hlam_lbar t (by omega)) (l - 1) le_rfl]
        exact hodd
      exact rot_nu_period_false lamR nuR p hp hpu hnu hlt l (by omega) (by omega) hper hodd'
    · -- `l = p + 1`: structure S, Lemma 6, and `ζ = λ`
      have hC0 : ∀ t (ht : t ≤ p.val), grayWord lamR ⟨j - p.val - 1 + t, by omega⟩ =
          grayWord nuR ⟨t, by omega⟩ := by
        intro t ht
        by_cases htp : t = p.val
        · subst htp
          have h1 := ha p.val (by omega)
          rw [show (⟨i + p.val, by omega⟩ : Fin j) = ⟨j - 1,
              by omega⟩ from Fin.ext (by simp; omega),
            lbar_letter lamR lbarR hlbar (j - 1) (by omega), ite_eq_left rfl,
            hlam_lbar p.val (by omega)] at h1
          rw [show (⟨j - p.val - 1 + p.val, by omega⟩ : Fin j) = ⟨j - 1, by omega⟩ from
            Fin.ext (by simp; omega)]
          have h2 : grayWord nuR ⟨p.val, by omega⟩ = !grayWord lamR ⟨p.val, by omega⟩ := by
            have := hp; revert this; cases grayWord lamR p <;> cases grayWord nuR p <;> simp
          rw [h2, ← h1]; simp
        · have h1 := ha t (by omega)
          rw [hlam_lbar t (by omega), hlam_lbar (i + t) (by omega)] at h1
          rw [show (⟨j - p.val - 1 + t, by omega⟩ : Fin j) = ⟨i + t, by omega⟩ from
            Fin.ext (by simp; omega), h1]
          exact nu_eq_lam_lt lamR nuR p hpu t (by omega) |>.symm
      have h6 := nu_prefix_eq_tail lamR nuR p hp hpu hnu hlt (by omega) hC0
      have : ζ = lamR := by
        apply grayWord_injective j; funext ⟨t, ht⟩
        rw [hζ t ht]
        by_cases h : t < l
        · rw [dite_eq_left h, ha t h, hlam_lbar t (by omega)]
        · rw [dite_eq_right h, h6 (t - l) (by omega)]
          rw [show (⟨p.val + 1 + (t - l), by omega⟩ : Fin j) = ⟨t,
              ht⟩ from Fin.ext (by simp; omega)]
          exact (hpu ⟨t, ht⟩ (fun he =>
              by have := congrArg Fin.val he; simp only at this; omega)).symm
      rw [this]; change lamR.val < lbarR.val; omega
    · -- `l ≥ p + 2`: a rotation of `ν` begins with `c b`
      exfalso
      apply rot_nu_cb_false lamR nuR p hp hpu hnu hlt (rk (rotate ⟨i, hij⟩ (grayWord nuR))) ⟨i, hij⟩
        (grayWord_rk _)
      intro t ht
      rw [grayWord_rk]
      change grayWord nuR ⟨(t + i) % j, _⟩ = _
      rw [word_congr (grayWord nuR) _ (by omega : i + t < j)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
        ← hpu ⟨i + t, by omega⟩ (fun he =>
            by have := congrArg Fin.val he; simp only at this; omega),
        ← hlam_lbar (i + t) (by omega), ha t (by omega), hlam_lbar t (by omega)]

include hn2 hp hpu hnu hlt hlam hlbar hlbv hlbp in
/-- **(In-a), `m = 2`.** Every nontrivial rotation of `λ̄ ν` has smaller rank. -/
theorem bp2_rot_lt (w0 : Rank n) (hw0 : grayWord w0 =
    barPowerThen hj (grayWord lamR) (grayWord nuR))
    (s : Rank n) (c : Fin n) (hc : grayWord s = rotate c (grayWord w0)) (hc0 : c.val ≠ 0) :
    s < w0 := by
  have hpl := p_lt_last lamR nuR lbarR p hp hpu hlt hlbar hlbv
  have hcl := c.isLt
  have hW : ∀ x (hx : x < n), grayWord w0 ⟨x, hx⟩ =
      if h : x < j then grayWord lbarR ⟨x, h⟩ else grayWord nuR ⟨x - j, by omega⟩ := fun x hx => by
    rw [hw0, bp2_letter hj hn2 lamR lbarR, hlbar]
  have hlam_lbar : ∀ t (ht : t + 1 < j), grayWord lbarR ⟨t, by omega⟩ = grayWord lamR ⟨t,
      by omega⟩ :=
    fun t ht => by rw [lbar_letter lamR lbarR hlbar t (by omega), ite_eq_right (by omega)]
  have hs : ∀ t (ht : t < j), grayWord s ⟨t, by omega⟩ =
      grayWord w0 ⟨(t + c.val) % n, Nat.mod_lt _ (by omega)⟩ := fun t ht => by rw [hc]; rfl
  obtain ⟨v, hv⟩ := (grayWord_bijective j).2 (fun t : Fin j => grayWord s ⟨t.val, by omega⟩)
  have hvt : ∀ t (ht : t < j), grayWord v ⟨t, ht⟩ = grayWord s ⟨t,
      by omega⟩ := fun t ht => by rw [hv]
  have hll : lamR < lbarR := by change lamR.val < lbarR.val; omega
  have hvl : v < lbarR := by
    by_cases hcj : c.val < j
    · by_cases hcp : p.val < c.val
      · apply zeta_lt_lbar (n := n) lamR nuR lbarR p hp hpu hnu hlt hlbar hlbv hlbp c.val hcp hcj v
        intro t ht
        rw [hvt t ht, hs t ht]
        by_cases h : t < j - c.val
        · rw [dite_eq_left h, word_congr (grayWord w0) _ (by omega : t + c.val < n)
            (Nat.mod_eq_of_lt (by omega)), hW _ (by omega), dite_eq_left (by omega)]
          exact word_congr _ _ _ (by omega)
        · rw [dite_eq_right h, word_congr (grayWord w0) _ (by omega : t + c.val < n)
            (Nat.mod_eq_of_lt (by omega)), hW _ (by omega), dite_eq_right (by omega)]
          exact word_congr _ _ _ (by omega)
      · push Not at hcp
        have hrot : grayWord v = rotate ⟨c.val, hcj⟩ (grayWord lbarR) := by
          funext ⟨t, ht⟩
          rw [hvt t ht, hs t ht, word_congr (grayWord w0) _ (by omega : t + c.val < n)
            (Nat.mod_eq_of_lt (by omega)), hW _ (by omega)]
          change _ = grayWord lbarR ⟨(t + c.val) % j, _⟩
          by_cases h : t + c.val < j
          · rw [dite_eq_left h]; exact word_congr _ _ _ (Nat.mod_eq_of_lt h).symm
          · rw [dite_eq_right h, nu_eq_lam_lt lamR nuR p hpu (t + c.val - j) (by omega),
              ← hlam_lbar (t + c.val - j) (by omega)]
            exact word_congr (grayWord lbarR) _ _ (show t + c.val - j = (t + c.val) % j by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])
        have hle := hlbp.1 v ⟨⟨c.val, hcj⟩, hrot⟩
        refine lt_of_le_of_ne hle (fun heq => hlbp.2 ⟨c.val, hcj⟩ (by simp only; omega) ?_)
        rw [← hrot, heq]
    · push Not at hcj
      set i' := c.val - j with hi'
      have hsw : ∀ t (ht : t < j), grayWord s ⟨t, by omega⟩ =
          if h : t + i' < j then grayWord nuR ⟨t + i', h⟩ else grayWord lamR ⟨t + i' - j,
              by omega⟩ := by
        intro t ht
        rw [hs t ht]
        by_cases h : t + i' < j
        · rw [dite_eq_left h, word_congr (grayWord w0) _ (by omega : j + (t + i') < n)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hW _ (by omega), dite_eq_right (by omega)]
          exact word_congr _ _ _ (by omega)
        · rw [dite_eq_right h, word_congr (grayWord w0) _ (by omega : t + i' - j < n)
            (by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
            hW _ (by omega), dite_eq_left (by omega), hlam_lbar _ (by omega)]
      by_cases hip : i' ≤ p.val
      · have hrot : grayWord v = rotate ⟨i', by omega⟩ (grayWord nuR) := by
          funext ⟨t, ht⟩
          rw [hvt t ht, hsw t ht]
          change _ = grayWord nuR ⟨(t + i') % j, _⟩
          by_cases h : t + i' < j
          · rw [dite_eq_left h]; exact word_congr _ _ _ (Nat.mod_eq_of_lt h).symm
          · rw [dite_eq_right h, ← nu_eq_lam_lt lamR nuR p hpu (t + i' - j) (by omega)]
            exact word_congr _ _ _
                (by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])
        exact lt_of_le_of_lt (hnu v ⟨⟨i', by omega⟩, hrot⟩) (lt_trans hlt hll)
      · push Not at hip
        have hrot : grayWord v = rotate ⟨i', by omega⟩ (grayWord lamR) := by
          funext ⟨t, ht⟩
          rw [hvt t ht, hsw t ht]
          change _ = grayWord lamR ⟨(t + i') % j, _⟩
          by_cases h : t + i' < j
          · rw [dite_eq_left h, ← hpu ⟨t + i', h⟩ (fun he => by
              have := congrArg Fin.val he; simp only at this; omega)]
            exact word_congr _ _ _ (Nat.mod_eq_of_lt h).symm
          · rw [dite_eq_right h]
            exact word_congr _ _ _
                (by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])
        exact lt_of_le_of_lt (hlam.1 v ⟨⟨i', by omega⟩, hrot⟩) hll
  apply lt_of_prefix_lt (by omega) s w0 v lbarR (fun t ht => (hvt t ht).symm)
  · intro t ht; rw [hW t (by omega), dite_eq_left ht]
  · exact hvl

include hn2 hp hpu hnu hlt hlam hev hlbar hlbv hlbp in
/-- **(In-b), `m = 2`** (paper Lemma 10.7). For `y` strictly between `ν` and `λ`, `λ̄ y` is not a
representative. -/
theorem bp2_not_rep (hnext : ∀ t : Rank j, nuR < t → t < lamR → ¬ IsRepresentativeRank t)
    (y : Rank j) (hny : nuR < y) (hyl : y < lamR) (r0 : Rank n)
    (hr0 : grayWord r0 = barPowerThen hj (grayWord lamR) (grayWord y)) :
    ¬ IsRepresentativeRank r0 := by
  intro hrep
  have hpl := p_lt_last lamR nuR lbarR p hp hpu hlt hlbar hlbv
  have hR : ∀ x (hx : x < n), grayWord r0 ⟨x, hx⟩ =
      if h : x < j then grayWord lbarR ⟨x, h⟩ else grayWord y ⟨x - j, by omega⟩ := fun x hx => by
    rw [hr0, bp2_letter hj hn2 lamR lbarR, hlbar]
  have hlam_lbar : ∀ t (ht : t + 1 < j), grayWord lbarR ⟨t, by omega⟩ = grayWord lamR ⟨t,
      by omega⟩ :=
    fun t ht => by rw [lbar_letter lamR lbarR hlbar t (by omega), ite_eq_right (by omega)]
  have hlbp' : lamR.val.testBit (j - 1 - p.val) = true := by
    rw [bit_flip_first_diff lamR nuR p.val p.isLt
      (fun t ht => (nu_eq_lam_lt lamR nuR p hpu t ht).symm) hp,
      nu_bit_p lamR nuR p hp hpu hlt]; rfl
  have hyc : ∀ t (ht : t < p.val), grayWord y ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩ :=
    fun t ht => letters_of_between (L := p.val) p.isLt.le nuR y lamR
      (nu_eq_lam_lt lamR nuR p hpu) hny.le hyl.le t ht
  obtain ⟨i, hi, hpi, hz⟩ := p2Core_at lamR nuR hlam hev hnu hlt p hp hpu hnext y hny hyl
  set l := j - i with hl
  let c : Fin n := ⟨j + i, by omega⟩
  let s0 := rk (rotate c (grayWord r0))
  have hs0 : ∀ t (ht : t < n), grayWord s0 ⟨t, ht⟩ =
      grayWord r0 ⟨(t + (j + i)) % n, Nat.mod_lt _ (by omega)⟩ := fun t ht => by
    simp only [s0, grayWord_rk]; rfl
  let z := rk (fun t : Fin j => grayWord s0 ⟨t.val, by omega⟩)
  have hzt : ∀ t (ht : t < j), grayWord z ⟨t, ht⟩ = grayWord s0 ⟨t, by omega⟩ := fun t ht => by
    simp only [z, grayWord_rk]
  have hzdef : ∀ t (ht : t < j), grayWord z ⟨t, ht⟩ =
      if h : t + i < j then grayWord y ⟨t + i, h⟩ else grayWord lamR ⟨t + i - j, by omega⟩ := by
    intro t ht
    rw [hzt t ht, hs0 t (by omega)]
    by_cases h : t + i < j
    · rw [dite_eq_left h, word_congr (grayWord r0) _ (by omega : j + (t + i) < n)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hR _ (by omega), dite_eq_right (by omega)]
      exact word_congr _ _ _ (by omega)
    · rw [dite_eq_right h, word_congr (grayWord r0) _ (by omega : t + i - j < n)
        (by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
        hR _ (by omega), dite_eq_left (by omega), hlam_lbar _ (by omega)]
  have hzlam : lamR < z := hz z hzdef
  have hpre : ∀ t (ht : t < j), grayWord r0 ⟨t, by omega⟩ = grayWord lbarR ⟨t, ht⟩ :=
    fun t ht => by rw [hR t (by omega), dite_eq_left ht]
  have hrs : r0 < s0 := by
    by_cases hzb : z = lbarR
    · -- compare the second halves after the odd prefix `λ̄`
      let E := rk (fun t : Fin j => grayWord s0 ⟨j + t.val, by omega⟩)
      have hEt : ∀ t (ht : t < j), grayWord E ⟨t, ht⟩ =
          if h : t + i < j then grayWord lbarR ⟨t + i, h⟩ else grayWord y ⟨t + i - j,
              by omega⟩ := by
        intro t ht
        simp only [E, grayWord_rk]
        rw [hs0 _ (by omega), word_congr (grayWord r0) _ (by omega : t + i < n)
          (by rw [show j + t + (j + i) = t + i + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]), hR _ (by omega)]
      have hcmp := lt_iff_suffix (L := j) (ℓ := j) (by omega) r0 s0
        (fun t ht => by rw [hpre t ht, ← hzb, hzt t ht]) y E
        (fun t ht =>
            by rw [hR _ (by omega), dite_eq_right (by omega)]; exact word_congr _ _ _ (by omega))
        (fun t ht => by simp only [E, grayWord_rk])
      have hpb : preBit r0 j = true := by
        unfold preBit; rw [ite_eq_right (by omega),
          rank_bit_prefix (by omega) r0 lbarR hpre (j - 1) (by omega),
          show j - 1 - (j - 1) = 0 by omega, Nat.testBit_zero, hlbv]
        have := Nat.even_iff.mp hev; simp; omega
      rw [hpb, ite_eq_left rfl] at hcmp
      apply hcmp.mpr
      -- facts from `z = λ̄`
      have hA : ∀ t (ht : t < l), grayWord y ⟨i + t, by omega⟩ = grayWord lbarR ⟨t, by omega⟩ := by
        intro t ht
        have := hzdef t (by omega); rw [hzb, dite_eq_left (by omega)] at this
        rw [this]; exact word_congr _ _ _ (by omega)
      have hB : ∀ t (ht : t < i), grayWord lbarR ⟨l + t, by omega⟩ = grayWord lamR ⟨t,
          by omega⟩ := by
        intro t ht
        have := hzdef (l + t) (by omega); rw [hzb, dite_eq_right (by omega)] at this
        rw [this]; exact word_congr _ _ _ (by omega)
      by_cases hlp : l ≤ p.val
      · -- Lemma 8, case `l ≤ p`
        let eR := rk (fun t : Fin l => grayWord lbarR ⟨i + t.val, by omega⟩)
        let aR := rk (fun t : Fin l => grayWord lbarR ⟨t.val, by omega⟩)
        let R1 := rk (rotate ⟨i, hi⟩ (grayWord lbarR))
        have hR1 : ∀ t (ht : t < j), grayWord R1 ⟨t, ht⟩ =
            grayWord lbarR ⟨(t + i) % j, Nat.mod_lt _ hj⟩ := fun t ht => by
          simp only [R1, grayWord_rk]; rfl
        have hR1lt : R1 < lbarR := by
          have hle := hlbp.1 R1 ⟨⟨i, hi⟩, grayWord_rk _⟩
          refine lt_of_le_of_ne hle (fun h => hlbp.2 ⟨i, hi⟩ (by simp only; omega) ?_)
          have e := congrArg grayWord h; rw [grayWord_rk] at e; exact e
        have hle : eR ≤ aR := prefix_le_of_lt (L := l) (by omega) R1 lbarR eR aR
          (fun t ht => by
            rw [hR1 t (by omega)]; simp only [eR, grayWord_rk]
            exact word_congr _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega))
          (fun t ht => by simp only [aR, grayWord_rk]) hR1lt
        have hne : eR ≠ aR := by
          intro heq
          apply hlbp.2 ⟨i, hi⟩ (by simp only; omega)
          funext ⟨t, ht⟩
          change grayWord lbarR ⟨(t + i) % j, _⟩ = grayWord lbarR ⟨t, ht⟩
          by_cases h : t < l
          · have := congrArg (fun w => grayWord w ⟨t, h⟩) heq
            simp only [eR, aR, grayWord_rk] at this
            rw [← this]; exact word_congr _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          · rw [word_congr (grayWord lbarR) _ (by omega : t - l < j)
              (by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
            have := hB (t - l) (by omega)
            rw [show (⟨l + (t - l), by omega⟩ : Fin j) = ⟨t,
                ht⟩ from Fin.ext (by simp; omega)] at this
            rw [this, hlam_lbar (t - l) (by omega)]
        have hlt' : eR < aR := lt_of_le_of_ne hle hne
        exact lt_of_prefix_lt (j := l) (by omega) E y eR aR
          (fun t ht => by
            rw [hEt t (by omega), dite_eq_left (by omega)]; simp only [eR, grayWord_rk]
            exact word_congr _ _ _ (by omega))
          (fun t ht => by
            simp only [aR, grayWord_rk]
            rw [hyc t (by omega), hlam_lbar t (by omega)]) hlt'
      · push Not at hlp
        by_cases hip : p.val + 2 ≤ i
        · -- impossible: a rotation of `ν` begins with `c b`
          exfalso
          apply rot_nu_cb_false lamR nuR p hp hpu hnu hlt (rk (rotate ⟨l, by omega⟩ (grayWord nuR)))
            ⟨l, by omega⟩ (grayWord_rk _)
          intro t ht
          rw [grayWord_rk]
          change grayWord nuR ⟨(t + l) % j, _⟩ = _
          rw [word_congr (grayWord nuR) _ (by omega : l + t < j)
              (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
            ← hpu ⟨l + t, by omega⟩ (fun he =>
                by have := congrArg Fin.val he; simp only at this; omega),
            ← hlam_lbar (l + t) (by omega), hB t (by omega)]
        · -- `i = p + 1`: structure S, Lemma 6, and `E < ν < y`
          have hip' : i = p.val + 1 := by omega
          have hC0 : ∀ t (ht : t ≤ p.val), grayWord lamR ⟨j - p.val - 1 + t, by omega⟩ =
              grayWord nuR ⟨t, by omega⟩ := by
            intro t ht
            by_cases htp : t = p.val
            · subst htp
              have h1 := hB p.val (by omega)
              rw [show (⟨l + p.val, by omega⟩ : Fin j) = ⟨j - 1,
                  by omega⟩ from Fin.ext (by simp; omega),
                lbar_letter lamR lbarR hlbar (j - 1) (by omega), ite_eq_left rfl] at h1
              rw [show (⟨j - p.val - 1 + p.val, by omega⟩ : Fin j) = ⟨j - 1, by omega⟩ from
                Fin.ext (by simp; omega)]
              have h2 : grayWord nuR ⟨p.val, by omega⟩ = !grayWord lamR ⟨p.val, by omega⟩ := by
                have := hp; revert this; cases grayWord lamR p <;> cases grayWord nuR p <;> simp
              rw [h2, ← h1]; simp
            · have h1 := hB t (by omega)
              rw [← hlam_lbar (l + t) (by omega) |>.symm.trans h1 |>.symm |>.symm] at h1
              rw [show (⟨j - p.val - 1 + t, by omega⟩ : Fin j) = ⟨l + t, by omega⟩ from
                Fin.ext (by simp; omega), ← hlam_lbar (l + t) (by omega), hB t (by omega)]
              exact (nu_eq_lam_lt lamR nuR p hpu t (by omega)).symm
          have h6 := nu_prefix_eq_tail lamR nuR p hp hpu hnu hlt (by omega) hC0
          set q := j - p.val - 1 with hq
          let sb := rk (fun t : Fin q => grayWord lbarR ⟨p.val + 1 + t.val, by omega⟩)
          let sl := rk (fun t : Fin q => grayWord lamR ⟨p.val + 1 + t.val, by omega⟩)
          have hsc := lt_iff_suffix (L := p.val + 1) (ℓ := q) (by omega) lamR lbarR
            (fun t ht => (hlam_lbar t (by omega)).symm) sl sb
            (fun t ht => by simp only [sl, grayWord_rk]) (fun t ht =>
                by simp only [sb, grayWord_rk])
          have hpbl : preBit lamR (p.val + 1) = true := by
            unfold preBit; rw [ite_eq_right (by omega), show p.val + 1 - 1 = p.val by omega]
            exact hlbp'
          rw [hpbl, ite_eq_left rfl] at hsc
          have hsbl : sb < sl := hsc.mp (by change lamR.val < lbarR.val; omega)
          have hEn : E < nuR := lt_of_prefix_lt (j := q) (by omega) E nuR sb sl
            (fun t ht => by
              rw [hEt t (by omega), dite_eq_left (by omega)]; simp only [sb, grayWord_rk]
              exact word_congr _ _ _ (by omega))
            (fun t ht => by
              simp only [sl, grayWord_rk]
              rw [h6 t ht, ← hpu ⟨p.val + 1 + t, by omega⟩ (fun he => by
                have := congrArg Fin.val he; simp only at this; omega)]) hsbl
          exact lt_trans hEn hny
    · have hlbz : lbarR < z := by
        change lbarR.val < z.val
        have h1 : lamR.val < z.val := hzlam
        have : z.val ≠ lbarR.val := fun h => hzb (Fin.ext h)
        omega
      exact lt_of_prefix_lt (by omega) r0 s0 lbarR z hpre (fun t ht => (hzt t ht).symm) hlbz
  exact absurd (hrep s0 ⟨c, by simp only [s0, grayWord_rk]⟩) (not_le.mpr hrs)

include hn2 hp hpu hnu hlt hlam hev hlbar hlbv hlbp in
/-- **The step into a block for `m = 2`.** The representative just before `λ̄ λ` is `λ̄ ν`. -/
theorem boundaryIn2 (hnext : ∀ t : Rank j, nuR < t → t < lamR → ¬ IsRepresentativeRank t)
    (r s : Rank n) (hs : grayWord s = barPowerThen hj (grayWord lamR) (grayWord lamR))
    (hcons : ConsecutiveInReverseOrder r s) :
    grayWord r = barPowerThen hj (grayWord lamR) (grayWord nuR) := by
  obtain ⟨hsr, hrrep, -, hbetween⟩ := hcons
  obtain ⟨w0, hw0⟩ := (grayWord_bijective n).2 (barPowerThen hj (grayWord lamR) (grayWord nuR))
  have hBP : ∀ y : Word j, ∀ x (hx : x < j),
      barPowerThen (n := n) hj (grayWord lamR) y ⟨x, by omega⟩ = grayWord lbarR ⟨x, hx⟩ := by
    intro y x hx; rw [bp2_letter hj hn2 lamR lbarR, dite_eq_left hx, hlbar]
  have hBL : ∀ y : Word j, ∀ t (ht : t < j),
      barPowerThen (n := n) hj (grayWord lamR) y ⟨j + t, by omega⟩ = y ⟨t, ht⟩ := by
    intro y t ht
    rw [bp2_letter hj hn2 lamR lbarR, dite_eq_right (by omega)]
    exact word_congr _ _ _ (by omega)
  have hpreBit : ∀ a : Rank n, (∀ x (hx : x < j), grayWord a ⟨x, by omega⟩ = grayWord lbarR ⟨x,
      hx⟩) →
      preBit a j = true := by
    intro a ha
    unfold preBit; rw [ite_eq_right (by omega),
        rank_bit_prefix (by omega) a lbarR ha (j - 1) (by omega),
      show j - 1 - (j - 1) = 0 by omega, Nat.testBit_zero, hlbv]
    have := Nat.even_iff.mp hev; simp; omega
  have hcmp : ∀ a b : Rank n, ∀ u v : Rank j,
      (∀ x (hx : x < j), grayWord a ⟨x, by omega⟩ = grayWord lbarR ⟨x, hx⟩) →
      (∀ x (hx : x < j), grayWord b ⟨x, by omega⟩ = grayWord lbarR ⟨x, hx⟩) →
      (∀ t (ht : t < j), grayWord a ⟨j + t, by omega⟩ = grayWord u ⟨t, ht⟩) →
      (∀ t (ht : t < j), grayWord b ⟨j + t, by omega⟩ = grayWord v ⟨t, ht⟩) →
      (a < b ↔ v < u) := by
    intro a b u v ha hb hu hv
    have := lt_iff_suffix (L := j) (ℓ := j) (by omega) a b
      (fun t ht => (ha t ht).trans (hb t ht).symm) u v hu hv
    rwa [hpreBit a ha, ite_eq_left rfl] at this
  have hsP : ∀ x (hx : x < j), grayWord s ⟨x, by omega⟩ = grayWord lbarR ⟨x, hx⟩ :=
    fun x hx => by rw [hs, hBP]
  have hsL : ∀ t (ht : t < j), grayWord s ⟨j + t, by omega⟩ = grayWord lamR ⟨t, ht⟩ :=
    fun t ht => by rw [hs, hBL]
  have hwP : ∀ x (hx : x < j), grayWord w0 ⟨x, by omega⟩ = grayWord lbarR ⟨x, hx⟩ :=
    fun x hx => by rw [hw0, hBP]
  have hwL : ∀ t (ht : t < j), grayWord w0 ⟨j + t, by omega⟩ = grayWord nuR ⟨t, ht⟩ :=
    fun t ht => by rw [hw0, hBL]
  have hsw : s < w0 := (hcmp s w0 lamR nuR hsP hwP hsL hwL).mpr hlt
  have hw0rep : IsRepresentativeRank w0 := by
    intro s' ⟨c, hc⟩
    by_cases hc0 : c.val = 0
    · have : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [this, rotate_zero] at hc
      exact le_of_eq (grayWord_injective n hc)
    · exact (bp2_rot_lt hj hn2 lamR nuR lbarR p hp hpu hnu hlt hlam hlbar hlbv hlbp
        w0 hw0 s' c hc hc0).le
  have hgap : ∀ t : Rank n, s < t → t < w0 → ¬ IsRepresentativeRank t := by
    intro t h1 h2
    have hmono : ∀ a b : Rank n, a ≤ b → a.val >>> (n - j) ≤ b.val >>> (n - j) := by
      intro a b hab
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right hab
    have htop0 := shiftRight_eq_of_letters (L := j) (by omega) s w0
      (fun x hx => (hsP x hx).trans (hwP x hx).symm)
    have htop : t.val >>> (n - j) = w0.val >>> (n - j) := by
      have := hmono s t h1.le; have := hmono t w0 h2.le; omega
    have htP : ∀ x (hx : x < j), grayWord t ⟨x, by omega⟩ = grayWord lbarR ⟨x, hx⟩ :=
      fun x hx => (letters_of_shiftRight_eq (by omega) t w0 htop x hx).trans (hwP x hx)
    obtain ⟨y, hy⟩ := (grayWord_bijective j).2 (fun q : Fin j => grayWord t ⟨j + q.val, by omega⟩)
    have htL : ∀ q (hq : q < j), grayWord t ⟨j + q, by omega⟩ = grayWord y ⟨q, hq⟩ :=
      fun q hq => by rw [hy]
    have hyl : y < lamR := (hcmp s t lamR y hsP htP hsL htL).mp h1
    have hny : nuR < y := (hcmp t w0 y nuR htP hwP htL hwL).mp h2
    apply bp2_not_rep hj hn2 lamR nuR lbarR p hp hpu hnu hlt hlam hev hlbar hlbv hlbp
      hnext y hny hyl t
    funext ⟨qv, hqv⟩
    by_cases hq : qv < j
    · rw [htP qv hq, hBP (grayWord y) qv hq]
    · obtain ⟨t', rfl⟩ : ∃ t', qv = j + t' := ⟨qv - j, by omega⟩
      rw [htL t' (by omega), hBL]
  rcases lt_trichotomy r w0 with h | h | h
  · exact absurd hrrep (hgap r hsr h)
  · rw [h, hw0]
  · exact absurd hw0rep (hbetween w0 hsw h)

end Into2

/-- **The step into a block for every `m ≥ 2`** (paper Theorem 10.1), with the one-letter step
`λ → ν` as a hypothesis and `λ̄` prime. -/
theorem boundaryIn {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (hjn : j < n)
    (lamR nuR lbarR : Rank j) (hlam : IsPrime lamR) (hev : Even lamR.val)
    (hlbar : grayWord lbarR = bar (grayWord lamR)) (hlbv : lbarR.val = lamR.val + 1)
    (hlbp : IsPrime lbarR) (hnu : IsRepresentativeRank nuR) (hlt : nuR < lamR)
    (hdiff : DifferInOneBit (grayWord lamR) (grayWord nuR))
    (hnext : ∀ t : Rank j, nuR < t → t < lamR → ¬ IsRepresentativeRank t)
    (r s : Rank n) (hs : grayWord s = barPowerThen hj (grayWord lamR) (grayWord lamR))
    (hcons : ConsecutiveInReverseOrder r s) :
    grayWord r = barPowerThen hj (grayWord lamR) (grayWord nuR) := by
  obtain ⟨p, hp, hpu⟩ := hdiff
  have h2 := two_mul_le_of_dvd hj hjd hjn
  by_cases h3 : 3 * j ≤ n
  · exact boundaryIn3 hj hjd h3 lamR nuR lbarR p hp hpu hnu hlt hlam hev hlbar hlbv hlbp hnext r s
      hs hcons
  · have hn2 : n = 2 * j := by
      obtain ⟨m, hm⟩ := hjd
      have : m < 3 := by
        by_contra hc
        have := Nat.mul_le_mul_left j (show 3 ≤ m by omega)
        omega
      have : 2 ≤ m := by
        by_contra hc
        have := Nat.mul_le_mul_left j (show m ≤ 1 by omega)
        omega
      have : m = 2 := by omega
      subst this; omega
    exact boundaryIn2 hj hn2 lamR nuR lbarR p hp hpu hnu hlt hlam hev hlbar hlbv hlbp hnext r s hs
        hcons

/-- **The step into a block** (fourth case of paper Section 11) is a one-bit step, given
Conjecture 3.12 at length `j` (all `m ≥ 2`). -/
theorem step_into_block {n b j : ℕ} (hj : 0 < j)
    (hjd : j ∣ n) (hjn : j < n) (hm : IsMaxWin n b j) (hb : b < 2 ^ j)
    (h12 : ¬ (b = 1 ∧ j = 2)) (ν : Rank j)
    (hν : IsRepresentativeRank ν) (hνlt : ν.val < 2 ^ j - 1 - b)
    (hνnext : ∀ t : Rank j, ν < t → t.val < 2 ^ j - 1 - b → ¬ IsRepresentativeRank t)
    (hlamrep : IsRepresentativeRank (⟨2 ^ j - 1 - b, by omega⟩ : Rank j))
    (hlamnex : ¬ ∃ (d k : ℕ) (π : Rank d), 2 ≤ k ∧ IsPrime π ∧ OddWeight (grayWord π) ∧
        IsPowerOf (grayWord (⟨2 ^ j - 1 - b, by omega⟩ : Rank j)) (grayWord π) k)
    (hIH : Conjecture312 j) (r s : Rank n)
    (hs : grayWord s = barPowerThen hj (grayWord (⟨2 ^ j - 1 - b, by omega⟩ : Rank j))
        (grayWord (⟨2 ^ j - 1 - b, by omega⟩ : Rank j)))
    (hcons : ConsecutiveInReverseOrder r s) :
    DifferInOneBit (grayWord r) (grayWord s) := by
  obtain ⟨hj1, hev, hprime, hprime'⟩ := maxWin_blocks_prime hm h12
  have hstep := hIH _ ν hlamrep hν (by change ν.val < 2 ^ j - 1 - b; exact hνlt)
    (fun t h1 h2 => hνnext t h1 h2) hlamnex
  set ρ : Rank j := ⟨2 ^ j - 1 - b, by omega⟩ with hρ
  have hr := boundaryIn hj hjd hjn ρ ν ⟨ρ.val ^^^ 1, xor01_lt hj1 ρ true⟩ hprime hev
    (bar_grayWord hj1 ρ).symm (by change ρ.val ^^^ 1 = ρ.val + 1; exact Nat.xor_one_of_even hev)
    hprime' hν (by change ν.val < 2 ^ j - 1 - b; exact hνlt) hstep
    (fun t h1 h2 => hνnext t h1 h2) r s hs hcons
  rw [hr, hs]
  exact differInOneBit_barPower hj hjd hjn _ _ hstep

end GrayNecklaces
