module

public import GrayNecklaces.Words.Order

/-!
# The bar lemma

Paper Lemma 2.3: if `λ` is a prime representative of even weight (even rank `ρ`), then `λ̄` (rank `ρ
+ 1`, the last letter flipped) is a prime representative.
-/

@[expose] public section

namespace GrayNecklaces

/-- The word of rank `ρ + 1`, for `ρ` even, is the word of rank `ρ` with its last letter
flipped. -/
lemma grayWord_succ_even {k : ℕ} (ρ ρ' : Rank k) (hev : Even ρ.val) (hs : ρ'.val = ρ.val + 1)
    (i : Fin k) : grayWord ρ' i = if i.val + 1 = k then !grayWord ρ i else grayWord ρ i := by
  have h1 : ρ'.val = ρ.val ^^^ 1 := by rw [hs, Nat.xor_one_of_even hev]
  rw [grayWord_apply, grayWord_apply, testBit_gcode, testBit_gcode, h1, Nat.testBit_xor,
    Nat.testBit_xor]
  have hz : ∀ t, 0 < t → (1 : ℕ).testBit t = false := fun t ht =>
    Nat.testBit_lt_two_pow (by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht)
  split_ifs with h
  · rw [show k - 1 - i.val = 0 by omega, Nat.testBit_one_zero, hz 1 (by norm_num)]
    cases ρ.val.testBit 0 <;> cases ρ.val.testBit (0 + 1) <;> rfl
  · rw [hz _ (by omega), hz _ (by omega)]
    cases ρ.val.testBit (k - 1 - i.val) <;> cases ρ.val.testBit (k - 1 - i.val + 1) <;> rfl

/-- If two words agree before position `p`, their rank bit at `p` xor their letter at `p`
agree (both are the parity of the common prefix). -/
lemma bit_xor_letter {n : ℕ} (a b : Rank n) (p : ℕ) (hp : p < n)
    (hpre : ∀ t (ht : t < p), grayWord a ⟨t, by omega⟩ = grayWord b ⟨t, by omega⟩) :
    (a.val.testBit (n - 1 - p) ^^ grayWord a ⟨p, hp⟩) =
      (b.val.testBit (n - 1 - p) ^^ grayWord b ⟨p, hp⟩) := by
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · have ha := rank_bit_top a hp; have hb := rank_bit_top b hp
    simp only [Nat.sub_zero] at ha hb ⊢
    rw [ha, hb]; cases grayWord a ⟨0, hp⟩ <;> cases grayWord b ⟨0, hp⟩ <;> rfl
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [rank_bit_succ a q hp, rank_bit_succ b q hp,
      rank_bits_agree a b q (by omega) (fun t ht => hpre t (by omega)) q le_rfl]
    cases grayWord a ⟨q + 1, hp⟩ <;> cases grayWord b ⟨q + 1, hp⟩ <;>
      cases b.val.testBit (n - 1 - q) <;> rfl

section Bar

variable {k : ℕ} (ρ ρ' : Rank k) (hρ : IsPrime ρ) (hev : Even ρ.val) (hs : ρ'.val = ρ.val + 1)
include hρ hev hs

/-- The main step: every nontrivial rotation of `λ̄` is strictly below `λ̄`. -/
lemma bar_rot_lt (s : ℕ) (hs0 : 0 < s) (hsk : s < k) :
    rk (rotate ⟨s, hsk⟩ (grayWord ρ')) < ρ' := by
  have hL' : ∀ (i : ℕ) (hi : i < k), i + 1 < k → grayWord ρ' ⟨i, hi⟩ = grayWord ρ ⟨i, hi⟩ :=
    fun i hi h => by rw [grayWord_succ_even ρ ρ' hev hs ⟨i, hi⟩, ite_eq_right (by simp only; omega)]
  have hLlast : grayWord ρ' ⟨k - 1, by omega⟩ = !grayWord ρ ⟨k - 1, by omega⟩ := by
    rw [grayWord_succ_even ρ ρ' hev hs ⟨k - 1, by omega⟩, ite_eq_left (by simp only; omega)]
  set A := rk (rotate ⟨s, hsk⟩ (grayWord ρ)) with hAdef
  set A' := rk (rotate ⟨s, hsk⟩ (grayWord ρ')) with hA'def
  have hAlo : ∀ i (hi : i + s < k), grayWord A ⟨i, by omega⟩ = grayWord ρ ⟨i + s, hi⟩ :=
    fun i hi => by rw [hAdef, grayWord_rk]; exact word_congr _ _ _ (Nat.mod_eq_of_lt hi)
  have hA'lo : ∀ i (hi : i + s < k), grayWord A' ⟨i, by omega⟩ = grayWord ρ' ⟨i + s, hi⟩ :=
    fun i hi => by rw [hA'def, grayWord_rk]; exact word_congr _ _ _ (Nat.mod_eq_of_lt hi)
  have hA'hi : ∀ i (hi : i < k) (h : k ≤ i + s), grayWord A' ⟨i, hi⟩ =
      grayWord ρ' ⟨i + s - k, by omega⟩ :=
    fun i hi h => by
      rw [hA'def, grayWord_rk]
      exact word_congr _ _ _
        (by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] : (i + s) % k = i + s - k)
  have hρodd : ρ'.val.testBit 0 = true := by
    rw [hs]; obtain ⟨c, hc⟩ := hev; rw [hc]; simp [Nat.testBit_zero]; omega
  -- `A < ρ`, since `ρ` is prime
  have hAρ : A < ρ := by
    have hle : A ≤ ρ := hρ.1 A ⟨⟨s, hsk⟩, by rw [hAdef, grayWord_rk]⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; apply hρ.2 ⟨s, hsk⟩ (by simp only; omega)
      rw [← grayWord_rk (rotate ⟨s, hsk⟩ (grayWord ρ)), ← hAdef, h]
  have hne : grayWord A ≠ grayWord ρ := fun h => absurd (grayWord_injective k h) (ne_of_lt hAρ)
  obtain ⟨t, ht, hpre, hnet⟩ := exists_first_diff _ _ hne
  have hAbit : A.val.testBit (k - 1 - t) = false :=
    (lt_iff_bit_of_first_diff A ρ t ht hpre hnet).mp hAρ
  set e := k - 1 - s with he
  rcases lt_trichotomy t e with hte | hte | hte
  · -- the first difference comes before the moved letter
    have hagree : ∀ i (hi : i ≤ t), grayWord A' ⟨i, by omega⟩ = grayWord A ⟨i, by omega⟩ := by
      intro i hi
      rw [hA'lo i (by omega), hAlo i (by omega), hL' _ _ (by omega)]
    have hpre' : ∀ i (hi : i < t), grayWord A' ⟨i, by omega⟩ = grayWord ρ' ⟨i, by omega⟩ := by
      intro i hi
      rw [hagree i hi.le, hpre i hi, hL' _ _ (by omega)]
    have hne' : grayWord A' ⟨t, ht⟩ ≠ grayWord ρ' ⟨t, ht⟩ := by
      rw [hagree t le_rfl, hL' t ht (by omega)]; exact hnet
    apply (lt_iff_bit_of_first_diff A' ρ' t ht hpre' hne').mpr
    rw [rank_bits_agree A' A t ht hagree t le_rfl]; exact hAbit
  · -- the first difference is exactly at the moved letter: `β = λ[:k-s]` is odd
    have hpreE : ∀ i (hi : i < e), grayWord A ⟨i, by omega⟩ = grayWord ρ ⟨i, by omega⟩ :=
      fun i hi => hpre i (by omega)
    have hAeE : grayWord A ⟨e, by omega⟩ = grayWord ρ ⟨k - 1, by omega⟩ := by
      rw [hAlo e (by omega)]; exact word_congr _ _ _ (by omega)
    have hneE : grayWord A ⟨e, by omega⟩ ≠ grayWord ρ ⟨e, by omega⟩ := by
      have := hnet; revert this; subst hte; intro h; exact h
    have hρbit : ρ.val.testBit (k - 1 - e) = true := by
      have h1 := bit_xor_letter A ρ e (by omega) hpreE
      have hAb : A.val.testBit (k - 1 - e) = false := by rw [← hte]; exact hAbit
      rw [hAb] at h1
      revert h1 hneE
      cases grayWord A ⟨e, by omega⟩ <;> cases grayWord ρ ⟨e, by omega⟩ <;>
        cases ρ.val.testBit (k - 1 - e) <;> simp
    -- `A'` and `ρ'` agree on the first `k - s` letters
    have hagr : ∀ i (hi : i ≤ e), grayWord A' ⟨i, by omega⟩ = grayWord ρ' ⟨i, by omega⟩ := by
      intro i hi
      rcases Nat.lt_or_ge i e with h | h
      · rw [hA'lo i (by omega), hL' (i + s) (by omega) (by omega), ← hAlo i (by omega), hpreE i h,
          hL' i (by omega) (by omega)]
      · have hi' : i = e := by omega
        subst hi'
        have e1 : grayWord ρ' ⟨e + s, by omega⟩ = grayWord ρ' ⟨k - 1, by omega⟩ :=
          word_congr _ _ _ (by omega)
        rw [hA'lo e (by omega), e1, hLlast, hL' e (by omega) (by omega)]
        revert hneE; rw [hAeE]
        cases grayWord ρ ⟨k - 1, by omega⟩ <;> cases grayWord ρ ⟨e, by omega⟩ <;> simp
    have hρ'bit : ρ'.val.testBit (k - 1 - e) = true := by
      rw [← rank_bits_agree ρ ρ' e (by omega)
        (fun i hi => (hL' i (by omega) (by omega)).symm) e le_rfl]
      exact hρbit
    have hA'bit : A'.val.testBit (k - 1 - e) = true := by
      rw [rank_bits_agree A' ρ' e (by omega) hagr e le_rfl]; exact hρ'bit
    -- compare the suffixes of length `s`
    set u := rk (fun i : Fin s => grayWord ρ ⟨i.val, by omega⟩) with hudef
    set v := rk (fun i : Fin s => grayWord ρ' ⟨k - s + i.val, by omega⟩) with hvdef
    have hu : ∀ i (hi : i < s), grayWord A' ⟨k - s + i, by omega⟩ = grayWord u ⟨i, hi⟩ := by
      intro i hi
      rw [hA'hi (k - s + i) (by omega) (by omega), hudef, grayWord_rk]
      simp only
      rw [← hL' i (by omega) (by omega)]
      exact word_congr _ _ _ (by omega)
    have hv : ∀ i (hi : i < s), grayWord ρ' ⟨k - s + i, by omega⟩ = grayWord v ⟨i, hi⟩ := by
      intro i hi; rw [hvdef, grayWord_rk]
    have hsuf := lt_iff_suffix (show k - s + s = k by omega) A' ρ'
      (fun i hi => hagr i (by omega)) u v hu hv
    have hpb : preBit A' (k - s) = true := by
      unfold preBit; rw [ite_eq_right (by omega), show k - 1 - (k - s - 1) = k - 1 - e by omega]
      exact hA'bit
    rw [hsuf, hpb, ite_eq_left rfl]
    have huρ : ∀ i (hi : i < s), grayWord ρ ⟨i, by omega⟩ = grayWord u ⟨i, hi⟩ := by
      intro i hi; rw [hudef, grayWord_rk]
    by_cases hbd : ∀ i (hi : i < s), grayWord ρ ⟨k - s + i, by omega⟩ = grayWord ρ ⟨i, by omega⟩
    · -- `γ = λ[:s]` is an odd border
      have hodd := border_odd ρ hρ s hs0 hsk (fun i hi => (hbd i hi).symm)
      have hub : u.val.testBit (s - 1 - (s - 1)) = true := by
        rw [← rank_bit_prefix (by omega) ρ u huρ (s - 1) (by omega)]; exact hodd
      have hvpre : ∀ i (hi : i < s - 1), grayWord v ⟨i, by omega⟩ = grayWord u ⟨i, by omega⟩ := by
        intro i hi
        rw [← hv i (by omega), ← huρ i (by omega), hL' _ _ (by omega), hbd i (by omega)]
      have hvlast : grayWord v ⟨s - 1, by omega⟩ = !grayWord u ⟨s - 1, by omega⟩ := by
        rw [← hv _ (by omega), ← huρ _ (by omega), ← hbd _ (by omega)]
        have e1 : grayWord ρ' ⟨k - s + (s - 1), by omega⟩ = grayWord ρ' ⟨k - 1, by omega⟩ :=
          word_congr _ _ _ (by omega)
        have e2 : grayWord ρ ⟨k - s + (s - 1), by omega⟩ = grayWord ρ ⟨k - 1, by omega⟩ :=
          word_congr _ _ _ (by omega)
        rw [e1, e2, hLlast]
      have hvne : grayWord v ⟨s - 1, by omega⟩ ≠ grayWord u ⟨s - 1, by omega⟩ := by
        rw [hvlast]; cases grayWord u ⟨s - 1, by omega⟩ <;> simp
      apply (lt_iff_bit_of_first_diff v u (s - 1) (by omega) hvpre hvne).mpr
      have h1 := bit_xor_letter v u (s - 1) (by omega) hvpre
      rw [hvlast, hub] at h1
      revert h1; cases grayWord u ⟨s - 1, by omega⟩ <;> cases v.val.testBit (s - 1 - (s - 1)) <;>
        simp
    · -- compare `λ[k-s:]` with `λ[:s]` through the rotation of `λ` by `k - s`
      set w := rk (fun i : Fin s => grayWord ρ ⟨k - s + i.val, by omega⟩) with hwdef
      have hwρ : ∀ i (hi : i < s), grayWord w ⟨i, hi⟩ = grayWord ρ ⟨k - s + i, by omega⟩ := by
        intro i hi; rw [hwdef, grayWord_rk]
      set B := rk (rotate ⟨k - s, by omega⟩ (grayWord ρ)) with hBdef
      have hBρ : B < ρ := by
        have hle : B ≤ ρ := hρ.1 B ⟨⟨k - s, by omega⟩, by rw [hBdef, grayWord_rk]⟩
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso; apply hρ.2 ⟨k - s, by omega⟩ (by simp only; omega)
          rw [← grayWord_rk (rotate ⟨k - s, by omega⟩ (grayWord ρ)), ← hBdef, h]
      have hBw : ∀ i (hi : i < s), grayWord B ⟨i, by omega⟩ = grayWord w ⟨i, hi⟩ := by
        intro i hi
        rw [hwρ, hBdef, grayWord_rk]
        exact word_congr _ _ _
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega : (i + (k - s)) % k = k - s + i)
      have hwu : w ≤ u := prefix_le_of_lt (by omega) B ρ w u hBw huρ hBρ
      have hwne : grayWord w ≠ grayWord u := by
        intro h; apply hbd; intro i hi
        rw [← hwρ i hi, huρ i hi, h]
      obtain ⟨p, hp, hppre, hpne⟩ := exists_first_diff _ _ hwne
      have hwlt : w < u := lt_of_le_of_ne hwu (fun h => hwne (by rw [h]))
      have hwbit : w.val.testBit (s - 1 - p) = false :=
        (lt_iff_bit_of_first_diff w u p hp hppre hpne).mp hwlt
      have hvw : ∀ i (hi : i < s), i + 1 < s → grayWord v ⟨i, hi⟩ = grayWord w ⟨i, hi⟩ := by
        intro i hi h
        rw [← hv i hi, hwρ i hi, hL' _ _ (by omega)]
      by_cases hps : p + 1 < s
      · have hag : ∀ i (hi : i ≤ p), grayWord v ⟨i, by omega⟩ = grayWord w ⟨i, by omega⟩ :=
          fun i hi => hvw i (by omega) (by omega)
        have hvpre : ∀ i (hi : i < p), grayWord v ⟨i, by omega⟩ = grayWord u ⟨i, by omega⟩ :=
          fun i hi => by rw [hag i hi.le, hppre i hi]
        have hvne : grayWord v ⟨p, hp⟩ ≠ grayWord u ⟨p, hp⟩ := by rw [hag p le_rfl]; exact hpne
        apply (lt_iff_bit_of_first_diff v u p hp hvpre hvne).mpr
        rw [rank_bits_agree v w p hp hag p le_rfl]; exact hwbit
      · -- then `v = u`, and `λ̄` would have even weight
        exfalso
        have hp1 : p = s - 1 := by omega
        subst hp1
        have hub : u.val.testBit (s - 1 - (s - 1)) = true := by
          have h1 := bit_xor_letter w u (s - 1) hp hppre
          rw [hwbit] at h1
          revert h1 hpne
          cases grayWord w ⟨s - 1, hp⟩ <;> cases grayWord u ⟨s - 1, hp⟩ <;>
            cases u.val.testBit (s - 1 - (s - 1)) <;> simp
        have hvu : v = u := by
          apply grayWord_injective
          funext ⟨i, hi⟩
          rcases Nat.lt_or_ge (i + 1) s with h | h
          · rw [hvw i hi h, hppre i (by omega)]
          · have hi' : i = s - 1 := by omega
            subst hi'
            have hv1 := hv (s - 1) hi
            have hw1 := hwρ (s - 1) hi
            have e1 : grayWord ρ' ⟨k - s + (s - 1), by omega⟩ = grayWord ρ' ⟨k - 1, by omega⟩ :=
              word_congr _ _ _ (by omega)
            have e2 : grayWord ρ ⟨k - s + (s - 1), by omega⟩ = grayWord ρ ⟨k - 1, by omega⟩ :=
              word_congr _ _ _ (by omega)
            have hpne' : grayWord w ⟨s - 1, hi⟩ ≠ grayWord u ⟨s - 1, hi⟩ := hpne
            rw [← hv1, e1, hLlast, ← e2, ← hw1]
            revert hpne'
            cases grayWord w ⟨s - 1, hi⟩ <;> cases grayWord u ⟨s - 1, hi⟩ <;> simp
        have hsh := rank_bit_shift (k - s) (show k - s + s ≤ k by omega) ρ' v hv (s - 1) (by omega)
        rw [show k - 1 - (k - s + (s - 1)) = 0 by omega, hρodd, hvu, hub, ite_eq_right (by omega),
          show k - 1 - (k - s - 1) = k - 1 - e by omega, hρ'bit] at hsh
        simp at hsh
  · -- `λ[s:]` is a border
    have hbord : ∀ i (hi : i < k - s), grayWord ρ ⟨i, by omega⟩ =
        grayWord ρ ⟨k - (k - s) + i, by omega⟩ := by
      intro i hi
      rw [← hpre i (by omega), hAlo i (by omega)]; exact word_congr _ _ _ (by omega)
    have hodd := border_odd ρ hρ (k - s) (by omega) (by omega) hbord
    rw [show k - 1 - (k - s - 1) = k - 1 - e by omega] at hodd
    have hpre' : ∀ i (hi : i < e), grayWord A' ⟨i, by omega⟩ = grayWord ρ' ⟨i, by omega⟩ := by
      intro i hi
      rw [hA'lo i (by omega), hL' _ _ (by omega), hL' _ _ (by omega), hbord i (by omega)]
      exact word_congr _ _ _ (by omega)
    have hAe : grayWord A' ⟨e, by omega⟩ = !grayWord ρ ⟨k - 1, by omega⟩ := by
      rw [hA'lo e (by omega), ← hLlast]; exact word_congr _ _ _ (by omega)
    have hρe : grayWord ρ' ⟨e, by omega⟩ = grayWord ρ ⟨k - 1, by omega⟩ := by
      rw [hL' _ _ (by omega), hbord e (by omega)]
      exact word_congr _ _ _ (by omega)
    have hne' : grayWord A' ⟨e, by omega⟩ ≠ grayWord ρ' ⟨e, by omega⟩ := by
      rw [hAe, hρe]; cases grayWord ρ ⟨k - 1, by omega⟩ <;> simp
    apply (lt_iff_bit_of_first_diff A' ρ' e (by omega) hpre' hne').mpr
    have h1 := bit_xor_letter A' ρ' e (by omega) hpre'
    have h2 := bit_xor_letter ρ' ρ e (by omega) (fun i hi => hL' i (by omega) (by omega))
    rw [hρe, hAe] at h1
    rw [hρe, hodd, hbord e (by omega)] at h2
    have e3 : grayWord ρ ⟨k - (k - s) + e, by omega⟩ = grayWord ρ ⟨k - 1, by omega⟩ :=
      word_congr _ _ _ (by omega)
    rw [e3] at h2
    revert h1 h2
    cases grayWord ρ ⟨k - 1, by omega⟩ <;> cases A'.val.testBit (k - 1 - e) <;>
      cases ρ'.val.testBit (k - 1 - e) <;> simp

/-- **Bar lemma** (paper Lemma 2.3). -/
theorem bar_prime : IsPrime ρ' := by
  refine ⟨fun r ⟨c, hc⟩ => ?_, fun c hc h => ?_⟩
  · rcases Nat.eq_zero_or_pos c.val with h0 | hpos
    · have : grayWord r = grayWord ρ' := by
        rw [hc]; funext i; simp only [rotate, h0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      exact (grayWord_injective k this).le
    · have := bar_rot_lt ρ ρ' hρ hev hs c.val hpos c.isLt
      have hr : r = rk (rotate ⟨c.val, c.isLt⟩ (grayWord ρ')) := by
        apply grayWord_injective; rw [grayWord_rk, hc]
      rw [hr]; exact this.le
  · have := bar_rot_lt ρ ρ' hρ hev hs c.val (Nat.pos_of_ne_zero hc) c.isLt
    rw [show (⟨c.val, c.isLt⟩ : Fin k) = c from rfl, h, rk_grayWord] at this
    exact lt_irrefl _ this

end Bar

end GrayNecklaces
