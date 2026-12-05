module

public import GrayNecklaces.Reflection.Theorem

/-!
# Height-1 representatives and their adjacency

Paper Section 5 and Theorem 9.1. `IsH1Rep` keeps the representatives whose leader survives the
window sieve, together with the constant words. `h1Adjacent` proves that consecutive height-1
representatives differ in one bit, apart from `1^p → 0^p`, at every odd `p ≥ 3`;
`h1Adjacent_nonconst` covers the nonconstant ones at every length `n ≥ 3`.
-/

@[expose] public section

namespace GrayNecklaces

/-- Height-1 representatives: `0`, even ranks whose leader `2^p - 1 - r` survives, and odd ranks
that are the constant word `1^p` or whose leader `2^p - r` survives. -/
def IsH1Rep {p : ℕ} (x : Rank p) : Prop :=
  x.val = 0 ∨ (Even x.val ∧ 2 ≤ x.val ∧ Surv p (2 ^ p - 1 - x.val)) ∨
    (Odd x.val ∧ (3 * (2 ^ p - x.val) = 2 ^ p + 1 ∨ Surv p (2 ^ p - x.val)))

/-- Consecutive height-1 representatives in decreasing rank. -/
def H1Consecutive {p : ℕ} (r s : Rank p) : Prop :=
  s < r ∧ IsH1Rep r ∧ IsH1Rep s ∧ ∀ t : Rank p, s < t → t < r → ¬ IsH1Rep t

lemma surv_le {p σ : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) (h : Surv p σ) : 6 * σ ≤ 2 ^ p - 2 := by
  obtain ⟨hτodd, hτ3, hnd⟩ := h
  have hmod := two_pow_odd_mod_three hodd
  by_contra hh
  push Not at hh
  have h6 : 2 ^ p < 6 * σ := by
    have : 6 * σ ≠ 2 ^ p - 1 := by obtain ⟨t, ht⟩ := hτodd; omega
    have : 6 * σ ≠ 2 ^ p := by omega
    omega
  have hdel : Del p 1 2 σ := by
    refine ⟨hτodd, ?_, ?_⟩
    · unfold wT wR; norm_num
      have : ((2 ^ p : ℕ) : ℝ) < 6 * σ := by exact_mod_cast h6
      push_cast at this; linarith
    · unfold wR; norm_num
      have : ((3 * σ : ℕ) : ℝ) < ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast hτ3
      push_cast at this; linarith
  exact hnd (del_maximal (window_one_two hp3) hdel)

/-- The largest leader `(2^p - 2)/6` survives every window. -/
lemma surv_sigmaMax {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) : Surv p ((2 ^ p - 2) / 6) := by
  have hmod := two_pow_odd_mod_three hodd
  have hM : Odd (2 ^ p - 1) := by
    have : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
    have : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
    exact ⟨2 ^ (p - 1) - 1, by omega⟩
  have hN8 : 8 ≤ 2 ^ p := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp3
  refine ⟨((sigmaMax_leader hodd hp3).bounds hM).1, by omega, ?_⟩
  rintro ⟨b, j, ⟨⟨hj2, hjp, hbo, hb3⟩, _⟩, ⟨_, hlo, hhi⟩⟩
  set s := (2 ^ p - 2) / 6 with hs
  have hpev : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
  have h6s : 6 * s = 2 ^ p - 2 := by omega
  have hjB : 2 ^ (j + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB2 : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
  have hB4 : 4 ≤ 2 ^ j := four_le_two_pow hj2
  have hj3 : 2 ^ j % 3 ≠ 0 := by
    intro h
    have : 3 ∣ 2 ^ j := Nat.dvd_of_mod_eq_zero h
    exact three_not_dvd_two_pow j this
  have hb1 : 1 ≤ b := hbo.pos
  set B : ℝ := 2 ^ j with hBdef
  set N : ℝ := 2 ^ p with hNdef
  have hBr : (4 : ℝ) ≤ B := by simp only [B]; exact_mod_cast hB4
  have hNB : 2 * B ≤ N := by
    have : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast hjB
    push_cast at this; rw [pow_succ] at this; simp only [B, N]; linarith
  have hsr : 6 * (s : ℝ) = N - 2 := by
    have : ((6 * s : ℕ) : ℝ) = ((2 ^ p - 2 : ℕ) : ℝ) := by rw [h6s]
    push_cast [show 2 ≤ 2 ^ p by omega] at this; simp only [N]; linarith
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hBm : (0 : ℝ) < B - 1 := by linarith
  unfold wR at hhi
  unfold wT wR at hlo
  rcases Nat.lt_or_gt_of_ne (show 6 * b ≠ 2 ^ j by omega) with h | h
  · -- the window lies below `s`
    have h' : 6 * b + 2 ≤ 2 ^ j := by omega
    have h'' : 6 * (b : ℝ) + 2 ≤ B := by
      have : ((6 * b + 2 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast h'
      push_cast at this; simp only [B]; linarith
    rw [mul_div_assoc', lt_div_iff₀ hBm] at hhi
    nlinarith
  · -- the window lies above `s`
    have h' : 2 ^ j + 2 ≤ 6 * b := by omega
    have h'' : B + 2 ≤ 6 * (b : ℝ) := by
      have : ((2 ^ j + 2 : ℕ) : ℝ) ≤ ((6 * b : ℕ) : ℝ) := by exact_mod_cast h'
      push_cast at this; simp only [B]; linarith
    have hBpos : (0 : ℝ) < B := by linarith
    have e : N * (b / (B - 1) * (1 - 2 / B)) = N * b * (B - 2) / (B * (B - 1)) := by
      field_simp
    rw [e, div_lt_iff₀ (by positivity)] at hlo
    have hN0 : (0 : ℝ) ≤ N := by linarith
    have k1 : N * (B - 2) * (B + 2) ≤ N * (B - 2) * (6 * b) :=
      mul_le_mul_of_nonneg_left h'' (mul_nonneg hN0 (by linarith))
    have k3 : 6 * ((s : ℝ) * (B * (B - 1))) = (N - 2) * (B * (B - 1)) := by rw [← hsr]; ring
    nlinarith [mul_nonneg hN0 (show (0 : ℝ) ≤ B - 4 by linarith), mul_pos hBpos hBm]

/-- Survivors are leaders modulo both `2^p - 1` and `2^p + 1`, at every length. -/
lemma surv_leader {p s M : ℕ} (hp : 2 ≤ p) (h : Surv p s)
    (hM : M = 2 ^ p - 1 ∨ M = 2 ^ p + 1) : IsLeader M s := by
  by_contra hnl
  obtain ⟨b, j, hw, he⟩ := enlDel_of_not_leader hp h.1 h.2.1 hM hnl
  obtain ⟨b', j', hm, hle⟩ := exists_maxWin hw
  exact h.2.2 ⟨b', j', hm, del_of_enlDel_good (hm.goodWin) (he.mono hle)⟩

/-- Height-1 representatives are representatives (greatest rank in their rotation class). -/
lemma IsH1Rep.isRep {p : ℕ} (hp3 : 3 ≤ p) {x : Rank p} (h : IsH1Rep x) :
    IsRepresentativeRank x := by
  have hp1 : 1 ≤ p := by omega
  rcases h with h0 | ⟨hev, h2, hS⟩ | ⟨hod, h3 | hS⟩
  · exact (isRep_iff hp1 x).mpr (Or.inl h0)
  · exact (isRep_iff hp1 x).mpr (Or.inr (Or.inl ⟨hev, h2, surv_leader (by omega) hS (Or.inl rfl)⟩))
  · have hx := x.isLt
    have hfix : rot1 p x.val = x.val := by
      unfold rot1
      have : min x.val (2 ^ p - 1 - x.val) = 2 ^ p - 1 - x.val := min_eq_right (by omega)
      rw [this]; omega
    rw [isRepresentativeRank_iff hp1]
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have : (rot1 p)^[k] x.val = x.val := by
        clear ih; induction k with
        | zero => simp
        | succ k ih2 => rw [Function.iterate_succ_apply', ih2, hfix]
      rw [this, hfix]
  · exact (isRep_iff hp1 x).mpr (Or.inr (Or.inr ⟨hod, surv_leader (by omega) hS (Or.inr rfl)⟩))

/-- **Height-1 adjacency (Degni–Drisko Conjecture 7.6, in our coordinates) at every odd length.**
Consecutive height-1 representatives differ in one bit, except for `1^p → 0^p`. -/
theorem h1Adjacent {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p)
    (r s : Rank p) (hcons : H1Consecutive r s) :
    IsTerminalPair (grayWord r) (grayWord s) ∨ DifferInOneBit (grayWord r) (grayWord s) := by
  obtain ⟨hlt, hrepr, hreps, hnone⟩ := hcons
  have hp1 : 1 ≤ p := by omega
  have hmod := two_pow_odd_mod_three hodd
  have hN8 : 8 ≤ 2 ^ p := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp3
  have hmaxL := surv_sigmaMax hp3 hodd
  have hle : ∀ σ, Surv p σ → 6 * σ ≤ 2 ^ p - 2 := fun σ h => surv_le hp3 hodd h
  -- uniqueness of the next representative
  have huniq : ∀ t : Rank p, IsH1Rep t → t < r →
      (∀ t' : Rank p, IsH1Rep t' → t < t' → t' < r → False) → s = t := by
    intro t ht htr hbet
    rcases lt_trichotomy s t with h | h | h
    · exact absurd ht (hnone t h htr)
    · exact h
    · exact (hbet s hreps h hlt).elim
  have hrep := hrepr
  have hrlt := r.isLt
  rcases hrep with hr0 | ⟨hrev, hr2, hrL⟩ | ⟨hrodd, hrL⟩
  · exact absurd hlt (by rw [Fin.lt_def, hr0]; omega)
  · -- `r = 2^p - 1 - σ`: an even representative
    set σ := 2 ^ p - 1 - r.val with hσdef
    have hσle := hle σ hrL
    have hσo := hrL.1
    by_cases hσm : σ = (2 ^ p - 2) / 6
    · -- the next representative is the constant word `1^p`
      set t : Rank p := ⟨(2 * 2 ^ p - 1) / 3, by omega⟩
      have hfix : rot1 p t.val = t.val := by
        simp only [t, rot1]
        have : min ((2 * 2 ^ p - 1) / 3) (2 ^ p - 1 - (2 * 2 ^ p - 1) / 3) =
            2 ^ p - 1 - (2 * 2 ^ p - 1) / 3 := min_eq_right (by omega)
        rw [this]; omega
      have htrep : IsH1Rep t := by
        right; right; refine ⟨⟨(2 ^ p - 2) / 3, by simp only [t]; omega⟩, Or.inl ?_⟩
        simp only [t]; omega
      have htr : t < r := by rw [Fin.lt_def]; simp only [t]; omega
      have hs : s = t := by
        apply huniq t htrep htr
        intro t' ht' h1 h2
        rw [Fin.lt_def] at h1 h2
        rcases ht' with h0 | ⟨_, _, hL'⟩ | ⟨ho', h3 | hL''⟩
        · simp only [t] at h1; omega
        · have := hle _ hL'; simp only [t] at h1; omega
        · simp only [t] at h1; omega
        · have := hle _ hL''; simp only [t] at h1; omega
      subst hs
      apply Or.inr
      apply differInOneBit_of_xor r t (e := p - 1) (by omega) (by omega)
      have hx1 : r.val = 2 ^ p - 1 - σ := by omega
      have hx2 : t.val = 2 ^ p - 1 - (2 ^ p - 2) / 3 := by simp only [t]; omega
      rw [hx1, hx2, compl_xor p rfl (by omega) (by omega), hσm]
      have := reflect_xor (σ := (2 ^ p - 2) / 6) (τ := (2 ^ p - 2) / 3 + 1) (e := p - 2) (c := 1)
        odd_one (by
          have : 2 ^ p = 4 * 2 ^ (p - 2) := by
            rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
          omega) (by
          have : 2 ^ p = 4 * 2 ^ (p - 2) := by
            rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
          omega) (by
          have : 2 ^ p = 4 * 2 ^ (p - 2) := by
            rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
          omega)
      rw [Nat.add_sub_cancel, show p - 2 + 1 = p - 1 by omega] at this
      exact this
    · -- the next leader `τ` gives the next representative `2^p - τ`
      classical
      have hexτ : ∃ τ, σ < τ ∧ Surv p τ := ⟨_, by omega, hmaxL⟩
      set τ := Nat.find hexτ
      obtain ⟨hστ, hτL⟩ := Nat.find_spec hexτ
      have hτmin : ∀ t, σ < t → t < τ → ¬ Surv p t :=
        fun t h1 h2 h3 => Nat.find_min hexτ h2 ⟨h1, h3⟩
      have hτle := hle τ hτL
      have hτo := hτL.1
      have hτ2 : σ + 2 ≤ τ := by obtain ⟨a, ha⟩ := hσo; obtain ⟨b, hb⟩ := hτo; omega
      set t : Rank p := ⟨2 ^ p - τ, by omega⟩
      have htrep : IsH1Rep t := by
        right; right
        refine ⟨⟨(2 ^ p - τ - 1) / 2, by
          have : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
          obtain ⟨b, hb⟩ := hτo; simp only [t]; omega⟩, Or.inr ?_⟩
        simp only [t]
        rw [show 2 ^ p - (2 ^ p - τ) = τ by omega]
        exact hτL
      have htr : t < r := by rw [Fin.lt_def]; simp only [t]; omega
      have hs : s = t := by
        apply huniq t htrep htr
        intro t' ht' h1 h2
        rw [Fin.lt_def] at h1 h2
        simp only [t] at h1
        rcases ht' with h0 | ⟨_, _, hL'⟩ | ⟨ho', h3 | hL''⟩
        · omega
        · exact hτmin _ (by omega) (by omega) hL'
        · omega
        · exact hτmin _ (by omega) (by omega) hL''
      subst hs
      apply Or.inr
      obtain ⟨e, c, hc, hsum, hlo, hσlt⟩ := reflectionCore hp3 σ τ hrL hτL hστ hτmin
      have he : e + 1 ≤ p := by
        by_contra hh
        have : 2 ^ p ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ e ≤ c * 2 ^ e := Nat.le_mul_of_pos_left _ hc.pos
        omega
      apply differInOneBit_of_xor r t (e := e + 1) (by omega) he
      have hx1 : r.val = 2 ^ p - 1 - σ := by omega
      have hx2 : t.val = 2 ^ p - 1 - (τ - 1) := by simp only [t]; omega
      rw [hx1, hx2, compl_xor p rfl (by omega) (by omega)]
      exact reflect_xor hc hsum hlo hσlt
  · -- `r = 2^p - σ`: an odd representative
    set σ := 2 ^ p - r.val with hσdef
    rcases hrL with h3 | hσL
    · -- `r` is the constant word `1^p`, followed by `0^p`
      set t : Rank p := ⟨0, by positivity⟩
      have htrep : IsH1Rep t := by left; rfl
      have htr : t < r := by rw [Fin.lt_def]; simp only [t]; omega
      have hs : s = t := by
        apply huniq t htrep htr
        intro t' ht' h1 h2
        rw [Fin.lt_def] at h1 h2
        rcases ht' with h0 | ⟨_, _, hL'⟩ | ⟨ho', h3' | hL''⟩
        · simp only [t] at h1; omega
        · have := hle _ hL'; omega
        · omega
        · have := hle _ hL''; omega
      subst hs
      apply Or.inl
      have hfix : rot1 p r.val = r.val := by
        unfold rot1
        have : min r.val (2 ^ p - 1 - r.val) = 2 ^ p - 1 - r.val := min_eq_right (by omega)
        rw [this]; omega
      refine ⟨fun i => ?_, fun i => grayWord_zero hp1 i⟩
      rw [grayWord_const_of_rot1_fixed hp1 r hfix i]
      by_contra hb
      rw [Bool.not_eq_true] at hb
      have hall : grayWord r = grayWord (⟨0, by positivity⟩ : Rank p) := by
        funext i'
        rw [grayWord_const_of_rot1_fixed hp1 r hfix i', hb, grayWord_zero hp1]
      have h0 : r.val = 0 := congrArg Fin.val (grayWord_injective p hall)
      obtain ⟨m, hm⟩ := hrodd; omega
    · -- the paired even representative `r - 1`
      set t : Rank p := ⟨r.val - 1, by omega⟩
      have hσo := hσL.1
      have hσ3 := hσL.2.1
      have htrep : IsH1Rep t := by
        right; left
        simp only [t]
        refine ⟨?_, by omega, ?_⟩
        · obtain ⟨m, hm⟩ := hrodd; exact ⟨m, by omega⟩
        · rw [show 2 ^ p - 1 - (r.val - 1) = σ by omega]; exact hσL
      have htr : t < r := by rw [Fin.lt_def]; simp only [t]; omega
      have hs : s = t := by
        apply huniq t htrep htr
        intro t' _ h1 h2
        rw [Fin.lt_def] at h1 h2; simp only [t] at h1; omega
      subst hs
      apply Or.inr
      apply differInOneBit_of_xor r t (e := 1) le_rfl hp1
      simp only [t]
      exact odd_xor_pred hrodd

/-- **Height-1 adjacency at every length `n ≥ 3`**, for steps between nonconstant height-1
representatives. -/
theorem h1Adjacent_nonconst {n : ℕ} (hn3 : 3 ≤ n)
    (r s : Rank n) (hcons : H1Consecutive r s) (hs0 : s.val ≠ 0)
    (hs1 : 3 * (2 ^ n - s.val) ≠ 2 ^ n + 1) :
    DifferInOneBit (grayWord r) (grayWord s) := by
  obtain ⟨hlt, hrepr, hreps, hnone⟩ := hcons
  have hn1 : 1 ≤ n := by omega
  have hrl := r.isLt
  have hsl := s.isLt
  have hslt : s.val < r.val := hlt
  have hN8 : 8 ≤ 2 ^ n := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn3
  have hNev : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  -- a nonconstant height-1 rank comes from a survivor
  have hsurv : ∀ t : Rank n, IsH1Rep t → t.val ≠ 0 → 3 * (2 ^ n - t.val) ≠ 2 ^ n + 1 →
      (Even t.val ∧ Surv n (2 ^ n - 1 - t.val)) ∨ (Odd t.val ∧ Surv n (2 ^ n - t.val)) := by
    intro t ht h0 h1
    rcases ht with h | ⟨he, _, hS⟩ | ⟨ho, h3 | hS⟩
    · exact absurd h h0
    · exact Or.inl ⟨he, hS⟩
    · exact absurd h3 h1
    · exact Or.inr ⟨ho, hS⟩
  have hr0 : r.val ≠ 0 := by omega
  have hN3 : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
    have := three_not_dvd_two_pow n; omega
  have hr1 : 3 * (2 ^ n - r.val) ≠ 2 ^ n + 1 := by
    intro h
    rcases hsurv s hreps hs0 hs1 with ⟨⟨v, hv⟩, hS⟩ | ⟨⟨u, hu⟩, hS⟩
    · have := hS.2.1; omega
    · have := hS.2.1; omega
  -- odd ranks pair with the next lower even rank
  have mkEven : ∀ σ, Surv n σ → IsH1Rep (⟨2 ^ n - 1 - σ, by omega⟩ : Rank n) := by
    intro σ hS
    obtain ⟨⟨t, ht⟩, h3, _⟩ := id hS
    right; left
    exact ⟨⟨2 ^ (n - 1) - 1 - t, by simp only; omega⟩, by simp only; omega, by
      simp only; rw [show 2 ^ n - 1 - (2 ^ n - 1 - σ) = σ by omega]; exact hS⟩
  have mkOdd : ∀ σ (_ : 0 < σ), Surv n σ → IsH1Rep (⟨2 ^ n - σ, by omega⟩ : Rank n) := by
    intro σ _ hS
    obtain ⟨⟨t, ht⟩, h3, _⟩ := id hS
    right; right
    exact ⟨⟨2 ^ (n - 1) - t - 1, by simp only; omega⟩, Or.inr (by
      simp only; rw [show 2 ^ n - (2 ^ n - σ) = σ by omega]; exact hS)⟩
  rcases hsurv r hrepr hr0 hr1 with ⟨⟨v, hv⟩, hS⟩ | ⟨⟨u, hu⟩, hS⟩
  · -- `r = 2^n - 1 - σ` even
    set σ := 2 ^ n - 1 - r.val with hσ
    have hσ3 := hS.2.1
    rcases hsurv s hreps hs0 hs1 with ⟨⟨v', hv'⟩, hS'⟩ | ⟨⟨u', hu'⟩, hS'⟩
    · -- the odd partner of `s` would lie between `s` and `r`
      exfalso
      set τ := 2 ^ n - 1 - s.val
      have hτ3 := hS'.2.1
      have hτo := hS'.1
      apply hnone ⟨2 ^ n - τ, by omega⟩ (by change s.val < 2 ^ n - τ; omega)
        (by change 2 ^ n - τ < r.val; obtain ⟨a, ha⟩ := hS.1; obtain ⟨b, hb⟩ := hτo; omega)
      exact mkOdd τ hτo.pos hS'
    · set τ := 2 ^ n - s.val with hτ
      have hτ3 := hS'.2.1
      have hστ : σ < τ := by omega
      have hτmin : ∀ t, σ < t → t < τ → ¬ Surv n t := by
        intro t h1 h2 ht
        have := ht.2.1
        exact hnone ⟨2 ^ n - t, by omega⟩ (by change s.val < 2 ^ n - t; omega)
          (by change 2 ^ n - t < r.val; obtain ⟨a, ha⟩ := hS.1; obtain ⟨b, hb⟩ := ht.1; omega)
          (mkOdd t ht.1.pos ht)
      obtain ⟨e, c, hc, hsum, hlo, hσlt⟩ := reflectionCore hn3 σ τ hS hS' hστ hτmin
      have he : e + 1 ≤ n := by
        by_contra hh
        have : 2 ^ n ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ e ≤ c * 2 ^ e := Nat.le_mul_of_pos_left _ hc.pos
        omega
      apply differInOneBit_of_xor r s (e := e + 1) (by omega) he
      have hx1 : r.val = 2 ^ n - 1 - σ := by omega
      have hx2 : s.val = 2 ^ n - 1 - (τ - 1) := by omega
      rw [hx1, hx2, compl_xor n rfl (by omega) (by omega)]
      exact reflect_xor hc hsum hlo hσlt
  · -- `r = 2^n - σ` odd: the next one down is `r - 1`
    set σ := 2 ^ n - r.val
    have hσ3 := hS.2.1
    have hs : s.val = r.val - 1 := by
      by_contra hne
      exact hnone ⟨r.val - 1, by omega⟩ (by change s.val < r.val - 1; omega)
          (by change r.val - 1 < r.val; omega)
        (by
          have := mkEven σ hS
          have e : (⟨2 ^ n - 1 - σ, by omega⟩ : Rank n) = ⟨r.val - 1, by omega⟩ := Fin.ext (by
            simp only; omega)
          rwa [e] at this)
    apply differInOneBit_of_xor r s (e := 1) le_rfl hn1
    rw [hs]
    exact odd_xor_pred ⟨u, hu⟩

end GrayNecklaces
