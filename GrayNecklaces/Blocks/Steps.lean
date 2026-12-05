module

public import GrayNecklaces.Blocks.Blocks

/-!
# Steps inside and at the edges of a block

Paper Theorem 9.2(i)–(ii) and Corollary 9.3, with the substitution `f_λ` of
`Words/Substitution.lean`.

* `maxWin_substitute_rep`, `block_contiguous`, `rep_classify`: `f_λ` maps the representatives of
  length `n / j` into the block, the block is a rank interval, and every representative other than
  the constants is height 1 or lies in a block.
* `maxWin_block_step`, `block_exit`, `block_entry`: paper Corollary 9.3.
* `step_both_h1`, `step_in_block`, `constant_step_exception`: cases of the final induction.
-/

@[expose] public section

namespace GrayNecklaces

/-! ### `f_λ` preserves Gray order (part of Degni–Drisko Theorem 7.4) -/

/-! ### Blocks are contiguous -/

/-- **Block contiguity.** Let `(b, j)` be a window with `j ∣ n`, block word `λ = grayWord ρ`,
`ρ = 2^j - 1 - b`, and put `q = 2^(n-j)`, `t = (q - 1)/(2^j - 1)`. Every nonzero representative
whose rank lies between `ρ (q + t)` (the rank of `λ^m`) and `(ρ + 1) q + b t` (the rank of
`f_λ(1 0^{m-1})`) is in `⟨λ, λ̄⟩`. -/
theorem block_contiguous {n j b t : ℕ} (hn3 : 3 ≤ n) (hj2 : 2 ≤ j) (hjd : j ∣ n) (hjn : j < n)
    (hb : Odd b) (h3 : 3 * b < 2 ^ j) (ht : 2 ^ (n - j) - 1 = (2 ^ j - 1) * t)
    (r : Rank n) (hrep : IsRepresentativeRank r) (h0 : r.val ≠ 0)
    (hlo : (2 ^ j - 1 - b) * (2 ^ (n - j) + t) ≤ r.val)
    (hhi : r.val ≤ (2 ^ j - b) * 2 ^ (n - j) + b * t) :
    InSemigroup (grayWord r) (grayWord (⟨2 ^ j - 1 - b, by omega⟩ : Rank j)) := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨c, w, M, hc, hMdef, hrank, hw1, hw, hL, hrot, hpos⟩ := rank_data hn2 r hrep h0
  have hr := r.isLt
  have hN : 2 ≤ 2 ^ n := two_le_two_pow hn1
  have hM : 0 < M := by rcases hc with rfl | rfl <;> omega
  have hB4 : 4 ≤ 2 ^ j := four_le_two_pow hj2
  have hNq : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
  have hq1 : 1 ≤ 2 ^ (n - j) := Nat.one_le_two_pow
  have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  -- integer data
  have hqt : ((2 ^ (n - j) : ℕ) : ℤ) = ((2 ^ j - 1 : ℕ) : ℤ) * t + 1 := by
    have := congrArg (Nat.cast (R := ℤ)) ht; push_cast [hq1, hj1] at this ⊢; linarith
  have hqev : Even ((2 ^ (n - j) : ℕ) : ℤ) :=
    (Int.even_natCast _).mpr (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hDodd : Odd ((2 ^ j - 1 : ℕ) : ℤ) := by
    have e : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    have := Nat.one_le_two_pow (n := j - 1)
    exact (Int.odd_natCast _).mpr ⟨2 ^ (j - 1) - 1, by omega⟩
  have htodd : Odd (t : ℤ) := by
    rcases Int.even_or_odd (t : ℤ) with h | h
    · exfalso
      have h1 : Even (((2 ^ j - 1 : ℕ) : ℤ) * t + 1 - 1) := by simpa using h.mul_left _
      rw [← hqt] at h1
      have h2 : Odd (((2 ^ (n - j) : ℕ) : ℤ) - 1) := hqev.sub_odd odd_one
      exact (Int.not_even_iff_odd.mpr h2) h1
    · exact h
  have hbodd : Odd (b : ℤ) := (Int.odd_natCast _).mpr hb
  have hMz : (M : ℤ) = (((2 ^ j - 1 : ℕ) : ℤ) + 1) * ((2 ^ (n - j) : ℕ) : ℤ) - 1 + 2 * c := by
    have hNz : (2 : ℤ) ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
    rw [hMdef]; push_cast [hj1, Nat.one_le_two_pow]; rw [hNz]; ring
  have hrz : (r.val : ℤ) + c = 2 * w := by exact_mod_cast hrank
  have hloz : (((2 ^ j - 1 : ℕ) : ℤ) - b) * (((2 ^ (n - j) : ℕ) : ℤ) + t) ≤ r.val := by
    have := (Nat.cast_le (α := ℤ)).mpr hlo
    push_cast [show b ≤ 2 ^ j - 1 by omega, hj1] at this ⊢; linarith
  have hhiz : (r.val : ℤ) ≤ (((2 ^ j - 1 : ℕ) : ℤ) + 1 - b) * ((2 ^ (n - j) : ℕ) : ℤ) + b * t := by
    have := (Nat.cast_le (α := ℤ)).mpr hhi
    push_cast [show b ≤ 2 ^ j by omega, hj1] at this ⊢; linarith
  have hbD : (b : ℤ) < ((2 ^ j - 1 : ℕ) : ℤ) := by
    have : b < 2 ^ j - 1 := by omega
    exact_mod_cast this
  have hcz : (c : ℤ) = 0 ∨ (c : ℤ) = 1 := by rcases hc with rfl | rfl <;> simp
  have hb1 : (1 : ℤ) ≤ b := by have := hb.pos; omega
  rcases contig_int hcz hb1 hbD hqt (by positivity) hqev htodd hbodd hDodd hMz hrz hloz hhiz with
    ⟨hc0, hreq⟩ | ⟨hR, hT⟩
  · -- the endpoint `λ^m`: every rotation by a multiple of `j` is `r` itself
    have hc0' : c = 0 := by exact_mod_cast hc0
    subst hc0'
    have hMv : M = 2 ^ n - 1 := by omega
    -- `σ (2^j - 1) = b M`
    have heq : ((M - 2 * w : ℕ) : ℤ) * ((2 ^ j - 1 : ℕ) : ℤ) = b * M := by
      push_cast [hw]
      have : (M : ℤ) = ((2 ^ j - 1 : ℕ) : ℤ) * (((2 ^ (n - j) : ℕ) : ℤ) + t) := by
        rw [hMz]; rw [hqt]; push_cast; ring
      rw [this]; rw [← hrz]; rw [hreq]; push_cast; ring
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hD : (0 : ℝ) < 2 ^ j - 1 := by
      have : (4 : ℝ) ≤ 2 ^ j := two_pow_ge_four hj2
      linarith
    have hx : ((M - 2 * w : ℕ) : ℝ) / M = wR b j := by
      have e : ((M - 2 * w : ℕ) : ℝ) * (2 ^ j - 1) = b * M := by
        have := congrArg (Int.cast (R := ℝ)) heq
        push_cast [hj1] at this; exact this
      unfold wR; rw [div_eq_div_iff hMr.ne' hD.ne']; linarith
    refine (inSemigroup_iff_window hj2 hjd hjn hb h3 r hc hMdef hrank hw hL hrot hpos).mpr
      ⟨?_, hx.le⟩
    rw [hx]; exact lt_trans (wT_lt_center hb.pos (by omega)) (center_lt_wR hb.pos (by omega))
  · -- an interior point: the window gives the cylinder
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hDr : (((2 ^ j - 1 : ℕ) : ℤ) : ℝ) = 2 ^ j - 1 := by push_cast [hj1]; ring
    have hσz : ((M - 2 * w : ℕ) : ℤ) = M - 2 * w := by rw [Nat.cast_sub hw]; push_cast; ring
    have hD : (0 : ℝ) < 2 ^ j - 1 := by
      have : (4 : ℝ) ≤ 2 ^ j := two_pow_ge_four hj2
      linarith
    have hT' : wT b j < ((M - 2 * w : ℕ) : ℝ) / M := by
      rw [wT_formula hj2, div_lt_div_iff₀ (by positivity) hMr]
      rw [← hσz] at hT
      have h' : (((b : ℤ) * (((2 ^ j - 1 : ℕ) : ℤ) - 1) * M : ℤ) : ℝ) <
          ((((M - 2 * w : ℕ) : ℤ) * (((2 ^ j - 1 : ℕ) : ℤ) + 1) * ((2 ^ j - 1 : ℕ) : ℤ) : ℤ) : ℝ) :=
              by
        exact_mod_cast hT
      push_cast [hj1] at h'
      nlinarith
    have hR' : ((M - 2 * w : ℕ) : ℝ) / M < wR b j := by
      unfold wR
      rw [div_lt_div_iff₀ hMr hD]
      rw [← hσz] at hR
      have h' : ((((M - 2 * w : ℕ) : ℤ) * ((2 ^ j - 1 : ℕ) : ℤ) : ℤ) : ℝ) < (((b : ℤ) *
          M : ℤ) : ℝ) := by
        exact_mod_cast hR
      push_cast [hj1] at h'; linarith
    exact (inSemigroup_iff_window hj2 hjd hjn hb h3 r hc hMdef hrank hw hL hrot hpos).mpr
      ⟨hT', hR'.le⟩

/-! ### Steps inside a block come from steps at length `n / k` -/

/-! ### Odd weight is odd rank -/

/-! ### Exceptions map to exceptions -/

/-! ### Every nonconstant representative is height 1 or in a block -/

/-- **Classification.** At every `n ≥ 3`, a representative other than `0^n` and the odd-rank
constant `1^n` is height 1, or lies in `⟨λ, λ̄⟩` for the block word `λ = grayWord(2^j - 1 - b)` of a
maximal window `(b, j)` with `j ∣ n`. Periodic representatives are included. -/
theorem rep_classify {n : ℕ} (hn3 : 3 ≤ n) (r : Rank n)
    (hrep : IsRepresentativeRank r) (h0 : r.val ≠ 0) (h1 : 3 * (2 ^ n - r.val) ≠ 2 ^ n + 1) :
    IsH1Rep r ∨ ∃ b j : ℕ, ∃ _ : j ∣ n, IsMaxWin n b j ∧ ∃ hb : b < 2 ^ j,
      InSemigroup (grayWord r) (grayWord (⟨2 ^ j - 1 - b, by omega⟩ : Rank j)) := by
  obtain ⟨c, w, M, hc, hMdef, hrank, hw1, hw, hL, hrot, hpos⟩ := rank_data (by omega) r hrep h0
  obtain ⟨hσo, hσ3⟩ := leader_bounds (by omega) r hc hMdef hrank hw h1 hL
  by_cases hS : Surv n (M - 2 * w)
  · exact Or.inl (h1rep_of_surv r hc hMdef hrank hw1 hw hS)
  obtain ⟨b, j, hm, hd⟩ : ∃ b j, IsMaxWin n b j ∧ Del n b j (M - 2 * w) := by
    by_contra h; exact hS ⟨hσo, hσ3, h⟩
  obtain ⟨hjd, hb, hsem⟩ := block_of_del r hc hMdef hrank hw hL hrot hpos hm hd
  exact Or.inr ⟨b, j, hjd, hm, hb, hsem⟩

/-! ### The period-2 window `λ = 11` -/

/-! ### Maximal windows have aperiodic `λ`, except `(1, 2)` -/

/-- For every maximal window, `λ` is a representative of even rank and `λ̄` is a prime
representative (paper (F1) with Lemma 2.3). -/
lemma maxWin_blocks {n b j : ℕ} (hm : IsMaxWin n b j) :
    ∃ hj1 : 1 ≤ j, Even (2 ^ j - 1 - b) ∧
      IsRepresentativeRank (⟨2 ^ j - 1 - b,
          by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j) ∧
      IsPrime (⟨(2 ^ j - 1 - b) ^^^ 1, xor01_lt hj1
        (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j) true⟩ : Rank j) :=
            by
  have g := hm.isGood
  exact ⟨by have := g.1; omega, g.even, g.rep, g.barPrime⟩

/-- **Every block is the image of the whole shorter list.** For a maximal window `(b, j)` with
`j ∣ n`, `j < n`, `f_λ` maps representatives of length `n / j` to representatives of length `n`. -/
theorem maxWin_substitute_rep {n b j : ℕ} (hm : IsMaxWin n b j)
    (hjd : j ∣ n) (hjn : j < n) (t : Rank (n / j)) (r : Rank n)
    (hr : grayWord r = substitute (by have := hm.1.1; omega) hjd
      (grayWord (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j))
      (grayWord t))
    (ht : IsRepresentativeRank t) : IsRepresentativeRank r := by
  obtain ⟨hj1, hev, hrep, hp'⟩ := maxWin_blocks hm
  exact isRep_substitute hj1 hjd hjn _ hev hrep hp' t r hr ht

/-- **Steps inside a block, for every maximal window.** If `r > s` are consecutive
representatives of length `n` in the block of a maximal window `(b, j)`, `j ∣ n`, then their
preimages are consecutive representatives of length `n / j`, and `r, s` differ in one bit exactly
when the preimages do. -/
theorem maxWin_block_step {n b j : ℕ}
    (hm : IsMaxWin n b j) (hjd : j ∣ n) (hjn : j < n) (r s : Rank n) (t t' : Rank (n / j))
    (hr : grayWord r = substitute (by have := hm.1.1; omega) hjd
      (grayWord (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j))
      (grayWord t))
    (hs : grayWord s = substitute (by have := hm.1.1; omega) hjd
      (grayWord (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j))
      (grayWord t'))
    (hcons : ConsecutiveInReverseOrder r s) :
    ConsecutiveInReverseOrder t t' ∧
      (DifferInOneBit (grayWord r) (grayWord s) ↔ DifferInOneBit (grayWord t) (grayWord t')) := by
  obtain ⟨hj1, hev, hrep, hp'⟩ := maxWin_blocks hm
  exact block_step hj1 hjd hjn _ hev hrep hp' r s t t' hr hs hcons

/-- For a maximal window other than `(1, 2)`, both block words are prime representatives. -/
lemma maxWin_blocks_prime {n b j : ℕ}
    (hm : IsMaxWin n b j) (h12 : ¬ (b = 1 ∧ j = 2)) :
    ∃ hj1 : 1 ≤ j, Even (2 ^ j - 1 - b) ∧
      IsPrime (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j) ∧
      IsPrime (⟨(2 ^ j - 1 - b) ^^^ 1, xor01_lt hj1
        (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j) true⟩ : Rank j) :=
            by
  have g := hm.isGood
  refine ⟨by have := g.1; omega, g.even, ?_, g.barPrime⟩
  rcases g.2.2.2 with hp | h
  · exact hp
  · exact absurd h h12

/-- Exceptions map to exceptions in the block of any maximal window. -/
theorem maxWin_exception {n b j : ℕ}
    (hm : IsMaxWin n b j) (hjd : j ∣ n) (t : Rank (n / j)) (r : Rank n)
    (hr : grayWord r = substitute (by have := hm.1.1; omega) hjd
      (grayWord (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j))
      (grayWord t))
    (hex : IsException (grayWord t)) : IsException (grayWord r) := by
  obtain ⟨hj1, hev, hrep, hp'⟩ := maxWin_blocks hm
  exact substitute_exception hj1 hjd _ hev hrep hp' t r hr hex

/-! ### Two of the four cases of the final induction -/

/-- **Both height 1** (first case of paper Section 11). -/
theorem step_both_h1 {n : ℕ} (hn3 : 3 ≤ n)
    (r s : Rank n) (hcons : ConsecutiveInReverseOrder r s) (hr : IsH1Rep r) (hs : IsH1Rep s)
    (hs0 : s.val ≠ 0) (hs1 : 3 * (2 ^ n - s.val) ≠ 2 ^ n + 1) :
    DifferInOneBit (grayWord r) (grayWord s) := by
  obtain ⟨hlt, -, -, hnone⟩ := hcons
  exact h1Adjacent_nonconst hn3 r s ⟨hlt, hr, hs, fun t h1 h2 ht =>
    hnone t h1 h2 (ht.isRep hn3)⟩ hs0 hs1

/-- **Both in the same block** (second case of paper Section 11). Uses Conjecture 3.12 at length
`n / j`. -/
theorem step_in_block {n b j : ℕ}
    (hm : IsMaxWin n b j) (hjd : j ∣ n) (hjn : j < n) (r s : Rank n) (t t' : Rank (n / j))
    (hr : grayWord r = substitute (by have := hm.1.1; omega) hjd
      (grayWord (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j))
      (grayWord t))
    (hs : grayWord s = substitute (by have := hm.1.1; omega) hjd
      (grayWord (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j))
      (grayWord t'))
    (hcons : ConsecutiveInReverseOrder r s) (hIH : Conjecture312 (n / j))
    (hnex : ¬ IsException (grayWord r)) :
    DifferInOneBit (grayWord r) (grayWord s) := by
  obtain ⟨⟨hlt, htr, htr', hnone⟩, hiff⟩ := maxWin_block_step hm hjd hjn r s t t' hr hs hcons
  rw [hiff]
  exact hIH t t' htr htr' hlt hnone (fun h => hnex (maxWin_exception hm hjd t r hr h))

/-! ### The rank of `λ^m` in closed form -/

/-- The rank of `λ^m` matches `block_contiguous`'s lower bound. -/
lemma repeatBlock_eq {n j x t : ℕ} (hj : 1 ≤ j) (hjd : j ∣ n)
    (ht : 2 ^ (n - j) - 1 = (2 ^ j - 1) * t) (hjn : j ≤ n) :
    repeatBlock j x (n / j) = x * (2 ^ (n - j) + t) := by
  have hD : 0 < 2 ^ j - 1 := by have : 2 ≤ 2 ^ j := two_le_two_pow hj; omega
  apply Nat.eq_of_mul_eq_mul_right hD
  rw [repeatBlock_mul, Nat.mul_div_cancel' hjd]
  have h1 : 1 ≤ 2 ^ (n - j) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hN : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
  zify [h1, h2, Nat.one_le_two_pow (n := n)] at ht ⊢
  have hNz : (2 : ℤ) ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
  rw [hNz]
  linear_combination (x : ℤ) * ht

/-- **Exit position.** If `r > s` are consecutive representatives, `r` is in the block of a
maximal window `(b, j)` and `s` is not, then `r = λ^m`. -/
theorem block_exit {n b j : ℕ} (hn3 : 3 ≤ n)
    (hm : IsMaxWin n b j) (hjd : j ∣ n) (hjn : j < n) (r s : Rank n)
    (hcons : ConsecutiveInReverseOrder r s)
    (hrin : InSemigroup (grayWord r)
      (grayWord (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j)))
    (hsout : ¬ InSemigroup (grayWord s)
      (grayWord (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j))) :
    r.val = repeatBlock j (2 ^ j - 1 - b) (n / j) := by
  obtain ⟨⟨hj2, -, hbo, hb3⟩, -, -⟩ := hm.goodWin
  have hj1 : 1 ≤ j := by omega
  have hj0 : 0 < j := by omega
  have hn0 : 0 < n := by omega
  set ρ : Rank j := ⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ with hρdef
  have hρev : Even ρ.val := by
    obtain ⟨t'', ht''⟩ := hbo
    have hB : 4 ≤ 2 ^ j := four_le_two_pow hj2
    have e : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    exact ⟨2 ^ (j - 1) - 1 - t'', by simp only [hρdef]; omega⟩
  obtain ⟨hlt, hrrep, hsrep, hnone⟩ := hcons
  -- `r = f_λ(u)`
  obtain ⟨u, hu⟩ := (inSemigroup_iff_substitute hj0 hjd _ _).mp hrin
  obtain ⟨t, htw⟩ := (grayWord_bijective (n / j)).2 u
  rw [← htw] at hu
  -- `λ^m = f_λ(0^m)`
  obtain ⟨m, hmm⟩ := id hjd
  have hmk : n / j = m := by rw [hmm]; exact Nat.mul_div_cancel_left m hj0
  have hRlt : repeatBlock j ρ.val (n / j) < 2 ^ n := by
    have := repeatBlock_lt ρ.isLt (n / j)
    rwa [Nat.mul_div_cancel' hjd] at this
  set rlo : Rank n := ⟨repeatBlock j ρ.val (n / j), hRlt⟩ with hrlo
  have hm0 : 0 < n / j := Nat.div_pos hjn.le hj0
  set tlo : Rank (n / j) := ⟨0, by positivity⟩ with htlo
  have hlow : grayWord rlo = substitute hj0 hjd (grayWord ρ) (grayWord tlo) := by
    rw [grayWord_repeat hj1 hjd ρ hρev hRlt]
    congr 1; funext q; rw [grayWord_zero (by omega)]
  have hlorep : IsRepresentativeRank rlo :=
    maxWin_substitute_rep hm hjd hjn tlo rlo hlow ((isRep_iff (by omega) tlo).mpr (Or.inl rfl))
  have hle : rlo ≤ r := by
    rcases eq_or_lt_of_le (Nat.zero_le t.val) with h | h
    · have : t = tlo := Fin.ext h.symm
      rw [this] at hu
      exact le_of_eq (grayWord_injective n (hlow.trans hu.symm))
    · exact le_of_lt ((substitute_lt_iff hj1 hjd ρ hρev tlo t rlo r hlow hu).mpr h)
  rcases eq_or_lt_of_le hle with h | h
  · exact (congrArg Fin.val h).symm
  · exfalso
    -- `s` lies below `λ^m`, else it would be in the block
    by_cases hsl : rlo ≤ s
    · apply hsout
      -- `s` is ranked between `λ^m` and `r ≤ f_λ(1 0^{m-1})`
      obtain ⟨t', ht'⟩ : 2 ^ j - 1 ∣ 2 ^ (n - j) - 1 :=
        (Nat.pow_sub_one_dvd_pow_sub_one_iff (by norm_num)).mpr
          (by exact ⟨m - 1, by rw [hmm, Nat.mul_sub, mul_one]⟩)
      -- the top substituted word `f_λ(1 0^{m-1})`
      have hthi : 2 ^ (n / j) - 1 < 2 ^ (n / j) := by have := Nat.one_le_two_pow (n := n / j); omega
      set thi : Rank (n / j) := ⟨2 ^ (n / j) - 1, hthi⟩ with hthidef
      have hwhi : grayWord thi = fun q => decide (q.val = 0) := by
        funext q; rw [grayWord_apply]; simp only [hthidef]
        rw [gcode_two_pow_sub_one _ (by omega), Nat.testBit_two_pow]
        have := q.isLt
        by_cases hq : q.val = 0 <;> simp [hq]; omega
      have hbb : 2 ^ j - 1 - ρ.val = b := by simp only [hρdef]; omega
      have hRhi : 2 ^ (n - j) * (ρ.val + 1) + repeatBlock j (2 ^ j - 1 - ρ.val) (n / j - 1) <
          2 ^ n := by
        have h1 := repeatBlock_lt (x := 2 ^ j - 1 - ρ.val) (j := j) (by omega) (n / j - 1)
        have hjm : j * (n / j - 1) = n - j := by rw [Nat.mul_sub, mul_one, Nat.mul_div_cancel' hjd]
        rw [hjm] at h1
        have hN : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
        have h2 : ρ.val + 1 < 2 ^ j := by
          obtain ⟨e0, he0⟩ := hρev
          have e2 : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
          have := ρ.isLt; omega
        rw [hN]
        have : 2 ^ (n - j) * (ρ.val + 1) + 2 ^ (n - j) ≤ 2 ^ (n - j) * 2 ^ j := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
        omega
      set rhi : Rank n := ⟨_, hRhi⟩ with hrhidef
      have hhiw : grayWord rhi = substitute hj0 hjd (grayWord ρ) (grayWord thi) := by
        rw [hwhi]; exact grayWord_first hj1 hjd hjn ρ hρev hRhi
      have hrle : r ≤ rhi := by
        rcases eq_or_lt_of_le (show t.val ≤ thi.val by simp only [hthidef]; have := t.isLt; omega)
          with h' | h'
        · have : t = thi := Fin.ext h'
          rw [this] at hu
          exact le_of_eq (grayWord_injective n (hu.trans hhiw.symm))
        · exact le_of_lt ((substitute_lt_iff hj1 hjd ρ hρev t thi r rhi hu hhiw).mpr h')
      have hlo_eq : rlo.val = (2 ^ j - 1 - b) * (2 ^ (n - j) + t') := by
        simp only [hrlo]; rw [repeatBlock_eq hj1 hjd ht' hjn.le]
      have hhi_eq : rhi.val = (2 ^ j - b) * 2 ^ (n - j) + b * t' := by
        simp only [hrhidef]
        have hrep : repeatBlock j (2 ^ j - 1 - ρ.val) (n / j - 1) = b * t' := by
          have hD : 0 < 2 ^ j - 1 := by have : 2 ≤ 2 ^ j := two_le_two_pow hj1; omega
          apply Nat.eq_of_mul_eq_mul_right hD
          rw [repeatBlock_mul, show j * (n / j - 1) = n - j by
            rw [Nat.mul_sub, mul_one, Nat.mul_div_cancel' hjd], ht', hbb]
          ring
        rw [hrep, show ρ.val + 1 = 2 ^ j - b by simp only [hρdef]; omega]; ring
      have hs0 : s.val ≠ 0 := by
        have hB4 : 4 ≤ 2 ^ j := four_le_two_pow hj2
        have : 0 < rlo.val := by
          rw [hlo_eq]; apply Nat.mul_pos (by omega)
          have := Nat.one_le_two_pow (n := n - j); omega
        have : rlo.val ≤ s.val := hsl
        omega
      apply block_contiguous hn3 hj2 hjd hjn hbo hb3 ht' s hsrep hs0
      · rw [← hlo_eq]; exact hsl
      · rw [← hhi_eq]; exact le_trans (le_of_lt hlt) hrle
    · push Not at hsl
      exact hnone rlo hsl h hlorep

/-- **Entry position.** If `r > s` are consecutive representatives, `s` is in the block of a
maximal window `(b, j)` and `r` is not, then `s = λ̄ λ^{m-1}` (the block's first word). -/
theorem block_entry {n b j : ℕ} (hn3 : 3 ≤ n)
    (hm : IsMaxWin n b j) (hjd : j ∣ n) (hjn : j < n) (r s : Rank n)
    (hcons : ConsecutiveInReverseOrder r s)
    (hsin : InSemigroup (grayWord s)
      (grayWord (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j)))
    (hrout : ¬ InSemigroup (grayWord r)
      (grayWord (⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ : Rank j))) :
    s.val = 2 ^ (n - j) * (2 ^ j - b) + repeatBlock j b (n / j - 1) := by
  obtain ⟨⟨hj2, -, hbo, hb3⟩, -, -⟩ := hm.goodWin
  have hj1 : 1 ≤ j := by omega
  have hj0 : 0 < j := by omega
  have hn0 : 0 < n := by omega
  set ρ : Rank j := ⟨2 ^ j - 1 - b, by have := Nat.one_le_two_pow (n := j); omega⟩ with hρdef
  have hρev : Even ρ.val := by
    obtain ⟨t'', ht''⟩ := hbo
    have hB : 4 ≤ 2 ^ j := four_le_two_pow hj2
    have e : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    exact ⟨2 ^ (j - 1) - 1 - t'', by simp only [hρdef]; omega⟩
  obtain ⟨hlt, hrrep, hsrep, hnone⟩ := hcons
  obtain ⟨u, hu⟩ := (inSemigroup_iff_substitute hj0 hjd _ _).mp hsin
  obtain ⟨t, htw⟩ := (grayWord_bijective (n / j)).2 u
  rw [← htw] at hu
  obtain ⟨m, hmm⟩ := id hjd
  have hmk : n / j = m := by rw [hmm]; exact Nat.mul_div_cancel_left m hj0
  have hm0 : 0 < n / j := Nat.div_pos hjn.le hj0
  have hRlt : repeatBlock j ρ.val (n / j) < 2 ^ n := by
    have := repeatBlock_lt ρ.isLt (n / j)
    rwa [Nat.mul_div_cancel' hjd] at this
  set rlo : Rank n := ⟨repeatBlock j ρ.val (n / j), hRlt⟩ with hrlo
  set tlo : Rank (n / j) := ⟨0, by positivity⟩ with htlo
  have hlow : grayWord rlo = substitute hj0 hjd (grayWord ρ) (grayWord tlo) := by
    rw [grayWord_repeat hj1 hjd ρ hρev hRlt]
    congr 1; funext q; rw [grayWord_zero (by omega)]
  have hthi : 2 ^ (n / j) - 1 < 2 ^ (n / j) := by have := Nat.one_le_two_pow (n := n / j); omega
  set thi : Rank (n / j) := ⟨2 ^ (n / j) - 1, hthi⟩ with hthidef
  have hwhi : grayWord thi = fun q => decide (q.val = 0) := by
    funext q; rw [grayWord_apply]; simp only [hthidef]
    rw [gcode_two_pow_sub_one _ (by omega), Nat.testBit_two_pow]
    have := q.isLt
    by_cases hq : q.val = 0 <;> simp [hq]; omega
  have hbb : 2 ^ j - 1 - ρ.val = b := by simp only [hρdef]; omega
  have hρ2 : ρ.val + 1 < 2 ^ j := by
    obtain ⟨e0, he0⟩ := hρev
    have e2 : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    have := ρ.isLt; omega
  have hRhi : 2 ^ (n - j) * (ρ.val + 1) + repeatBlock j (2 ^ j - 1 - ρ.val) (n / j - 1) <
      2 ^ n := by
    have h1 := repeatBlock_lt (x := 2 ^ j - 1 - ρ.val) (j := j) (by omega) (n / j - 1)
    rw [show j * (n / j - 1) = n - j by rw [Nat.mul_sub, mul_one, Nat.mul_div_cancel' hjd]] at h1
    have hN : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
    rw [hN]
    have : 2 ^ (n - j) * (ρ.val + 1) + 2 ^ (n - j) ≤ 2 ^ (n - j) * 2 ^ j := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hρ2
    omega
  set rhi : Rank n := ⟨_, hRhi⟩ with hrhidef
  have hhiw : grayWord rhi = substitute hj0 hjd (grayWord ρ) (grayWord thi) := by
    rw [hwhi]; exact grayWord_first hj1 hjd hjn ρ hρev hRhi
  have hthirep : IsRepresentativeRank thi := by
    rw [isRep_iff (by omega)]
    right; right
    refine ⟨⟨2 ^ (n / j - 1) - 1, by
      simp only [hthidef]
      have e2 : 2 ^ (n / j) = 2 * 2 ^ (n / j - 1) := by rw [← pow_succ']; congr 1; omega
      have := Nat.one_le_two_pow (n := n / j - 1); omega⟩, ?_⟩
    simp only [hthidef]
    rw [show 2 ^ (n / j) - (2 ^ (n / j) - 1) = 1 by have := Nat.one_le_two_pow (n := n / j); omega]
    refine ⟨by norm_num, fun i => ?_⟩
    have hodd : Odd (2 ^ (n / j) + 1) := ⟨2 ^ (n / j - 1), by
      have e2 : 2 ^ (n / j) = 2 * 2 ^ (n / j - 1) := by rw [← pow_succ']; congr 1; omega
      omega⟩
    have := sd_pos_of_coprime (M := 2 ^ (n / j) + 1) (x := 1) (k := i) hodd le_rfl (by
      have := Nat.one_le_two_pow (n := n / j); omega)
    exact this
  have hhirep : IsRepresentativeRank rhi := maxWin_substitute_rep hm hjd hjn thi rhi hhiw hthirep
  have hle : s ≤ rhi := by
    rcases eq_or_lt_of_le (show t.val ≤ thi.val by simp only [hthidef]; have := t.isLt; omega)
      with h' | h'
    · have : t = thi := Fin.ext h'
      rw [this] at hu
      exact le_of_eq (grayWord_injective n (hu.trans hhiw.symm))
    · exact le_of_lt ((substitute_lt_iff hj1 hjd ρ hρev t thi s rhi hu hhiw).mpr h')
  have hlos : rlo ≤ s := by
    rcases eq_or_lt_of_le (Nat.zero_le t.val) with h | h
    · have : t = tlo := Fin.ext h.symm
      rw [this] at hu
      exact le_of_eq (grayWord_injective n (hlow.trans hu.symm))
    · exact le_of_lt ((substitute_lt_iff hj1 hjd ρ hρev tlo t rlo s hlow hu).mpr h)
  have hval : rhi.val = 2 ^ (n - j) * (2 ^ j - b) + repeatBlock j b (n / j - 1) := by
    simp only [hrhidef, hbb, show ρ.val + 1 = 2 ^ j - b by simp only [hρdef]; omega]
  rcases eq_or_lt_of_le hle with h | h
  · rw [h]; exact hval
  · exfalso
    by_cases hrh : r ≤ rhi
    · apply hrout
      obtain ⟨t', ht'⟩ : 2 ^ j - 1 ∣ 2 ^ (n - j) - 1 :=
        (Nat.pow_sub_one_dvd_pow_sub_one_iff (by norm_num)).mpr
          (by exact ⟨m - 1, by rw [hmm, Nat.mul_sub, mul_one]⟩)
      have hlo_eq : rlo.val = (2 ^ j - 1 - b) * (2 ^ (n - j) + t') := by
        simp only [hrlo]; rw [repeatBlock_eq hj1 hjd ht' hjn.le]
      have hhi_eq : rhi.val = (2 ^ j - b) * 2 ^ (n - j) + b * t' := by
        rw [hval]
        have hrep : repeatBlock j b (n / j - 1) = b * t' := by
          have hD : 0 < 2 ^ j - 1 := by have : 2 ≤ 2 ^ j := two_le_two_pow hj1; omega
          apply Nat.eq_of_mul_eq_mul_right hD
          rw [repeatBlock_mul, show j * (n / j - 1) = n - j by
            rw [Nat.mul_sub, mul_one, Nat.mul_div_cancel' hjd], ht']
          ring
        rw [hrep]; ring
      have hr0 : r.val ≠ 0 := by
        have : s.val < r.val := hlt
        omega
      apply block_contiguous hn3 hj2 hjd hjn hbo hb3 ht' r hrrep hr0
      · rw [← hlo_eq]; exact le_of_lt (lt_of_le_of_lt hlos hlt)
      · rw [← hhi_eq]; exact hrh
    · push Not at hrh
      exact hnone rhi h hrh hhirep

/-- Every positive rank has a next representative below it. -/
theorem exists_succ_rep {j : ℕ} (hj : 1 ≤ j) (ρ : Rank j) (hρ : 0 < ρ.val) :
    ∃ ν : Rank j, IsRepresentativeRank ν ∧ ν < ρ ∧
      ∀ t : Rank j, ν < t → t < ρ → ¬ IsRepresentativeRank t := by
  classical
  let P : ℕ → Prop := fun x => ∃ h : x < 2 ^ j, x < ρ.val ∧ IsRepresentativeRank (⟨x, h⟩ : Rank j)
  have hP0 : P 0 := ⟨by positivity, hρ, (isRep_iff hj _).mpr (Or.inl rfl)⟩
  set x := Nat.findGreatest P ρ.val with hx
  obtain ⟨hxl, hxρ, hxrep⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  refine ⟨⟨x, hxl⟩, hxrep, hxρ, fun t h1 h2 ht => ?_⟩
  have : t.val ≤ x := Nat.le_findGreatest (le_of_lt h2) ⟨t.isLt, h2, by simpa using ht⟩
  exact absurd h1 (not_lt.mpr this)

/-- **The representative just above `0^n` is `1^n`.** -/
theorem above_zero_allOnes {n : ℕ} (hn : 2 ≤ n) (r s : Rank n)
    (hcons : ConsecutiveInReverseOrder r s) (hs : s.val = 0) : ∀ i, grayWord r i = true := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hlt, hrrep, -, hnone⟩ := hcons
  have hr0 : r.val ≠ 0 := by have : s.val < r.val := hlt; omega
  -- the all-ones rank
  obtain ⟨r1, hr1⟩ := (grayWord_bijective n).2 (fun _ => true)
  have hr1rep : IsRepresentativeRank r1 := by
    intro t ⟨k, hk⟩
    have : grayWord t = grayWord r1 := by
      rw [hk, hr1]; funext i; simp [rotate]
    exact le_of_eq (grayWord_injective n this)
  have hr10 : r1.val ≠ 0 := by
    intro h
    have := congrFun hr1 ⟨0, by omega⟩
    have h0 : r1 = ⟨0, by positivity⟩ := Fin.ext h
    rw [h0, grayWord_zero hn1] at this; simp at this
  have hrot1 : rot1 n r1.val = r1.val := by
    have := rotate_grayWord hn1 r1 ⟨1, by omega⟩
    have h' : rotate ⟨1, by omega⟩ (grayWord r1) = grayWord r1 :=
        by rw [hr1]; funext i; simp [rotate]
    rw [h'] at this
    have := congrArg Fin.val (grayWord_injective n this)
    simpa using this.symm
  rcases rot1_fixed_cases r1.isLt hrot1 with h | h | ⟨hev, h⟩
  · exact absurd h hr10
  all_goals
    -- `r ≤ r1`, since nothing lies between `0` and `r`
    have hle : r ≤ r1 := by
      by_contra hh; push Not at hh
      exact hnone r1 (by change s.val < r1.val; omega) hh hr1rep
    -- and `r ≥ r1` unless `r` is constant
    by_contra hnot
    push Not at hnot
    obtain ⟨i0, hi0⟩ := hnot
    have hrne : r ≠ r1 := by intro he; rw [he, hr1] at hi0; exact hi0 rfl
    have hlt1 : r < r1 := lt_of_le_of_ne hle hrne
    obtain ⟨c, w, M, hc, hMdef, hrank, hw1, hw, hL, hrot, hpos⟩ := rank_data hn r hrrep hr0
    have hN : 2 ≤ 2 ^ n := two_le_two_pow hn1
    have hMo : Odd M := by
      obtain ⟨P, hP, _⟩ := two_pow_eq_two_mul hn1
      rcases hc with rfl | rfl
      · exact ⟨P - 1, by omega⟩
      · exact ⟨P, by omega⟩
    obtain ⟨hσo, hσ3⟩ := hL.bounds hMo
    -- `3σ = M` would make `r` constant
    have hstrict : 3 * (M - 2 * w) < M := by
      rcases eq_or_lt_of_le hσ3 with he | he
      · exfalso
        have hfix : rot1 n r.val = r.val := by
          have := hrot 1
          rw [Function.iterate_one] at this
          rw [this]
          have hM0 : 0 < M := by rcases hc with rfl | rfl <;> omega
          have hsd : sd M (2 ^ 1 * w) = w := by
            unfold sd
            rw [pow_one, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hsd]; omega
        apply hi0
        rw [grayWord_const_of_rot1_fixed hn1 r hfix i0]
        by_contra hb
        have hall : grayWord r = grayWord (⟨0, by positivity⟩ : Rank n) := by
          funext i'
          rw [grayWord_const_of_rot1_fixed hn1 r hfix i', grayWord_zero hn1]
          simpa using hb
        exact hr0 (congrArg Fin.val (grayWord_injective n hall))
      · exact he
    have hmod : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by have := three_not_dvd_two_pow n; omega
    have hev2 : 2 ^ n % 2 = 0 := by
      obtain ⟨P, hP, _⟩ := two_pow_eq_two_mul hn1; omega
    have : r1.val ≤ r.val := by
      rcases hc with rfl | rfl <;> omega
    exact absurd hlt1 (not_lt.mpr this)

/-! ### The assembly: the constant-word cases -/

/-- **Assembly, constant cases.** If `r > s` are consecutive and either `s = 0^n` or `r` is the
odd-rank constant `1^n`, then `r` is an exception, so Conjecture 3.12 asks nothing of the step. -/
theorem constant_step_exception {n : ℕ} (hn : 2 ≤ n) (r s : Rank n)
    (hcons : ConsecutiveInReverseOrder r s)
    (h : s.val = 0 ∨ 3 * (2 ^ n - r.val) = 2 ^ n + 1) : IsException (grayWord r) := by
  apply allOnes_exception hn r
  rcases h with h | h
  · exact above_zero_allOnes hn r s hcons h
  · have hn1 : 1 ≤ n := by omega
    have hfix := rot1_fixed_of r.isLt (Or.inr h)
    have hr0 : r.val ≠ 0 := by have : s.val < r.val := hcons.1; omega
    intro i
    rw [grayWord_const_of_rot1_fixed hn1 r hfix i]
    by_contra hb
    have hall : grayWord r = grayWord (⟨0, by positivity⟩ : Rank n) := by
      funext i'
      rw [grayWord_const_of_rot1_fixed hn1 r hfix i', grayWord_zero hn1]
      simpa using hb
    exact hr0 (congrArg Fin.val (grayWord_injective n hall))

end GrayNecklaces
