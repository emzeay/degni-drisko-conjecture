module

public import GrayNecklaces.Blocks.Adjacency

/-!
# Blocks and periodic necklaces

Paper Theorem 9.2(iii), the main step of Theorem 9.2(ii), and Lemma 12.1, from the cylinder lemma
(Lemma 3.1) and the deletion lemma (Lemma 3.3).

* `block_of_del` (the main step of Theorem 9.2(ii)): if a maximal window deletes the leader of a
  representative, its period divides `n` and the representative lies in its block `⟨λ, λ̄⟩`.
* `not_h1_of_mem` (Theorem 9.2(iii), Lemma 12.1): a representative in `⟨λ, λ̄⟩` for an admissible
  window `(a, d)` with `d < n` is not a nonconstant height-1 representative.
* `window_of_rep`: a representative `π` of length `d` other than `0^d` and the odd-rank `1^d`, or
  its bar, is the block word of an admissible window.
* `h1rep_aperiodic` (Lemma 12.1): nonconstant height-1 representatives are aperiodic.
-/

@[expose] public section

namespace GrayNecklaces

/-! ### Leaders of representatives -/

/-- The leader `σ = M - 2w` of a representative other than the odd-rank `1^n` is odd and
`3σ < 2^n`. -/
lemma leader_bounds {n c w M : ℕ} (hn1 : 1 ≤ n) (r : Rank n) (hc : c = 0 ∨ c = 1)
    (hMdef : M = 2 ^ n - 1 + 2 * c) (hrank : r.val + c = 2 * w) (hw : 2 * w ≤ M)
    (h1 : 3 * (2 ^ n - r.val) ≠ 2 ^ n + 1) (hL : IsLeader M (M - 2 * w)) :
    Odd (M - 2 * w) ∧ 3 * (M - 2 * w) < 2 ^ n := by
  have hN : 2 ≤ 2 ^ n := two_le_two_pow hn1
  have hMo : Odd M := by
    obtain ⟨P, hP, _⟩ := two_pow_eq_two_mul hn1
    rcases hc with rfl | rfl
    · exact ⟨P - 1, by omega⟩
    · exact ⟨P, by omega⟩
  obtain ⟨hσo, hσ3'⟩ := hL.bounds hMo
  refine ⟨hσo, ?_⟩
  have h3n : 3 * (M - 2 * w) ≠ 2 ^ n := fun h => three_not_dvd_two_pow n ⟨_, h.symm⟩
  rcases hc with rfl | rfl <;> omega

/-- A representative whose leader is a survivor is a height-1 representative. -/
lemma h1rep_of_surv {n c w M : ℕ} (r : Rank n) (hc : c = 0 ∨ c = 1)
    (hMdef : M = 2 ^ n - 1 + 2 * c) (hrank : r.val + c = 2 * w) (hw1 : 1 ≤ w) (hw : 2 * w ≤ M)
    (hS : Surv n (M - 2 * w)) : IsH1Rep r := by
  rcases hc with rfl | rfl
  · right; left
    refine ⟨⟨w, by omega⟩, by omega, ?_⟩
    rw [show 2 ^ n - 1 - r.val = M - 2 * w by omega]; exact hS
  · right; right
    refine ⟨⟨w - 1, by omega⟩, Or.inr ?_⟩
    rw [show 2 ^ n - r.val = M - 2 * w by omega]; exact hS

/-- The leader of a height-1 representative other than `0^n` and the odd-rank `1^n` is a
survivor. -/
lemma surv_of_h1rep {n c w M : ℕ} (r : Rank n) (hrep : IsH1Rep r) (h0 : r.val ≠ 0)
    (h1 : 3 * (2 ^ n - r.val) ≠ 2 ^ n + 1) (hc : c = 0 ∨ c = 1)
    (hMdef : M = 2 ^ n - 1 + 2 * c) (hrank : r.val + c = 2 * w) :
    Surv n (M - 2 * w) := by
  have hr := r.isLt
  rcases hrep with h | ⟨⟨t, ht⟩, _, hS⟩ | ⟨⟨t, ht⟩, h3 | hS⟩
  · exact absurd h h0
  · rcases hc with rfl | rfl
    · rw [show M - 2 * w = 2 ^ n - 1 - r.val by omega]; exact hS
    · omega
  · exact absurd h3 h1
  · rcases hc with rfl | rfl
    · omega
    · rw [show M - 2 * w = 2 ^ n - r.val by omega]; exact hS

/-! ### Theorem 9.2(ii) and (iii) -/

/-- **Theorem 9.2(ii)**: if a maximal window `(b, j)` deletes the leader of a nonzero representative
`r`, then `j ∣ n` (Lemma 3.3) and `r` lies in `⟨λ, λ̄⟩` (Lemma 3.1(ii)). -/
theorem block_of_del {n c w M b j : ℕ} (r : Rank n) (hc : c = 0 ∨ c = 1)
    (hMdef : M = 2 ^ n - 1 + 2 * c) (hrank : r.val + c = 2 * w) (hw : 2 * w ≤ M)
    (hL : IsLeader M (M - 2 * w)) (hrot : ∀ i, (rot1 n)^[i] r.val = 2 * sd M (2 ^ i * w) - c)
    (hpos : ∀ i, c = 1 → 1 ≤ sd M (2 ^ i * w)) (hm : IsMaxWin n b j)
    (hd : Del n b j (M - 2 * w)) :
    ∃ hjd : j ∣ n, ∃ hb : b < 2 ^ j,
      InSemigroup (grayWord r) (grayWord (⟨2 ^ j - 1 - b, by omega⟩ : Rank j)) := by
  obtain ⟨⟨hj2, hjn, hbo, hb3⟩, -, -⟩ := hm.goodWin
  have hjd : j ∣ n := by
    by_contra hjd
    have := not_leader_of_del hjd hm.isGood hjn hd
    rcases hc with rfl | rfl
    · exact this.1 (by convert hL using 2; omega)
    · exact this.2 (by convert hL using 2; omega)
  refine ⟨hjd, by omega, ?_⟩
  exact (inSemigroup_iff_window hj2 hjd hjn hbo hb3 r hc hMdef hrank hw hL hrot hpos).mpr
    (window_of_del hj2 hjd hjn hbo hb3 hc hMdef hd)

/-- **Theorem 9.2(iii)**, and the core of Lemma 12.1: a representative in `⟨λ, λ̄⟩` for an
admissible window `(a, d)` is deleted, so it is not a height-1 representative other than `0^n`
and the odd-rank `1^n`. -/
theorem not_h1_of_mem {n d a : ℕ} (hn3 : 3 ≤ n) (r : Rank n) (hrep : IsH1Rep r)
    (h0 : r.val ≠ 0) (h1 : 3 * (2 ^ n - r.val) ≠ 2 ^ n + 1) (hd2 : 2 ≤ d) (hdn : d < n)
    (ha : Odd a) (h3 : 3 * a < 2 ^ d)
    (hsem : InSemigroup (grayWord r) (grayWord (⟨2 ^ d - 1 - a, by omega⟩ : Rank d))) : False := by
  obtain ⟨c, w, M, hc, hMdef, hrank, -, hw, hL, hrot, hpos⟩ :=
    rank_data (by omega) r (hrep.isRep hn3) h0
  have hS := surv_of_h1rep r hrep h0 h1 hc hMdef hrank
  obtain ⟨hT, hR⟩ := (inSemigroup_iff_window hd2 hsem.2.1 hdn ha h3 r hc hMdef hrank hw hL hrot
    hpos).mp hsem
  have hE := enlDel_of_window_le hd2 hsem.2.1 hdn ha h3 r hc hMdef hrank hw hS.1 hT hR
  obtain ⟨b', j', hm, hle⟩ := exists_maxWin (⟨hd2, hdn, ha, h3⟩ : IsWin n a d)
  exact hS.2.2 ⟨b', j', hm, del_of_enlDel_good hm.goodWin (hE.mono hle)⟩

/-! ### Lemma 12.1 -/

/-- A representative `π` of length `d ≥ 2` other than `0^d` and the odd-rank `1^d` gives an
admissible window `(a, d)` whose semigroup is `⟨π, π̄⟩`: for even rank `π` is the block word, for
odd rank `π̄` is. -/
lemma window_of_rep {d : ℕ} (hd2 : 2 ≤ d) (π : Rank d) (hπ : IsRepresentativeRank π)
    (h0 : π.val ≠ 0) (h1 : 3 * (2 ^ d - π.val) ≠ 2 ^ d + 1) :
    ∃ a, ∃ _ : Odd a, ∃ h3 : 3 * a < 2 ^ d, ∀ {n : ℕ} (w : Word n),
      InSemigroup w (grayWord π) → InSemigroup w (grayWord (⟨2 ^ d - 1 - a,
          by omega⟩ : Rank d)) := by
  have hd1 : 1 ≤ d := by omega
  have hπl := π.isLt
  have hD4 : 4 ≤ 2 ^ d := four_le_two_pow hd2
  rcases (isRep_iff hd1 π).mp hπ with hz | ⟨hev, h2, hL'⟩ | ⟨hod, hL'⟩
  · exact absurd hz h0
  · have hMo : Odd (2 ^ d - 1) := by
      obtain ⟨P, hP, _⟩ := two_pow_eq_two_mul hd1; exact ⟨P - 1, by omega⟩
    obtain ⟨hao, ha3⟩ := hL'.bounds hMo
    refine ⟨2 ^ d - 1 - π.val, hao, by omega, fun w hsem => ?_⟩
    have : (⟨2 ^ d - 1 - (2 ^ d - 1 - π.val), by omega⟩ : Rank d) = π := Fin.ext (by simp; omega)
    rw [this]; exact hsem
  · have hMo : Odd (2 ^ d + 1) := by
      obtain ⟨P, hP, _⟩ := two_pow_eq_two_mul hd1; exact ⟨P, by omega⟩
    obtain ⟨hao, ha3⟩ := hL'.bounds hMo
    have hne' : 3 * (2 ^ d - π.val) ≠ 2 ^ d := fun h => three_not_dvd_two_pow d ⟨_, h.symm⟩
    refine ⟨2 ^ d - π.val, hao, by omega, fun w hsem => ?_⟩
    have hev' : Even (π.val - 1) := by obtain ⟨t, ht⟩ := hod; exact ⟨t, by omega⟩
    have hb := bar_grayWord hd1 (⟨π.val - 1, by omega⟩ : Rank d)
    have e : (⟨(π.val - 1) ^^^ 1, by
        rw [Nat.xor_one_of_even hev']; omega⟩ : Rank d) = π := by
      ext; simp only; rw [Nat.xor_one_of_even hev']; obtain ⟨t, ht⟩ := hod; omega
    have e2 : (⟨2 ^ d - 1 - (2 ^ d - π.val), by omega⟩ : Rank d) = ⟨π.val - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [e2, ← inSemigroup_bar_iff, hb]
    convert hsem using 2

lemma rot_gcd {n r k : ℕ} (hn : 1 ≤ n) (hr : r < 2 ^ n) (hk : 0 < k) (hkn : k < n)
    (h : (rot1 n)^[k] r = r) : (rot1 n)^[Nat.gcd k n] r = r := by
  have hg : Nat.gcd k n < n := lt_of_le_of_lt (Nat.gcd_le_left n hk) hkn
  obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_gcd (k := n) (n := k) hg
  have h1 : (rot1 n)^[k * t] r = r := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed h t
  rw [rot1_iterate_mod hn hr, ht] at h1
  exact h1

/-- `0^n` and the odd-rank constant `1^n` are fixed by `rot1`. -/
lemma rot1_fixed_of {n r : ℕ} (hr : r < 2 ^ n) (h : r = 0 ∨ 3 * (2 ^ n - r) = 2 ^ n + 1) :
    rot1 n r = r := by
  unfold rot1
  rcases h with h | h
  · subst h; simp
  · rw [min_eq_right (by omega)]; omega

/-- The ranks fixed by `rot1`. -/
lemma rot1_fixed_cases {n r : ℕ} (hr : r < 2 ^ n) (h : rot1 n r = r) :
    r = 0 ∨ 3 * (2 ^ n - r) = 2 ^ n + 1 ∨ (r % 2 = 0 ∧ 3 * r = 2 * 2 ^ n - 2) := by
  unfold rot1 at h
  rcases le_total r (2 ^ n - 1 - r) with h' | h'
  · rw [min_eq_left h'] at h; left; omega
  · rw [min_eq_right h'] at h; right; omega

/-- A prime of length `≥ 2` is not a constant word. -/
lemma prime_nonconst {n : ℕ} (hn : 2 ≤ n) (r : Rank n) (hpr : IsPrime r) :
    r.val ≠ 0 ∧ 3 * (2 ^ n - r.val) ≠ 2 ^ n + 1 := by
  have h1 : rot1 n r.val ≠ r.val := by
    intro h
    apply hpr.2 ⟨1, by omega⟩ (by simp)
    rw [rotate_eq_iff (by omega)]; simpa using h
  constructor
  · intro h; exact h1 (rot1_fixed_of r.isLt (Or.inl h))
  · intro h; exact h1 (rot1_fixed_of r.isLt (Or.inr h))

/-- A word fixed by the rotation by `g` has period `g`. -/
lemma letter_mod {n g : ℕ} (hg : 0 < g) (hgl : g < n) (W : Word n)
    (hfix : rotate ⟨g, hgl⟩ W = W) (p : ℕ) (hp : p < n) :
    W ⟨p, hp⟩ = W ⟨p % g, by have := Nat.mod_lt p hg; omega⟩ := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases Nat.lt_or_ge p g with h | h
    · exact word_congr _ _ _ (Nat.mod_eq_of_lt h).symm
    · have e := congrFun hfix ⟨p - g, by omega⟩
      simp only [rotate] at e
      rw [ih (p - g) (by omega) (by omega)] at e
      calc W ⟨p, hp⟩ = W ⟨(p - g + g) % n, Nat.mod_lt _ (by omega)⟩ :=
            word_congr _ _ _ (by rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hp])
        _ = _ := e
        _ = _ := word_congr _ _ _ (by rw [← Nat.mod_eq_sub_mod h])

/-- **The first statement of Lemma 12.1**: a word fixed by the rotation by `g ∣ n` is `β^(n/g)`
for a representative `β` of length `g`, namely its first `g` letters. -/
lemma power_rep {n g : ℕ} (hg : 0 < g) (hgn : g ∣ n) (hgl : g < n) (r : Rank n)
    (hrep : IsRepresentativeRank r) (hfix : rotate ⟨g, hgl⟩ (grayWord r) = grayWord r) :
    ∃ β : Rank g, IsRepresentativeRank β ∧ InSemigroup (grayWord r) (grayWord β) ∧
      ∀ t (ht : t < g), grayWord r ⟨t, by omega⟩ = grayWord β ⟨t, ht⟩ := by
  set β : Rank g := rk (fun t : Fin g => grayWord r ⟨t.val, by omega⟩) with hβ
  have hβw : ∀ t (ht : t < g), grayWord r ⟨t, by omega⟩ = grayWord β ⟨t, ht⟩ := by
    intro t ht; rw [hβ, grayWord_rk]
  have hmod := letter_mod hg hgl (grayWord r) hfix
  refine ⟨β, ?_, ⟨hg, hgn, fun _ => false, fun i => ?_⟩, hβw⟩
  · intro s ⟨k, hk⟩
    by_contra hlt
    push Not at hlt
    set R2 : Rank n := rk (rotate ⟨k.val, by omega⟩ (grayWord r)) with hR2
    have hR2le : R2 ≤ r := hrep R2 ⟨⟨k.val, by omega⟩, by rw [hR2, grayWord_rk]⟩
    have hR2w : ∀ t (ht : t < g), grayWord R2 ⟨t, by omega⟩ = grayWord s ⟨t, ht⟩ := by
      intro t ht
      rw [hR2, grayWord_rk, hk]
      simp only [rotate]
      rw [hmod, ← hβw _ (Nat.mod_lt _ hg)]
      exact word_congr _ _ _ (Nat.mod_mod_of_dvd _ hgn)
    exact absurd hR2le (not_le.mpr (lt_of_prefix_lt hgl.le r R2 β s hβw hR2w hlt))
  · simp only [Bool.false_eq_true, ite_false]
    rw [hmod, hβw]

/-- **Lemma 12.1**: a height-1 representative other than `0^n` and the odd-rank `1^n` is fixed by
no nontrivial rotation. -/
theorem h1rep_aperiodic {n : ℕ} (hn3 : 3 ≤ n) (r : Rank n) (hrep : IsH1Rep r)
    (h0 : r.val ≠ 0) (h1 : 3 * (2 ^ n - r.val) ≠ 2 ^ n + 1) (k : Fin n) (hk : k.val ≠ 0) :
    rotate k (grayWord r) ≠ grayWord r := by
  have hn1 : 1 ≤ n := by omega
  have hr := r.isLt
  -- the rotation by one fixes no such word
  have hnc : rot1 n r.val ≠ r.val := by
    intro hg
    rcases rot1_fixed_cases r.isLt hg with h | h | ⟨hev, h3⟩
    · exact h0 h
    · exact h1 h
    · -- the even-rank constant `1^n`: its leader `(2^n - 1)/3` is deleted by `(1, 2)`
      have hN8 : 8 ≤ 2 ^ n := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn3
      rcases hrep with h | ⟨_, _, hS⟩ | ⟨⟨u, hu⟩, _⟩
      · exact h0 h
      · apply hS.2.2
        refine del_maximal (window_one_two hn3) ⟨hS.1, ?_, ?_⟩
        · unfold wT wR; norm_num
          have : ((3 * (2 ^ n - 1 - r.val) : ℕ) : ℝ) = ((2 ^ n - 1 : ℕ) : ℝ) := by
            congr 1; omega
          push_cast [Nat.one_le_two_pow, show r.val ≤ 2 ^ n - 1 by omega] at this
          have : (8 : ℝ) ≤ 2 ^ n := by exact_mod_cast hN8
          push_cast [show r.val ≤ 2 ^ n - 1 by omega, Nat.one_le_two_pow]
          linarith
        · unfold wR; norm_num
          have : ((3 * (2 ^ n - 1 - r.val) : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
            exact_mod_cast hS.2.1
          push_cast [show r.val ≤ 2 ^ n - 1 by omega, Nat.one_le_two_pow] at this ⊢
          linarith
      · omega
  intro hrot
  rw [rotate_eq_iff hn1] at hrot
  have hg := rot_gcd hn1 r.isLt (Nat.pos_of_ne_zero hk) k.isLt hrot
  set g := Nat.gcd k.val n
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hk)
  have hgd : g ∣ n := Nat.gcd_dvd_right _ _
  have hgn : g < n := lt_of_le_of_lt (Nat.gcd_le_left n (Nat.pos_of_ne_zero hk)) k.isLt
  rcases Nat.lt_or_ge g 2 with hg1 | hg2
  · rw [show g = 1 by omega, Function.iterate_one] at hg
    exact hnc hg
  -- `r = β^(n/g)` for a representative `β`, which is not constant since `r` is not
  have hfix : rotate ⟨g, hgn⟩ (grayWord r) = grayWord r := (rotate_eq_iff hn1 r _).mpr hg
  obtain ⟨β, hβ, hsem, hβw⟩ := power_rep hg0 hgd hgn r (hrep.isRep hn3) hfix
  have hβc : β.val ≠ 0 ∧ 3 * (2 ^ g - β.val) ≠ 2 ^ g + 1 := by
    by_contra hβc
    have hβfix : rotate ⟨1, by omega⟩ (grayWord β) = grayWord β :=
      (rotate_eq_iff (by omega) β _).mpr (by
        rw [Function.iterate_one]
        exact rot1_fixed_of β.isLt (by tauto))
    apply hnc
    have := (rotate_eq_iff hn1 r ⟨1, by omega⟩).mp (by
      funext i
      obtain ⟨p, hp⟩ := i
      simp only [rotate]
      rw [letter_mod hg0 hgn _ hfix, letter_mod hg0 hgn _ hfix p hp,
        hβw _ (Nat.mod_lt _ hg0), hβw _ (Nat.mod_lt _ hg0),
        ← congrFun hβfix ⟨p % g, Nat.mod_lt _ hg0⟩]
      simp only [rotate]
      exact word_congr _ _ _ (by
        rw [Nat.mod_mod_of_dvd _ hgd, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < g by omega)]))
    simpa using this
  obtain ⟨a, ha, h3, hab⟩ := window_of_rep hg2 β hβ hβc.1 hβc.2
  exact not_h1_of_mem hn3 r hrep h0 h1 hg2 hgn ha h3 (hab _ hsem)

end GrayNecklaces
