module

public import GrayNecklaces.Windows.Renormalization

/-!
# Leaders at the ends, and no crossing

Paper Lemmas 4.2 and 4.3. For a good window (`Windows/Good.lean`) the substitution lemma gives the
leaders at its two ends (`good_ends`, Lemma 4.2), and these show that good windows never cross
(`no_cross`, Lemma 4.3).
-/

@[expose] public section

namespace GrayNecklaces

lemma repeatBlock_odd {j x m : ℕ} (hj : 1 ≤ j) (hx : Odd x) (hm : 1 ≤ m) :
    Odd (repeatBlock j x m) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [repeatBlock]
  exact Even.add_odd ((Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right _) hx

lemma repeatBlock_even {j x : ℕ} (hj : 1 ≤ j) (hx : Even x) (m : ℕ) :
    Even (repeatBlock j x m) := by
  cases m with
  | zero => simp [repeatBlock]
  | succ m => simp only [repeatBlock]; exact ((Nat.even_pow.mpr ⟨even_two,
      by omega⟩).mul_right _).add hx

lemma two_pow_sub_one_pos {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < 2 ^ k - 1 := by
  have : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith

lemma wR_pos' {a k : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) : 0 < wR a k := by
  unfold wR; have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  exact div_pos (by linarith) (two_pow_sub_one_pos hk)

/-- The repeated block `w^m` is `R (2^{mk} - 1)`. -/
lemma repeat_real {k a m : ℕ} (hk : 1 ≤ k) :
    ((repeatBlock k a m : ℕ) : ℝ) = wR a k * (2 ^ (k * m) - 1) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (repeatBlock_mul (j := k) (x := a) m)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow,
    Nat.cast_sub Nat.one_le_two_pow] at h
  push_cast at h
  unfold wR
  have hX := two_pow_sub_one_pos hk
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hX.ne']; linarith

/-- The rank `2^m - 1` spells `1 0^{m-1}`. -/
lemma grayWord_top {m : ℕ} (hm : 1 ≤ m) (q : Fin m) :
    grayWord (⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩ : Rank m) q =
      decide (q.val = 0) := by
  rw [grayWord_apply, testBit_gcode]
  have hb : ∀ t, (2 ^ m - 1).testBit t = decide (t < m) := fun t => by
    rw [Nat.testBit_two_pow_sub_one]
  rw [hb, hb]
  by_cases h : q.val = 0
  · simp [h]; omega
  · simp [h]; omega

/-- The top rank `2^m - 1` and the zero rank are representatives. -/
lemma isRep_top {m : ℕ} : IsRepresentativeRank
    (⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩ : Rank m) :=
  fun s _ => by have := s.isLt; change s.val ≤ 2 ^ m - 1; omega

lemma isRep_zero {m : ℕ} (hm : 1 ≤ m) : IsRepresentativeRank (⟨0, Nat.two_pow_pos m⟩ : Rank m) := by
  intro s ⟨c, hc⟩
  have : grayWord s = grayWord (⟨0, Nat.two_pow_pos m⟩ : Rank m) := by
    rw [hc]; funext i; simp only [rotate]; rw [grayWord_zero hm, grayWord_zero hm]
  exact (grayWord_injective m this).le

/-- **Leaders at the ends of a good window** (paper Lemma 4.2, `m ≥ 2`): `λ^m` and `λ̄ λ^{m-1}`
are representatives, with leaders `repeatBlock k a m` modulo `2^{km} - 1` and
`a 2^{k(m-1)} - repeatBlock k a (m - 1)` modulo `2^{km} + 1`. -/
theorem good_ends {a k m : ℕ} (g : IsGood a k) (hm : 2 ≤ m) :
    IsLeader (2 ^ (k * m) - 1) (repeatBlock k a m) ∧
      IsLeader (2 ^ (k * m) + 1) (a * 2 ^ (k * m - k) - repeatBlock k a (m - 1)) := by
  have hk1 : 1 ≤ k := by have := g.1; omega
  have h4 := g.four_le
  have h3 := g.2.2.1
  set n := k * m with hn
  have hkn : k ∣ n := Dvd.intro m rfl
  have hnk : n / k = m := Nat.mul_div_cancel_left m (by omega)
  have hkn' : k < n := by rw [hn]; nlinarith
  set ρ := blockRank a k with hρdef
  have hρv : ρ.val = 2 ^ k - 1 - a := rfl
  have hrep := g.rep
  have hbar := g.barPrime
  have hev := g.even
  have hD : 0 < 2 ^ k - 1 := by omega
  -- `repeatBlock k ρ m + repeatBlock k a m = 2^n - 1`
  have hsum : repeatBlock k ρ.val m + repeatBlock k a m = 2 ^ n - 1 := by
    have e1 := repeatBlock_mul (j := k) (x := ρ.val) m
    have e2 := repeatBlock_mul (j := k) (x := a) m
    have e3 : (repeatBlock k ρ.val m + repeatBlock k a m) * (2 ^ k - 1) =
        (2 ^ n - 1) * (2 ^ k - 1) := by
      rw [Nat.add_mul, e1, e2, ← Nat.add_mul, hρv, show 2 ^ k - 1 - a + a = 2 ^ k - 1 by omega,
        hn, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right hD e3
  have hpos2 : 2 ≤ 2 ^ n :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hρ2 : 2 ≤ ρ.val := by rw [hρv]; omega
  constructor
  · -- `λ^m`
    have hR : repeatBlock k ρ.val (n / k) < 2 ^ n := by rw [hnk]; omega
    have hw := grayWord_repeat hk1 hkn ρ hev hR
    have hz : (fun _ : Fin (n / k) => false) = grayWord (⟨0,
        Nat.two_pow_pos _⟩ : Rank (n / k)) := by
      funext i; rw [grayWord_zero (by rw [hnk]; omega)]
    rw [hz] at hw
    have hr := isRep_substitute hk1 hkn hkn' ρ hev hrep hbar _ _ hw
      (isRep_zero (by rw [hnk]; omega))
    rcases (isRep_iff (by omega) _).mp hr with h0 | ⟨-, -, hL⟩ | ⟨hod, -⟩
    · dsimp only at h0; rw [hnk] at h0
      have e := repeatBlock_mul (j := k) (x := ρ.val) m
      rw [h0, zero_mul] at e
      have h2 : 2 ≤ 2 ^ (k * m) := hpos2
      exact absurd e.symm (Nat.mul_ne_zero (by omega) (by omega))
    · have e : 2 ^ n - 1 - (⟨repeatBlock k ρ.val (n / k),
        hR⟩ : Rank n).val = repeatBlock k a m := by
        change 2 ^ n - 1 - repeatBlock k ρ.val (n / k) = _
        rw [hnk]; omega
      rwa [e] at hL
    · dsimp only at hod; rw [hnk] at hod
      exact absurd (repeatBlock_even hk1 hev m) (by rwa [Nat.not_even_iff_odd])
  · -- `λ̄ λ^{m-1}`
    have hnk' : n - k = k * (m - 1) := by rw [hn, Nat.mul_sub, mul_one]
    have hrbl : repeatBlock k a (m - 1) < 2 ^ (n - k) := by
      rw [hnk']; exact repeatBlock_lt (by omega) (m - 1)
    have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add]; congr 1; omega
    have ha' : 2 ^ k - 1 - ρ.val = a := by omega
    have e1 : 2 ^ (n - k) * (ρ.val + 1) + a * 2 ^ (n - k) = 2 ^ n := by
      rw [hpow, mul_comm a, ← Nat.mul_add, show ρ.val + 1 + a = 2 ^ k by omega, mul_comm]
    have haQ : 2 ^ (n - k) ≤ a * 2 ^ (n - k) := Nat.le_mul_of_pos_left _ g.2.1.pos
    have hR : 2 ^ (n - k) * (ρ.val + 1) + repeatBlock k (2 ^ k - 1 - ρ.val) (n / k - 1) < 2 ^ n :=
        by
      rw [ha', hnk]; omega
    have hw := grayWord_first hk1 hkn hkn' ρ hev hR
    have ht : (fun q : Fin (n / k) => decide (q.val = 0)) =
        grayWord (⟨2 ^ (n / k) - 1, by have := Nat.one_le_two_pow (n := n / k); omega⟩ :
          Rank (n / k)) := by
      funext q; rw [grayWord_top (by rw [hnk]; omega)]
    rw [ht] at hw
    have hr := isRep_substitute hk1 hkn hkn' ρ hev hrep hbar _ _ hw isRep_top
    have hQ : 0 < 2 ^ (n - k) * (ρ.val + 1) := by positivity
    rcases (isRep_iff (by omega) _).mp hr with h0 | ⟨hev', -⟩ | ⟨-, hL⟩
    · dsimp only at h0; omega
    · exfalso; dsimp only at hev'
      rw [ha', hnk] at hev'
      have ho := repeatBlock_odd (j := k) (x := a) hk1 g.2.1 (by omega : 1 ≤ m - 1)
      have he : Even (2 ^ (n - k) * (ρ.val + 1)) :=
        (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right _
      exact (Nat.not_even_iff_odd.mpr (he.add_odd ho)) hev'
    · dsimp only at hL
      rw [ha', hnk] at hL
      rwa [show 2 ^ n - (2 ^ (n - k) * (ρ.val + 1) + repeatBlock k a (m - 1)) =
        a * 2 ^ (n - k) - repeatBlock k a (m - 1) by omega] at hL

/-- The top leader as a real number: `a 2^{k(m-1)} - repeatBlock k a (m-1) = 2^{km} T + R`. -/
lemma top_real {k a m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ((a * 2 ^ (k * m - k) - repeatBlock k a (m - 1) : ℕ) : ℝ) =
      2 ^ (k * m) * wT a k + wR a k := by
  have hrb := repeat_real (k := k) (a := a) (m := m - 1) hk
  have hle : repeatBlock k a (m - 1) ≤ a * 2 ^ (k * m - k) := by
    have e := repeatBlock_mul (j := k) (x := a) (m - 1)
    have hD : 0 < 2 ^ k - 1 := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    rw [show k * m - k = k * (m - 1) by rw [Nat.mul_sub, mul_one]]
    calc repeatBlock k a (m - 1) ≤ repeatBlock k a (m - 1) * (2 ^ k - 1) :=
          Nat.le_mul_of_pos_right _ hD
      _ = a * (2 ^ (k * (m - 1)) - 1) := e
      _ ≤ a * 2 ^ (k * (m - 1)) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [Nat.cast_sub hle, hrb]
  push_cast
  have hX1 := two_pow_sub_one_pos hk
  have hp : (2 : ℝ) ^ (k * m) = 2 ^ k * 2 ^ (k * (m - 1)) := by
    rw [← pow_add]; congr 1
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp; ring
  rw [show k * m - k = k * (m - 1) by rw [Nat.mul_sub, mul_one], hp]
  unfold wT wR
  have hX0 : (0 : ℝ) < 2 ^ k := by positivity
  field_simp
  ring

lemma exists_large {ε : ℝ} (hε : 0 < ε) (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∃ N, 1 ≤ N ∧ 1 < 2 ^ (k * (1 + j * N)) * ε := by
  obtain ⟨N0, hN0⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N0 + 1, by omega, ?_⟩
  have hle : N0 ≤ k * (1 + j * (N0 + 1)) := by
    have h' : N0 + 1 ≤ j * (N0 + 1) := Nat.le_mul_of_pos_left _ hj
    have h'' : 1 + j * (N0 + 1) ≤ k * (1 + j * (N0 + 1)) := Nat.le_mul_of_pos_left _ hk
    omega
  have h2 : (2 : ℝ) ^ N0 ≤ 2 ^ (k * (1 + j * (N0 + 1))) := pow_le_pow_right₀ (by norm_num) hle
  rw [div_lt_iff₀ hε] at hN0
  nlinarith

/-- **(B)** Two good windows never cross. -/
theorem no_cross {a1 k1 a2 k2 : ℕ} (g1 : IsGood a1 k1) (g2 : IsGood a2 k2)
    (h1 : wT a1 k1 < wT a2 k2) (h2 : wT a2 k2 < wR a1 k1) (h3 : wR a1 k1 < wR a2 k2) : False := by
  obtain ⟨hk1, ho1, h31, -⟩ := id g1
  obtain ⟨hk2, ho2, h32, -⟩ := id g2
  have hR1 := wR_le_third (by omega : 1 ≤ k1) h31
  have hR2 := wR_le_third (by omega : 1 ≤ k2) h32
  have hR1p := wR_pos' (by omega : 1 ≤ k1) ho1.pos
  have hR2p := wR_pos' (by omega : 1 ≤ k2) ho2.pos
  by_cases hkk : k1 = k2
  · subst hkk
    have hX1 := two_pow_sub_one_pos (by omega : 1 ≤ k1)
    have hX4 := two_pow_ge_four hk1
    have ha : (a1 : ℝ) < a2 := by
      unfold wR at h3; exact (div_lt_div_iff_of_pos_right hX1).mp h3
    have ha' : (a1 : ℝ) + 1 ≤ a2 := by
      have : a1 + 1 ≤ a2 := by exact_mod_cast ha
      exact_mod_cast this
    have h3a : (3 : ℝ) * a1 + 1 ≤ 2 ^ k1 := by exact_mod_cast h31
    have key : (a2 : ℝ) * (2 ^ k1 - 2) < a1 * 2 ^ k1 := by
      have e1 : wT a2 k1 = a2 * (2 ^ k1 - 2) / (2 ^ k1 * (2 ^ k1 - 1)) := by
        unfold wT wR; field_simp
      have e2 : wR a1 k1 = a1 * 2 ^ k1 / (2 ^ k1 * (2 ^ k1 - 1)) := by
        unfold wR; field_simp
      rw [e1, e2] at h2
      exact (div_lt_div_iff_of_pos_right (by positivity)).mp h2
    nlinarith
  by_cases hdv : k2 ∣ k1
  · -- `k2 < k1`: approximate `T₂` from above by the leader of (L_T)
    have hlt : k2 < k1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdv) (Ne.symm hkk)
    obtain ⟨N, hN1, hbig⟩ := exists_large (sub_pos.mpr h2) k1 k2 (by omega) (by omega)
    set m := 1 + k1 * N with hm
    set p := k2 * m with hp
    have hm1 : 1 ≤ m := by omega
    have hpe : p = k2 + k1 * (N * k2) := by rw [hp, hm]; ring
    have hkp : ¬ k1 ∣ p := by
      rw [hpe]; intro h
      have := (Nat.dvd_add_left (Dvd.intro _ rfl)).mp h
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have hk1p : k1 < p := by rw [hpe]; nlinarith
    have hm2 : 2 ≤ m := by rw [hm]; nlinarith
    have hlead := (good_ends g2 hm2).2
    have hodd := (IsLeader.bounds (Even.add_one (Nat.even_pow.mpr ⟨even_two, by omega⟩)) hlead).1
    have hd : Del p a1 k1 (a2 * 2 ^ (k2 * m - k2) - repeatBlock k2 a2 (m - 1)) := by
      refine ⟨hodd, ?_, ?_⟩
      · rw [top_real (by omega) hm1, ← hp]
        have : (0 : ℝ) < 2 ^ p := by positivity
        nlinarith [mul_lt_mul_of_pos_left h1 this]
      · rw [top_real (by omega) hm1, ← hp]
        nlinarith
    exact (not_leader_of_del hkp g1 hk1p hd).2 (by rw [hp]; exact hlead)
  · -- `k2 ∤ k1`: approximate `R₁` from below by the leader of (L_R)
    obtain ⟨N, hN1, hbig⟩ := exists_large (sub_pos.mpr h2) k2 k1 (by omega) (by omega)
    set m := 1 + k2 * N with hm
    set p := k1 * m with hp
    have hm1 : 1 ≤ m := by omega
    have hpe : p = k1 + k2 * (N * k1) := by rw [hp, hm]; ring
    have hkp : ¬ k2 ∣ p := by
      rw [hpe]; intro h
      exact hdv ((Nat.dvd_add_left (Dvd.intro _ rfl)).mp h)
    have hk2p : k2 < p := by rw [hpe]; nlinarith
    have hm2 : 2 ≤ m := by rw [hm]; nlinarith
    have hlead := (good_ends g1 hm2).1
    have hd : Del p a2 k2 (repeatBlock k1 a1 m) := by
      refine ⟨repeatBlock_odd (by omega) ho1 hm1, ?_, ?_⟩
      · rw [repeat_real (by omega), ← hp]
        nlinarith
      · rw [repeat_real (by omega), ← hp]
        have : (0 : ℝ) < 2 ^ p := by positivity
        nlinarith [mul_lt_mul_of_pos_left h3 this]
    exact (not_leader_of_del hkp g2 hk2p hd).1
      (by rw [hp]; exact hlead)

end GrayNecklaces
