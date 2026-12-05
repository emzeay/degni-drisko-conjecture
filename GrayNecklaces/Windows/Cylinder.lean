module

public import GrayNecklaces.Words.Substitution
public import GrayNecklaces.Windows.Deletion

/-!
# The cylinder lemma

Paper Lemma 3.1. For an admissible window `(a, k)` with block word `λ`, if the leader point `x` of a
representative lies in the open window, every rotation of its word by a multiple of `k` begins with
`λ` or `λ̄` (`cyl_rot`). For `k ∣ n` the word lies in `⟨λ, λ̄⟩` exactly when `x` lies in `(T, R]`
(`inSemigroup_iff_window`), and this matches deletion by the window (`window_of_del`,
`enlDel_of_window_le`) and a rank interval (`contig_int`). The `k`-fold doubling acts on the rank
cylinder as the tent map `X ↦ |B X - a|` (`tent_step`).
-/

@[expose] public section

namespace GrayNecklaces

/-- The orbit of a minimal window point stays in the window at multiples of `k`
(the first step of `renorm`). -/
lemma orbit_stay {k a : ℕ} (hk : 1 ≤ k) (ha : 0 < a) (h3 : 3 * a < 2 ^ k) {x : ℝ}
    (hT : wT a k < x) (hR : x < wR a k) (hK : ∀ j, x ≤ nint (2 ^ j * x)) :
    ∀ m : ℕ, wT a k < nint (2 ^ (m * k) * x) ∧ nint (2 ^ (m * k) * x) < wR a k := by
  set B : ℝ := 2 ^ k
  set R := wR a k
  have hB : (2 : ℝ) ≤ B := by
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk; simpa [B] using this
  have hR3 : 3 * R ≤ 1 := three_wR_le hk h3
  have hReq : R = a / B + R / B := wR_eq hk
  have hTeq : wT a k = a / B - R / B := wT_eq hk
  have hRpos : 0 < R := wR_pos ha hk
  have hT0 : 0 ≤ wT a k := by
    unfold wT; apply mul_nonneg hRpos.le
    rw [sub_nonneg, div_le_one (by positivity)]; exact hB
  have hBpos : 0 < B := by positivity
  intro n
  induction n with
  | zero =>
    simp only [zero_mul, pow_zero, one_mul]
    rw [nint_of_mem (by linarith) (by linarith)]; exact ⟨hT, hR⟩
  | succ n ih =>
    set z := nint (2 ^ (n * k) * x)
    have hstep : nint (2 ^ ((n + 1) * k) * x) = nint (B * z) := by
      rw [show (n + 1) * k = k + n * k by ring, pow_add, mul_assoc,
        ← nint_pow_mul_nint k (2 ^ (n * k) * x)]
    rw [hstep]
    have hBz1 : B * z - a < R := by
      have : z < a / B + R / B := by rw [← hReq]; exact ih.2
      have := mul_lt_mul_of_pos_left this hBpos
      field_simp at this; linarith
    have hBz2 : -(R) < B * z - a := by
      have : a / B - R / B < z := by rw [← hTeq]; exact ih.1
      have := mul_lt_mul_of_pos_left this hBpos
      field_simp at this; linarith
    have habs : |B * z - (a : ℤ)| < R := by
      push_cast; rw [abs_lt]; exact ⟨hBz2, hBz1⟩
    rw [nint_eq_abs_sub (n := a) (by linarith)]
    refine ⟨?_, habs⟩
    have := hK ((n + 1) * k)
    rw [hstep, nint_eq_abs_sub (n := a) (by linarith)] at this
    linarith

/-- On the closed window, `nint (2^k z) = |2^k z - a|`. -/
lemma nint_pow_mul_win {k a : ℕ} (hk : 1 ≤ k) (h3 : 3 * a < 2 ^ k) {z : ℝ}
    (hT : wT a k ≤ z) (hR : z ≤ wR a k) :
    nint (2 ^ k * z) = |2 ^ k * z - a| := by
  have hR3 : 3 * wR a k ≤ 1 := three_wR_le hk h3
  have hReq : wR a k = a / 2 ^ k + wR a k / 2 ^ k := wR_eq hk
  have hTeq : wT a k = a / 2 ^ k - wR a k / 2 ^ k := wT_eq hk
  have hBpos : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : (2 : ℝ) ^ k * z ≤ a + wR a k := by
    have : z ≤ a / 2 ^ k + wR a k / 2 ^ k := by rw [← hReq]; exact hR
    have := mul_le_mul_of_nonneg_left this hBpos.le
    field_simp at this; linarith
  have h2 : (a : ℝ) - wR a k ≤ 2 ^ k * z := by
    have : a / 2 ^ k - wR a k / 2 ^ k ≤ z := by rw [← hTeq]; exact hT
    have := mul_le_mul_of_nonneg_left this hBpos.le
    field_simp at this; linarith
  have := nint_eq_abs_sub (y := 2 ^ k * z) (n := a) (by
    push_cast; rw [abs_le]; constructor <;> linarith)
  simpa using this

end GrayNecklaces

namespace GrayNecklaces

/-- The center of the rank cylinder of the window `(a, k)`. -/
noncomputable def ystar (a k : ℕ) : ℝ := (2 ^ k - a) / (2 * 2 ^ k)

lemma half_step {k a : ℕ} (hk : 1 ≤ k) (ha : Odd a) {Y : ℝ}
    (hY : |Y - ystar a k| ≤ 1 / (2 * 2 ^ k)) :
    nint (2 ^ k * Y) = 1 / 2 - 2 ^ k * |Y - ystar a k| := by
  obtain ⟨c, rfl⟩ := ha
  have hBr : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have e : (2 : ℝ) ^ k * Y = (((2 ^ (k - 1) : ℤ) - c - 1 : ℤ) : ℝ) + 1 / 2 +
      2 ^ k * (Y - ystar (2 * c + 1) k) := by
    unfold ystar; push_cast; rw [hBr]; field_simp; ring
  rw [e, nint_half_add]
  · rw [abs_mul, abs_of_pos hpos]
  · rw [abs_mul, abs_of_pos hpos]
    calc 2 ^ k * |Y - ystar (2 * c + 1) k| ≤ 2 ^ k * (1 / (2 * 2 ^ k)) := by gcongr
      _ = 1 / 2 := by field_simp

lemma two_ystar {k a : ℕ} : 2 * ystar a k = 1 - a / 2 ^ k := by
  unfold ystar; have : (0 : ℝ) < 2 ^ k := by positivity
  field_simp

/-- The tent step in the window coordinate `X = 1 - 2Y`. -/
lemma tent_step {k a : ℕ} (hk : 1 ≤ k) (ha : Odd a) {Y : ℝ}
    (hY : |Y - ystar a k| ≤ 1 / (2 * 2 ^ k)) :
    1 - 2 * nint (2 ^ k * Y) = |2 ^ k * (1 - 2 * Y) - a| := by
  rw [half_step hk ha hY]
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have : (2 : ℝ) ^ k * (1 - 2 * Y) - a = -(2 * 2 ^ k * (Y - ystar a k)) := by
    have := two_ystar (a := a) (k := k)
    have e : (a : ℝ) = 2 ^ k * (1 - 2 * ystar a k) := by
      rw [this]; field_simp; ring
    rw [e]; ring
  rw [this, abs_neg, abs_mul, abs_mul, abs_of_pos hpos]; norm_num; ring

/-- **Orbits that stay in the cylinder lie in the closed window.** -/
lemma window_of_cyl {k a : ℕ} (hk : 1 ≤ k) (ha : Odd a) (h3 : 3 * a < 2 ^ k) (Y : ℕ → ℝ)
    (hrec : ∀ j, Y (j + 1) = nint (2 ^ k * Y j))
    (hcyl : ∀ j, |Y j - ystar a k| ≤ 1 / (2 * 2 ^ k)) :
    wT a k ≤ 1 - 2 * Y 0 ∧ 1 - 2 * Y 0 ≤ wR a k := by
  set X : ℕ → ℝ := fun j => 1 - 2 * Y j with hXdef
  set B : ℝ := 2 ^ k
  have hBpos : (0 : ℝ) < B := by positivity
  have hB2 : (2 : ℝ) ≤ B := by
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk; simpa [B] using this
  have hXs : ∀ j, X (j + 1) = |B * X j - a| := by
    intro j; simp only [hXdef]; rw [hrec j]; exact tent_step hk ha (hcyl j)
  have hbd : ∀ j, X j ≤ 1 := by
    intro j
    have h := hcyl j
    have h2 := two_ystar (a := a) (k := k)
    rw [abs_le] at h
    simp only [hXdef]
    have : (a : ℝ) / B ≤ 1 / 3 := by
      rw [div_le_iff₀ hBpos]
      have : ((3 * a : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at this; simp only [B]; linarith
    have : 1 / (2 * B) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [h.1]
  have hReq : wR a k = a / B + wR a k / B := wR_eq hk
  have hTeq : wT a k = a / B - wR a k / B := wT_eq hk
  have hRpos : 0 < wR a k := wR_pos ha.pos hk
  have hBR : B * wR a k - a = wR a k := by
    rw [hReq]; field_simp; ring_nf; field_simp at hReq ⊢; linarith
  have hBT : B * wT a k = a - wR a k := by
    rw [hTeq]; field_simp
  -- above the window, the distance to `wR` grows by `B`
  have hgrow : ∀ j, wR a k < X j → ∀ t, X (j + t) - wR a k = B ^ t * (X j - wR a k) := by
    intro j hj t
    induction t with
    | zero => simp
    | succ t ih =>
      have hpos : wR a k < X (j + t) := by
        have : 0 < B ^ t * (X j - wR a k) := by
          apply mul_pos (by positivity); linarith
        linarith
      have hc : a / B < X (j + t) := by
        have : 0 < wR a k / B := by positivity
        linarith
      have hnn : 0 ≤ B * X (j + t) - a := by
        have := mul_lt_mul_of_pos_left hc hBpos
        field_simp at this; linarith
      rw [show j + (t + 1) = j + t + 1 by ring, hXs, abs_of_nonneg hnn, pow_succ]
      have : B * X (j + t) - a - wR a k = B * (X (j + t) - wR a k) := by linarith
      rw [this, ih]; ring
  have hnot : ∀ j, ¬ wR a k < X j := by
    intro j hj
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / (X j - wR a k)) (by linarith : (1:ℝ) < B)
    have e := hgrow j hj t
    have := hbd (j + t)
    rw [div_lt_iff₀ (by linarith)] at ht
    nlinarith [hRpos]
  refine ⟨?_, not_lt.mp (hnot 0)⟩
  by_contra hlt
  push Not at hlt
  apply hnot 1
  rw [hXs 0]
  have hneg : B * X 0 - a < 0 := by
    have := mul_lt_mul_of_pos_left hlt hBpos
    linarith
  rw [abs_of_neg hneg]
  have := mul_lt_mul_of_pos_left hlt hBpos
  linarith

/-- The two endpoints both map to `wR`. -/
lemma tent_endpoints {k a : ℕ} (hk : 1 ≤ k) (ha : 0 < a) :
    |2 ^ k * wR a k - a| = wR a k ∧ |2 ^ k * wT a k - a| = wR a k := by
  have hReq : wR a k = a / 2 ^ k + wR a k / 2 ^ k := wR_eq hk
  have hTeq : wT a k = a / 2 ^ k - wR a k / 2 ^ k := wT_eq hk
  have hRpos : 0 < wR a k := wR_pos ha hk
  have hBpos : (0 : ℝ) < 2 ^ k := by positivity
  constructor
  · have : (2 : ℝ) ^ k * wR a k - a = wR a k := by
      conv_lhs => rw [hReq]
      field_simp; ring
    rw [this, abs_of_pos hRpos]
  · have : (2 : ℝ) ^ k * wT a k - a = -wR a k := by
      rw [hTeq]; field_simp; ring
    rw [this, abs_neg, abs_of_pos hRpos]

/-- **Window points stay in the window, in rank coordinates.** If `x` is a minimal window point
and `Y 0 = (1 - x)/2`, then every `Y j` equals `(1 - nint (2^(jk) x))/2`. -/
lemma cyl_of_window {k a : ℕ} (hk : 1 ≤ k) (ha : Odd a) (h3 : 3 * a < 2 ^ k) {x : ℝ}
    (hT : wT a k < x) (hR : x < wR a k) (hK : ∀ j, x ≤ nint (2 ^ j * x)) (Y : ℕ → ℝ)
    (hrec : ∀ j, Y (j + 1) = nint (2 ^ k * Y j)) (h0 : Y 0 = (1 - x) / 2) :
    ∀ j, Y j = (1 - nint (2 ^ (j * k) * x)) / 2 ∧
      wT a k < nint (2 ^ (j * k) * x) ∧ nint (2 ^ (j * k) * x) < wR a k := by
  have stay := orbit_stay hk ha.pos h3 hT hR hK
  have hR3 : 3 * wR a k ≤ 1 := three_wR_le hk h3
  have hReq : wR a k = a / 2 ^ k + wR a k / 2 ^ k := wR_eq hk
  have hTeq : wT a k = a / 2 ^ k - wR a k / 2 ^ k := wT_eq hk
  have hBpos : (0 : ℝ) < 2 ^ k := by positivity
  have h2 := two_ystar (a := a) (k := k)
  intro j
  induction j with
  | zero =>
    refine ⟨?_, stay 0⟩
    rw [h0]; simp only [zero_mul, pow_zero, one_mul]
    have hT0 : (0 : ℝ) ≤ wT a k := by
      unfold wT; apply mul_nonneg (wR_pos ha.pos hk).le
      rw [sub_nonneg, div_le_one hBpos]
      have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk; simpa using this
    rw [nint_of_mem (by linarith) (by linarith)]
  | succ j ih =>
    refine ⟨?_, stay (j + 1)⟩
    obtain ⟨hYj, hlo, hhi⟩ := ih
    set z := nint (2 ^ (j * k) * x)
    have hcyl : |Y j - ystar a k| ≤ 1 / (2 * 2 ^ k) := by
      rw [hYj]
      have : (1 - z) / 2 - ystar a k = -(z - a / 2 ^ k) / 2 := by linarith
      rw [this, abs_div, abs_neg, abs_two, div_le_iff₀ (by norm_num)]
      rw [abs_le]
      have : wR a k / 2 ^ k ≤ 1 / (2 * 2 ^ k) * 2 := by
        rw [div_le_iff₀ hBpos]; field_simp; linarith
      constructor <;> linarith
    have hnext : nint (2 ^ ((j + 1) * k) * x) = |2 ^ k * z - a| := by
      rw [show (j + 1) * k = k + j * k by ring, pow_add, mul_assoc,
        ← nint_pow_mul_nint k (2 ^ (j * k) * x)]
      exact nint_pow_mul_win hk h3 hlo.le hhi.le
    rw [hrec j, hnext]
    have := tent_step hk ha hcyl
    rw [hYj] at this ⊢
    have e : (1 : ℝ) - 2 * ((1 - z) / 2) = z := by ring
    rw [e] at this
    linarith

/-- Integer cylinder bounds give the real cylinder. -/
lemma cyl_real {B q a c u M : ℝ} (hc : c = 0 ∨ c = 1) (hB : 4 ≤ B) (hq : 1 ≤ q) (ha : 1 ≤ a)
    (h3 : 3 * a < B) (hM : M = B * q - 1 + 2 * c) (hlo : (B - 1 - a) * q + c ≤ 2 * u)
    (hhi : 2 * u ≤ (B + 1 - a) * q + c - 1) :
    |u / M - (B - a) / (2 * B)| ≤ 1 / (2 * B) := by
  have hM0 : 0 < M := by rcases hc with rfl | rfl <;> nlinarith
  have hB0 : 0 < B := by linarith
  have e : u / M - (B - a) / (2 * B) = (2 * B * u - M * (B - a)) / (2 * B * M) := by
    field_simp
  have hl := mul_le_mul_of_nonneg_left hlo hB0.le
  have hh := mul_le_mul_of_nonneg_left hhi hB0.le
  have h1 : M * (B - a - 1) ≤ 2 * B * u := by
    rcases hc with rfl | rfl <;> subst hM <;> nlinarith
  have h2 : 2 * B * u ≤ M * (B - a + 1) := by
    rcases hc with rfl | rfl <;> subst hM <;> nlinarith
  have habs : |2 * B * u - M * (B - a)| ≤ M := by
    rw [abs_le]; constructor <;> nlinarith
  rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2 * B * M by positivity),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  nlinarith

/-- A window point gives strict integer cylinder bounds. -/
lemma window_cyl_real {B q a c u M x : ℝ} (hc : c = 0 ∨ c = 1) (hB : 4 ≤ B) (hq : 1 ≤ q)
    (_ha : 1 ≤ a) (h3 : 3 * a < B) (hM : M = B * q - 1 + 2 * c) (hu : 2 * u = M * (1 - x))
    (hT : a * (B - 2) / (B * (B - 1)) < x) (hR : x < a / (B - 1)) :
    (B - 1 - a) * q + c < 2 * u + 1 ∧ 2 * u < (B + 1 - a) * q + c := by
  have hB1 : 0 < B - 1 := by linarith
  have hM0 : 0 < M := by rcases hc with rfl | rfl <;> nlinarith
  rw [lt_div_iff₀ hB1] at hR
  rw [div_lt_iff₀ (by positivity)] at hT
  constructor
  · -- `2u = M(1 - x) > M(1 - R) ≥ ρ q + c - 1`
    have h1 : M * (B - 1) * (1 - x) > M * (B - 1 - a) := by nlinarith
    have h2 : M * (B - 1 - a) ≥ ((B - 1 - a) * q + c - 1) * (B - 1) := by
      rcases hc with rfl | rfl <;> subst hM <;> nlinarith
    nlinarith
  · have h1 : M * (B * (B - 1)) * (1 - x) < M * (B * (B - 1) - a * (B - 2)) := by nlinarith
    have h2 : M * (B * (B - 1) - a * (B - 2)) ≤ ((B + 1 - a) * q + c) * (B * (B - 1)) := by
      rcases hc with rfl | rfl <;> subst hM <;> nlinarith [mul_pos (by linarith : (0:ℝ) < B)
        (by linarith : (0:ℝ) < B - 1 - a)]
    have h3' : 0 < B * (B - 1) := by positivity
    nlinarith

section

variable {n k a c M w : ℕ}

lemma wT_formula (hk : 2 ≤ k) : wT a k = a * (2 ^ k - 2) / (2 ^ k * ((2 : ℝ) ^ k - 1)) := by
  unfold wT wR
  have : (2 : ℝ) ^ k - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ 2 ^ k := two_pow_ge_four hk
    linarith
  field_simp

lemma Y_rec (hM : 0 < M) (j : ℕ) :
    (sd M (2 ^ ((j + 1) * k) * w) : ℝ) / M =
      nint (2 ^ k * ((sd M (2 ^ (j * k) * w) : ℝ) / M)) := by
  rw [sd_div_eq_nint _ _ hM, sd_div_eq_nint _ _ hM, nint_pow_mul_nint]
  congr 1; push_cast
  rw [show (j + 1) * k = k + j * k by ring, pow_add]; ring

lemma M_real (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c) (hkn : k ≤ n) :
    (M : ℝ) = 2 ^ k * 2 ^ (n - k) - 1 + 2 * c := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [hMdef, ← pow_split hkn]
  rcases hc with rfl | rfl <;> push_cast [h1] <;> ring

/-- Periodicity of the rank-coordinate sequence. -/
lemma sd_period (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c) (hkn : k ∣ n) (j : ℕ) :
    sd M (2 ^ ((j + n / k) * k) * w) = sd M (2 ^ (j * k) * w) := by
  obtain ⟨m, hm⟩ := hkn
  have hk0 : 0 < k ∨ k = 0 := by omega
  rcases hk0 with hk0 | hk0
  · have : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk0
    rw [this, show (j + m) * k = j * k + n by rw [hm]; ring]
    rcases hc with rfl | rfl
    · rw [hMdef]; simpa using sd_pow_period_sub n (j * k) w
    · have : M = 2 ^ n + 1 := by have := Nat.one_le_two_pow (n := n); omega
      rw [this]; exact sd_pow_period_add n (j * k) w
  · subst hk0; simp

/-- **Window to cylinder.** A minimal point of the open window has every rotation by a
multiple of `k` in the rank cylinder. -/
theorem cyl_of_window_nat (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c) (hk2 : 2 ≤ k)
    (hkn : k < n) (ha : Odd a) (h3 : 3 * a < 2 ^ k) (hw : 2 * w ≤ M)
    (hK : ∀ j, ((M - 2 * w : ℕ) : ℝ) / M ≤ nint (2 ^ j * (((M - 2 * w : ℕ) : ℝ) / M)))
    (hT : wT a k < ((M - 2 * w : ℕ) : ℝ) / M) (hR : ((M - 2 * w : ℕ) : ℝ) / M < wR a k) (j : ℕ) :
    (2 ^ k - 1 - a) * 2 ^ (n - k) + c ≤ 2 * sd M (2 ^ (j * k) * w) ∧
      2 * sd M (2 ^ (j * k) * w) < (2 ^ k + 1 - a) * 2 ^ (n - k) + c := by
  have hk1 : 1 ≤ k := by omega
  have hN : 2 ≤ 2 ^ n := two_le_two_pow (by omega)
  have hM : 0 < M := by rcases hc with rfl | rfl <;> omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set x : ℝ := ((M - 2 * w : ℕ) : ℝ) / M with hxdef
  set Y : ℕ → ℝ := fun j => (sd M (2 ^ (j * k) * w) : ℝ) / M with hYdef
  have hrec : ∀ j, Y (j + 1) = nint (2 ^ k * Y j) := fun j => Y_rec hM j
  have h0 : Y 0 = (1 - x) / 2 := by
    simp only [hYdef, hxdef, zero_mul, pow_zero, one_mul]
    rw [sd_eq_self hw, Nat.cast_sub hw]; push_cast; field_simp; ring
  obtain ⟨hYj, hlo, hhi⟩ := cyl_of_window hk1 ha h3 hT hR hK Y hrec h0 j
  have hB4 : (4 : ℝ) ≤ 2 ^ k := two_pow_ge_four hk2
  have hq : (1 : ℝ) ≤ 2 ^ (n - k) := one_le_pow₀ (by norm_num)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.pos
  have h3r : 3 * (a : ℝ) < 2 ^ k := by exact_mod_cast h3
  have hcr : (c : ℝ) = 0 ∨ (c : ℝ) = 1 := by rcases hc with rfl | rfl <;> simp
  have hu : 2 * (sd M (2 ^ (j * k) * w) : ℝ) = M * (1 - nint (2 ^ (j * k) * x)) := by
    have : Y j * M = (sd M (2 ^ (j * k) * w) : ℝ) := by simp only [hYdef]; field_simp
    rw [← this, hYj]; ring
  rw [wT_formula hk2] at hlo
  have hR' : nint (2 ^ (j * k) * x) < a / ((2 : ℝ) ^ k - 1) := hhi
  obtain ⟨b1, b2⟩ := window_cyl_real hcr hB4 hq ha1 h3r (M_real hc hMdef hkn.le) hu hlo hR'
  have hak : a + 1 ≤ 2 ^ k := by omega
  constructor
  · have : ((2 ^ k - 1 - a) * 2 ^ (n - k) + c : ℕ) < 2 * sd M (2 ^ (j * k) * w) + 1 := by
      have e : (((2 ^ k - 1 - a) * 2 ^ (n - k) + c : ℕ) : ℝ) =
          ((2 : ℝ) ^ k - 1 - a) * 2 ^ (n - k) + c := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub Nat.one_le_two_pow]
        push_cast; ring
      have : (((2 ^ k - 1 - a) * 2 ^ (n - k) + c : ℕ) : ℝ) <
          ((2 * sd M (2 ^ (j * k) * w) + 1 : ℕ) : ℝ) := by
        rw [e]; push_cast; linarith
      exact_mod_cast this
    omega
  · have e : (((2 ^ k + 1 - a) * 2 ^ (n - k) + c : ℕ) : ℝ) =
        ((2 : ℝ) ^ k + 1 - a) * 2 ^ (n - k) + c := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    have : ((2 * sd M (2 ^ (j * k) * w) : ℕ) : ℝ) <
        (((2 ^ k + 1 - a) * 2 ^ (n - k) + c : ℕ) : ℝ) := by
      rw [e]; push_cast; linarith
    exact_mod_cast this

/-- **Cylinder to window, closed form** (paper Lemma 3.1(ii), one direction): if every rotation by
a multiple of `k` is in the rank cylinder, the leader point lies in `(T, R]`. -/
theorem window_of_cyl_closed (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c) (hk2 : 2 ≤ k)
    (hkd : k ∣ n) (hkn : k < n) (ha : Odd a) (h3 : 3 * a < 2 ^ k) (hw : 2 * w ≤ M)
    (hcyl : ∀ j, j < n / k → (2 ^ k - 1 - a) * 2 ^ (n - k) + c ≤ 2 * sd M (2 ^ (j * k) * w) ∧
      2 * sd M (2 ^ (j * k) * w) < (2 ^ k + 1 - a) * 2 ^ (n - k) + c) :
    wT a k < ((M - 2 * w : ℕ) : ℝ) / M ∧ ((M - 2 * w : ℕ) : ℝ) / M ≤ wR a k := by
  have hk1 : 1 ≤ k := by omega
  have hN : 2 ≤ 2 ^ n := two_le_two_pow (by omega)
  have hM : 0 < M := by rcases hc with rfl | rfl <;> omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hk0 : 0 < k := by omega
  have hm1 : 1 ≤ n / k := by
    rw [Nat.le_div_iff_mul_le hk0]; omega
  set x : ℝ := ((M - 2 * w : ℕ) : ℝ) / M with hxdef
  set Y : ℕ → ℝ := fun j => (sd M (2 ^ (j * k) * w) : ℝ) / M with hYdef
  have hrec : ∀ j, Y (j + 1) = nint (2 ^ k * Y j) := fun j => Y_rec hM j
  have h0 : Y 0 = (1 - x) / 2 := by
    simp only [hYdef, hxdef, zero_mul, pow_zero, one_mul]
    rw [sd_eq_self hw, Nat.cast_sub hw]; push_cast; field_simp; ring
  -- the cylinder holds for every `j`, by periodicity
  have hper : ∀ j, Y (j + n / k) = Y j := by
    intro j; simp only [hYdef]; rw [sd_period hc hMdef hkd]
  have hcyl' : ∀ j, (2 ^ k - 1 - a) * 2 ^ (n - k) + c ≤ 2 * sd M (2 ^ (j * k) * w) ∧
      2 * sd M (2 ^ (j * k) * w) < (2 ^ k + 1 - a) * 2 ^ (n - k) + c := by
    intro j
    have e : sd M (2 ^ (j * k) * w) = sd M (2 ^ ((j % (n / k)) * k) * w) := by
      have key : ∀ t r, sd M (2 ^ ((r + (n / k) * t) * k) * w) = sd M (2 ^ (r * k) * w) := by
        intro t r
        induction t with
        | zero => simp
        | succ t ih =>
          rw [show r + n / k * (t + 1) = (r + n / k * t) + n / k by ring, sd_period hc hMdef hkd,
            ih]
      have := key (j / (n / k)) (j % (n / k))
      rwa [Nat.mod_add_div] at this
    rw [e]; exact hcyl _ (Nat.mod_lt _ (by omega))
  have hB4 : (4 : ℝ) ≤ 2 ^ k := two_pow_ge_four hk2
  have hq : (1 : ℝ) ≤ 2 ^ (n - k) := one_le_pow₀ (by norm_num)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.pos
  have h3r : 3 * (a : ℝ) < 2 ^ k := by exact_mod_cast h3
  have hcr : (c : ℝ) = 0 ∨ (c : ℝ) = 1 := by rcases hc with rfl | rfl <;> simp
  have hak : a + 1 ≤ 2 ^ k := by omega
  have hcylr : ∀ j, |Y j - ystar a k| ≤ 1 / (2 * 2 ^ k) := by
    intro j
    obtain ⟨l1, l2⟩ := hcyl' j
    have r1 : ((2 : ℝ) ^ k - 1 - a) * 2 ^ (n - k) + c ≤ 2 * (sd M (2 ^ (j * k) * w) : ℝ) := by
      have : (((2 ^ k - 1 - a) * 2 ^ (n - k) + c : ℕ) : ℝ) ≤
          ((2 * sd M (2 ^ (j * k) * w) : ℕ) : ℝ) := by exact_mod_cast l1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub Nat.one_le_two_pow]
        at this
      push_cast at this; linarith
    have r2 : 2 * (sd M (2 ^ (j * k) * w) : ℝ) ≤ ((2 : ℝ) ^ k + 1 - a) * 2 ^ (n - k) + c - 1 := by
      have e : (((2 ^ k + 1 - a) * 2 ^ (n - k) + c : ℕ) : ℝ) =
          ((2 : ℝ) ^ k + 1 - a) * 2 ^ (n - k) + c := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
      have : ((2 * sd M (2 ^ (j * k) * w) + 1 : ℕ) : ℝ) ≤
          (((2 ^ k + 1 - a) * 2 ^ (n - k) + c : ℕ) : ℝ) := by exact_mod_cast l2
      rw [e] at this
      push_cast at this; linarith
    have := cyl_real hcr hB4 hq ha1 h3r (M_real hc hMdef hkn.le) r1 r2
    unfold ystar; simpa [hYdef] using this
  obtain ⟨w1, w2⟩ := window_of_cyl hk1 ha h3 Y hrec hcylr
  rw [h0] at w1 w2
  have hx1 : 1 - 2 * ((1 - x) / 2) = x := by ring
  rw [hx1] at w1 w2
  -- endpoints are periodic points
  have hXs : ∀ j, 1 - 2 * Y (j + 1) = |2 ^ k * (1 - 2 * Y j) - a| := by
    intro j; rw [hrec j]; exact tent_step hk1 ha (hcylr j)
  obtain ⟨eR, eT⟩ := tent_endpoints (a := a) hk1 ha.pos
  have hstuck : ∀ i, 1 - 2 * Y i = wR a k → ∀ t, 1 - 2 * Y (i + t) = wR a k := by
    intro i hi t
    induction t with
    | zero => simpa using hi
    | succ t ih => rw [show i + (t + 1) = i + t + 1 by ring, hXs, ih, eR]
  have hTR : wT a k < wR a k :=
    lt_trans (wT_lt_center ha.pos hk1) (center_lt_wR ha.pos hk1)
  refine ⟨lt_of_le_of_ne w1 ?_, w2⟩
  intro hTx
  have h1 : 1 - 2 * Y 1 = wR a k := by
    rw [hXs 0, h0, hx1, ← hTx, eT]
  have h2 := hstuck 1 h1 (n / k - 1)
  rw [show 1 + (n / k - 1) = 0 + n / k by omega, hper, h0, hx1] at h2
  linarith

end

/-- Letters of `grayWord r` from position `j k` on are the letters of the rotated rank. -/
lemma grayWord_block {n k : ℕ} (hn : 1 ≤ n) (r : Rank n) (j t : ℕ) (h : j * k + t < n)
    (ht : t < n) :
    grayWord r ⟨j * k + t, h⟩ =
      grayWord ⟨(rot1 n)^[j * k] r.val, rot1_iterate_lt hn r.isLt _⟩ ⟨t, ht⟩ := by
  have := congrFun (rotate_grayWord hn r ⟨j * k, by omega⟩) ⟨t, ht⟩
  rw [← this]
  simp only [rotate]
  congr 2
  rw [Nat.mod_eq_of_lt (by omega)]; ring

/-- **Semigroup membership in rank form.** -/
lemma inSemigroup_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) (hkn' : k ≤ n) (r : Rank n)
    (ρ : Rank k) :
    InSemigroup (grayWord r) (grayWord ρ) ↔
      ∀ j, j < n / k → ((rot1 n)^[j * k] r.val >>> (n - k) = ρ.val ∨
        (rot1 n)^[j * k] r.val >>> (n - k) = ρ.val ^^^ 1) := by
  have hn : 1 ≤ n := le_trans hk hkn'
  have hk0 : 0 < k := by omega
  obtain ⟨m, hm⟩ := hkn
  have hmk : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk0
  rw [hmk]
  constructor
  · rintro ⟨hd, -, c, hc⟩ j hj
    have hjk : j * k + k ≤ n := by
      rw [hm]; nlinarith
    set r' : Rank n := ⟨(rot1 n)^[j * k] r.val, rot1_iterate_lt hn r.isLt _⟩
    have hblock : ∀ i : Fin k, grayWord r' ⟨i.val, by omega⟩ =
        (if c j then bar (grayWord ρ) else grayWord ρ) i := by
      intro i
      have e := grayWord_block (k := k) hn r j i.val (by omega) (by omega)
      rw [← e, hc]
      have h1 : (j * k + i.val) / k = j := by
        rw [show j * k + i.val = i.val + k * j by ring, Nat.add_mul_div_left _ _ hk0,
          Nat.div_eq_of_lt i.isLt]; ring
      have h2 : (j * k + i.val) % k = i.val := by
        rw [show j * k + i.val = i.val + k * j by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt i.isLt]
      simp only [h1, h2]
    by_cases hcj : c j
    · right
      simp only [hcj, ite_true] at hblock
      rw [bar_grayWord hk] at hblock
      exact (firstBlock_iff hkn' r' _).mp hblock
    · left
      simp only [hcj, ite_false, Bool.false_eq_true] at hblock
      exact (firstBlock_iff hkn' r' ρ).mp hblock
  · intro h
    refine ⟨hk0, ⟨m, hm⟩, fun j => decide ((rot1 n)^[j * k] r.val >>> (n - k) ≠ ρ.val), ?_⟩
    intro i
    set j := i.val / k
    set t := i.val % k
    have hi : i.val = j * k + t := by
      have := Nat.div_add_mod i.val k; simp only [j, t]; linarith
    have hj : j < m := by
      simp only [j]; rw [Nat.div_lt_iff_lt_mul hk0]
      have : i.val < k * m := lt_of_lt_of_eq i.isLt hm
      linarith
    have htk : t < k := Nat.mod_lt _ hk0
    set r' : Rank n := ⟨(rot1 n)^[j * k] r.val, rot1_iterate_lt hn r.isLt _⟩
    have e : grayWord r i = grayWord r' ⟨t, by omega⟩ := by
      have := grayWord_block (k := k) hn r j t (by omega) (by omega)
      rw [← this]; congr 1; exact Fin.ext hi
    rw [e]
    rcases h j hj with h1 | h1
    · by_cases heq : ρ.val = ρ.val ^^^ 1
      · exfalso
        have := congrArg (fun x => x % 2) heq
        rw [Nat.xor_mod_two_eq] at this
        omega
      · have hdec : decide ((rot1 n)^[j * k] r.val >>> (n - k) ≠ ρ.val) = false := by
          simp [h1]
        simp only [hdec, Bool.false_eq_true, ite_false]
        exact (firstBlock_iff hkn' r' ρ).mpr h1 ⟨t, htk⟩
    · have hne : (rot1 n)^[j * k] r.val >>> (n - k) ≠ ρ.val := by
        rw [h1]; intro heq
        have := congrArg (fun x => x % 2) heq
        rw [Nat.xor_mod_two_eq] at this
        omega
      have hdec : decide ((rot1 n)^[j * k] r.val >>> (n - k) ≠ ρ.val) = true := by
        simp [hne]
      simp only [hdec, ite_true]
      rw [bar_grayWord hk]
      exact (firstBlock_iff hkn' r' _).mpr h1 ⟨t, htk⟩

lemma bar_bar {d : ℕ} (w : Word d) : bar (bar w) = w := by
  funext i; unfold bar; split_ifs <;> simp

lemma inSemigroup_bar_iff {n d : ℕ} (w : Word n) (lam : Word d) :
    InSemigroup w (bar lam) ↔ InSemigroup w lam := by
  constructor
  · rintro ⟨hd, hdn, c, hc⟩
    refine ⟨hd, hdn, fun b => !c b, fun i => ?_⟩
    rw [hc i]; cases hcb : c (i.val / d) <;> simp [hcb, bar_bar]
  · rintro ⟨hd, hdn, c, hc⟩
    refine ⟨hd, hdn, fun b => !c b, fun i => ?_⟩
    rw [hc i]; cases hcb : c (i.val / d) <;> simp [hcb, bar_bar]

/-- Integer core of `del_window`. -/
lemma del_window_int {σ b q D t c : ℤ} (hc : c = 0 ∨ c = 1) (hb : 1 ≤ b) (hbD : b < D)
    (hq : q = D * t + 1) (ht : 0 ≤ t) (hdel : |σ - b * q| * D < b * q)
    (hnR : c = 0 → σ * D ≠ b * ((D + 1) * q - 1 + 2 * c)) :
    σ * D < b * ((D + 1) * q - 1 + 2 * c) ∧
      b * (D - 1) * ((D + 1) * q - 1 + 2 * c) < σ * (D + 1) * D := by
  have hD : 0 < D := by linarith
  have hq1 : 1 ≤ q := by nlinarith
  rcases le_or_gt (b * q) σ with hs | hs
  · rw [abs_of_nonneg (by linarith)] at hdel
    have hR1 : σ * D < b * q * (D + 1) := by nlinarith
    constructor
    · rcases hc with rfl | rfl
      · -- `σ D < b M` or `σ D = b M`
        by_contra hh
        push Not at hh
        apply hnR rfl
        set k := σ - b * (q + t) with hk
        have e : σ * D - b * ((D + 1) * q - 1 + 2 * 0) = D * k := by rw [hk, hq]; ring
        rcases lt_trichotomy k 0 with h | h | h
        · nlinarith
        · have : σ * D - b * ((D + 1) * q - 1 + 2 * 0) = 0 := by rw [e, h]; ring
          linarith
        · have : D ≤ D * k := by nlinarith
          nlinarith
      · nlinarith
    · have h1 : b * q * ((D + 1) * D) ≤ σ * ((D + 1) * D) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have h2 : 0 < b * q * (D + 1) := by positivity
      have h3 : 0 ≤ b * (D - 1) := by nlinarith
      rcases hc with rfl | rfl <;> nlinarith
  · rw [abs_of_neg (by linarith)] at hdel
    have hL1 : b * q * (D - 1) < σ * D := by nlinarith
    constructor
    · rcases hc with rfl | rfl <;> nlinarith
    · rcases hc with rfl | rfl
      · nlinarith
      · -- `σ D ≥ b q (D - 1) + b`, by divisibility
        set k := σ - b * (q - t) with hk
        have e : σ * D - (b * q * (D - 1) + b) = D * k := by rw [hk, hq]; ring
        have hk0 : 0 ≤ k := by
          by_contra hh; push Not at hh
          have : D * k ≤ -D := by nlinarith
          nlinarith
        have : b * q * (D - 1) + b ≤ σ * D := by nlinarith
        nlinarith

/-- **Deletion gives a window point** at lengths divisible by the window period, unless the point
is the right endpoint (a periodic word). -/
lemma del_window {n b j σ M c : ℕ} (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c)
    (hj2 : 2 ≤ j) (hjd : j ∣ n) (hjn : j < n) (hb : Odd b) (h3 : 3 * b < 2 ^ j)
    (hd : Del n b j σ) (hnR : c = 0 → σ * (2 ^ j - 1) ≠ b * M) :
    wT b j < (σ : ℝ) / M ∧ (σ : ℝ) / M < wR b j := by
  have hj1 : 1 ≤ j := by omega
  have hdel := ((del_iff_nat hj1 hjn.le).mp hd).2
  have hB4 : 4 ≤ 2 ^ j := four_le_two_pow hj2
  have hq2 : 2 ≤ 2 ^ (n - j) := two_le_two_pow (by omega)
  have hN : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
  obtain ⟨t, ht⟩ : 2 ^ j - 1 ∣ 2 ^ (n - j) - 1 :=
    (Nat.pow_sub_one_dvd_pow_sub_one_iff (by norm_num)).mpr
      (by obtain ⟨m, hm⟩ := hjd; exact ⟨m - 1, by rw [hm, Nat.mul_sub, mul_one]⟩)
  have hN2 : 2 ≤ 2 ^ n := two_le_two_pow (by omega)
  have hM : 0 < M := by rcases hc with rfl | rfl <;> omega
  -- integer data
  set D : ℤ := 2 ^ j - 1 with hDdef
  set q : ℤ := 2 ^ (n - j) with hqdef
  have hDn : ((2 ^ j - 1 : ℕ) : ℤ) = D := by rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
  have hqt : q = D * t + 1 := by
    have : ((2 ^ (n - j) - 1 : ℕ) : ℤ) = ((2 ^ j - 1 : ℕ) : ℤ) * t := by rw [ht]; push_cast; ring
    rw [Nat.cast_sub Nat.one_le_two_pow, hDn] at this; push_cast at this; linarith
  have hMz : (M : ℤ) = (D + 1) * q - 1 + 2 * c := by
    rw [hMdef, Nat.cast_add, Nat.cast_sub Nat.one_le_two_pow, hN]; push_cast; ring
  have hbz : (1 : ℤ) ≤ b := by exact_mod_cast hb.pos
  have hbD : (b : ℤ) < D := by
    have : 3 * (b : ℤ) < 2 ^ j := by exact_mod_cast h3
    have : (4 : ℤ) ≤ 2 ^ j := by exact_mod_cast hB4
    rw [hDdef]; linarith
  have hdelz : |(σ : ℤ) - b * q| * D < b * q := by
    have h' : (((σ : ℤ) - (b * 2 ^ (n - j) : ℕ)).natAbs * (2 ^ j - 1) : ℕ) <
        b * 2 ^ (n - j) := hdel
    have : ((((σ : ℤ) - (b * 2 ^ (n - j) : ℕ)).natAbs * (2 ^ j - 1) : ℕ) : ℤ) <
        ((b * 2 ^ (n - j) : ℕ) : ℤ) := by exact_mod_cast h'
    rw [Nat.cast_mul, hDn, Int.natCast_natAbs] at this
    push_cast at this; exact this
  have hnRz : c = 0 → (σ : ℤ) * D ≠ b * ((D + 1) * q - 1 + 2 * c) := by
    intro h0 heq; apply hnR h0
    rw [← hMz, ← hDn] at heq; exact_mod_cast heq
  have hcz : (c : ℤ) = 0 ∨ (c : ℤ) = 1 := by rcases hc with rfl | rfl <;> simp
  obtain ⟨r1, r2⟩ := del_window_int hcz hbz hbD hqt (by positivity) hdelz
    (fun h => hnRz (by exact_mod_cast h))
  rw [← hMz] at r1 r2
  -- back to reals
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hDr : ((D : ℤ) : ℝ) = 2 ^ j - 1 := by rw [hDdef]; push_cast; ring
  have hDpos : (0 : ℝ) < 2 ^ j - 1 := by
    have : (4 : ℝ) ≤ 2 ^ j := two_pow_ge_four hj2
    linarith
  constructor
  · rw [wT_formula hj2, div_lt_div_iff₀ (by positivity) hMr]
    have : ((b * (D - 1) * M : ℤ) : ℝ) < ((σ * (D + 1) * D : ℤ) : ℝ) := by exact_mod_cast r2
    push_cast at this; rw [hDr] at this; nlinarith
  · unfold wR
    rw [div_lt_div_iff₀ hMr hDpos]
    have : ((σ * D : ℤ) : ℝ) < ((b * M : ℤ) : ℝ) := by exact_mod_cast r1
    push_cast at this; rw [hDr] at this; linarith

/-- The parity data of a nonzero representative. -/
lemma rank_data {n : ℕ} (hn : 2 ≤ n) (r : Rank n) (hrep : IsRepresentativeRank r)
    (h0 : r.val ≠ 0) :
    ∃ c w M : ℕ, (c = 0 ∨ c = 1) ∧ M = 2 ^ n - 1 + 2 * c ∧ r.val + c = 2 * w ∧ 1 ≤ w ∧
      2 * w ≤ M ∧ IsLeader M (M - 2 * w) ∧
      (∀ k, (rot1 n)^[k] r.val = 2 * sd M (2 ^ k * w) - c) ∧
      (∀ k, c = 1 → 1 ≤ sd M (2 ^ k * w)) := by
  have hn1 : 1 ≤ n := by omega
  have hr := r.isLt
  have hN : 2 ≤ 2 ^ n := two_le_two_pow (by omega)
  rcases (isRep_iff hn1 r).mp hrep with h | ⟨hev, h2, hL⟩ | ⟨hod, hL⟩
  · exact absurd h h0
  · obtain ⟨v, hv⟩ := hev
    refine ⟨0, v, 2 ^ n - 1, Or.inl rfl, by ring, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [show 2 ^ n - 1 - 2 * v = 2 ^ n - 1 - r.val by omega]; exact hL
    · intro k; rw [show r.val = 2 * v by omega, rot1_iterate_even hn1 (by omega)]; rfl
    · intro k h; omega
  · obtain ⟨u, hu⟩ := hod
    have hodd : Odd (2 ^ n + 1) := by
      obtain ⟨P, hP, _⟩ := two_pow_eq_two_mul hn1; exact ⟨P, by omega⟩
    refine ⟨1, u + 1, 2 ^ n + 1, Or.inr rfl, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [show 2 ^ n + 1 - 2 * (u + 1) = 2 ^ n - r.val by omega]; exact hL
    · intro k
      rw [show r.val = 2 * (u + 1) - 1 by omega, rot1_iterate_odd hn1 (by omega) (by omega)]
    · intro k _
      exact sd_pos_of_coprime hodd (by omega) (by omega)

/-- Top `m` bits in `{ρ, ρ+1}`, as an interval. -/
lemma top_bits_iff (x m ρ : ℕ) (hρ : Even ρ) :
    (x >>> m = ρ ∨ x >>> m = ρ ^^^ 1) ↔ ρ * 2 ^ m ≤ x ∧ x < (ρ + 2) * 2 ^ m := by
  rw [Nat.xor_one_of_even hρ, Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ m := by positivity
  constructor
  · rintro (h | h)
    · constructor
      · rw [← h]; exact Nat.div_mul_le_self x _
      · have := Nat.lt_div_mul_add (a := x) hp
        rw [h] at this; nlinarith
    · constructor
      · have := Nat.div_mul_le_self x (2 ^ m)
        rw [h] at this; nlinarith
      · have := Nat.lt_div_mul_add (a := x) hp
        rw [h] at this; nlinarith
  · rintro ⟨h1, h2⟩
    have l : ρ ≤ x / 2 ^ m := (Nat.le_div_iff_mul_le hp).mpr h1
    have u : x / 2 ^ m < ρ + 2 := (Nat.div_lt_iff_lt_mul hp).mpr h2
    omega

/-- **Semigroup membership as a cylinder condition on the half-ranks.** -/
lemma inSemigroup_iff_cyl {n k a c w M : ℕ} (hk2 : 2 ≤ k) (hkd : k ∣ n) (hkn : k < n)
    (ha : Odd a) (h3 : 3 * a < 2 ^ k) (r : Rank n)
    (hrot : ∀ i, (rot1 n)^[i] r.val = 2 * sd M (2 ^ i * w) - c) (hc : c = 0 ∨ c = 1)
    (hpos : ∀ i, c = 1 → 1 ≤ sd M (2 ^ i * w)) :
    InSemigroup (grayWord r) (grayWord (⟨2 ^ k - 1 - a, by omega⟩ : Rank k)) ↔
      ∀ j, j < n / k → (2 ^ k - 1 - a) * 2 ^ (n - k) + c ≤ 2 * sd M (2 ^ (j * k) * w) ∧
        2 * sd M (2 ^ (j * k) * w) < (2 ^ k + 1 - a) * 2 ^ (n - k) + c := by
  have hρ : Even (2 ^ k - 1 - a) := by
    obtain ⟨t, ht⟩ := ha
    have e : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    exact ⟨2 ^ (k - 1) - 1 - t, by omega⟩
  rw [inSemigroup_iff (by omega) hkd hkn.le]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  simp only
  rw [top_bits_iff _ _ _ hρ, hrot]
  have := hpos (j * k)
  rcases hc with rfl | rfl
  · rw [show 2 ^ k - 1 - a + 2 = 2 ^ k + 1 - a by omega]; omega
  · rw [show 2 ^ k - 1 - a + 2 = 2 ^ k + 1 - a by omega]
    have := this rfl
    omega

/-- A window point is enlarged-deleted. -/
lemma enlDel_of_window {n a k σ M : ℕ} (hk : 1 ≤ k) (ha : 0 < a) (hσ : Odd σ)
    (hM1 : M + 1 ≥ 2 ^ n) (hM2 : M ≤ 2 ^ n + 1) (hM : 0 < M)
    (hT : wT a k < (σ : ℝ) / M) (hR : (σ : ℝ) / M < wR a k) : EnlDel n a k σ := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (M : ℝ) + 1 ≥ 2 ^ n := by exact_mod_cast hM1
  have h2 : (M : ℝ) ≤ 2 ^ n + 1 := by exact_mod_cast hM2
  have hT0 : 0 ≤ wT a k := by
    unfold wT; apply mul_nonneg (wR_pos ha hk).le
    rw [sub_nonneg, div_le_one (by positivity)]
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk; simpa using this
  rw [lt_div_iff₀ hMr] at hT
  rw [div_lt_iff₀ hMr] at hR
  have hTR : wT a k < wR a k := by
    by_contra hh; push Not at hh; nlinarith
  have hRpos : 0 ≤ wR a k := le_trans hT0 hTR.le
  have m1 : wT a k * (2 ^ n - 1) ≤ wT a k * M := mul_le_mul_of_nonneg_left (by linarith) hT0
  have m2 : wR a k * M ≤ wR a k * (2 ^ n + 1) := mul_le_mul_of_nonneg_left h2 hRpos
  refine ⟨hσ, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Integer core of `block_contiguous`. -/
lemma contig_int {b q D t c r w M : ℤ} (hc : c = 0 ∨ c = 1) (hb1 : 1 ≤ b) (hbD : b < D)
    (hq : q = D * t + 1) (_ht : 0 ≤ t) (hqev : Even q) (htodd : Odd t) (hbodd : Odd b)
    (hDodd : Odd D) (hM : M = (D + 1) * q - 1 + 2 * c) (hr : r + c = 2 * w)
    (hlo : (D - b) * (q + t) ≤ r) (hhi : r ≤ (D + 1 - b) * q + b * t) :
    (c = 0 ∧ r = (D - b) * (q + t)) ∨
      ((M - 2 * w) * D < b * M ∧ b * (D - 1) * M < (M - 2 * w) * (D + 1) * D) := by
  have hD0 : 0 < D := by linarith
  have hMD : (D + 1) * q - 1 = D * (q + t) := by rw [hq]; ring
  have hlo_odd : Even ((D - b) * (q + t)) := (Odd.sub_odd hDodd hbodd).mul_right _
  have hhi_odd : Odd ((D + 1 - b) * q + b * t) := (hqev.mul_left _).add_odd (hbodd.mul htodd)
  have hqt : b * (q - t) ≤ b * q := by nlinarith
  rcases hc with rfl | rfl
  · have hrev : r = 2 * w := by linarith
    rcases eq_or_lt_of_le hlo with h | h
    · left; exact ⟨rfl, h.symm⟩
    · right
      have hr1 : r ≤ (D + 1 - b) * q + b * t - 1 := by
        rcases eq_or_lt_of_le hhi with h' | h'
        · exfalso
          have : Even r := ⟨w, by linarith⟩
          rw [h'] at this
          exact (Int.not_even_iff_odd.mpr hhi_odd) this
        · linarith
      have hMr : M - r ≥ b * (q - t) := by rw [hM, hq] at *; nlinarith
      constructor
      · have : (M - r) * D < b * M := by
          rw [hM]; rw [hMD]
          have : D * (q + t) - r < b * (q + t) := by nlinarith
          nlinarith
        rw [hrev] at this; linarith
      · have h1 : b * (q - t) * ((D + 1) * D) ≤ (M - r) * ((D + 1) * D) :=
          mul_le_mul_of_nonneg_right hMr (by positivity)
        have h2 : b * (D - 1) * M < b * (q - t) * ((D + 1) * D) := by
          rw [hM, hMD, hq]; nlinarith
        rw [hrev] at h1; nlinarith
  · right
    have hrodd : r = 2 * w - 1 := by linarith
    have hr1 : (D - b) * (q + t) + 1 ≤ r := by
      rcases eq_or_lt_of_le hlo with h' | h'
      · exfalso
        have : Odd r := ⟨w - 1, by linarith⟩
        rw [← h'] at this
        exact (Int.not_even_iff_odd.mpr this) hlo_odd
      · linarith
    have hM2 : M = D * (q + t) + 2 := by rw [hM]; linarith [hMD]
    have hσ1 : M - 2 * w ≤ b * (q + t) := by rw [hM2]; nlinarith
    have hσ2 : M - 2 * w ≥ b * (q - t) := by rw [hM2, hq] at *; nlinarith
    constructor
    · have := mul_le_mul_of_nonneg_right hσ1 hD0.le
      rw [hM2]; nlinarith
    · have h1 : b * (q - t) * ((D + 1) * D) ≤ (M - 2 * w) * ((D + 1) * D) :=
        mul_le_mul_of_nonneg_right hσ2 (by positivity)
      have h2 : b * (D - 1) * M < b * (q - t) * ((D + 1) * D) := by
        rw [hM2, hq]; nlinarith
      nlinarith

/-! ### Paper Lemma 3.1 -/

section Cyl

variable {n k a c M w : ℕ}

/-- At `x = R` the word is `λ^m` (and `c = 0`), when `k ∣ n`. -/
lemma eq_wR_imp (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c) (hk2 : 2 ≤ k) (hkd : k ∣ n)
    (hkn : k < n) (ha : Odd a) (h3 : 3 * a < 2 ^ k) (r : Rank n) (hrw : r.val + c = 2 * w)
    (hw : 2 * w ≤ M) (hx : ((M - 2 * w : ℕ) : ℝ) / M = wR a k) :
    c = 0 ∧ r.val = repeatBlock k (2 ^ k - 1 - a) (n / k) := by
  have hB4 : 4 ≤ 2 ^ k := four_le_two_pow hk2
  have hN2 : 2 ≤ 2 ^ n := two_le_two_pow (by omega)
  have hM : 0 < M := by rcases hc with rfl | rfl <;> omega
  set D := 2 ^ k - 1 with hD
  have hDpos : (0 : ℝ) < 2 ^ k - 1 := by
    have : (4 : ℝ) ≤ 2 ^ k := two_pow_ge_four hk2
    linarith
  have hDr : ((D : ℕ) : ℝ) = 2 ^ k - 1 := by rw [hD]; push_cast [Nat.one_le_two_pow]; ring
  have hnat : (M - 2 * w) * D = a * M := by
    unfold wR at hx
    rw [div_eq_div_iff (by exact_mod_cast hM.ne') hDpos.ne', ← hDr] at hx
    exact_mod_cast hx
  obtain ⟨m, hm⟩ := hkd
  have hnk : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m (by omega)
  obtain ⟨t, ht⟩ : D ∣ 2 ^ n - 1 :=
    (Nat.pow_sub_one_dvd_pow_sub_one_iff (by norm_num)).mpr ⟨m, hm⟩
  have hDodd : Odd D := Nat.Even.sub_odd Nat.one_le_two_pow
    (Nat.even_pow.mpr ⟨even_two, by omega⟩) odd_one
  have hc0 : c = 0 := by
    rcases hc with h | h
    · exact h
    · exfalso
      have hMt : M = D * t + 2 := by omega
      have hcop : Nat.Coprime D M := by
        rw [hMt, Nat.coprime_mul_left_add_right]
        exact (Nat.coprime_two_right).mpr hDodd
      have hdv : D ∣ a * M := ⟨M - 2 * w, by rw [← hnat]; ring⟩
      have := Nat.le_of_dvd ha.pos (hcop.dvd_of_dvd_mul_right hdv)
      omega
  refine ⟨hc0, ?_⟩
  subst hc0
  have hrb := repeatBlock_mul (j := k) (x := 2 ^ k - 1 - a) (n / k)
  rw [hnk, ← hm] at hrb
  have hM' : M = 2 ^ n - 1 := by omega
  have hrD : r.val * D = (2 ^ k - 1 - a) * (2 ^ n - 1) := by
    have e2 : r.val * D + (M - 2 * w) * D = M * D := by rw [← Nat.add_mul]; congr 1; omega
    have e3 : (D - a) * M = D * M - a * M := Nat.sub_mul _ _ _
    have e4 : M * D = D * M := mul_comm _ _
    have e5 : a * M ≤ D * M := Nat.mul_le_mul_right _ (by omega)
    rw [show 2 ^ k - 1 - a = D - a by rw [hD], ← hM']
    omega
  rw [hnk]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < D by omega)
  rw [hrD, hrb]

/-- **Paper Lemma 3.1(ii)**: for `k ∣ n`, the word of a representative lies in `⟨λ, λ̄⟩` exactly
when
its leader point lies in `(T, R]`. -/
theorem inSemigroup_iff_window (hk2 : 2 ≤ k) (hkd : k ∣ n) (hkn : k < n) (ha : Odd a)
    (h3 : 3 * a < 2 ^ k) (r : Rank n) (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c)
    (hrw : r.val + c = 2 * w) (hw : 2 * w ≤ M) (hL : IsLeader M (M - 2 * w))
    (hrot : ∀ i, (rot1 n)^[i] r.val = 2 * sd M (2 ^ i * w) - c)
    (hpos : ∀ i, c = 1 → 1 ≤ sd M (2 ^ i * w)) :
    InSemigroup (grayWord r) (grayWord (⟨2 ^ k - 1 - a, by omega⟩ : Rank k)) ↔
      (wT a k < ((M - 2 * w : ℕ) : ℝ) / M ∧ ((M - 2 * w : ℕ) : ℝ) / M ≤ wR a k) := by
  have hN2 : 2 ≤ 2 ^ n := two_le_two_pow (by omega)
  have hM : 0 < M := by rcases hc with rfl | rfl <;> omega
  constructor
  · intro hsem
    exact window_of_cyl_closed hc hMdef hk2 hkd hkn ha h3 hw
      ((inSemigroup_iff_cyl hk2 hkd hkn ha h3 r hrot hc hpos).mp hsem)
  · rintro ⟨hT, hR⟩
    rcases lt_or_eq_of_le hR with hR' | hR'
    · have hK := ((isLeader_iff_real M _ hM).mp hL).2
      exact (inSemigroup_iff_cyl hk2 hkd hkn ha h3 r hrot hc hpos).mpr
        (fun j _ => cyl_of_window_nat hc hMdef hk2 hkn ha h3 hw hK hT hR' j)
    · obtain ⟨-, hr⟩ := eq_wR_imp hc hMdef hk2 hkd hkn ha h3 r hrw hw hR'
      have hev : Even (2 ^ k - 1 - a) := by
        obtain ⟨b', hb'⟩ := ha
        have hB : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
        exact ⟨2 ^ (k - 1) - 1 - b', by omega⟩
      have hR : repeatBlock k (2 ^ k - 1 - a) (n / k) < 2 ^ n := by rw [← hr]; exact r.isLt
      have hw' := grayWord_repeat (n := n) (by omega) hkd (⟨2 ^ k - 1 - a, by omega⟩ : Rank k)
        hev hR
      rw [inSemigroup_iff_substitute (by omega) hkd]
      refine ⟨fun _ => false, ?_⟩
      rw [← hw']; congr 1; exact Fin.ext hr

/-- **Paper Lemma 3.1(ii)**, deletion: if `k ∣ n` and the window deletes the leader, its leader
point lies in `(T, R]`. -/
theorem window_of_del (hk2 : 2 ≤ k) (hkd : k ∣ n) (hkn : k < n) (ha : Odd a)
    (h3 : 3 * a < 2 ^ k) (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c)
    (hd : Del n a k (M - 2 * w)) :
    wT a k < ((M - 2 * w : ℕ) : ℝ) / M ∧ ((M - 2 * w : ℕ) : ℝ) / M ≤ wR a k := by
  have hN2 : 2 ≤ 2 ^ n := two_le_two_pow (by omega)
  have hM : 0 < M := by rcases hc with rfl | rfl <;> omega
  by_cases hR : c = 0 ∧ (M - 2 * w) * (2 ^ k - 1) = a * M
  · have hx : ((M - 2 * w : ℕ) : ℝ) / M = wR a k := by
      unfold wR
      have hDpos : (0 : ℝ) < 2 ^ k - 1 := by
        have : (4 : ℝ) ≤ 2 ^ k := two_pow_ge_four hk2
        linarith
      rw [div_eq_div_iff (by exact_mod_cast hM.ne') hDpos.ne']
      have : (((M - 2 * w) * (2 ^ k - 1) : ℕ) : ℝ) = ((a * M : ℕ) : ℝ) := by rw [hR.2]
      push_cast [Nat.one_le_two_pow] at this; linarith
    rw [hx]
    exact ⟨lt_trans (wT_lt_center ha.pos (by omega)) (center_lt_wR ha.pos (by omega)), le_rfl⟩
  · obtain ⟨h1, h2⟩ := del_window hc hMdef hk2 hkd hkn ha h3 hd (fun h0 he => hR ⟨h0, he⟩)
    exact ⟨h1, h2.le⟩

/-- **Paper Lemma 3.1(ii)**, deletion: if `k ∣ n` and the leader point lies in `(T, R]`, the window
deletes the leader with enlarged radius. -/
theorem enlDel_of_window_le (hk2 : 2 ≤ k) (hkd : k ∣ n) (hkn : k < n) (ha : Odd a)
    (h3 : 3 * a < 2 ^ k) (r : Rank n) (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c)
    (hrw : r.val + c = 2 * w) (hw : 2 * w ≤ M) (hodd : Odd (M - 2 * w))
    (hT : wT a k < ((M - 2 * w : ℕ) : ℝ) / M) (hR : ((M - 2 * w : ℕ) : ℝ) / M ≤ wR a k) :
    EnlDel n a k (M - 2 * w) := by
  have hN2 : 2 ≤ 2 ^ n := two_le_two_pow (by omega)
  have hM : 0 < M := by rcases hc with rfl | rfl <;> omega
  rcases lt_or_eq_of_le hR with hR' | hR'
  · exact enlDel_of_window (by omega) ha.pos hodd (by rcases hc with rfl | rfl <;> omega)
      (by rcases hc with rfl | rfl <;> omega) hM hT hR'
  · obtain ⟨hc0, -⟩ := eq_wR_imp hc hMdef hk2 hkd hkn ha h3 r hrw hw hR'
    subst hc0
    have hMr : (M : ℝ) = 2 ^ n - 1 := by rw [hMdef]; push_cast [Nat.one_le_two_pow]; ring
    have hMp : (0 : ℝ) < M := by exact_mod_cast hM
    have hRp := wR_pos ha.pos (by omega : 1 ≤ k)
    have hs : ((M - 2 * w : ℕ) : ℝ) = wR a k * M := by
      rw [← hR']; field_simp
    have hT1 : 0 ≤ wT a k := by
      unfold wT; apply mul_nonneg hRp.le
      rw [sub_nonneg, div_le_one (by positivity)]
      have : (2 : ℝ) ≤ 2 ^ k := by
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ k by omega)
        simpa using this
      linarith
    have hTR : wT a k < wR a k :=
      lt_trans (wT_lt_center ha.pos (by omega)) (center_lt_wR ha.pos (by omega))
    refine ⟨hodd, ?_, ?_⟩
    · rw [hs, hMr]; nlinarith
    · rw [hs, hMr]; nlinarith

/-- **Paper Lemma 3.1(i)**: if the leader point lies in the open window, every rotation of the word
by a multiple of `k` begins with `λ` or `λ̄` (no divisibility needed). -/
theorem cyl_rot (hk2 : 2 ≤ k) (hkn : k < n) (ha : Odd a) (h3 : 3 * a < 2 ^ k) (r : Rank n)
    (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c) (hw : 2 * w ≤ M)
    (hL : IsLeader M (M - 2 * w))
    (hrot : ∀ i, (rot1 n)^[i] r.val = 2 * sd M (2 ^ i * w) - c)
    (hT : wT a k < ((M - 2 * w : ℕ) : ℝ) / M) (hR : ((M - 2 * w : ℕ) : ℝ) / M < wR a k)
    (j : ℕ) :
    (∀ t (ht : t < k), grayWord r ⟨(j * k + t) % n, Nat.mod_lt _ (by omega)⟩ =
        grayWord (⟨2 ^ k - 1 - a, by omega⟩ : Rank k) ⟨t, ht⟩) ∨
      (∀ t (ht : t < k), grayWord r ⟨(j * k + t) % n, Nat.mod_lt _ (by omega)⟩ =
        grayWord (⟨2 ^ k - a, Nat.sub_lt (Nat.two_pow_pos k) ha.pos⟩ : Rank k) ⟨t, ht⟩) := by
  have hn1 : 1 ≤ n := by omega
  have hN2 : 2 ≤ 2 ^ n := two_le_two_pow (by omega)
  have hM : 0 < M := by rcases hc with rfl | rfl <;> omega
  have hB4 : 4 ≤ 2 ^ k := four_le_two_pow hk2
  have hK := ((isLeader_iff_real M _ hM).mp hL).2
  obtain ⟨l1, l2⟩ := cyl_of_window_nat hc hMdef hk2 hkn ha h3 hw hK hT hR j
  set s := (rot1 n)^[j * k] r.val with hs
  have hslt : s < 2 ^ n := rot1_iterate_lt hn1 r.isLt _
  have hsv : s = 2 * sd M (2 ^ (j * k) * w) - c := hrot (j * k)
  have hev : Even (2 ^ k - 1 - a) := by
    obtain ⟨b', hb'⟩ := ha
    have hB : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    exact ⟨2 ^ (k - 1) - 1 - b', by omega⟩
  have htop := (top_bits_iff s (n - k) (2 ^ k - 1 - a) hev).mpr ⟨by
      rw [hsv]; omega, by rw [hsv, show 2 ^ k - 1 - a + 2 = 2 ^ k + 1 - a by omega]; omega⟩
  have hnq : ∀ q, (rot1 n)^[n * q] r.val = r.val := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show n * (q + 1) = n + n * q by ring, Function.iterate_add_apply, ih,
        rot1_iterate_period hn1 r.isLt]
  have hper : (rot1 n)^[j * k] r.val = (rot1 n)^[(j * k) % n] r.val := by
    conv_lhs => rw [← Nat.mod_add_div (j * k) n]
    rw [Function.iterate_add_apply, hnq]
  have hlet : ∀ t (ht : t < k), grayWord r ⟨(j * k + t) % n, Nat.mod_lt _ (by omega)⟩ =
      grayWord (⟨s, hslt⟩ : Rank n) ⟨t, by omega⟩ := by
    intro t ht
    have e := rotate_grayWord hn1 r ⟨(j * k) % n, Nat.mod_lt _ (by omega)⟩
    have e2 : grayWord (⟨s, hslt⟩ : Rank n) ⟨t, by omega⟩ =
        rotate ⟨(j * k) % n, Nat.mod_lt _ (by omega)⟩ (grayWord r) ⟨t, by omega⟩ := by
      rw [e]; congr 2
    rw [e2]; simp only [rotate]
    congr 2; rw [Nat.add_comm t (j * k % n), Nat.mod_add_mod]
  rcases htop with h | h
  · left; intro t ht
    rw [hlet t ht]
    exact (firstBlock_iff (by omega) (⟨s, hslt⟩ : Rank n) (⟨2 ^ k - 1 - a, by omega⟩ : Rank k)).mpr
      h ⟨t, ht⟩
  · right; intro t ht
    rw [hlet t ht]
    have e : (2 ^ k - 1 - a) ^^^ 1 = 2 ^ k - a := by rw [Nat.xor_one_of_even hev]; omega
    rw [e] at h
    exact (firstBlock_iff (by omega) (⟨s, hslt⟩ : Rank n) (⟨2 ^ k - a,
        Nat.sub_lt (Nat.two_pow_pos k) ha.pos⟩ : Rank k)).mpr
      h ⟨t, ht⟩

end Cyl

end GrayNecklaces
