module

public import GrayNecklaces.Windows.Cylinder
public import GrayNecklaces.Windows.Good

/-!
# Renormalization and deletion at every length

Paper Lemmas 3.2 and 3.3.

* `renorm` (Lemma 3.2): for a good window `(a, k)` with `k ∤ n`, no nonzero representative of
  length `n` has its leader point in the open window. By the cylinder lemma every `k`-block of the
  word at a multiple of `gcd(k, n)` is `λ` or `λ̄`; the overlaps make all blocks one word, which
  rotation by `gcd(k, n)` fixes, against primality (`blocks_uniform`).
* `not_leader_of_del` (Lemma 3.3): such a window deletes no leader modulo `2^n ± 1`.
-/

@[expose] public section

namespace GrayNecklaces

/-! ### Paper Lemma 3.2: renormalization by words -/

section RenormWord

/-- If the `k`-letter blocks of a cyclic word at all multiples of `g` are `λ` or `λ'`, and these
two agree except at their last letter, then all blocks are one word `μ`, and the rotation by `g`
fixes `μ`. -/
lemma blocks_uniform {n k g : ℕ} (W : Word n) (l l' : Word k) (hg0 : 0 < g) (hgk : g < k)
    (hkn : k < n) (hgn : g ∣ n) (hgk' : g ∣ k)
    (hagree : ∀ t (ht : t + 1 < k), l ⟨t, by omega⟩ = l' ⟨t, by omega⟩)
    (hblk : ∀ i, (∀ t (ht : t < k), W ⟨(i * g + t) % n, Nat.mod_lt _ (by omega)⟩ = l ⟨t, ht⟩) ∨
      (∀ t (ht : t < k), W ⟨(i * g + t) % n, Nat.mod_lt _ (by omega)⟩ = l' ⟨t, ht⟩)) :
    ∃ μ : Word k, (μ = l ∨ μ = l') ∧
      (∀ i t (ht : t < k), W ⟨(i * g + t) % n, Nat.mod_lt _ (by omega)⟩ = μ ⟨t, ht⟩) ∧
      rotate ⟨g, hgk⟩ μ = μ := by
  have hlow : ∀ i t (ht : t + 1 < k),
      W ⟨(i * g + t) % n, Nat.mod_lt _ (by omega)⟩ = l ⟨t, by omega⟩ := by
    intro i t ht
    rcases hblk i with h | h
    · exact h t (by omega)
    · rw [h t (by omega), hagree t ht]
  -- the last letter of a block is a letter of the next block, so it is the same for all blocks
  have hlast : ∀ i,
      W ⟨(i * g + (k - 1)) % n, Nat.mod_lt _ (by omega)⟩ = l ⟨k - 1 - g, by omega⟩ := by
    intro i
    rw [← hlow (i + 1) (k - 1 - g) (by omega)]
    apply word_congr; congr 1; rw [Nat.add_mul]; omega
  obtain ⟨μ, hμ, h0⟩ : ∃ μ : Word k, (μ = l ∨ μ = l') ∧
      ∀ t (ht : t < k), W ⟨(0 * g + t) % n, Nat.mod_lt _ (by omega)⟩ = μ ⟨t, ht⟩ := by
    rcases hblk 0 with h | h
    · exact ⟨l, Or.inl rfl, h⟩
    · exact ⟨l', Or.inr rfl, h⟩
  have hall : ∀ i t (ht : t < k), W ⟨(i * g + t) % n, Nat.mod_lt _ (by omega)⟩ = μ ⟨t, ht⟩ := by
    intro i t ht
    rw [← h0 t ht]
    rcases Nat.lt_or_ge (t + 1) k with h | h
    · rw [hlow i t h, hlow 0 t h]
    · obtain rfl : t = k - 1 := by omega
      rw [hlast i, hlast 0]
  refine ⟨μ, hμ, hall, ?_⟩
  funext i
  obtain ⟨t, ht⟩ := i
  simp only [rotate]
  rw [← hall 0 _ (Nat.mod_lt _ (by omega))]
  rcases Nat.lt_or_ge (t + g) k with h | h
  · rw [← hall 1 t ht]
    apply word_congr; rw [Nat.mod_eq_of_lt h]; congr 1; ring
  · obtain ⟨d, hd⟩ := Nat.dvd_sub hgn hgk'
    rw [← hall (1 + d) t ht]
    apply word_congr
    have e1 : (t + g) % k = t + g - k := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    have e2 : (1 + d) * g + t = (t + g - k) + n := by
      rw [Nat.add_mul, one_mul, mul_comm d g, ← hd]; omega
    rw [e1, e2, Nat.add_mod_right, zero_mul, zero_add]

/-- **Paper Lemma 3.2 (renormalization).** For a good window `(a, k)` with `k ∤ n`, no nonzero
representative of length `n` has its leader point in the open window `(T, R)`. -/
theorem renorm {n k a c M w : ℕ} (g : IsGood a k) (hkn : ¬ k ∣ n) (hk : k < n)
    (r : Rank n) (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c) (hrw : r.val + c = 2 * w)
    (hw : 2 * w ≤ M) (hL : IsLeader M (M - 2 * w))
    (hrot : ∀ i, (rot1 n)^[i] r.val = 2 * sd M (2 ^ i * w) - c)
    (hT : wT a k < ((M - 2 * w : ℕ) : ℝ) / M) (hR : ((M - 2 * w : ℕ) : ℝ) / M < wR a k) :
    False := by
  obtain ⟨hk2, ha, h3, -⟩ := id g
  have hn1 : 1 ≤ n := by omega
  have hN2 : 2 ≤ 2 ^ n := two_le_two_pow (by omega)
  have hM : 0 < M := by rcases hc with rfl | rfl <;> omega
  set g0 := Nat.gcd k n with hg0
  have hgk : g0 ∣ k := Nat.gcd_dvd_left k n
  have hgn : g0 ∣ n := Nat.gcd_dvd_right k n
  have hgpos : 0 < g0 := Nat.gcd_pos_of_pos_left n (by omega)
  have hglt : g0 < k := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hgk) with h | h
    · exact h
    · exact absurd (h ▸ hgn) hkn
  -- Bezout: the multiples of `k` modulo `n` are the multiples of `g0`
  obtain ⟨j0, -, hj0⟩ := Nat.exists_mul_mod_eq_gcd (k := n) (n := k) (by omega)
  have hpos : ∀ i t, (j0 * i * k + t) % n = (i * g0 + t) % n := by
    intro i t
    have : j0 * i * k % n = i * g0 % n := by
      rw [show j0 * i * k = i * (k * j0) by ring, Nat.mul_mod, hj0]
      conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt (show g0 < n by omega)]
    rw [Nat.add_mod, this, ← Nat.add_mod]
  set l := grayWord (⟨2 ^ k - 1 - a, by omega⟩ : Rank k) with hl
  set l' := grayWord (⟨2 ^ k - a, Nat.sub_lt (Nat.two_pow_pos k) ha.pos⟩ : Rank k) with hl'
  have hblk : ∀ i,
      (∀ t (ht : t < k), grayWord r ⟨(i * g0 + t) % n, Nat.mod_lt _ (by omega)⟩ = l ⟨t, ht⟩) ∨
      (∀ t (ht : t < k), grayWord r ⟨(i * g0 + t) % n, Nat.mod_lt _ (by omega)⟩ = l' ⟨t, ht⟩) := by
    intro i
    rcases cyl_rot hk2 hk ha h3 r hc hMdef hw hL hrot hT hR (j0 * i) with h | h
    · left; intro t ht; exact (word_congr _ _ _ (hpos i t).symm).trans (h t ht)
    · right; intro t ht; exact (word_congr _ _ _ (hpos i t).symm).trans (h t ht)
  have hagree : ∀ t (ht : t + 1 < k), l ⟨t, by omega⟩ = l' ⟨t, by omega⟩ := by
    intro t ht
    have e := grayWord_succ_even (⟨2 ^ k - 1 - a, by omega⟩ : Rank k)
      (⟨2 ^ k - a, Nat.sub_lt (Nat.two_pow_pos k) ha.pos⟩ : Rank k) g.even
      (by dsimp only; omega) ⟨t, by omega⟩
    rw [hl, hl', e]
    split_ifs with h
    · exact absurd h (by simp only; omega)
    · rfl
  obtain ⟨μ, hμ, hall, hfix⟩ := blocks_uniform (grayWord r) l l' hgpos hglt hk hgn hgk hagree hblk
  have hl'eq : (⟨2 ^ k - a, Nat.sub_lt (Nat.two_pow_pos k) ha.pos⟩ : Rank k) =
      ⟨(blockRank a k).val ^^^ 1, xor01_lt (by omega) _ true⟩ :=
    Fin.ext (by change 2 ^ k - a = (2 ^ k - 1 - a) ^^^ 1; rw [Nat.xor_one_of_even g.even]; omega)
  rcases hμ with rfl | rfl
  · rcases g.2.2.2 with hp | ⟨rfl, rfl⟩
    · exact hp.2 ⟨g0, hglt⟩ (by simp only; omega) hfix
    · -- the window `(1, 2)`: every letter is a first letter, so the word is constant
      have hg1 : g0 = 1 := by omega
      have hconst : rotate ⟨1, by omega⟩ (grayWord r) = grayWord r := by
        funext i
        obtain ⟨p, hp⟩ := i
        simp only [rotate]
        calc grayWord r ⟨(p + 1) % n, _⟩
            = grayWord r ⟨((p + 1) * g0 + 0) % n, Nat.mod_lt _ (by omega)⟩ :=
              word_congr _ _ _ (by rw [hg1]; simp)
          _ = l ⟨0, by omega⟩ := hall _ 0 (by omega)
          _ = grayWord r ⟨(p * g0 + 0) % n, Nat.mod_lt _ (by omega)⟩ := (hall p 0 (by omega)).symm
          _ = grayWord r ⟨p, hp⟩ := word_congr _ _ _ (by rw [hg1]; simp [Nat.mod_eq_of_lt hp])
      have h1 := (rotate_eq_iff hn1 r ⟨1, by omega⟩).mp hconst
      rw [hrot 1, pow_one] at h1
      have hsd : sd M (2 * w) = w := by rcases hc with rfl | rfl <;> omega
      have h3w : M ≤ 3 * (M - 2 * w) := by
        unfold sd at hsd
        rcases lt_or_eq_of_le hw with h | h
        · rw [Nat.mod_eq_of_lt h] at hsd
          rcases le_total (2 * w) (M - 2 * w) with h' | h'
          · rw [min_eq_left h'] at hsd; omega
          · rw [min_eq_right h'] at hsd; omega
        · rw [h, Nat.mod_self, Nat.sub_zero, min_eq_left (Nat.zero_le _)] at hsd; omega
      have hR3 : wR 1 2 = 1 / 3 := by unfold wR; norm_num
      have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      rw [hR3, div_lt_iff₀ hMr] at hR
      have : (M : ℝ) ≤ 3 * ((M - 2 * w : ℕ) : ℝ) := by exact_mod_cast h3w
      linarith
  · exact g.barPrime.2 ⟨g0, hglt⟩ (by simp only; omega) (hl'eq ▸ hfix)

/-- Lemma 3.2 for an odd leader `s` modulo `M = 2^n ∓ 1`: `s` is the leader of a representative
(Lemma 2.1), so `s / M` is not in the open window. -/
theorem renorm_leader {n k a c M s : ℕ} (g : IsGood a k) (hkn : ¬ k ∣ n) (hk : k < n)
    (hc : c = 0 ∨ c = 1) (hMdef : M = 2 ^ n - 1 + 2 * c) (hs : Odd s) (hsM : s < M)
    (hL : IsLeader M s) (hT : wT a k < (s : ℝ) / M) (hR : (s : ℝ) / M < wR a k) : False := by
  have hn1 : 1 ≤ n := by have := g.1; omega
  obtain ⟨P, hP, hP1⟩ := two_pow_eq_two_mul hn1
  obtain ⟨u, hu⟩ := hs
  obtain ⟨w, hw2⟩ : ∃ w, M - s = 2 * w := ⟨(M - s) / 2, by rcases hc with rfl | rfl <;> omega⟩
  have hs' : M - 2 * w = s := by omega
  refine renorm (w := w) g hkn hk ⟨2 * w - c, by rcases hc with rfl | rfl <;> omega⟩ hc hMdef
    (by simp only; rcases hc with rfl | rfl <;> omega) (by omega) (by rwa [hs']) ?_
    (by rwa [hs']) (by rwa [hs'])
  intro i
  subst hMdef
  rcases hc with rfl | rfl
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
    exact rot1_iterate_even hn1 (by omega) i
  · simp only
    rw [show 2 ^ n - 1 + 2 * 1 = 2 ^ n + 1 by omega]
    exact rot1_iterate_odd hn1 (by omega) (by omega) i

end RenormWord

/-! ### The deletion lemma at every length -/

/-- `2^k - 1` does not divide `(2^(p-k) - 1) a` for a primitive window with `k ∤ p`. -/
lemma not_dvd_of_good {p a k : ℕ} (hkn : ¬ k ∣ p) (h : GoodWin p a k) :
    ¬ (2 ^ k - 1) ∣ (2 ^ (p - k) - 1) * a := by
  obtain ⟨⟨hk2, hkp, _, _⟩, _, hprim⟩ := h
  intro hd
  set i := p - k
  have hsplit : 2 ^ i - 1 = 2 ^ (i % k) * ((2 ^ k) ^ (i / k) - 1) + (2 ^ (i % k) - 1) := by
    have h1 : 2 ^ i = 2 ^ (i % k) * (2 ^ k) ^ (i / k) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have h2 : 1 ≤ (2 ^ k) ^ (i / k) := Nat.one_le_pow _ _ (by positivity)
    have h3 : 1 ≤ 2 ^ (i % k) := Nat.one_le_two_pow
    rw [h1, Nat.mul_sub, mul_one]
    have : 2 ^ (i % k) ≤ 2 ^ (i % k) * (2 ^ k) ^ (i / k) := Nat.le_mul_of_pos_right _ h2
    omega
  have hdvd1 : (2 ^ k - 1) ∣ (2 ^ k) ^ (i / k) - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow (2 ^ k) 1 (i / k)
  have hd2 : (2 ^ k - 1) ∣ (2 ^ (i % k) - 1) * a := by
    rw [hsplit, add_mul] at hd
    have : (2 ^ k - 1) ∣ 2 ^ (i % k) * ((2 ^ k) ^ (i / k) - 1) * a :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_left hdvd1 _) _
    exact (Nat.dvd_add_right this).mp hd
  by_cases hm : i % k = 0
  · have hki : k ∣ p := by
      have : k ∣ i := Nat.dvd_of_mod_eq_zero hm
      have : k ∣ i + k := Nat.dvd_add this dvd_rfl
      rwa [show i + k = p by omega] at this
    exact hkn hki
  · exact hprim (i % k) (Nat.pos_of_ne_zero hm) (Nat.mod_lt _ (by omega)) hd2

/-- Deletion by a primitive signed-leader window with `k ∤ p` rules out both kinds of leader,
at every length `p` (prime or not). -/
theorem not_leader_of_del {p a k s : ℕ} (hkn : ¬ k ∣ p) (g : IsGood a k)
    (hkp : k < p) (hd : Del p a k s) :
    ¬ IsLeader (2 ^ p - 1) s ∧ ¬ IsLeader (2 ^ p + 1) s := by
  have hgood := g.goodWin hkp
  obtain ⟨⟨hk2, -, haodd, ha3⟩, -, -⟩ := id hgood
  have hk : 1 ≤ k := by omega
  have hdel := (del_iff_nat hk hkp.le).mp hd
  have hs := hdel.1
  have hsd := sd_le_of_good hgood
  have hnd := not_dvd_of_good hkn hgood
  have hev := good_center_even hgood
  have hN : 2 ^ p = 2 ^ k * 2 ^ (p - k) := by rw [← pow_add]; congr 1; omega
  have hB4 : 4 ≤ 2 ^ k := four_le_two_pow hk2
  have hq2 : 2 ≤ 2 ^ (p - k) := two_le_two_pow (by omega)
  have hN2 : 2 ≤ 2 ^ p := two_le_two_pow (by omega)
  have hapos := haodd.pos
  have hM : 0 < 2 ^ k - 1 := by omega
  have hρ : a ≤ a * 2 ^ (p - k) % (2 ^ k - 1) := le_trans hsd (sd_le_mod _ _)
  have hml := Nat.mod_le (a * 2 ^ (p - k)) (2 ^ k - 1)
  -- a real-number view of the window, needed for renormalization
  have hwR : wR a k = a / ((2:ℝ) ^ k - 1) := rfl
  have hwT : wT a k = a * (2 ^ k - 2) / (2 ^ k * ((2:ℝ) ^ k - 1)) := by
    unfold wT wR; have : (2:ℝ) ^ k - 1 ≠ 0 := by
      have : (4:ℝ) ≤ 2 ^ k := two_pow_ge_four hk2
      linarith
    field_simp
  have hNr : (2 : ℝ) ^ p = 2 ^ k * 2 ^ (p - k) := pow_split hkp.le
  set q := 2 ^ (p - k) with hq
  set B := 2 ^ k with hB
  have hne : s ≠ a * q := by
    intro he; rw [← he] at hev
    exact (Nat.not_even_iff_odd.mpr hs) hev
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- left half: renormalization
    have hδnat : ((s : ℤ) - (a * q : ℕ)).natAbs = a * q - s := by omega
    have hdel2 := hdel.2
    rw [hδnat] at hdel2
    have hm := mult_le hM hsd (by omega : (a * q - s) * (B - 1) < a * q + a)
    have hδle : (a * q - s) * (B - 1) + a ≤ a * q := by
      generalize a * q % (B - 1) = ρ at hρ hm hml; omega
    -- real bounds
    have hBr : (4 : ℝ) ≤ B := by exact_mod_cast hB4
    have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    have har : (1 : ℝ) ≤ a := by exact_mod_cast hapos
    obtain ⟨δ, hδ⟩ : ∃ δ, s + δ = a * q := ⟨a * q - s, by omega⟩
    have hδle' : δ * (B - 1) + a ≤ a * q := by
      rw [show δ = a * q - s by omega]; exact hδle
    have hsr : (s : ℝ) = a * q - δ := by
      have : (s : ℝ) + δ = a * q := by exact_mod_cast hδ
      linarith
    have hδ1 : (δ : ℝ) * (B - 1) + a ≤ a * q := by
      have : ((δ * (B - 1) + a : ℕ) : ℝ) ≤ ((a * q : ℕ) : ℝ) := by exact_mod_cast hδle'
      push_cast [show 1 ≤ B by omega] at this; linarith
    have hδ0 : (0 : ℝ) ≤ δ := by positivity
    have hBm : (0 : ℝ) < (B : ℝ) - 1 := by linarith
    have hBc : ((2:ℝ) ^ k) = B := by rw [hB]; push_cast; ring
    have hqc : ((2:ℝ) ^ (p - k)) = q := by rw [hq]; push_cast; ring
    rw [hBc] at hwR hwT hNr
    rw [hqc] at hNr
    constructor
    · intro hL
      have hMr : ((2 ^ p - 1 : ℕ) : ℝ) = B * q - 1 := by
        rw [two_pow_sub_one_cast, hNr]
      have haq : a * q < B * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      refine renorm_leader g hkn hkp (Or.inl rfl) (by omega) hs (by omega) hL ?_ ?_
      · rw [hwT, hMr, div_lt_div_iff₀ (by positivity) (by nlinarith), hsr]
        nlinarith
      · rw [hwR, hMr, div_lt_div_iff₀ (by nlinarith) hBm, hsr]
        nlinarith
    · intro hL
      have hMr : ((2 ^ p + 1 : ℕ) : ℝ) = B * q + 1 := by push_cast; rw [hNr]
      have haq : a * q < B * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      refine renorm_leader g hkn hkp (Or.inr rfl) (by omega) hs (by omega) hL ?_ ?_
      · rw [hwT, hMr, div_lt_div_iff₀ (by positivity) (by positivity), hsr]
        nlinarith
      · rw [hwR, hMr, div_lt_div_iff₀ (by positivity) hBm, hsr]
        nlinarith
  · -- right half: a direct hole
    have hδnat : ((s : ℤ) - (a * q : ℕ)).natAbs = s - a * q := by omega
    have hdel2 := hdel.2
    rw [hδnat] at hdel2
    have hm := mult_le hM hsd (by omega : (s - a * q) * (B - 1) < a * q + a)
    have hstrict : (s - a * q) * (B - 1) + a < a * q := by
      by_contra hh
      have hρa : a * q % (B - 1) = a := by
        generalize a * q % (B - 1) = ρ at hρ hm hml ⊢; omega
      apply hnd
      have : (q - 1) * a = (s - a * q) * (B - 1) := by
        rw [Nat.sub_mul, one_mul, mul_comm q a]
        generalize a * q % (B - 1) = ρ at hρ hm hml hρa; omega
      rw [this]; exact dvd_mul_left _ _
    obtain ⟨δ, hδ⟩ : ∃ δ, s = a * q + δ := ⟨s - a * q, by omega⟩
    rw [hδ, Nat.add_sub_cancel_left] at hstrict
    have hBd : B * δ = δ * (B - 1) + δ := by
      rw [Nat.mul_sub, mul_one, mul_comm]
      have : δ ≤ δ * B := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hq1 : a ≤ a * q := Nat.le_mul_of_pos_right _ (by omega)
    constructor
    · intro hL
      have h1 : s ≤ sd (2 ^ p - 1) (B * s) := hL.2 k
      have h2 := sd_le_natAbs (2 ^ p - 1) (B * s) (a : ℤ) (by omega)
      have hBq : 1 ≤ B * q := by have := Nat.mul_le_mul hB4 hq2; omega
      have h3 : ((B * s : ℕ) : ℤ) - a * ((2 ^ p - 1 : ℕ) : ℤ) = ((B * δ : ℕ) : ℤ) + a := by
        have e : ((2 ^ p - 1 : ℕ) : ℤ) = (B : ℤ) * q - 1 := by
          rw [hN, Nat.cast_sub hBq]; push_cast; ring
        rw [e, hδ]; push_cast; ring
      rw [h3] at h2
      generalize δ * (B - 1) = Y at hBd hstrict
      generalize B * δ = X at hBd h2
      omega
    · intro hL
      have h1 : s ≤ sd (2 ^ p + 1) (B * s) := hL.2 k
      have h2 := sd_le_natAbs (2 ^ p + 1) (B * s) (a : ℤ) (by omega)
      have h3 : ((B * s : ℕ) : ℤ) - a * ((2 ^ p + 1 : ℕ) : ℤ) = ((B * δ : ℕ) : ℤ) - a := by
        have e : ((2 ^ p + 1 : ℕ) : ℤ) = (B : ℤ) * q + 1 := by
          rw [hN]; push_cast; ring
        rw [e, hδ]; push_cast; ring
      rw [h3] at h2
      generalize δ * (B - 1) = Y at hBd hstrict
      generalize B * δ = X at hBd h2
      generalize a * q = A at hstrict hq1 hδ
      omega

end GrayNecklaces
