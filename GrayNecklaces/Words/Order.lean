module

public import GrayNecklaces.Words.Ranks

/-!
# Gray order on words

Facts about the Gray (BRGC rank) order on words, used throughout: rank bits as prefix parities,
first-difference comparison (paper (G1)), prefixes (G2), concatenation and suffixes (G3), and
borders of primes are odd (paper Lemma 2.2).
-/

@[expose] public section

namespace GrayNecklaces

/-- `4 ≤ 2^k` for `k ≥ 2`. -/
lemma four_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 4 ≤ 2 ^ k :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

end GrayNecklaces

namespace GrayNecklaces

lemma word_congr {n : ℕ} (w : Word n) {a b : ℕ} (ha : a < n) (hb : b < n) (h : a = b) :
    w ⟨a, ha⟩ = w ⟨b, hb⟩ := by subst h; rfl

lemma rank_bit_top {n : ℕ} (r : Rank n) (hn : 0 < n) :
    r.val.testBit (n - 1) = grayWord r ⟨0, hn⟩ := by
  rw [grayWord_apply, testBit_gcode]
  simp only [Nat.sub_zero]
  rw [show n - 1 + 1 = n by omega, Nat.testBit_lt_two_pow r.isLt]; simp

lemma rank_bit_succ {n : ℕ} (r : Rank n) (i : ℕ) (h : i + 1 < n) :
    r.val.testBit (n - 1 - (i + 1)) = (grayWord r ⟨i + 1, h⟩ ^^ r.val.testBit (n - 1 - i)) := by
  rw [grayWord_apply, testBit_gcode]
  simp only
  rw [show n - 1 - (i + 1) + 1 = n - 1 - i by omega]
  cases r.val.testBit (n - 1 - (i + 1)) <;> cases r.val.testBit (n - 1 - i) <;> rfl

/-- The highest bit where two different numbers differ. -/
lemma exists_top_diff {x y : ℕ} (h : x ≠ y) :
    ∃ p, x.testBit p ≠ y.testBit p ∧ ∀ j, p < j → x.testBit j = y.testBit j := by
  have hne : x ^^^ y ≠ 0 := by
    intro h0; apply h
    apply Nat.eq_of_testBit_eq; intro i
    have := congrArg (fun z => z.testBit i) h0
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    revert this; cases x.testBit i <;> cases y.testBit i <;> simp
  obtain ⟨p, hp, hp'⟩ := Nat.exists_most_significant_bit hne
  refine ⟨p, ?_, fun j hj => ?_⟩
  · rw [Nat.testBit_xor] at hp
    cases hx : x.testBit p <;> cases hy : y.testBit p <;> simp_all
  · have := hp' j hj
    rw [Nat.testBit_xor] at this
    cases hx : x.testBit j <;> cases hy : y.testBit j <;> simp_all

lemma lt_of_top_diff {x y p : ℕ} (hx : x.testBit p = false) (hy : y.testBit p = true)
    (h : ∀ j, p < j → x.testBit j = y.testBit j) : x < y := Nat.lt_of_testBit p hx hy h

lemma rotate_rotate {n : ℕ} (w : Word n) (a b : Fin n) :
    rotate a (rotate b w) = rotate ⟨(a.val + b.val) % n,
        Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ w := by
  funext i
  simp only [rotate]
  congr 2
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_mod]

lemma rotate_zero {n : ℕ} (w : Word n) (h : 0 < n) : rotate ⟨0, h⟩ w = w := by
  funext i; simp [rotate, Nat.mod_eq_of_lt i.isLt]

/-- Words that agree on their first `i + 1` letters agree on the corresponding rank bits. -/
lemma rank_bits_agree {n : ℕ} (a b : Rank n) (i : ℕ) (hi : i < n)
    (h : ∀ j (hj : j ≤ i), grayWord a ⟨j, by omega⟩ = grayWord b ⟨j, by omega⟩) :
    ∀ j, j ≤ i → a.val.testBit (n - 1 - j) = b.val.testBit (n - 1 - j) := by
  intro j hj
  induction j with
  | zero =>
    simp only [Nat.sub_zero]
    rw [rank_bit_top a (by omega), rank_bit_top b (by omega)]; exact h 0 (by omega)
  | succ j ih =>
    rw [rank_bit_succ a j (by omega), rank_bit_succ b j (by omega), ih (by omega),
      h (j + 1) hj]

/-- If two words first differ at letter `j0` and `a` has rank bit `0` there, then `a < b`. -/
lemma lt_of_first_diff {n : ℕ} (a b : Rank n) (j0 : ℕ) (hj0 : j0 < n)
    (hpre : ∀ j (hj : j < j0), grayWord a ⟨j, by omega⟩ = grayWord b ⟨j, by omega⟩)
    (hne : grayWord a ⟨j0, hj0⟩ ≠ grayWord b ⟨j0, hj0⟩)
    (ha : a.val.testBit (n - 1 - j0) = false) : a < b := by
  have hb : b.val.testBit (n - 1 - j0) = true := by
    rcases Nat.eq_zero_or_pos j0 with h0 | hpos
    · subst h0
      have h1 := rank_bit_top a hj0
      have h2 := rank_bit_top b hj0
      simp only [Nat.sub_zero] at ha ⊢
      rw [h1] at ha; rw [h2]
      cases hx : grayWord b ⟨0, hj0⟩
      · exact absurd (ha.trans hx.symm) hne
      · rfl
    · have hag := rank_bits_agree a b (j0 - 1) (by omega) (fun j hj => hpre j (by omega))
        (j0 - 1) le_rfl
      have h1 := rank_bit_succ a (j0 - 1) (by omega)
      have h2 := rank_bit_succ b (j0 - 1) (by omega)
      have e : (⟨j0 - 1 + 1, by omega⟩ : Fin n) = ⟨j0,
          hj0⟩ := Fin.ext (show j0 - 1 + 1 = j0 by omega)
      rw [e, show n - 1 - (j0 - 1 + 1) = n - 1 - j0 by omega] at h1 h2
      rw [h2]; rw [h1] at ha; rw [← hag]
      revert ha hne
      cases grayWord a ⟨j0, hj0⟩ <;> cases grayWord b ⟨j0, hj0⟩ <;>
        cases a.val.testBit (n - 1 - (j0 - 1)) <;> simp
  apply lt_of_top_diff ha hb
  intro p hp
  by_cases hpn : n ≤ p
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by norm_num) hpn)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num) hpn))]
  push Not at hpn
  rcases Nat.eq_zero_or_pos j0 with h0 | hpos
  · omega
  have := rank_bits_agree a b (j0 - 1) (by omega) (fun j hj => hpre j (by omega))
    (n - 1 - p) (by omega)
  rwa [show n - 1 - (n - 1 - p) = p by omega] at this

/-! ### Gray-order facts -/

/-- Rank bits of a factor. Suppose the letters of `a` at positions `L + t` (`t < j`) are the
letters of `u`. Then the rank bit of `a` at word position `L + t` is the rank bit of `u` at `t`,
xor the rank bit of `a` just before the factor (`false` when `L = 0`). -/
lemma rank_bit_shift {n j : ℕ} (L : ℕ) (hLn : L + j ≤ n) (a : Rank n) (u : Rank j)
    (h : ∀ t (ht : t < j), grayWord a ⟨L + t, by omega⟩ = grayWord u ⟨t, ht⟩) (t : ℕ) (ht : t < j) :
    a.val.testBit (n - 1 - (L + t)) =
      (u.val.testBit (j - 1 - t) ^^ (if L = 0 then false else a.val.testBit (n - 1 - (L - 1)))) :=
          by
  induction t with
  | zero =>
    have hu := rank_bit_top u ht
    simp only [Nat.sub_zero] at hu ⊢
    rw [hu, ← h 0 ht]
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp only [Nat.zero_add, ite_true, Bool.xor_false]
      exact rank_bit_top a (by omega)
    · simp only [show L ≠ 0 by omega, ite_false, Nat.add_zero]
      have := rank_bit_succ a (L - 1) (by omega)
      have e : (⟨L - 1 + 1, by omega⟩ : Fin n) = ⟨L, by omega⟩ := Fin.ext (by simp; omega)
      rw [e, show n - 1 - (L - 1 + 1) = n - 1 - L by omega] at this
      exact this
  | succ t ih =>
    have ih' := ih (by omega)
    have h1 := rank_bit_succ a (L + t) (by omega)
    have h2 := rank_bit_succ u t ht
    rw [show L + (t + 1) = L + t + 1 by omega, h1, ih', h2]
    rw [show (⟨L + t + 1, by omega⟩ : Fin n) = ⟨L + (t + 1),
        by omega⟩ from Fin.ext (by simp; omega),
      h (t + 1) ht]
    cases grayWord u ⟨t + 1, ht⟩ <;> cases u.val.testBit (j - 1 - t) <;>
      cases (if L = 0 then false else a.val.testBit (n - 1 - (L - 1))) <;> rfl

/-- Rank bits of a prefix (the case `L = 0`). -/
lemma rank_bit_prefix {n j : ℕ} (hjn : j ≤ n) (a : Rank n) (u : Rank j)
    (h : ∀ t (ht : t < j), grayWord a ⟨t, by omega⟩ = grayWord u ⟨t, ht⟩) (t : ℕ) (ht : t < j) :
    a.val.testBit (n - 1 - t) = u.val.testBit (j - 1 - t) := by
  have := rank_bit_shift 0 (by omega) a u (fun t ht => by
    rw [show (⟨0 + t, by omega⟩ : Fin n) = ⟨t, by omega⟩ from Fin.ext (by simp)]; exact h t ht) t ht
  simpa using this

/-- The top `j` bits of a rank are the rank of the length-`j` prefix. -/
lemma shiftRight_prefix {n j : ℕ} (hjn : j ≤ n) (a : Rank n) (u : Rank j)
    (h : ∀ t (ht : t < j), grayWord a ⟨t, by omega⟩ = grayWord u ⟨t, ht⟩) :
    a.val >>> (n - j) = u.val := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_shiftRight]
  by_cases hk : k < j
  · have := rank_bit_prefix hjn a u h (j - 1 - k) (by omega)
    rwa [show n - 1 - (j - 1 - k) = n - j + k by omega,
      show j - 1 - (j - 1 - k) = k by omega] at this
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by norm_num)
        (by omega : j ≤ k))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by norm_num)
        (by omega : n ≤ n - j + k)))]

/-- **(G2)** If the length-`j` prefixes compare strictly, so do the words. -/
lemma lt_of_prefix_lt {n j : ℕ} (hjn : j ≤ n) (a b : Rank n) (u v : Rank j)
    (ha : ∀ t (ht : t < j), grayWord a ⟨t, by omega⟩ = grayWord u ⟨t, ht⟩)
    (hb : ∀ t (ht : t < j), grayWord b ⟨t, by omega⟩ = grayWord v ⟨t, ht⟩) (h : u < v) :
    a < b := by
  have h1 := shiftRight_prefix hjn a u ha
  have h2 := shiftRight_prefix hjn b v hb
  change a.val < b.val
  by_contra hc
  have : b.val >>> (n - j) ≤ a.val >>> (n - j) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (by omega)
  have : v.val ≤ u.val := by omega
  exact absurd h (not_lt.mpr this)

/-- At the first difference of `u < v`, the rank bit of `u` is `0`. -/
lemma rank_bit_false_of_lt {j : ℕ} (u v : Rank j) (p : ℕ) (hp : p < j)
    (hpre : ∀ t (ht : t < p), grayWord u ⟨t, by omega⟩ = grayWord v ⟨t, by omega⟩)
    (hne : grayWord u ⟨p, hp⟩ ≠ grayWord v ⟨p, hp⟩) (h : u < v) :
    u.val.testBit (j - 1 - p) = false := by
  by_contra hc
  have hc' : u.val.testBit (j - 1 - p) = true := by simpa using hc
  have hv : v.val.testBit (j - 1 - p) = false := by
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0
      have h1 := rank_bit_top u hp; have h2 := rank_bit_top v hp
      simp only [Nat.sub_zero] at hc' ⊢
      rw [h1] at hc'; rw [h2]
      revert hne hc'; cases grayWord u ⟨0, hp⟩ <;> cases grayWord v ⟨0, hp⟩ <;> simp
    · have hag := rank_bits_agree u v (p - 1) (by omega) (fun t ht => hpre t (by omega))
        (p - 1) le_rfl
      have h1 := rank_bit_succ u (p - 1) (by omega)
      have h2 := rank_bit_succ v (p - 1) (by omega)
      have e : (⟨p - 1 + 1, by omega⟩ : Fin j) = ⟨p, hp⟩ := Fin.ext (show p - 1 + 1 = p by omega)
      rw [e, show j - 1 - (p - 1 + 1) = j - 1 - p by omega] at h1 h2
      rw [h2]; rw [h1] at hc'; rw [← hag]
      revert hne hc'
      cases grayWord u ⟨p, hp⟩ <;> cases grayWord v ⟨p, hp⟩ <;>
        cases u.val.testBit (j - 1 - (p - 1)) <;> simp
  have := lt_of_first_diff v u p hp (fun t ht => (hpre t ht).symm) (fun h' => hne h'.symm) hv
  exact absurd h (not_lt.mpr this.le)

/-- Ranks whose words agree on the first `L` letters have equal top `L` bits. -/
lemma shiftRight_eq_of_letters {n L : ℕ} (hL : L ≤ n) (a b : Rank n)
    (h : ∀ t (ht : t < L), grayWord a ⟨t, by omega⟩ = grayWord b ⟨t, by omega⟩) :
    a.val >>> (n - L) = b.val >>> (n - L) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hk : k < L
  · rcases Nat.eq_zero_or_pos L with h0 | h0
    · omega
    · have := rank_bits_agree a b (L - 1) (by omega) (fun t ht => h t (by omega)) (L - 1 - k)
        (by omega)
      rwa [show n - 1 - (L - 1 - k) = n - L + k by omega] at this
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by norm_num)
        (by omega : n ≤ n - L + k))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num)
        (by omega : n ≤ n - L + k)))]

/-- Equal top `L` bits give equal first `L` letters. -/
lemma letters_of_shiftRight_eq {n L : ℕ} (hL : L ≤ n) (a b : Rank n)
    (h : a.val >>> (n - L) = b.val >>> (n - L)) (t : ℕ) (ht : t < L) :
    grayWord a ⟨t, by omega⟩ = grayWord b ⟨t, by omega⟩ := by
  have hb : ∀ k, n - L ≤ k → a.val.testBit k = b.val.testBit k := fun k hk => by
    have := congrArg (fun z => z.testBit (k - (n - L))) h
    simp only [Nat.testBit_shiftRight] at this
    rwa [show n - L + (k - (n - L)) = k by omega] at this
  rw [grayWord_apply, grayWord_apply, testBit_gcode, testBit_gcode, hb _ (by simp only; omega),
    hb _ (by simp only; omega)]

/-- The prefix bit before position `L` (`false` for `L = 0`). -/
def preBit {n : ℕ} (a : Rank n) (L : ℕ) : Bool :=
  if L = 0 then false else a.val.testBit (n - 1 - (L - 1))

/-- **Suffix lemma.** The low `ℓ` bits of a rank are the rank of the suffix of length `ℓ`
(`L + ℓ = n`), reflected when the prefix has odd weight. -/
lemma mod_suffix {n L ℓ : ℕ} (hℓ : L + ℓ = n) (a : Rank n) (u : Rank ℓ)
    (h : ∀ t (ht : t < ℓ), grayWord a ⟨L + t, by omega⟩ = grayWord u ⟨t, ht⟩) :
    a.val % 2 ^ ℓ = if preBit a L then 2 ^ ℓ - 1 - u.val else u.val := by
  have hc : 2 ^ ℓ - 1 - u.val < 2 ^ ℓ := by have := u.isLt; omega
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < ℓ
  · simp only [hk, decide_true, Bool.true_and]
    have hsh := rank_bit_shift L (by omega) a u h (ℓ - 1 - k) (by omega)
    rw [show n - 1 - (L + (ℓ - 1 - k)) = k by omega,
      show ℓ - 1 - (ℓ - 1 - k) = k by omega] at hsh
    rw [hsh]; unfold preBit
    cases hp : (if L = 0 then false else a.val.testBit (n - 1 - (L - 1)))
    · simp
    · simp only [ite_true, Bool.xor_true]; rw [testBit_compl u.isLt hk]
  · simp only [hk, decide_false, Bool.false_and]
    split_ifs
    · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num)
        (by omega)))).symm
    · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by norm_num)
        (by omega)))).symm

/-- **(G3)** Two words with a common prefix of length `L` compare as their suffixes, reversed
after an odd prefix. -/
lemma lt_iff_suffix {n L ℓ : ℕ} (hℓ : L + ℓ = n) (a b : Rank n)
    (hpre : ∀ t (ht : t < L), grayWord a ⟨t, by omega⟩ = grayWord b ⟨t, by omega⟩)
    (u v : Rank ℓ)
    (hu : ∀ t (ht : t < ℓ), grayWord a ⟨L + t, by omega⟩ = grayWord u ⟨t, ht⟩)
    (hv : ∀ t (ht : t < ℓ), grayWord b ⟨L + t, by omega⟩ = grayWord v ⟨t, ht⟩) :
    a < b ↔ (if preBit a L then v < u else u < v) := by
  have htop := shiftRight_eq_of_letters (by omega) a b hpre
  rw [show n - L = ℓ by omega] at htop
  have hpb : preBit a L = preBit b L := by
    unfold preBit
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · simp [h0]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact rank_bits_agree a b (L - 1) (by omega) (fun t ht => hpre t (by omega)) (L - 1) le_rfl
  have ha := mod_suffix hℓ a u hu
  have hb := mod_suffix hℓ b v hv
  rw [← hpb] at hb
  have hda := Nat.div_add_mod a.val (2 ^ ℓ)
  have hdb := Nat.div_add_mod b.val (2 ^ ℓ)
  rw [← Nat.shiftRight_eq_div_pow] at hda hdb
  rw [htop] at hda
  have hu' := u.isLt; have hv' := v.isLt
  change a.val < b.val ↔ _
  generalize a.val % 2 ^ ℓ = A at ha hda
  generalize b.val % 2 ^ ℓ = B at hb hdb
  generalize 2 ^ ℓ * (b.val >>> ℓ) = T at hda hdb
  cases hp : preBit a L <;> simp only [hp, ite_true, ite_false, Bool.false_eq_true] at ha hb ⊢
  · rw [Fin.lt_def]; omega
  · rw [Fin.lt_def]; omega

lemma preBit_congr {n L : ℕ} (hL : L ≤ n) (a b : Rank n)
    (h : ∀ t (ht : t < L), grayWord a ⟨t, by omega⟩ = grayWord b ⟨t, by omega⟩) :
    preBit a L = preBit b L := by
  unfold preBit
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · simp [h0]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact rank_bits_agree a b (L - 1) (by omega) (fun t ht => h t (by omega)) (L - 1) le_rfl

/-! ### Tools for paper Lemma 10.4 -/

/-- The rank of a word. -/
noncomputable def rk {j : ℕ} (w : Word j) : Rank j := Function.surjInv (grayWord_bijective j).2 w

lemma grayWord_rk {j : ℕ} (w : Word j) : grayWord (rk w) = w := Function.surjInv_eq _ w

lemma rk_grayWord {j : ℕ} (r : Rank j) : rk (grayWord r) = r :=
  grayWord_injective j (grayWord_rk _)

/-- Words squeezed between two words with a common prefix share it. -/
lemma letters_of_between {n L : ℕ} (hL : L ≤ n) (a x b : Rank n)
    (hab : ∀ t (ht : t < L), grayWord a ⟨t, by omega⟩ = grayWord b ⟨t, by omega⟩)
    (h1 : a ≤ x) (h2 : x ≤ b) (t : ℕ) (ht : t < L) :
    grayWord x ⟨t, by omega⟩ = grayWord b ⟨t, by omega⟩ := by
  have htop := shiftRight_eq_of_letters hL a b hab
  have hmono : ∀ c d : Rank n, c ≤ d → c.val >>> (n - L) ≤ d.val >>> (n - L) := by
    intro c d hcd
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right hcd
  have : x.val >>> (n - L) = b.val >>> (n - L) := by
    have := hmono a x h1; have := hmono x b h2; omega
  exact letters_of_shiftRight_eq hL x b this t ht

/-- Prefix monotonicity: if `a < b`, their length-`L` prefixes compare weakly. -/
lemma prefix_le_of_lt {n L : ℕ} (hL : L ≤ n) (a b : Rank n) (u v : Rank L)
    (hu : ∀ t (ht : t < L), grayWord a ⟨t, by omega⟩ = grayWord u ⟨t, ht⟩)
    (hv : ∀ t (ht : t < L), grayWord b ⟨t, by omega⟩ = grayWord v ⟨t, ht⟩) (h : a < b) : u ≤ v := by
  have h1 := shiftRight_prefix hL a u hu
  have h2 := shiftRight_prefix hL b v hv
  change u.val ≤ v.val
  rw [← h1, ← h2, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right h.le

/-- Flipping the first letter complements the rank. -/
lemma rank_flip_first {ℓ : ℕ} (hℓ : 0 < ℓ) (y y' : Rank ℓ)
    (h0 : grayWord y' ⟨0, hℓ⟩ ≠ grayWord y ⟨0, hℓ⟩)
    (h : ∀ t (ht : t < ℓ), 0 < t → grayWord y' ⟨t, ht⟩ = grayWord y ⟨t, ht⟩) :
    y'.val = 2 ^ ℓ - 1 - y.val := by
  have hb : ∀ t (ht : t < ℓ), y'.val.testBit (ℓ - 1 - t) = !y.val.testBit (ℓ - 1 - t) := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.sub_zero]
      rw [rank_bit_top y' hℓ, rank_bit_top y hℓ]
      revert h0; cases grayWord y' ⟨0, hℓ⟩ <;> cases grayWord y ⟨0, hℓ⟩ <;> simp
    | succ t ih =>
      rw [rank_bit_succ y' t ht, rank_bit_succ y t ht, ih (by omega), h (t + 1) ht (by omega)]
      cases grayWord y ⟨t + 1, ht⟩ <;> cases y.val.testBit (ℓ - 1 - t) <;> rfl
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < ℓ
  · have := hb (ℓ - 1 - k) (by omega)
    rw [show ℓ - 1 - (ℓ - 1 - k) = k by omega] at this
    rw [this, testBit_compl y.isLt hk]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le y'.isLt (Nat.pow_le_pow_right (by norm_num)
        (by omega : ℓ ≤ k))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 2 ^ ℓ - 1 - y.val < 2 ^ ℓ by
        have := y.isLt; omega) (Nat.pow_le_pow_right (by norm_num) (by omega : ℓ ≤ k)))]

/-- A rotation of maximal rank exists, and it is a representative. -/
lemma exists_max_rot {j : ℕ} (hj : 0 < j) (w : Word j) :
    ∃ i : Fin j, (∀ k : Fin j, rk (rotate k w) ≤ rk (rotate i w)) ∧
      IsRepresentativeRank (rk (rotate i w)) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k : Fin j => rk (rotate k w))
    ⟨⟨0, hj⟩, Finset.mem_univ _⟩
  refine ⟨i, fun k => hi k (Finset.mem_univ _), ?_⟩
  intro s ⟨k, hk⟩
  rw [grayWord_rk, rotate_rotate] at hk
  rw [← rk_grayWord s, hk]
  exact hi _ (Finset.mem_univ _)

/-! ### First differences, and borders (paper Lemma 2.2) -/

/-- **First-difference rule (G1).** If `a` and `b` agree before `q` and differ at `q`, then
`a < b` exactly when the rank bit of `a` at `q` is `0`. -/
lemma lt_iff_bit_of_first_diff {n : ℕ} (a b : Rank n) (q : ℕ) (hq : q < n)
    (hpre : ∀ t (ht : t < q), grayWord a ⟨t, by omega⟩ = grayWord b ⟨t, by omega⟩)
    (hne : grayWord a ⟨q, hq⟩ ≠ grayWord b ⟨q, hq⟩) :
    a < b ↔ a.val.testBit (n - 1 - q) = false :=
  ⟨rank_bit_false_of_lt a b q hq hpre hne, lt_of_first_diff a b q hq hpre hne⟩

/-- Two different words have a first difference. -/
lemma exists_first_diff {n : ℕ} (u v : Word n) (h : u ≠ v) :
    ∃ q, ∃ hq : q < n, (∀ t (ht : t < q), u ⟨t, by omega⟩ = v ⟨t, by omega⟩) ∧
      u ⟨q, hq⟩ ≠ v ⟨q, hq⟩ := by
  have hex : ∃ q, ∃ hq : q < n, u ⟨q, hq⟩ ≠ v ⟨q, hq⟩ := by
    by_contra hc; push Not at hc; exact h (funext fun i => hc i.val i.isLt)
  classical
  let q := Nat.find hex
  obtain ⟨hq, hne⟩ := Nat.find_spec hex
  refine ⟨q, hq, fun t ht => ?_, hne⟩
  by_contra hc
  exact Nat.find_min hex ht ⟨by omega, hc⟩

/-- **Paper Lemma 2.2 (borders are odd).** A border of an aperiodic representative has odd
weight: if the first `l` letters of `w` equal its last `l` letters (`0 < l < j`), the rank bit of
`w` at `l - 1` is `1`. -/
theorem border_odd {j : ℕ} (w : Rank j) (hw : IsPrime w) (l : ℕ) (hl0 : 0 < l) (hlj : l < j)
    (hb : ∀ t (ht : t < l), grayWord w ⟨t, by omega⟩ = grayWord w ⟨j - l + t, by omega⟩) :
    w.val.testBit (j - 1 - (l - 1)) = true := by
  by_contra hodd
  have hev : w.val.testBit (j - 1 - (l - 1)) = false := by simpa using hodd
  -- `rot_{j-l} w = α w₂` and `w = α w₁`, with common even prefix `α` of length `l`
  set A := rotate ⟨j - l, by omega⟩ (grayWord w) with hA
  set B := rotate ⟨l, by omega⟩ (grayWord w) with hB
  have hAw : rk A < w := by
    have hle := hw.1 (rk A) ⟨⟨j - l, by omega⟩, by rw [grayWord_rk]⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; apply hw.2 ⟨j - l, by omega⟩ (by simp only; omega)
      have e : grayWord w = A := by rw [← h, grayWord_rk]
      exact e.symm
  have hBw : rk B < w := by
    have hle := hw.1 (rk B) ⟨⟨l, by omega⟩, by rw [grayWord_rk]⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; apply hw.2 ⟨l, by omega⟩ (by simp only; omega)
      have e : grayWord w = B := by rw [← h, grayWord_rk]
      exact e.symm
  -- letters
  have hAt : ∀ t (ht : t < j), A ⟨t, ht⟩ = grayWord w ⟨(t + (j - l)) % j,
      Nat.mod_lt _ (by omega)⟩ :=
    fun t ht => rfl
  have hBt : ∀ t (ht : t < j), B ⟨t, ht⟩ = grayWord w ⟨(t + l) % j, Nat.mod_lt _ (by omega)⟩ :=
    fun t ht => rfl
  -- `B = w₁ α` and `w = w₂ α` share the suffix `α`; compare the prefixes `w₁` and `w₂`
  obtain ⟨u1, hu1⟩ := (grayWord_bijective (j - l)).2
    (fun t : Fin (j - l) => grayWord w ⟨l + t.val, by omega⟩)
  obtain ⟨u2, hu2⟩ := (grayWord_bijective (j - l)).2
    (fun t : Fin (j - l) => grayWord w ⟨t.val, by omega⟩)
  have hw12 : u1 ≤ u2 := by
    apply prefix_le_of_lt (by omega) (rk B) w u1 u2
    · intro t ht
      rw [grayWord_rk, hBt t (by omega), hu1]; dsimp only
      exact word_congr _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · intro t ht; rw [hu2]
    · exact hBw
  have hne12 : u1 ≠ u2 := by
    intro heq
    apply hw.2 ⟨l, by omega⟩ (by simp only; omega)
    funext ⟨t, ht⟩
    change grayWord w ⟨(t + l) % j, _⟩ = grayWord w ⟨t, ht⟩
    by_cases htl : t < j - l
    · have := congrArg (fun z => grayWord z ⟨t, htl⟩) heq
      simp only [hu1, hu2] at this
      rw [← this]; exact word_congr _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [word_congr (grayWord w) _ (by omega : t + l - j < j)
        (show (t + l) % j = t + l - j
            by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])]
      rw [hb (t + l - j) (by omega)]
      exact word_congr _ _ _ (by omega)
  have h12 : u1 < u2 := lt_of_le_of_ne hw12 hne12
  -- `A = α w₂` and `w = α w₁`: common prefix `α` of length `l`, even, so `rk A < w` gives `u2 < u1`
  have hcmp := lt_iff_suffix (L := l) (ℓ := j - l) (by omega) (rk A) w
    (fun t ht => by
      rw [grayWord_rk, hAt t (by omega)]
      rw [word_congr (grayWord w) _ (by omega : j - l + t < j)
        (show (t + (j - l)) % j = j - l + t by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      exact (hb t ht).symm)
    u2 u1
    (fun t ht => by
      rw [grayWord_rk, hAt (l + t) (by omega), hu2]; dsimp only
      exact word_congr _ _ _ (by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
    (fun t ht => by rw [hu1])
  have hpb : preBit (rk A) l = false := by
    unfold preBit; rw [ite_eq_right (by omega)]
    rw [rank_bits_agree (rk A) w (l - 1) (by omega) (fun t ht => by
      rw [grayWord_rk, hAt t (by omega),
        word_congr (grayWord w) _ (by omega : j - l + t < j)
          (show (t + (j - l)) % j = j - l + t by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      exact (hb t (by omega)).symm) (l - 1) le_rfl]
    exact hev
  rw [hpb, ite_eq_right (by simp)] at hcmp
  exact absurd (hcmp.mp hAw) (not_lt.mpr h12.le)

/-! ### Gray codes, first blocks and bars -/

lemma gcode_shiftRight (r m : ℕ) : gcode (r >>> m) = gcode r >>> m := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_gcode, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    testBit_gcode]
  rw [show m + (t + 1) = m + t + 1 by ring]

lemma gcode_lt {x k : ℕ} (hx : x < 2 ^ k) : gcode x < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit; intro i hi
  rw [testBit_gcode, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right
    (by norm_num) hi)), Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right
    (by norm_num) (by omega)))]
  rfl

/-- The first `k` letters of `grayWord r` are `grayWord ρ` iff the top `k` bits of `r` are `ρ`. -/
lemma firstBlock_iff {n k : ℕ} (hkn : k ≤ n) (r : Rank n) (ρ : Rank k) :
    (∀ i : Fin k, grayWord r ⟨i.val, by omega⟩ = grayWord ρ i) ↔ r.val >>> (n - k) = ρ.val := by
  have hsh : r.val >>> (n - k) < 2 ^ k := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, show n - k + k = n by omega]; exact r.isLt
  have key : ∀ i : Fin k, grayWord r ⟨i.val, by omega⟩ =
      (gcode (r.val >>> (n - k))).testBit (k - 1 - i.val) := by
    intro i
    rw [grayWord_apply, gcode_shiftRight, Nat.testBit_shiftRight]
    congr 1; simp only; have := i.isLt; omega
  constructor
  · intro h
    apply gcode_inj
    apply Nat.eq_of_testBit_eq; intro t
    by_cases ht : t < k
    · have := h ⟨k - 1 - t, by omega⟩
      rw [key, grayWord_apply] at this
      simp only at this
      rwa [show k - 1 - (k - 1 - t) = t by omega] at this
    · push Not at ht
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (gcode_lt hsh) (Nat.pow_le_pow_right
          (by norm_num) ht)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (gcode_lt ρ.isLt) (Nat.pow_le_pow_right
          (by norm_num) ht))]
  · intro h i
    rw [key, grayWord_apply, h]

lemma gcode_one : gcode 1 = 1 := by decide

/-- `bar (grayWord ρ)` is `grayWord (ρ xor 1)`. -/
lemma bar_grayWord {k : ℕ} (hk : 1 ≤ k) (ρ : Rank k) :
    bar (grayWord ρ) = grayWord ⟨ρ.val ^^^ 1, by
      apply Nat.lt_pow_two_of_testBit; intro i hi
      rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (lt_of_lt_of_le ρ.isLt
        (Nat.pow_le_pow_right (by norm_num) hi))]
      have : (1 : ℕ).testBit i = false := by
        rw [Nat.testBit_lt_two_pow]; calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [this]; rfl⟩ := by
  funext i
  unfold bar
  rw [grayWord_apply, grayWord_apply]
  simp only
  rw [gcode_xor, gcode_one, Nat.testBit_xor]
  split_ifs with h
  · rw [show k - 1 - i.val = 0 by omega]; simp
  · have : (1 : ℕ).testBit (k - 1 - i.val) = false := by
      rw [Nat.testBit_lt_two_pow]
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1 - i.val) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [this]; simp

lemma rotate_eq_iff {n : ℕ} (hn : 1 ≤ n) (r : Rank n) (k : Fin n) :
    rotate k (grayWord r) = grayWord r ↔ (rot1 n)^[k.val] r.val = r.val := by
  rw [rotate_grayWord hn]
  constructor
  · intro h; exact congrArg Fin.val (grayWord_injective n h)
  · intro h; congr 1; exact Fin.ext h

end GrayNecklaces
