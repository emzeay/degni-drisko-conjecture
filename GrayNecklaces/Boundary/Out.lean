module

public import GrayNecklaces.Boundary.Words

/-!
# Boundary lemma: the step out of a block

Paper Theorem 10.1, the step out of a block, with Lemmas 10.2 (the gap), 10.3 (the exit word) and
10.4 (escape from the gap): the representative after `λ^m` is `λ^{m-1} ν` (`boundaryOut`), and the
step is one bit (`step_out_of_block`).
-/

@[expose] public section

namespace GrayNecklaces

/-! ### Paper Lemma 10.3: `λ^{m-1} ν` is a representative -/

/-- Positions in the last block of a word of length `n` cut into blocks of length `j ∣ n`. -/
lemma mod_last_block {n j x : ℕ} (hjd : j ∣ n) (hjn : j ≤ n) (hx1 : n - j ≤ x) (hx2 : x < n) :
    x % j = x - (n - j) := by
  obtain ⟨m, rfl⟩ := hjd
  rcases m with _ | m
  · simp at hx2
  · have hnj : j * (m + 1) - j = j * m := by rw [Nat.mul_succ]; omega
    rw [hnj] at hx1 ⊢
    rw [show x = (x - j * m) + j * m by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by rw [Nat.mul_succ] at hx2; omega)]
    omega

/-- `λ^{m-1} ν` is `λ^m` with the single letter at `n - j + p` changed to `ν p`. -/
lemma prefixPower_apply {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (hjn : j ≤ n) (lam nu : Word j)
    (p : Fin j) (hpu : ∀ q : Fin j, q ≠ p → lam q = nu q) (x : Fin n) :
    prefixPowerThen hj lam nu x =
      if x.val = n - j + p.val then nu p else lam ⟨x.val % j, Nat.mod_lt _ hj⟩ := by
  unfold prefixPowerThen
  by_cases h1 : x.val + j < n
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
  · rw [ite_eq_right h1]
    have hm := mod_last_block hjd hjn (by omega) x.isLt
    by_cases h2 : x.val = n - j + p.val
    · rw [ite_eq_left h2]; congr 1; ext; simp only; omega
    · rw [ite_eq_right h2]
      exact (hpu _ (fun he => h2 (by have := congrArg Fin.val he; simp only at this; omega))).symm

lemma mod_cancel_lt {j t t' i : ℕ} (ht : t < j) (ht' : t' < j)
    (h : (t + i) % j = (t' + i) % j) : t = t' := by
  have := Nat.ModEq.add_right_cancel' i h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at this

/-- The rank bit closing a run of whole blocks `λ^k` of even rank is `0`. -/
lemma rank_bit_blocks {n j : ℕ} (a : Rank n) (lamR : Rank j) (hev : Even lamR.val) (hj : 0 < j) :
    ∀ k, 0 < k → ∀ _hkn : k * j ≤ n,
      (∀ x (hx : x < k * j), grayWord a ⟨x, by omega⟩ = grayWord lamR ⟨x % j, Nat.mod_lt _ hj⟩) →
      a.val.testBit (n - 1 - (k * j - 1)) = false := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hkn hw
    have hsh := rank_bit_shift (k * j) (by rw [Nat.succ_mul] at hkn; omega) a lamR
      (fun t ht => by
        rw [hw (k * j + t) (by rw [Nat.succ_mul]; omega)]
        congr 1; ext; simp only
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]) (j - 1) (by omega)
    rw [show k * j + (j - 1) = (k + 1) * j - 1 by rw [Nat.succ_mul]; omega] at hsh
    rw [hsh, show j - 1 - (j - 1) = 0 by omega, Nat.testBit_zero]
    have h0 : lamR.val % 2 = 0 := Nat.even_iff.mp hev
    simp only [h0]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · rw [ite_eq_right (by positivity)]
      have := ih hk (by rw [Nat.succ_mul] at hkn; omega)
        (fun x hx => hw x (by rw [Nat.succ_mul]; omega))
      rw [show k * j - 1 = k * j - 1 by rfl] at this
      simpa using this

/-- **Paper Lemma 10.3.** Every nontrivial rotation of `λ^{m-1} ν` has smaller rank, so it is an
aperiodic representative. Hypotheses: `λ` prime of even rank, `ν` a representative below `λ`
differing from it in one letter. -/
theorem prefixPower_rot_lt {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (hjn : j < n)
    (lamR nuR : Rank j) (hlam : IsPrime lamR) (hev : Even lamR.val)
    (hnu : IsRepresentativeRank nuR) (hlt : nuR < lamR)
    (hdiff : DifferInOneBit (grayWord lamR) (grayWord nuR))
    (r : Rank n) (hr : grayWord r = prefixPowerThen hj (grayWord lamR) (grayWord nuR))
    (s : Rank n) (c : Fin n) (hc : grayWord s = rotate c (grayWord r)) (hc0 : c.val ≠ 0) :
    s < r := by
  obtain ⟨p, hp, hpu⟩ := hdiff
  have hpj : p.val < j := p.isLt
  have hcl : c.val < n := c.isLt
  have hpu' : ∀ q : Fin j, q ≠ p → grayWord lamR q = grayWord nuR q := hpu
  have hw := prefixPower_apply hj hjd hjn.le (grayWord lamR) (grayWord nuR) p hpu'
  obtain ⟨m, hm⟩ := id hjd
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · simp at hm; omega
    · simp at hm; omega
    · omega
  have h2j : 2 * j ≤ n := by have := Nat.mul_le_mul_left j hm2; omega
  have hn : 0 < n := by omega
  -- letters of `s` and `r`
  have hs : ∀ x : Fin n, grayWord s x = if (x.val + c.val) % n = n - j + p.val then
      grayWord nuR p else grayWord lamR ⟨(x.val + c.val) % j, Nat.mod_lt _ hj⟩ := by
    intro x
    rw [hc]; unfold rotate; rw [hr, hw]
    dsimp only
    by_cases h : (x.val + c.val) % n = n - j + p.val
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]; congr 1; ext; exact Nat.mod_mod_of_dvd _ hjd
  have hs' : ∀ x (hx : x < n), grayWord s ⟨x, hx⟩ = if (x + c.val) % n = n - j + p.val then
      grayWord nuR p else grayWord lamR ⟨(x + c.val) % j, Nat.mod_lt _ hj⟩ := fun x hx => hs ⟨x, hx⟩
  have hrw : ∀ x : Fin n, x.val < n - j → grayWord r x = grayWord lamR ⟨x.val % j,
      Nat.mod_lt _ hj⟩ := by
    intro x hx; rw [hr, hw, ite_eq_right (by omega)]
  by_cases hcj : c.val % j = 0
  · -- rotation by whole blocks: first difference at `L + p`, with `L = n - j - c`
    set L := n - j - c.val with hL
    have hcq : j ≤ c.val := by
      have hdm := Nat.div_add_mod c.val j
      rcases Nat.eq_zero_or_pos (c.val / j) with h0 | h0
      · rw [hcj, h0] at hdm; omega
      · have := Nat.le_mul_of_pos_right j h0; omega
    have hcn : c.val ≤ n - j := by
      obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero hcj
      have h1 : j * d < j * m := by rw [← hd, ← hm]; exact c.isLt
      have h2 : d < m := Nat.lt_of_mul_lt_mul_left h1
      have h3 : j * d ≤ j * (m - 1) := Nat.mul_le_mul_left j (by omega)
      have h4 : j * (m - 1) = j * m - j := Nat.mul_sub_one j m
      omega
    have hLdiv : j ∣ L := by
      rw [hL]; apply Nat.dvd_sub (Nat.dvd_sub hjd (dvd_refl j)) (Nat.dvd_of_mod_eq_zero hcj)
    -- agreement before `L + p`
    have hpre : ∀ x (hx : x < L + p.val), grayWord s ⟨x, by omega⟩ = grayWord r ⟨x, by omega⟩ := by
      intro x hx
      rw [hs' x (by omega), ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
        hrw ⟨x, by omega⟩ (by simp; omega)]
      congr 1; ext; simp only
      obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero hcj
      rw [hd, Nat.add_mul_mod_self_left]
    have hne : grayWord s ⟨L + p.val, by omega⟩ ≠ grayWord r ⟨L + p.val, by omega⟩ := by
      rw [hs' (L + p.val) (by omega), ite_eq_left (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
        hrw ⟨L + p.val, by omega⟩ (by simp only; omega)]
      have : (⟨(L + p.val) % j, Nat.mod_lt _ hj⟩ : Fin j) = p := by
        ext; simp only
        obtain ⟨e, he⟩ := hLdiv
        rw [he, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.isLt]
      rw [this]; exact fun h => hp h.symm
    -- rank bit of `s` at `L + p`
    have hsbit : s.val.testBit (n - 1 - (L + p.val)) = false := by
      have hsh := rank_bit_shift L (by omega) s nuR (fun t ht => by
        rw [hs' (L + t) (by omega)]
        have e1 : (L + t + c.val) % n = n - j + t := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have e2 : (L + t + c.val) % j = t := by
          rw [← Nat.mod_mod_of_dvd _ hjd, e1, mod_last_block hjd hjn.le (by omega) (by omega)]
          omega
        by_cases htp : t = p.val
        · rw [ite_eq_left (by omega)]; congr 1; ext; simp [htp]
        · rw [ite_eq_right (by omega), show (⟨(L + t + c.val) % j, Nat.mod_lt _ hj⟩ : Fin j) = ⟨t,
            ht⟩
            from Fin.ext e2]
          exact hpu' ⟨t, ht⟩ (fun he => htp (congrArg Fin.val he))) p.val p.isLt
      have hnub := rank_bit_false_of_lt nuR lamR p.val p.isLt
        (fun t ht => (hpu' ⟨t, by omega⟩ (fun he => by
          have := congrArg Fin.val he; simp only at this; omega)).symm)
        (fun h => hp h.symm) hlt
      rw [hsh, hnub, Bool.false_xor]
      rcases Nat.eq_zero_or_pos L with hL0 | hL0
      · simp [hL0]
      · rw [ite_eq_right (by omega)]
        obtain ⟨k, hk⟩ := hLdiv
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · rw [h, Nat.mul_zero] at hk; omega
          · exact h
        have := rank_bit_blocks s lamR hev hj k hk0 (by rw [Nat.mul_comm, ← hk]; omega)
          (fun x hx => by
            rw [hpre x (by rw [Nat.mul_comm, ← hk] at hx; omega),
              hrw ⟨x, by rw [Nat.mul_comm, ← hk] at hx; omega⟩
                (by simp only; rw [Nat.mul_comm, ← hk] at hx; omega)])
        rwa [show k * j = L by rw [Nat.mul_comm, hk]] at this
    exact lt_of_first_diff s r (L + p.val) (by omega) hpre hne hsbit
  · -- rotation starting inside a block: the first `j` letters are `rot_i λ` or `rot_i ν`
    set i := c.val % j with hi
    have hij : i < j := Nat.mod_lt _ hj
    have hmodi : ∀ t, (t + c.val) % j = (t + i) % j := fun t => by rw [hi, Nat.add_mod_mod]
    obtain ⟨v, hv⟩ := (grayWord_bijective j).2 (fun t : Fin j => grayWord s ⟨t.val, by omega⟩)
    have hvt : ∀ t : Fin j, grayWord v t = grayWord s ⟨t.val, by omega⟩ := fun t => by rw [hv]
    have hvlt : v < lamR := by
      by_cases hex : ∃ t, t < j ∧ (t + c.val) % n = n - j + p.val
      · -- the window meets the changed letter: it is `rot_i ν`
        obtain ⟨t0, ht0, ht0e⟩ := hex
        have hrot : grayWord v = rotate ⟨i, hij⟩ (grayWord nuR) := by
          funext t
          rw [hvt t, hs' t.val (by omega)]
          unfold rotate; simp only
          have hm' : ∀ x, (x + c.val) % n = n - j + p.val → (x + i) % j = p.val := fun x hx => by
            rw [← hmodi, ← Nat.mod_mod_of_dvd _ hjd, hx,
              mod_last_block hjd hjn.le (by omega) (by omega)]
            omega
          by_cases ht : (t.val + c.val) % n = n - j + p.val
          · rw [ite_eq_left ht]; congr 1; ext; simp only; exact (hm' _ ht).symm
          · rw [ite_eq_right ht, show (⟨(t.val + c.val) % j, Nat.mod_lt _ hj⟩ : Fin j) =
                ⟨(t.val + i) % j, Nat.mod_lt _ hj⟩ from Fin.ext (hmodi _)]
            apply hpu'
            intro he
            have h1 : (t.val + i) % j = p.val := congrArg Fin.val he
            have h2 := hm' t0 ht0e
            have := mod_cancel_lt t.isLt ht0 (h1.trans h2.symm)
            exact ht (by rw [this]; exact ht0e)
        have := hnu v ⟨⟨i, hij⟩, hrot⟩
        exact lt_of_le_of_lt this hlt
      · -- otherwise it is `rot_i λ`
        push Not at hex
        have hrot : grayWord v = rotate ⟨i, hij⟩ (grayWord lamR) := by
          funext t
          rw [hvt t, hs' t.val (by omega), ite_eq_right (hex t.val t.isLt)]
          unfold rotate; simp only
          congr 1; ext; exact hmodi _
        have hle := hlam.1 v ⟨⟨i, hij⟩, hrot⟩
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso
          apply hlam.2 ⟨i, hij⟩ (by simp only; omega)
          rw [← hrot, h]
    refine lt_of_prefix_lt hjn.le s r v lamR (fun t ht => (hvt ⟨t, ht⟩).symm) ?_ hvlt
    intro t ht
    rw [hrw ⟨t, by omega⟩ (by simp only; omega)]
    congr 1; ext; exact Nat.mod_eq_of_lt ht

/-! ### The step out of a block from paper Lemma 10.4 at length `j` -/

/-- **Paper Lemma 10.4** at length `j`. For every word `x` strictly
between `ν` and `λ` there is a shift `0 < i < j` such that `x[i:] λ[:i]` has larger rank than
`λ`. -/
def P2Core (j : ℕ) : Prop :=
  ∀ (lamR nuR : Rank j), IsPrime lamR → Even lamR.val → IsRepresentativeRank nuR → nuR < lamR →
    DifferInOneBit (grayWord lamR) (grayWord nuR) →
    (∀ t : Rank j, nuR < t → t < lamR → ¬ IsRepresentativeRank t) →
    ∀ x : Rank j, nuR < x → x < lamR →
      ∃ i : ℕ, ∃ hi : i < j, 0 < i ∧ ∀ z : Rank j,
        (∀ t (ht : t < j), grayWord z ⟨t, ht⟩ =
          if h : t + i < j then grayWord x ⟨t + i, h⟩ else grayWord lamR ⟨t + i - j, by omega⟩) →
        lamR < z

lemma two_mul_le_of_dvd {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (hjn : j < n) : 2 * j ≤ n := by
  obtain ⟨m, hm⟩ := hjd
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · simp at hm; omega
    · simp at hm; omega
    · omega
  have := Nat.mul_le_mul_left j hm2
  omega

lemma prefixPower_lt {n j : ℕ} (hj : 0 < j) (lam nu : Word j) (t : ℕ) (ht : t + j < n) :
    prefixPowerThen (n := n) hj lam nu ⟨t, by omega⟩ = lam ⟨t % j, Nat.mod_lt _ hj⟩ := by
  unfold prefixPowerThen; rw [ite_eq_left ht]

lemma prefixPower_last {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (hjn : j ≤ n) (lam nu : Word j)
    (t : ℕ) (ht : t < j) :
    prefixPowerThen (n := n) hj lam nu ⟨n - j + t, by omega⟩ = nu ⟨t, ht⟩ := by
  unfold prefixPowerThen; rw [ite_eq_right (by simp only; omega)]
  congr 1; ext; simp only
  rw [mod_last_block hjd hjn (by omega) (by omega)]; omega

/-- With the core shift, `λ^{m-1} x` has a rotation of larger rank. -/
lemma prefixPower_not_rep {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (hjn : j < n) (lamR x : Rank j)
    (i : ℕ) (hi : i < j)
    (hz : ∀ z : Rank j, (∀ t (ht : t < j), grayWord z ⟨t, ht⟩ =
      if h : t + i < j then grayWord x ⟨t + i, h⟩ else grayWord lamR ⟨t + i - j, by omega⟩) →
      lamR < z)
    (r : Rank n) (hr : grayWord r = prefixPowerThen hj (grayWord lamR) (grayWord x)) :
    ¬ IsRepresentativeRank r := by
  intro hrep
  have h2j := two_mul_le_of_dvd hj hjd hjn
  let c : Fin n := ⟨n - j + i, by omega⟩
  obtain ⟨s, hs⟩ := (grayWord_bijective n).2 (rotate c (grayWord r))
  obtain ⟨z, hzd⟩ := (grayWord_bijective j).2 (fun t : Fin j => grayWord s ⟨t.val, by omega⟩)
  have hlz := hz z (fun t ht => by
    rw [hzd]; simp only
    rw [hs]; unfold rotate; rw [hr]; simp only [c]
    by_cases h : t + i < j
    · rw [dite_eq_left h]
      refine (word_congr _ _ (by omega) (show (t + (n - j + i)) % n = n - j + (t + i) by
        rw [Nat.mod_eq_of_lt (by omega)]; omega)).trans ?_
      exact prefixPower_last hj hjd hjn.le _ _ (t + i) h
    · rw [dite_eq_right h]
      refine (word_congr _ _ (by omega) (show (t + (n - j + i)) % n = t + i - j by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)).trans ?_
      rw [prefixPower_lt hj _ _ (t + i - j) (by omega)]
      congr 1; ext; simp only; exact Nat.mod_eq_of_lt (by omega))
  have hrs : r < s := lt_of_prefix_lt hjn.le r s lamR z
    (fun t ht => by
      rw [hr, prefixPower_lt hj _ _ t (by omega)]; congr 1; ext; exact Nat.mod_eq_of_lt ht)
    (fun t ht => by rw [hzd]) hlz
  exact absurd (hrep s ⟨c, hs⟩) (not_le.mpr hrs)

/-- **The step out of a block, from the core.** If `ν` is the next representative below the prime
even block word `λ`, one letter away, then the representative after `λ^m` is `λ^{m-1} ν`. -/
theorem boundaryOut_of_core {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (hjn : j < n) (hcore : P2Core j)
    (lamR nuR : Rank j) (hlam : IsPrime lamR) (hev : Even lamR.val)
    (hnu : IsRepresentativeRank nuR) (hlt : nuR < lamR)
    (hdiff : DifferInOneBit (grayWord lamR) (grayWord nuR))
    (hnext : ∀ t : Rank j, nuR < t → t < lamR → ¬ IsRepresentativeRank t)
    (r s : Rank n) (hr : ∀ i : Fin n, grayWord r i = grayWord lamR ⟨i.val % j, Nat.mod_lt _ hj⟩)
    (hcons : ConsecutiveInReverseOrder r s) :
    grayWord s = prefixPowerThen hj (grayWord lamR) (grayWord nuR) := by
  have h2j := two_mul_le_of_dvd hj hjd hjn
  obtain ⟨hsr, -, hsrep, hbetween⟩ := hcons
  obtain ⟨w0, hw0⟩ := (grayWord_bijective n).2 (prefixPowerThen hj (grayWord lamR) (grayWord nuR))
  -- prefixes of `r`, and the prefix bit after `λ^{m-1}`
  have hrpre : ∀ t (ht : t < n - j), grayWord r ⟨t, by omega⟩ = grayWord lamR ⟨t % j,
      Nat.mod_lt _ hj⟩ :=
    fun t ht => hr ⟨t, by omega⟩
  have hrlast : ∀ t (ht : t < j), grayWord r ⟨n - j + t, by omega⟩ = grayWord lamR ⟨t, ht⟩ := by
    intro t ht; rw [hr]; congr 1; ext; simp only
    rw [mod_last_block hjd hjn.le (by omega) (by omega)]; omega
  have hpreBit : ∀ a : Rank n, (∀ t (ht : t < n - j),
      grayWord a ⟨t, by omega⟩ = grayWord lamR ⟨t % j,
          Nat.mod_lt _ hj⟩) → preBit a (n - j) = false := by
    intro a ha
    unfold preBit; rw [ite_eq_right (by omega)]
    obtain ⟨m, hm⟩ := hjd
    have hk := rank_bit_blocks a lamR hev hj (m - 1) (by
        have h2 := two_mul_le_of_dvd hj ⟨m, hm⟩ hjn
        by_contra hc
        have := Nat.mul_le_mul_left j (show m ≤ 1 by omega)
        omega)
      (by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← hm]; omega)
      (fun x hx => ha x (by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← hm] at hx; omega))
    rwa [show (m - 1) * j = n - j by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← hm]] at hk
  have hw0pre : ∀ t (ht : t < n - j), grayWord w0 ⟨t, by omega⟩ = grayWord lamR ⟨t % j,
      Nat.mod_lt _ hj⟩ :=
    fun t ht => by rw [hw0, prefixPower_lt hj _ _ t (by omega)]
  have hw0last : ∀ t (ht : t < j), grayWord w0 ⟨n - j + t, by omega⟩ = grayWord nuR ⟨t, ht⟩ :=
    fun t ht => by rw [hw0, prefixPower_last hj hjd hjn.le]
  -- `w0` is a representative, below `r`
  have hw0rep : IsRepresentativeRank w0 := by
    intro s' ⟨c, hc⟩
    by_cases hc0 : c.val = 0
    · have : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [this, rotate_zero] at hc
      exact le_of_eq (congrArg id (grayWord_injective n hc))
    · exact (prefixPower_rot_lt hj hjd hjn lamR nuR hlam hev hnu hlt hdiff w0 hw0 s' c hc hc0).le
  have hcmp : ∀ a b : Rank n, ∀ u v : Rank j,
      (∀ t (ht : t < n - j), grayWord a ⟨t, by omega⟩ = grayWord lamR ⟨t % j, Nat.mod_lt _ hj⟩) →
      (∀ t (ht : t < n - j), grayWord b ⟨t, by omega⟩ = grayWord lamR ⟨t % j, Nat.mod_lt _ hj⟩) →
      (∀ t (ht : t < j), grayWord a ⟨n - j + t, by omega⟩ = grayWord u ⟨t, ht⟩) →
      (∀ t (ht : t < j), grayWord b ⟨n - j + t, by omega⟩ = grayWord v ⟨t, ht⟩) →
      (a < b ↔ u < v) := by
    intro a b u v ha hb hu hv
    have := lt_iff_suffix (L := n - j) (ℓ := j) (by omega) a b
      (fun t ht => (ha t ht).trans (hb t ht).symm) u v hu hv
    rwa [hpreBit a ha, ite_eq_right (by simp)] at this
  have hw0r : w0 < r := (hcmp w0 r nuR lamR hw0pre hrpre hw0last hrlast).mpr hlt
  -- nothing strictly between `w0` and `r` is a representative
  have hgap : ∀ t : Rank n, w0 < t → t < r → ¬ IsRepresentativeRank t := by
    intro t h1 h2
    have htop1 := shiftRight_eq_of_letters (L := n - j) (by omega) w0 r
      (fun t ht => (hw0pre t ht).trans (hrpre t ht).symm)
    have hmono : ∀ a b : Rank n, a ≤ b → a.val >>> (n - (n - j)) ≤ b.val >>> (n - (n - j)) := by
      intro a b hab
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right hab
    have htop : t.val >>> (n - (n - j)) = r.val >>> (n - (n - j)) := by
      have := hmono w0 t h1.le; have := hmono t r h2.le; omega
    have htpre : ∀ x (hx : x < n - j), grayWord t ⟨x, by omega⟩ = grayWord lamR ⟨x % j,
        Nat.mod_lt _ hj⟩ :=
      fun x hx => (letters_of_shiftRight_eq (by omega) t r htop x hx).trans (hrpre x hx)
    obtain ⟨x, hx⟩ := (grayWord_bijective j).2 (fun q : Fin j => grayWord t ⟨n - j + q.val,
        by omega⟩)
    have htlast : ∀ q (hq : q < j), grayWord t ⟨n - j + q, by omega⟩ = grayWord x ⟨q, hq⟩ :=
      fun q hq => by rw [hx]
    have hnx : nuR < x := (hcmp w0 t nuR x hw0pre htpre hw0last htlast).mp h1
    have hxl : x < lamR := (hcmp t r x lamR htpre hrpre htlast hrlast).mp h2
    obtain ⟨i, hi, -, hz⟩ := hcore lamR nuR hlam hev hnu hlt hdiff hnext x hnx hxl
    apply prefixPower_not_rep hj hjd hjn lamR x i hi hz t
    funext q
    obtain ⟨qv, hqv⟩ := q
    by_cases hq : qv < n - j
    · rw [htpre qv hq, prefixPower_lt hj _ _ qv (by omega)]
    · obtain ⟨t', rfl⟩ : ∃ t', qv = n - j + t' := ⟨qv - (n - j), by omega⟩
      rw [htlast t' (by omega), prefixPower_last hj hjd hjn.le]
  -- conclude
  rcases lt_trichotomy s w0 with h | h | h
  · exact absurd hw0rep (hbetween w0 h hw0r)
  · rw [h, hw0]
  · exact absurd hsrep (hgap s h hsr)

/-! ### Rotations of `ν` that would beat `ν` -/

section NuRotations

variable {j : ℕ} (lamR nuR : Rank j) (p : Fin j)
  (hp : grayWord lamR p ≠ grayWord nuR p)
  (hpu : ∀ q : Fin j, q ≠ p → grayWord lamR q = grayWord nuR q)
  (hnu : IsRepresentativeRank nuR) (hlt : nuR < lamR)
include hp hpu hlt

omit hp hlt in
lemma nu_eq_lam_lt (t : ℕ) (ht : t < p.val) :
    grayWord nuR ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩ :=
  (hpu ⟨t, by omega⟩ (fun he => by have := congrArg Fin.val he; simp only at this; omega)).symm

omit hpu hlt in
lemma nu_ne_lam : grayWord nuR p ≠ grayWord lamR p := fun h => hp h.symm

/-- The rank bit of `ν` at its flip position `p` is `0`. -/
lemma nu_bit_p : nuR.val.testBit (j - 1 - p.val) = false :=
  rank_bit_false_of_lt nuR lamR p.val p.isLt (fun t ht => nu_eq_lam_lt lamR nuR p hpu t ht)
    (nu_ne_lam lamR nuR p hp) hlt

include hnu

/-- **(H1)** No rotation of `ν` begins with `λ[:p+1] = c b`. -/
lemma rot_nu_cb_false (R : Rank j) (k : Fin j) (hR : grayWord R = rotate k (grayWord nuR))
    (hcb : ∀ t (ht : t ≤ p.val), grayWord R ⟨t, by omega⟩ = grayWord lamR ⟨t,
        by omega⟩) : False := by
  have hlt' : nuR < R := lt_of_first_diff nuR R p.val p.isLt
    (fun t ht => (nu_eq_lam_lt lamR nuR p hpu t ht).trans (hcb t (by omega)).symm)
    (by rw [hcb p.val le_rfl]; exact nu_ne_lam lamR nuR p hp)
    (nu_bit_p lamR nuR p hp hpu hlt)
  exact absurd (hnu R ⟨k, hR⟩) (not_le.mpr hlt')

omit hp hpu hlt hnu in
/-- Windows of length `r` in an `r`-periodic stretch all have the parity of the first one. -/
lemma window_parity (a : Rank j) (r e : ℕ) (hr : 0 < r) (he : e < j)
    (hper : ∀ t (htr : t + r ≤ e), grayWord a ⟨t + r, by omega⟩ = grayWord a ⟨t, by omega⟩) :
    ∀ t, r ≤ t → t ≤ e →
      (a.val.testBit (j - 1 - t) ^^ a.val.testBit (j - 1 - (t - r))) =
        a.val.testBit (j - 1 - (r - 1)) := by
  intro t hrt hte
  induction t, hrt using Nat.le_induction with
  | base =>
    have h1 := rank_bit_succ a (r - 1) (by omega)
    have e1 : (⟨r - 1 + 1, by omega⟩ : Fin j) = ⟨0 + r, by omega⟩ := Fin.ext (by simp; omega)
    rw [e1, hper 0 (by omega)] at h1
    rw [show j - 1 - (r - 1 + 1) = j - 1 - r by omega] at h1
    rw [h1, show r - r = 0 by omega, Nat.sub_zero, rank_bit_top a (by omega)]
    cases grayWord a ⟨0, by omega⟩ <;> cases a.val.testBit (j - 1 - (r - 1)) <;> rfl
  | succ t hrt ih =>
    have ih' := ih (by omega)
    have h1 := rank_bit_succ a t (by omega)
    have h2 := rank_bit_succ a (t - r) (by omega)
    rw [show (⟨t - r + 1, by omega⟩ : Fin j) = ⟨t + 1 - r, by omega⟩ from Fin.ext (by simp; omega)]
      at h2
    rw [show j - 1 - (t - r + 1) = j - 1 - (t + 1 - r) by omega] at h2
    rw [h1, h2, ← ih']
    have hp' := hper (t + 1 - r) (by omega)
    rw [show (⟨t + 1, by omega⟩ : Fin j) = ⟨t + 1 - r + r, by omega⟩ from Fin.ext (by simp; omega),
      hp']
    cases grayWord a ⟨t + 1 - r, by omega⟩ <;> cases a.val.testBit (j - 1 - t) <;>
      cases a.val.testBit (j - 1 - (t - r)) <;> rfl

/-- **(H2)** If `λ[:p+1]` has period `r ≤ p` and `λ[:r]` has odd weight, then `rot_r ν > ν`. -/
lemma rot_nu_period_false (r : ℕ) (hr0 : 0 < r) (hrp : r ≤ p.val)
    (hper : ∀ t (htr : t + r ≤ p.val),
      grayWord lamR ⟨t + r, by omega⟩ = grayWord lamR ⟨t, by omega⟩)
    (hodd : lamR.val.testBit (j - 1 - (r - 1)) = true) : False := by
  have hj : 0 < j := by omega
  let R := rk (rotate ⟨r, by omega⟩ (grayWord nuR))
  have hRt : ∀ t (ht : t < j), grayWord R ⟨t, ht⟩ =
      grayWord nuR ⟨(t + r) % j, Nat.mod_lt _ hj⟩ := fun t ht => by
    simp only [R, grayWord_rk]; rfl
  set q0 := p.val - r with hq0
  -- `ν` and `R` first differ at `q0`
  have hpre : ∀ t (ht : t < q0), grayWord nuR ⟨t, by omega⟩ = grayWord R ⟨t, by omega⟩ := by
    intro t ht
    rw [hRt t (by omega), word_congr (grayWord nuR) _ (by omega : t + r < j)
      (Nat.mod_eq_of_lt (by omega)), nu_eq_lam_lt lamR nuR p hpu (t + r) (by omega),
      hper t (by omega), nu_eq_lam_lt lamR nuR p hpu t (by omega)]
  have hne : grayWord nuR ⟨q0, by omega⟩ ≠ grayWord R ⟨q0, by omega⟩ := by
    rw [hRt q0 (by omega), word_congr (grayWord nuR) _ p.isLt
      (show (q0 + r) % j = p.val by rw [Nat.mod_eq_of_lt (by omega)]; omega),
      nu_eq_lam_lt lamR nuR p hpu q0 (by omega)]
    have := hper q0 (by omega)
    rw [show (⟨q0 + r, by omega⟩ : Fin j) = p from Fin.ext (by simp; omega)] at this
    rw [← this]; exact hp
  -- the rank bit of `ν` at `q0` is `0`
  have hlp : lamR.val.testBit (j - 1 - p.val) = true := by
    have hnb := nu_bit_p lamR nuR p hp hpu hlt
    have h1 := rank_bit_succ nuR (p.val - 1) (by omega)
    have h2 := rank_bit_succ lamR (p.val - 1) (by omega)
    have e : (⟨p.val - 1 + 1, by omega⟩ : Fin j) = p := Fin.ext (by simp; omega)
    rw [e, show j - 1 - (p.val - 1 + 1) = j - 1 - p.val by omega] at h1 h2
    have hag := rank_bits_agree nuR lamR (p.val - 1) (by omega)
      (fun t ht => nu_eq_lam_lt lamR nuR p hpu t (by omega)) (p.val - 1) le_rfl
    rw [h2, ← hag]; rw [h1] at hnb
    revert hnb hp
    cases grayWord lamR p <;> cases grayWord nuR p <;> cases nuR.val.testBit (j - 1 - (p.val -
        1)) <;>
      simp
  have hw := window_parity lamR r p.val hr0 p.isLt hper p.val hrp le_rfl
  rw [hlp, hodd] at hw
  have hlq : lamR.val.testBit (j - 1 - q0) = false := by
    revert hw; cases lamR.val.testBit (j - 1 - (p.val - r)) <;> simp
  have hnq : nuR.val.testBit (j - 1 - q0) = false := by
    rw [rank_bits_agree nuR lamR q0 (by omega)
      (fun t ht => nu_eq_lam_lt lamR nuR p hpu t (by omega)) q0 le_rfl]
    exact hlq
  have hlt' : nuR < R := lt_of_first_diff nuR R q0 (by omega) hpre hne hnq
  exact absurd (hnu R ⟨⟨r, by omega⟩, by simp only [R, grayWord_rk]⟩) (not_le.mpr hlt')

/-- **Lemma 6.** If `λ` ends in `ν[:p+1] = c b̄` and `q = j - p - 1 > p`, then `ν[:q] = ν[p+1:]`. -/
lemma nu_prefix_eq_tail (hq : p.val + 1 + p.val < j)
    (hC0 : ∀ t (ht : t ≤ p.val), grayWord lamR ⟨j - p.val - 1 + t, by omega⟩ =
      grayWord nuR ⟨t, by omega⟩) :
    ∀ t (ht : t < j - p.val - 1), grayWord nuR ⟨t, by omega⟩ =
      grayWord nuR ⟨p.val + 1 + t, by omega⟩ := by
  have hj : 0 < j := by omega
  set q := j - p.val - 1 with hqd
  let A := rk (fun t : Fin q => grayWord nuR ⟨t.val, by omega⟩)
  let B := rk (fun t : Fin q => grayWord nuR ⟨p.val + 1 + t.val, by omega⟩)
  have hA : ∀ t (ht : t < q), grayWord A ⟨t, ht⟩ = grayWord nuR ⟨t, by omega⟩ := fun t ht => by
    simp only [A, grayWord_rk]
  have hB : ∀ t (ht : t < q), grayWord B ⟨t, ht⟩ = grayWord nuR ⟨p.val + 1 + t, by omega⟩ :=
    fun t ht => by simp only [B, grayWord_rk]
  -- rotation by `p + 1`
  let R1 := rk (rotate ⟨p.val + 1, by omega⟩ (grayWord nuR))
  have hR1 : ∀ t (ht : t < j), grayWord R1 ⟨t, ht⟩ =
      grayWord nuR ⟨(t + (p.val + 1)) % j, Nat.mod_lt _ hj⟩ := fun t ht => by
    simp only [R1, grayWord_rk]; rfl
  have hBA : B ≤ A := by
    have hle := hnu R1 ⟨⟨p.val + 1, by omega⟩, by simp only [R1, grayWord_rk]⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact prefix_le_of_lt (L := q) (by omega) R1 nuR B A
        (fun t ht => by
          rw [hR1 t (by omega), hB t ht]
          exact word_congr (grayWord nuR) _ _
            (show (t + (p.val + 1)) % j = p.val + 1 + t by rw [Nat.mod_eq_of_lt (by omega)]; omega))
        (fun t ht => (hA t ht).symm) h
    · apply le_of_eq; apply grayWord_injective q; funext ⟨t, ht⟩
      rw [hA t ht, hB t ht]
      have e := congrArg (fun w => grayWord w ⟨t, by omega⟩) h
      rw [hR1 t (by omega)] at e
      rw [← e]
      exact (word_congr (grayWord nuR) _ _
        (show (t + (p.val + 1)) % j = p.val + 1 +
            t by rw [Nat.mod_eq_of_lt (by omega)]; omega)).symm
  -- rotation by `q`
  let R2 := rk (rotate ⟨q, by omega⟩ (grayWord nuR))
  have hR2 : ∀ t (ht : t < j), grayWord R2 ⟨t, ht⟩ =
      grayWord nuR ⟨(t + q) % j, Nat.mod_lt _ hj⟩ := fun t ht => by
    simp only [R2, grayWord_rk]; rfl
  have hR2pre : ∀ t (ht : t < p.val + 1), grayWord R2 ⟨t, by omega⟩ = grayWord nuR ⟨t,
      by omega⟩ := by
    intro t ht
    rw [hR2 t (by omega), word_congr (grayWord nuR) _ (by omega : q + t < j)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    rw [← hpu ⟨q + t, by omega⟩ (fun he =>
        by have := congrArg Fin.val he; simp only at this; omega)]
    exact hC0 t (by omega)
  have hAB : A ≤ B := by
    have hc := lt_iff_suffix (L := p.val + 1) (ℓ := q) (by omega) R2 nuR hR2pre A B
      (fun t ht => by
        rw [hR2 _ (by omega), hA t ht]
        exact word_congr (grayWord nuR) _ _ (show (p.val + 1 + t + q) % j = t by
          rw [show p.val + 1 + t + q = t +
              j by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
      (fun t ht => (hB t ht).symm)
    have hpb : preBit R2 (p.val + 1) = false := by
      rw [preBit_congr (by omega) R2 nuR hR2pre]
      unfold preBit; rw [ite_eq_right (by omega), show p.val + 1 - 1 = p.val by omega]
      exact nu_bit_p lamR nuR p hp hpu hlt
    rw [hpb, ite_eq_right (by simp)] at hc
    have hle := hnu R2 ⟨⟨q, by omega⟩, by simp only [R2, grayWord_rk]⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact (hc.mp h).le
    · apply le_of_eq; apply grayWord_injective q; funext ⟨t, ht⟩
      rw [hA t ht, hB t ht]
      have e := congrArg (fun w => grayWord w ⟨p.val + 1 + t, by omega⟩) h
      rw [hR2 _ (by omega)] at e
      rw [← e]
      exact (word_congr (grayWord nuR) _ _ (show (p.val + 1 + t + q) % j = t by
          rw [show p.val + 1 + t + q = t + j by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)])).symm
  intro t ht
  have := congrArg (fun w => grayWord w ⟨t, ht⟩) (le_antisymm hAB hBA)
  rw [hA t ht, hB t ht] at this
  exact this

end NuRotations

/-! ### Rotations of `λ` inside the gap -/

/-- Parity split: if the last `ℓ` letters of `a` repeat its first `ℓ` letters (`L + ℓ = j`),
the total parity is the parity of the first `L` letters xor that of the first `ℓ`. -/
lemma bit_split {j : ℕ} (a : Rank j) (L ℓ : ℕ) (hLℓ : L + ℓ = j) (hL : 0 < L) (hℓ : 0 < ℓ)
    (h : ∀ t (ht : t < ℓ), grayWord a ⟨L + t, by omega⟩ = grayWord a ⟨t, by omega⟩) :
    a.val.testBit (j - 1 - (j - 1)) =
      (a.val.testBit (j - 1 - (ℓ - 1)) ^^ a.val.testBit (j - 1 - (L - 1))) := by
  let u := rk (fun t : Fin ℓ => grayWord a ⟨t.val, by omega⟩)
  have hu : ∀ t (ht : t < ℓ), grayWord a ⟨t, by omega⟩ = grayWord u ⟨t, ht⟩ := fun t ht => by
    simp only [u, grayWord_rk]
  have hsh := rank_bit_shift L (by omega) a u (fun t ht => (h t ht).trans (hu t ht)) (ℓ - 1)
    (by omega)
  rw [show L + (ℓ - 1) = j - 1 by omega, ite_eq_right (by omega)] at hsh
  rw [hsh, ← rank_bit_prefix (by omega) a u hu (ℓ - 1) (by omega)]

lemma even_bit_last {j : ℕ} (a : Rank j) (hev : Even a.val) :
    a.val.testBit (j - 1 - (j - 1)) = false := by
  rw [Nat.sub_self, Nat.testBit_zero, Nat.even_iff.mp hev]; rfl

section LamRotations

variable {j : ℕ} (lamR nuR : Rank j) (p : Fin j)
  (hp : grayWord lamR p ≠ grayWord nuR p)
  (hpu : ∀ q : Fin j, q ≠ p → grayWord lamR q = grayWord nuR q)
  (hnu : IsRepresentativeRank nuR) (hlt : nuR < lamR)
  (hlam : IsPrime lamR) (hev : Even lamR.val)
include hp hpu hnu hlt hlam hev

/-- **Cases A1–A3.** A rotation `rot_r λ` beginning with `λ[:p+1]` can only have `r ≤ p`,
`p + r < j` and `λ[:r]` of even weight. -/
lemma rot_lam_cb (y : Rank j) (r : ℕ) (hr0 : 0 < r) (hrj : r < j)
    (hy : grayWord y = rotate ⟨r, hrj⟩ (grayWord lamR))
    (hycb : ∀ t (ht : t ≤ p.val), grayWord y ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩) :
    r ≤ p.val ∧ p.val + r < j ∧ lamR.val.testBit (j - 1 - (r - 1)) = false := by
  have hyt : ∀ t (ht : t < j), grayWord y ⟨t, ht⟩ =
      grayWord lamR ⟨(t + r) % j, Nat.mod_lt _ (by omega)⟩ := fun t ht => by rw [hy]; rfl
  by_cases h1 : p.val + 1 ≤ r
  · exfalso
    let R := rk (rotate ⟨r, hrj⟩ (grayWord nuR))
    apply rot_nu_cb_false lamR nuR p hp hpu hnu hlt R ⟨r, hrj⟩ (by simp only [R, grayWord_rk])
    intro t ht
    have hne : (t + r) % j ≠ p.val := by
      by_cases hw : t + r < j
      · rw [Nat.mod_eq_of_lt hw]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    simp only [R, grayWord_rk]
    change grayWord nuR ⟨(t + r) % j, _⟩ = _
    rw [← hpu ⟨(t + r) % j, Nat.mod_lt _ (by omega)⟩ (fun he => hne (congrArg Fin.val he)),
      ← hyt t (by omega)]
    exact hycb t ht
  · push Not at h1
    have hrp : r ≤ p.val := by omega
    by_cases h2 : p.val + r < j
    · have hper : ∀ t (htr : t + r ≤ p.val),
          grayWord lamR ⟨t + r, by omega⟩ = grayWord lamR ⟨t, by omega⟩ := by
        intro t htr
        rw [← hycb t (by omega), hyt t (by omega)]
        exact word_congr _ _ _ (Nat.mod_eq_of_lt (by omega)).symm
      refine ⟨hrp, h2, ?_⟩
      by_contra hodd
      exact rot_nu_period_false lamR nuR p hp hpu hnu hlt r hr0 hrp hper (by simpa using hodd)
    · exfalso
      push Not at h2
      -- `λ[r:]` is a border of length `j - r`
      have hbord : ∀ t (ht : t < j - r), grayWord lamR ⟨r + t, by omega⟩ = grayWord lamR ⟨t,
          by omega⟩ := by
        intro t ht
        rw [← hycb t (by omega), hyt t (by omega)]
        exact word_congr _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hodd := border_odd lamR hlam (j - r) (by omega) (by omega)
        (fun t ht => by
          rw [← hbord t ht]; exact word_congr _ _ _ (by omega))
      have hsplit := bit_split lamR r (j - r) (by omega) hr0 (by omega) hbord
      rw [even_bit_last lamR hev, hodd] at hsplit
      have hr1 : lamR.val.testBit (j - 1 - (r - 1)) = true := by
        revert hsplit; cases lamR.val.testBit (j - 1 - (r - 1)) <;> simp
      exact rot_nu_period_false lamR nuR p hp hpu hnu hlt r hr0 hrp
        (fun t htr => by rw [show (⟨t + r, by omega⟩ : Fin j) = ⟨r + t, by omega⟩ from
          Fin.ext (by simp; omega)]; exact hbord t (by omega)) hr1

end LamRotations

/-! ### Paper Lemma 10.4 -/

/-- At a first difference, the rank bits are opposite. -/
lemma bit_flip_first_diff {n : ℕ} (a b : Rank n) (q : ℕ) (hq : q < n)
    (hpre : ∀ t (ht : t < q), grayWord a ⟨t, by omega⟩ = grayWord b ⟨t, by omega⟩)
    (hne : grayWord a ⟨q, hq⟩ ≠ grayWord b ⟨q, hq⟩) :
    a.val.testBit (n - 1 - q) = !b.val.testBit (n - 1 - q) := by
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · subst h0
    simp only [Nat.sub_zero]
    rw [rank_bit_top a hq, rank_bit_top b hq]
    revert hne; cases grayWord a ⟨0, hq⟩ <;> cases grayWord b ⟨0, hq⟩ <;> simp
  · have h1 := rank_bit_succ a (q - 1) (by omega)
    have h2 := rank_bit_succ b (q - 1) (by omega)
    have e : (⟨q - 1 + 1, by omega⟩ : Fin n) = ⟨q, hq⟩ := Fin.ext (by simp; omega)
    rw [e, show n - 1 - (q - 1 + 1) = n - 1 - q by omega] at h1 h2
    rw [h1, h2, rank_bits_agree a b (q - 1) (by omega) (fun t ht => hpre t (by omega)) (q - 1)
        le_rfl]
    revert hne; cases grayWord a ⟨q, hq⟩ <;> cases grayWord b ⟨q, hq⟩ <;>
      cases b.val.testBit (n - 1 - (q - 1)) <;> simp

section Core

variable {j : ℕ} (lamR nuR : Rank j) (p : Fin j)
  (hp : grayWord lamR p ≠ grayWord nuR p)
  (hpu : ∀ q : Fin j, q ≠ p → grayWord lamR q = grayWord nuR q)
  (hnu : IsRepresentativeRank nuR) (hlt : nuR < lamR)
  (hlam : IsPrime lamR) (hev : Even lamR.val)
  (hnext : ∀ t : Rank j, nuR < t → t < lamR → ¬ IsRepresentativeRank t)
include hp hpu hnu hlt hlam hev hnext

/-- **Paper Lemma 10.4 for gap words beginning with `λ[:p+1]`.** -/
theorem core_cb (x : Rank j) (hnx : nuR < x) (hxl : x < lamR)
    (hxcb : ∀ t (ht : t ≤ p.val), grayWord x ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩) :
    ∃ i, ∃ hi : i < j, p.val < i ∧ ∀ z : Rank j,
      (∀ t (ht : t < j), grayWord z ⟨t, ht⟩ =
        if h : t + i < j then grayWord x ⟨t + i, h⟩ else grayWord lamR ⟨t + i - j, by omega⟩) →
      lamR < z := by
  have hj : 0 < j := by have := p.isLt; omega
  have hlbp : lamR.val.testBit (j - 1 - p.val) = true := by
    rw [bit_flip_first_diff lamR nuR p.val p.isLt
      (fun t ht => (nu_eq_lam_lt lamR nuR p hpu t ht).symm) hp,
      nu_bit_p lamR nuR p hp hpu hlt]; rfl
  obtain ⟨i, hmax, hrep⟩ := exists_max_rot hj (grayWord x)
  set ρ := rk (rotate i (grayWord x)) with hρ
  have hρt : ∀ t (ht : t < j), grayWord ρ ⟨t, ht⟩ =
      grayWord x ⟨(t + i.val) % j, Nat.mod_lt _ hj⟩ := fun t ht => by
    rw [hρ, grayWord_rk]; rfl
  have hxρ : x ≤ ρ := by
    have := hmax ⟨0, hj⟩; rwa [rotate_zero, rk_grayWord] at this
  have hxne : x ≠ ρ := fun h => hnext x hnx hxl (h ▸ hrep)
  have hxρ' : x < ρ := lt_of_le_of_ne hxρ hxne
  have hlρ : lamR ≤ ρ := by
    by_contra hc; push Not at hc
    exact hnext ρ (lt_trans hnx hxρ') hc hrep
  have hi0 : i.val ≠ 0 := by
    intro h0; apply hxne
    have : i = ⟨0, hj⟩ := Fin.ext h0
    rw [hρ, this, rotate_zero, rk_grayWord]
  have hrotlt : ∀ k : ℕ, ∀ hk : k < j, 0 < k → rk (rotate ⟨k, hk⟩ (grayWord lamR)) < lamR := by
    intro k hk hk0
    have hle := hlam.1 _ ⟨⟨k, hk⟩, grayWord_rk _⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; apply hlam.2 ⟨k, hk⟩ (by simp only; omega)
      have e := congrArg grayWord h
      rw [grayWord_rk] at e
      exact e
  rcases eq_or_lt_of_le hlρ with heq | hgt
  · ---------------- Case A: `ρ = λ`, so `x = rot_r λ`
    set r := j - i.val with hr
    have hxrot : grayWord x = rotate ⟨r, by omega⟩ (grayWord lamR) := by
      have e1 : grayWord lamR = rotate i (grayWord x) := by rw [heq, hρ, grayWord_rk]
      rw [e1, rotate_rotate, show (⟨(r + i.val) % j, Nat.mod_lt _ (by omega)⟩ : Fin j) = ⟨0, hj⟩
        from Fin.ext (by simp only; rw [show r + i.val = j by omega, Nat.mod_self]), rotate_zero]
    obtain ⟨hrp, hpr, hbit⟩ := rot_lam_cb lamR nuR p hp hpu hnu hlt hlam hev x r (by omega)
      (by omega) hxrot hxcb
    refine ⟨i.val, i.isLt, by omega, fun z hz => ?_⟩
    have hxt : ∀ t (ht : t < j), grayWord x ⟨t, ht⟩ =
        grayWord lamR ⟨(t + r) % j, Nat.mod_lt _ hj⟩ := fun t ht => by rw [hxrot]; rfl
    let u := rk (fun t : Fin (j - r) => grayWord lamR ⟨r + t.val, by omega⟩)
    let v := rk (fun t : Fin (j - r) => grayWord lamR ⟨t.val, by omega⟩)
    have hcmp := lt_iff_suffix (L := r) (ℓ := j - r) (by omega) lamR z
      (fun t ht => by
        rw [hz t (by omega), dite_eq_left (by omega), hxt _ (by omega)]
        exact word_congr _ _ _ (by rw [show t + i.val + r = t + j by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]))
      u v (fun t ht => by simp only [u, grayWord_rk])
      (fun t ht => by
        rw [hz (r + t) (by omega), dite_eq_right (by omega)]; simp only [v, grayWord_rk]
        exact word_congr _ _ _ (by omega))
    have hpb : preBit lamR r = false := by unfold preBit; rw [ite_eq_right (by omega)]; exact hbit
    rw [hpb, ite_eq_right (by simp)] at hcmp
    apply hcmp.mpr
    have huv : u ≤ v := prefix_le_of_lt (L := j - r) (by omega) x lamR u v
      (fun t ht => by
        rw [hxt t (by omega)]; simp only [u, grayWord_rk]
        exact word_congr _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega))
      (fun t ht => by simp only [v, grayWord_rk]) hxl
    refine lt_of_le_of_ne huv (fun heuv => ?_)
    have hbord : ∀ t (ht : t < j - r), grayWord lamR ⟨r + t, by omega⟩ = grayWord lamR ⟨t,
        by omega⟩ := by
      intro t ht
      have := congrArg (fun w => grayWord w ⟨t, ht⟩) heuv
      simpa [u, v, grayWord_rk] using this
    have hodd := border_odd lamR hlam (j - r) (by omega) (by omega)
      (fun t ht => by rw [← hbord t ht]; exact word_congr _ _ _ (by omega))
    have hsplit := bit_split lamR r (j - r) (by omega) (by omega) (by omega) hbord
    rw [even_bit_last lamR hev, hodd, hbit] at hsplit
    exact absurd hsplit (by decide)
  · ---------------- Case B: `ρ > λ`
    by_cases hip : i.val ≤ p.val
    · ---------------- B1: impossible
      exfalso
      set m0 := p.val + 1 - i.val with hm0
      let Rl := rk (rotate i (grayWord lamR))
      have hRlt : ∀ t (ht : t < j), grayWord Rl ⟨t, ht⟩ =
          grayWord lamR ⟨(t + i.val) % j, Nat.mod_lt _ hj⟩ := fun t ht => by
        simp only [Rl, grayWord_rk]; rfl
      have hRl : Rl < lamR := hrotlt i.val i.isLt (by omega)
      have hagree : ∀ t (ht : t < m0), grayWord Rl ⟨t, by omega⟩ = grayWord ρ ⟨t, by omega⟩ := by
        intro t ht
        rw [hRlt t (by omega), hρt t (by omega)]
        rw [word_congr (grayWord lamR) _ (by omega : t + i.val < j) (Nat.mod_eq_of_lt (by omega)),
          word_congr (grayWord x) _ (by omega : t + i.val < j) (Nat.mod_eq_of_lt (by omega))]
        exact (hxcb (t + i.val) (by omega)).symm
      -- the common prefix `P₀` equals `λ[:m0]`
      let a0 := rk (fun t : Fin m0 => grayWord ρ ⟨t.val, by omega⟩)
      let b0 := rk (fun t : Fin m0 => grayWord lamR ⟨t.val, by omega⟩)
      have hab : a0 ≤ b0 := prefix_le_of_lt (L := m0) (by omega) Rl lamR a0 b0
        (fun t ht => by simp only [a0, grayWord_rk]; exact hagree t ht)
        (fun t ht => by simp only [b0, grayWord_rk]) hRl
      have hba : b0 ≤ a0 := prefix_le_of_lt (L := m0) (by omega) lamR ρ b0 a0
        (fun t ht => by simp only [b0, grayWord_rk])
        (fun t ht => by simp only [a0, grayWord_rk]) hgt
      have hP0 : ∀ t (ht : t < m0), grayWord ρ ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩ := by
        intro t ht
        have := congrArg (fun w => grayWord w ⟨t, ht⟩) (le_antisymm hab hba)
        simpa [a0, b0, grayWord_rk] using this
      have hper : ∀ t (htr : t + i.val ≤ p.val),
          grayWord lamR ⟨t + i.val, by omega⟩ = grayWord lamR ⟨t, by omega⟩ := by
        intro t htr
        rw [← hP0 t (by omega), hρt t (by omega),
          word_congr (grayWord x) _ (by omega : t + i.val < j) (Nat.mod_eq_of_lt (by omega))]
        exact (hxcb _ htr).symm
      -- twist after `c b` for `x < λ`
      set q := j - p.val - 1 with hq
      let sx := rk (fun t : Fin q => grayWord x ⟨p.val + 1 + t.val, by omega⟩)
      let sl := rk (fun t : Fin q => grayWord lamR ⟨p.val + 1 + t.val, by omega⟩)
      have hc1 := lt_iff_suffix (L := p.val + 1) (ℓ := q) (by omega) x lamR
        (fun t ht => hxcb t (by omega)) sx sl
        (fun t ht => by simp only [sx, grayWord_rk]) (fun t ht => by simp only [sl, grayWord_rk])
      have hpbx : preBit x (p.val + 1) = true := by
        unfold preBit; rw [ite_eq_right (by omega), show p.val + 1 - 1 = p.val by omega,
          rank_bits_agree x lamR p.val p.isLt (fun t ht => hxcb t ht) p.val le_rfl]
        exact hlbp
      rw [hpbx, ite_eq_left rfl] at hc1
      have hslx : sl < sx := hc1.mp hxl
      -- twist after `P₀` for `Rl < ρ`
      let wR := rk (fun t : Fin (j - m0) => grayWord Rl ⟨m0 + t.val, by omega⟩)
      let wρ := rk (fun t : Fin (j - m0) => grayWord ρ ⟨m0 + t.val, by omega⟩)
      have hc2 := lt_iff_suffix (L := m0) (ℓ := j - m0) (by omega) Rl ρ hagree wR wρ
        (fun t ht => by simp only [wR, grayWord_rk]) (fun t ht => by simp only [wρ, grayWord_rk])
      have hT1 : preBit Rl m0 = false := by
        by_contra hT
        have hT' : preBit Rl m0 = true := by simpa using hT
        rw [hT', ite_eq_left rfl] at hc2
        have h := hc2.mp (lt_trans hRl hgt)
        have := prefix_le_of_lt (L := q) (by omega) wρ wR sx sl
          (fun t ht => by
            simp only [wρ, grayWord_rk, sx]
            rw [hρt _ (by omega)]
            exact word_congr _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega))
          (fun t ht => by
            simp only [wR, grayWord_rk, sl]
            rw [hRlt _ (by omega)]
            exact word_congr _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)) h
        exact absurd hslx (not_lt.mpr this)
      have hb1 : lamR.val.testBit (j - 1 - (m0 - 1)) = false := by
        unfold preBit at hT1; rw [ite_eq_right (by omega)] at hT1
        rw [← rank_bits_agree Rl lamR (m0 - 1) (by omega) (fun t ht => by
          rw [hagree t (by omega), hP0 t (by omega)]) (m0 - 1) le_rfl]
        exact hT1
      have hw := window_parity lamR i.val p.val (by omega) p.isLt hper p.val hip le_rfl
      rw [hlbp, show p.val - i.val = m0 - 1 by omega, hb1] at hw
      exact rot_nu_period_false lamR nuR p hp hpu hnu hlt i.val (by omega) hip hper
          (by simpa using hw.symm)
    · ---------------- B2–B4: `i > p`
      push Not at hip
      refine ⟨i.val, i.isLt, hip, fun z hz => ?_⟩
      set L := j - i.val with hL
      have hzρ : ∀ t (ht : t < L), grayWord z ⟨t, by omega⟩ = grayWord ρ ⟨t, by omega⟩ := by
        intro t ht
        rw [hz t (by omega), dite_eq_left (by omega), hρt t (by omega)]
        exact word_congr _ _ _ (Nat.mod_eq_of_lt (by omega)).symm
      let a0 := rk (fun t : Fin L => grayWord ρ ⟨t.val, by omega⟩)
      let b0 := rk (fun t : Fin L => grayWord lamR ⟨t.val, by omega⟩)
      have hba : b0 ≤ a0 := prefix_le_of_lt (L := L) (by omega) lamR ρ b0 a0
        (fun t ht => by simp only [b0, grayWord_rk])
        (fun t ht => by simp only [a0, grayWord_rk]) hgt
      by_cases hpref : a0 = b0
      · have hP : ∀ t (ht : t < L), grayWord ρ ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩ := by
          intro t ht
          have := congrArg (fun w => grayWord w ⟨t, ht⟩) hpref
          simpa [a0, b0, grayWord_rk] using this
        let xi := rk (fun t : Fin i.val => grayWord x ⟨t.val, by omega⟩)
        let li := rk (fun t : Fin i.val => grayWord lamR ⟨t.val, by omega⟩)
        have hρsuf : ∀ t (ht : t < i.val), grayWord ρ ⟨L + t, by omega⟩ = grayWord xi ⟨t, ht⟩ := by
          intro t ht
          rw [hρt _ (by omega)]; simp only [xi, grayWord_rk]
          exact word_congr _ _ _
              (by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        by_cases hδ : preBit ρ L = true
        · ---- B4: impossible
          exfalso
          let γ := rk (fun t : Fin i.val => grayWord lamR ⟨L + t.val, by omega⟩)
          have hc := lt_iff_suffix (L := L) (ℓ := i.val) (by omega) lamR ρ
            (fun t ht => (hP t ht).symm) γ xi (fun t ht => by simp only [γ, grayWord_rk]) hρsuf
          have hpbl : preBit lamR L = true := by
            unfold preBit at hδ ⊢; rw [ite_eq_right (by omega)] at hδ ⊢
            rw [← rank_bits_agree ρ lamR (L - 1) (by omega) (fun t ht => hP t (by omega))
              (L - 1) le_rfl]
            exact hδ
          rw [hpbl, ite_eq_left rfl] at hc
          have hxγ : xi < γ := hc.mp hgt
          let y := rk (rotate ⟨L, by omega⟩ (grayWord lamR))
          have hyt : ∀ t (ht : t < j), grayWord y ⟨t, ht⟩ =
              grayWord lamR ⟨(t + L) % j, Nat.mod_lt _ hj⟩ := fun t ht => by
            simp only [y, grayWord_rk]; rfl
          have hyl : y < lamR := hrotlt L (by omega) (by omega)
          have hxy : x < y := lt_of_prefix_lt (j := i.val) (by omega) x y xi γ
            (fun t ht => by simp only [xi, grayWord_rk])
            (fun t ht => by
              rw [hyt t (by omega)]; simp only [γ, grayWord_rk]
              exact word_congr _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)) hxγ
          have hycb : ∀ t (ht : t ≤ p.val), grayWord y ⟨t, by omega⟩ = grayWord lamR ⟨t,
              by omega⟩ :=
            fun t ht => letters_of_between (L := p.val + 1) (by omega) x y lamR
              (fun t ht => hxcb t (by omega)) hxy.le hyl.le t (by omega)
          obtain ⟨-, -, hb⟩ := rot_lam_cb lamR nuR p hp hpu hnu hlt hlam hev y L (by omega)
            (by omega) (by simp only [y, grayWord_rk]) hycb
          unfold preBit at hpbl; rw [ite_eq_right (by omega)] at hpbl
          rw [hpbl] at hb; exact absurd hb (by decide)
        · ---- B2: `z ≥ ρ`
          have hδ' : preBit ρ L = false := by simpa using hδ
          have hzsuf : ∀ t (ht : t < i.val), grayWord z ⟨L + t, by omega⟩ = grayWord li ⟨t,
              ht⟩ := by
            intro t ht
            rw [hz _ (by omega), dite_eq_right (by omega)]; simp only [li, grayWord_rk]
            exact word_congr _ _ _ (by omega)
          have hc := lt_iff_suffix (L := L) (ℓ := i.val) (by omega) ρ z
            (fun t ht => (hzρ t ht).symm) xi li hρsuf hzsuf
          rw [hδ', ite_eq_right (by simp)] at hc
          have hxli : xi ≤ li := prefix_le_of_lt (L := i.val) (by omega) x lamR xi li
            (fun t ht => by simp only [xi, grayWord_rk])
            (fun t ht => by simp only [li, grayWord_rk]) hxl
          rcases lt_or_eq_of_le hxli with h | h
          · exact lt_trans hgt (hc.mpr h)
          · have : z = ρ := by
              apply grayWord_injective j; funext ⟨t, ht⟩
              by_cases htL : t < L
              · exact hzρ t htL
              · have h1 := hzsuf (t - L) (by omega)
                have h2 := hρsuf (t - L) (by omega)
                rw [h] at h2
                rw [show (⟨L + (t - L), by omega⟩ : Fin j) = ⟨t, ht⟩ from Fin.ext (by simp; omega)]
                  at h1 h2
                rw [h1, h2]
            rw [this]; exact hgt
      · ---- B3: prefixes differ
        have hlt0 : b0 < a0 := lt_of_le_of_ne hba (fun h => hpref h.symm)
        exact lt_of_prefix_lt (j := L) (by omega) lamR z b0 a0
          (fun t ht => by simp only [b0, grayWord_rk])
          (fun t ht => by rw [hzρ t ht]; simp only [a0, grayWord_rk]) hlt0

end Core

/-! ### Paper Lemma 10.2 (the gap) and Lemma 10.4 in full -/

/-- **Paper Lemma 10.4.** -/
theorem p2Core_at {j : ℕ} (lamR nuR : Rank j) (hlam : IsPrime lamR) (hev : Even lamR.val)
    (hnu : IsRepresentativeRank nuR) (hlt : nuR < lamR) (p : Fin j)
    (hp : grayWord lamR p ≠ grayWord nuR p)
    (hpu : ∀ q : Fin j, q ≠ p → grayWord lamR q = grayWord nuR q)
    (hnext : ∀ t : Rank j, nuR < t → t < lamR → ¬ IsRepresentativeRank t)
    (x : Rank j) (hnx : nuR < x) (hxl : x < lamR) :
    ∃ i : ℕ, ∃ hi : i < j, p.val < i ∧ ∀ z : Rank j,
      (∀ t (ht : t < j), grayWord z ⟨t, ht⟩ =
        if h : t + i < j then grayWord x ⟨t + i, h⟩ else grayWord lamR ⟨t + i - j, by omega⟩) →
      lamR < z := by
  have hj : 0 < j := by have := p.isLt; omega
  have hnl : ∀ t (ht : t < p.val), grayWord nuR ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩ :=
    nu_eq_lam_lt lamR nuR p hpu
  have hxc : ∀ t (ht : t < p.val), grayWord x ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩ :=
    fun t ht => letters_of_between (L := p.val) p.isLt.le nuR x lamR hnl hnx.le hxl.le t ht
  -- normalize the letter at `p`
  let X0 : Word j := fun t => if t = p then grayWord lamR p else grayWord x t
  let x0 := rk X0
  have hx0t : ∀ t, grayWord x0 t = X0 t := fun t => by simp only [x0, grayWord_rk]
  have hx0ne : ∀ t : Fin j, t ≠ p → grayWord x0 t = grayWord x t := fun t ht => by
    rw [hx0t]; simp only [X0, ite_eq_right ht]
  have hx0cb : ∀ t (ht : t ≤ p.val), grayWord x0 ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩ := by
    intro t ht
    by_cases htp : t = p.val
    · rw [hx0t]; simp only [X0]; rw [ite_eq_left (Fin.ext htp)]
      exact congrArg _ (Fin.ext htp.symm)
    · rw [hx0ne _ (fun he => htp (congrArg Fin.val he))]; exact hxc t (by omega)
  have hgap0 : nuR < x0 ∧ x0 < lamR := by
    by_cases hxp : grayWord x p = grayWord lamR p
    · have : x0 = x := by
        apply grayWord_injective j; funext t
        by_cases htp : t = p
        · rw [hx0t]; simp only [X0, ite_eq_left htp]; rw [htp, hxp]
        · exact hx0ne t htp
      rw [this]; exact ⟨hnx, hxl⟩
    · set ℓ := j - p.val with hℓ
      have hℓ0 : 0 < ℓ := by have := p.isLt; omega
      let suf : Rank j → Rank ℓ := fun a => rk (fun t : Fin ℓ => grayWord a ⟨p.val + t.val,
          by omega⟩)
      have hsuf : ∀ a : Rank j, ∀ t (ht : t < ℓ), grayWord a ⟨p.val + t, by omega⟩ =
          grayWord (suf a) ⟨t, ht⟩ := fun a t ht => by simp only [suf, grayWord_rk]
      have hn_l : (suf nuR).val = 2 ^ ℓ - 1 - (suf lamR).val := by
        apply rank_flip_first hℓ0
        · rw [← hsuf, ← hsuf]
          rw [show (⟨p.val + 0, by omega⟩ : Fin j) = p from Fin.ext (by simp)]
          exact fun h => hp h.symm
        · intro t ht ht0
          rw [← hsuf, ← hsuf]
          exact (hpu _ (fun he => by have := congrArg Fin.val he; simp only at this; omega)).symm
      have hx0_x : (suf x0).val = 2 ^ ℓ - 1 - (suf x).val := by
        apply rank_flip_first hℓ0
        · rw [← hsuf, ← hsuf]
          rw [show (⟨p.val + 0, by omega⟩ : Fin j) = p from Fin.ext (by simp), hx0t]
          simp only [X0, ite_eq_left rfl]; exact fun h => hxp h.symm
        · intro t ht ht0
          rw [← hsuf, ← hsuf]
          exact hx0ne _ (fun he => by have := congrArg Fin.val he; simp only at this; omega)
      have hcmp : ∀ a b : Rank j,
          (∀ t (ht : t < p.val), grayWord a ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩) →
          (∀ t (ht : t < p.val), grayWord b ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩) →
          (a < b ↔ if preBit lamR p.val then suf b < suf a else suf a < suf b) := by
        intro a b ha hb
        have := lt_iff_suffix (L := p.val) (ℓ := ℓ) (by omega) a b
          (fun t ht => (ha t ht).trans (hb t ht).symm) (suf a) (suf b) (hsuf a) (hsuf b)
        rwa [preBit_congr p.isLt.le a lamR ha] at this
      have hx0c : ∀ t (ht : t < p.val), grayWord x0 ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩ :=
        fun t ht => hx0cb t (by omega)
      have hll : ∀ t (ht : t < p.val), grayWord lamR ⟨t, by omega⟩ = grayWord lamR ⟨t, by omega⟩ :=
        fun _ _ => rfl
      have c1 := hcmp nuR x hnl hxc
      have c2 := hcmp x lamR hxc hll
      have c3 := hcmp nuR x0 hnl hx0c
      have c4 := hcmp x0 lamR hx0c hll
      have b1 := (suf x).isLt; have b2 := (suf lamR).isLt
      cases hT : preBit lamR p.val <;>
        simp only [hT, ite_true, ite_false, Bool.false_eq_true, Fin.lt_def] at c1 c2 c3 c4 <;>
        simp only [Fin.lt_def] at hnx hxl ⊢ <;>
        exact ⟨c3.mpr (by have := c1.mp hnx; have := c2.mp hxl; omega),
          c4.mpr (by have := c1.mp hnx; have := c2.mp hxl; omega)⟩
  obtain ⟨i, hi, hpi, hz⟩ := core_cb lamR nuR p hp hpu hnu hlt hlam hev hnext x0 hgap0.1
    hgap0.2 hx0cb
  refine ⟨i, hi, hpi, fun z hzd => hz z (fun t ht => ?_)⟩
  rw [hzd t ht]
  by_cases h : t + i < j
  · rw [dite_eq_left h, dite_eq_left h]
    exact (hx0ne _ (fun he => by have := congrArg Fin.val he; simp only at this; omega)).symm
  · rw [dite_eq_right h, dite_eq_right h]

theorem p2Core (j : ℕ) : P2Core j := by
  intro lamR nuR hlam hev hnu hlt hdiff hnext x hnx hxl
  obtain ⟨p, hp, hpu⟩ := hdiff
  obtain ⟨i, hi, hpi, hz⟩ := p2Core_at lamR nuR hlam hev hnu hlt p hp hpu hnext x hnx hxl
  exact ⟨i, hi, by omega, hz⟩

/-- **The step out of a block** (paper Theorem 10.1), with the one-letter step `λ → ν` from 3.12
at length `j` as a hypothesis. -/
theorem boundaryOut {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (hjn : j < n)
    (lamR nuR : Rank j) (hlam : IsPrime lamR) (hev : Even lamR.val)
    (hnu : IsRepresentativeRank nuR) (hlt : nuR < lamR)
    (hdiff : DifferInOneBit (grayWord lamR) (grayWord nuR))
    (hnext : ∀ t : Rank j, nuR < t → t < lamR → ¬ IsRepresentativeRank t)
    (r s : Rank n) (hr : ∀ i : Fin n, grayWord r i = grayWord lamR ⟨i.val % j, Nat.mod_lt _ hj⟩)
    (hcons : ConsecutiveInReverseOrder r s) :
    grayWord s = prefixPowerThen hj (grayWord lamR) (grayWord nuR) :=
  boundaryOut_of_core hj hjd hjn (p2Core j) lamR nuR hlam hev hnu hlt hdiff hnext r s hr hcons

/-- **The step out of a block** (third case of paper Section 11) is a one-bit step, given
Conjecture 3.12 at length `j`. -/
theorem step_out_of_block {n b j : ℕ} (hj : 0 < j)
    (hjd : j ∣ n) (hjn : j < n) (hm : IsMaxWin n b j) (hb : b < 2 ^ j) (h12 : ¬ (b = 1 ∧ j = 2))
    (ν : Rank j) (hν : IsRepresentativeRank ν) (hνlt : ν.val < 2 ^ j - 1 - b)
    (hνnext : ∀ t : Rank j, ν < t → t.val < 2 ^ j - 1 - b → ¬ IsRepresentativeRank t)
    (hlamrep : IsRepresentativeRank (⟨2 ^ j - 1 - b, by omega⟩ : Rank j))
    (hlamnex : ¬ ∃ (d k : ℕ) (π : Rank d), 2 ≤ k ∧ IsPrime π ∧ OddWeight (grayWord π) ∧
        IsPowerOf (grayWord (⟨2 ^ j - 1 - b, by omega⟩ : Rank j)) (grayWord π) k)
    (hIH : Conjecture312 j) (r s : Rank n)
    (hr : IsPowerOf (grayWord r) (grayWord (⟨2 ^ j - 1 - b, by omega⟩ : Rank j)) (n / j))
    (hcons : ConsecutiveInReverseOrder r s) :
    DifferInOneBit (grayWord r) (grayWord s) := by
  obtain ⟨-, hev, hprime, -⟩ := maxWin_blocks_prime hm h12
  have hstep := hIH _ ν hlamrep hν (by change ν.val < 2 ^ j - 1 - b; exact hνlt)
    (fun t h1 h2 => hνnext t h1 h2) hlamnex
  obtain ⟨hj', -, hpow⟩ := hr
  have hs := boundaryOut hj hjd hjn (⟨2 ^ j - 1 - b, by omega⟩ : Rank j) ν hprime hev hν
    (by change ν.val < 2 ^ j - 1 - b; exact hνlt) hstep
    (fun t h1 h2 => hνnext t h1 h2) r s hpow hcons
  exact differInOneBit_prefixPower hj hjd hjn.le _ _ hstep _ _ hpow hs

end GrayNecklaces
