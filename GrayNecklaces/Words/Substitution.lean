module

public import GrayNecklaces.Words.Bar
public import GrayNecklaces.Words.RepeatBlock
public import GrayNecklaces.Words.Representatives

/-!
# The substitution `f_λ`

Degni and Drisko's `f_λ` (their (7.8), p. 20), in our convention: letter `1` of `u` becomes `bar λ`,
letter `0` becomes `λ`. Paper Lemma 2.4 (part of their Theorem 7.4): `f_λ` preserves Hamming
distance one, Gray order and rank parity, reflects representatives, and sends representatives,
primes and excepted powers to the same when `λ` is a representative of even rank and `λ̄` is prime.
-/

@[expose] public section

namespace GrayNecklaces

/-- Degni and Drisko's `f_λ`, from words of length `n / k` to words of length `n`. -/
def substitute {n k : ℕ} (hk : 0 < k) (hkn : k ∣ n) (lam : Word k) (u : Word (n / k)) : Word n :=
  fun i => (if u ⟨i.val / k, Nat.div_lt_div_of_lt_of_dvd hkn i.isLt⟩ then bar lam else lam)
    ⟨i.val % k, Nat.mod_lt _ hk⟩

lemma inSemigroup_iff_substitute {n k : ℕ} (hk : 0 < k) (hkn : k ∣ n) (w : Word n) (lam : Word k) :
    InSemigroup w lam ↔ ∃ u : Word (n / k), w = substitute hk hkn lam u := by
  constructor
  · rintro ⟨_, _, c, hc⟩
    exact ⟨fun j => c j.val, funext fun i => by rw [hc i]; rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨hk, hkn, fun j => if h : j < n / k then u ⟨j, h⟩ else false, fun i => ?_⟩
    simp only [substitute, Nat.div_lt_div_of_lt_of_dvd hkn i.isLt, dite_true]

lemma bar_ne_iff {k : ℕ} (lam : Word k) (t : Fin k) : bar lam t ≠ lam t ↔ t.val + 1 = k := by
  unfold bar; split_ifs with h <;> simp [h]

/-- `f_λ` preserves and reflects "differ in exactly one bit". -/
theorem differInOneBit_substitute {n k : ℕ} (hk : 0 < k) (hkn : k ∣ n) (lam : Word k)
    (u u' : Word (n / k)) :
    DifferInOneBit (substitute hk hkn lam u) (substitute hk hkn lam u') ↔ DifferInOneBit u u' := by
  have ite_ne : ∀ (b b' : Bool) (t : Fin k), (if b then bar lam else lam) t ≠
      (if b' then bar lam else lam) t ↔ (b ≠ b' ∧ t.val + 1 = k) := by
    intro b b' t
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_false, ite_true, ne_eq,
      not_true_eq_false, false_and, Bool.true_eq_false, not_false_eq_true, true_and]
    · exact ne_comm.trans (bar_ne_iff lam t)
    · exact bar_ne_iff lam t
  -- where the two images differ
  have key : ∀ i : Fin n, substitute hk hkn lam u i ≠ substitute hk hkn lam u' i ↔
      u ⟨i.val / k, Nat.div_lt_div_of_lt_of_dvd hkn i.isLt⟩ ≠
        u' ⟨i.val / k, Nat.div_lt_div_of_lt_of_dvd hkn i.isLt⟩ ∧ i.val % k + 1 = k := by
    intro i
    exact ite_ne _ _ ⟨i.val % k, Nat.mod_lt _ hk⟩
  obtain ⟨m, hm⟩ := id hkn
  have hmk : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk
  constructor
  · rintro ⟨i0, hi0, huniq⟩
    obtain ⟨hdj, hlast⟩ := (key i0).mp hi0
    refine ⟨⟨i0.val / k, Nat.div_lt_div_of_lt_of_dvd hkn i0.isLt⟩, hdj, fun j hj => ?_⟩
    by_contra hne
    have hjl : j.val * k + (k - 1) < n := by
      have hjm : j.val < m := by have := j.isLt; omega
      have h' : j.val * k + k ≤ k * m := by
        have := Nat.mul_le_mul_right k (show j.val + 1 ≤ m by omega)
        rw [Nat.add_mul, one_mul, mul_comm m k] at this; exact this
      omega
    have hpos : (j.val * k + (k - 1)) / k = j.val := by
      rw [show j.val * k + (k - 1) = (k - 1) + k * j.val by ring, Nat.add_mul_div_left _ _ hk,
        Nat.div_eq_of_lt (by omega)]; ring
    have hmod : (j.val * k + (k - 1)) % k = k - 1 := by
      rw [show j.val * k + (k - 1) = (k - 1) + k * j.val by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    have hd : substitute hk hkn lam u ⟨_, hjl⟩ ≠ substitute hk hkn lam u' ⟨_, hjl⟩ := by
      rw [key]
      refine ⟨?_, by simp only [hmod]; omega⟩
      have e : (⟨(j.val * k + (k - 1)) / k,
          Nat.div_lt_div_of_lt_of_dvd hkn hjl⟩ : Fin (n / k)) = j :=
        Fin.ext hpos
      rw [e]; exact hne
    have := huniq ⟨_, hjl⟩
    by_cases heq : (⟨j.val * k + (k - 1), hjl⟩ : Fin n) = i0
    · apply hj; ext; simp only; rw [← heq]; exact hpos.symm
    · exact hd (this heq)
  · rintro ⟨j0, hj0, huniq⟩
    have hjl : j0.val * k + (k - 1) < n := by
      have hjm : j0.val < m := by have := j0.isLt; omega
      have h' : j0.val * k + k ≤ k * m := by
        have := Nat.mul_le_mul_right k (show j0.val + 1 ≤ m by omega)
        rw [Nat.add_mul, one_mul, mul_comm m k] at this; exact this
      omega
    have hpos : (j0.val * k + (k - 1)) / k = j0.val := by
      rw [show j0.val * k + (k - 1) = (k - 1) + k * j0.val by ring, Nat.add_mul_div_left _ _ hk,
        Nat.div_eq_of_lt (by omega)]; ring
    have hmod : (j0.val * k + (k - 1)) % k = k - 1 := by
      rw [show j0.val * k + (k - 1) = (k - 1) + k * j0.val by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨_, hjl⟩, ?_, fun i hi => ?_⟩
    · rw [key]
      refine ⟨?_, by simp only [hmod]; omega⟩
      have e : (⟨(j0.val * k + (k - 1)) / k, Nat.div_lt_div_of_lt_of_dvd hkn hjl⟩ : Fin (n / k)) =
          j0 := Fin.ext hpos
      rw [e]; exact hj0
    · by_contra hne
      obtain ⟨hdj, hlast⟩ := (key i).mp hne
      have hj := huniq _ |>.mt (by simpa using hdj)
      push Not at hj
      apply hi
      ext; simp only
      have h1 : i.val / k = j0.val := congrArg Fin.val hj
      have := Nat.div_add_mod i.val k
      rw [h1] at this
      have : i.val % k = k - 1 := by omega
      linarith [Nat.div_add_mod i.val k]

lemma xor01_lt {k : ℕ} (hk : 1 ≤ k) (ρ : Rank k) (c : Bool) :
    ρ.val ^^^ (if c then 1 else 0) < 2 ^ k := by
  cases c
  · simp
  · have hb := bar_grayWord hk ρ
    exact (⟨ρ.val ^^^ 1, by
      apply Nat.lt_pow_two_of_testBit; intro i hi
      rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (lt_of_lt_of_le ρ.isLt
        (Nat.pow_le_pow_right (by norm_num) hi))]
      have : (1 : ℕ).testBit i = false := by
        rw [Nat.testBit_lt_two_pow]; calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [this]; rfl⟩ : Rank k).isLt

lemma lw_eq {k : ℕ} (hk : 1 ≤ k) (ρ : Rank k) (c : Bool) :
    (if c then bar (grayWord ρ) else grayWord ρ) =
      grayWord (⟨ρ.val ^^^ (if c then 1 else 0), xor01_lt hk ρ c⟩ : Rank k) := by
  cases c
  · simp
  · simp only [ite_true]; rw [bar_grayWord hk]

/-- Rank bits of a substituted word. Writing `P j` for the rank bit of `t` at word position `j` and
`c j` for the letter `j` of `t`, the rank bit of `r` at word position `i = j k + s` is
`P (j - 1) xor` the rank bit of `λ` or `λ̄` (chosen by `c j`) at position `s`. -/
lemma substitute_rank_bits {n k : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) (ρ : Rank k) (hρ : Even ρ.val)
    (t : Rank (n / k)) (r : Rank n)
    (hr : grayWord r = substitute (by omega) hkn (grayWord ρ) (grayWord t)) (i : ℕ) (hi : i < n) :
    r.val.testBit (n - 1 - i) =
      ((if i / k = 0 then false else t.val.testBit (n / k - i / k)) ^^
        (ρ.val ^^^ (if grayWord t ⟨i / k,
            Nat.div_lt_div_of_lt_of_dvd hkn hi⟩ then 1 else 0)).testBit
          (k - 1 - i % k)) := by
  have hk0 : 0 < k := by omega
  have hW : ∀ (j : ℕ) (hj : j < n), grayWord r ⟨j, hj⟩ =
      grayWord (⟨ρ.val ^^^ (if grayWord t ⟨j / k,
          Nat.div_lt_div_of_lt_of_dvd hkn hj⟩ then 1 else 0),
        xor01_lt hk ρ _⟩ : Rank k) ⟨j % k, Nat.mod_lt _ hk0⟩ := by
    intro j hj
    rw [hr]; simp only [substitute]; rw [lw_eq hk]
  induction i with
  | zero =>
    simp only [Nat.zero_div, ite_true, Bool.false_xor, Nat.zero_mod, Nat.sub_zero]
    rw [rank_bit_top r (by omega), hW 0 hi]
    simp only [Nat.zero_div, Nat.zero_mod]
    rw [← rank_bit_top _ (by omega)]
  | succ i ih =>
    have ih := ih (by omega)
    rw [rank_bit_succ r i hi, ih, hW (i + 1) hi]
    set q := i / k with hqdef
    set sm := i % k with hsdef
    have hdm : k * q + sm = i := Nat.div_add_mod i k
    have hml : sm < k := Nat.mod_lt i hk0
    have hρ0 : ∀ c : Bool, (ρ.val ^^^ (if c then 1 else 0)).testBit 0 = c := by
      intro c; obtain ⟨e, he⟩ := hρ
      rw [Nat.testBit_xor]
      have : ρ.val.testBit 0 = false := by
        rw [Nat.testBit_zero, he]; simp [Nat.add_mod]; omega
      rw [this]; cases c <;> simp
    rcases Nat.lt_or_ge (sm + 1) k with hs | hs
    · -- same block: `(i+1)/k = q`, `(i+1) % k = sm + 1`
      have e1 : i + 1 = (sm + 1) + k * q := by omega
      have hq : (i + 1) / k = q := by
        rw [e1, Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt hs, zero_add]
      have hm : (i + 1) % k = sm + 1 := by
        rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
      have hfin : (⟨(i + 1) / k, Nat.div_lt_div_of_lt_of_dvd hkn hi⟩ : Fin (n / k)) =
          ⟨q, Nat.div_lt_div_of_lt_of_dvd hkn (by omega : i < n)⟩ := Fin.ext hq
      simp only [hq, hm, ← hqdef]
      have hb := rank_bit_succ (⟨ρ.val ^^^ (if grayWord t ⟨q, Nat.div_lt_div_of_lt_of_dvd hkn
        (by omega : i < n)⟩ then 1 else 0), xor01_lt hk ρ _⟩ : Rank k) sm hs
      simp only at hb
      rw [hb, Bool.xor_left_comm]
    · -- new block: `(i+1)/k = q + 1`, `(i+1) % k = 0`, `sm = k - 1`
      have hsk : sm = k - 1 := by omega
      have e1 : i + 1 = 0 + k * (q + 1) := by rw [Nat.mul_add, mul_one]; omega
      have hq : (i + 1) / k = q + 1 := by
        rw [e1, Nat.add_mul_div_left _ _ hk0, Nat.zero_div, zero_add]
      have hm : (i + 1) % k = 0 := by
        rw [e1, Nat.add_mul_mod_self_left, Nat.zero_mod]
      have hqm : q + 1 < n / k := by rw [← hq]; exact Nat.div_lt_div_of_lt_of_dvd hkn hi
      have hfin : (⟨(i + 1) / k, Nat.div_lt_div_of_lt_of_dvd hkn hi⟩ : Fin (n / k)) =
          ⟨q + 1, hqm⟩ := Fin.ext hq
      simp only [hq, hm, hsk, Nat.sub_zero, show k - 1 - (k - 1) = 0 by omega,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      rw [hρ0]
      -- the rank bit of `t` at word position `q`
      have hP : t.val.testBit (n / k - 1 - q) =
          ((if q = 0 then false else t.val.testBit (n / k - q)) ^^ grayWord t ⟨q, by omega⟩) := by
        rcases Nat.eq_zero_or_pos q with h0 | hpos
        · simp only [h0, ite_true, Bool.false_xor]
          rw [Nat.sub_zero, rank_bit_top t (by omega)]
        · simp only [show q ≠ 0 by omega, ite_false]
          have := rank_bit_succ t (q - 1) (by omega)
          have e : (⟨q - 1 + 1, by omega⟩ : Fin (n / k)) = ⟨q, by omega⟩ :=
            Fin.ext (Nat.sub_add_cancel hpos)
          rw [e, show n / k - 1 - (q - 1 + 1) = n / k - 1 - q by omega,
            show n / k - 1 - (q - 1) = n / k - q by omega] at this
          rw [this, Bool.xor_comm]
      have htop := rank_bit_top (⟨ρ.val ^^^ (if grayWord t ⟨q + 1, hqm⟩ then 1 else 0),
        xor01_lt hk ρ _⟩ : Rank k) hk0
      rw [show n / k - (q + 1) = n / k - 1 - q by omega, hP, ← htop]
      cases (if q = 0 then false else t.val.testBit (n / k - q)) <;>
        cases grayWord t ⟨q, by omega⟩ <;>
        cases (ρ.val ^^^ (if grayWord t ⟨q + 1, hqm⟩ then 1 else 0)).testBit (k - 1) <;> rfl

/-- **`f_λ` preserves Gray order** (part of Degni–Drisko Theorem 7.4). For an even block rank
`ρ`, if `r, r'` are the images of `t, t'` under `f_λ`, then `r < r' ↔ t < t'`. -/
theorem substitute_lt_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) (ρ : Rank k) (hρ : Even ρ.val)
    (t t' : Rank (n / k)) (r r' : Rank n)
    (hr : grayWord r = substitute (by omega) hkn (grayWord ρ) (grayWord t))
    (hr' : grayWord r' = substitute (by omega) hkn (grayWord ρ) (grayWord t')) :
    r < r' ↔ t < t' := by
  have hk0 : 0 < k := by omega
  obtain ⟨m, hm⟩ := id hkn
  have hmk : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk0
  -- one direction, used twice
  have key : ∀ (t t' : Rank (n / k)) (r r' : Rank n),
      grayWord r = substitute (by omega) hkn (grayWord ρ) (grayWord t) →
      grayWord r' = substitute (by omega) hkn (grayWord ρ) (grayWord t') → t < t' → r < r' := by
    intro t t' r r' hr hr' hlt
    have hne : t.val ≠ t'.val := Nat.ne_of_lt hlt
    obtain ⟨p, hp, hpj⟩ := exists_top_diff hne
    have hpm : p < n / k := by
      by_contra hh; push Not at hh
      apply hp
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (by norm_num) hh)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le t'.isLt (Nat.pow_le_pow_right (by norm_num) hh))]
    have htp : t.val.testBit p = false := by
      by_contra hh
      have h1 : t.val.testBit p = true := by simpa using hh
      have h2 : t'.val.testBit p = false := by
        cases h : t'.val.testBit p
        · rfl
        · exact absurd (h1.trans h.symm) hp
      have := lt_of_top_diff h2 h1 (fun j hj => (hpj j hj).symm)
      exact absurd hlt (not_lt.mpr this.le)
    have htp' : t'.val.testBit p = true := by
      cases h : t'.val.testBit p
      · exact absurd (htp.trans h.symm) hp
      · rfl
    -- word position of the differing rank bit
    set j0 := n / k - 1 - p with hj0
    have hj0m : j0 < n / k := by omega
    -- rank bits of `t` and `t'` agree above `p`, so letters agree before `j0`
    have hPeq : ∀ j, j < j0 → t.val.testBit (n / k - 1 - j) = t'.val.testBit (n / k - 1 - j) :=
      fun j hj => hpj _ (by omega)
    have hceq : ∀ j (hj : j < j0), grayWord t ⟨j, by omega⟩ = grayWord t' ⟨j, by omega⟩ := by
      intro j hj
      rw [grayWord_apply, grayWord_apply, testBit_gcode, testBit_gcode]
      simp only
      rw [hpj _ (by omega), hpj _ (by omega)]
    -- the rank position in `r`
    set i0 := j0 * k + (k - 1) with hi0
    have hi0n : i0 < n := by
      have h' : j0 * k + k ≤ k * m := by
        have := Nat.mul_le_mul_right k (show j0 + 1 ≤ m by omega)
        rw [Nat.add_mul, one_mul, mul_comm m k] at this; exact this
      omega
    have hdiv : ∀ s, s < k → (j0 * k + s) / k = j0 := fun s hs => by
      rw [show j0 * k + s = s + k * j0 by ring, Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt hs,
        zero_add]
    have hmod : ∀ s, s < k → (j0 * k + s) % k = s := fun s hs => by
      rw [show j0 * k + s = s + k * j0 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    have hρ0 : ∀ c : Bool, (ρ.val ^^^ (if c then 1 else 0)).testBit 0 = c := by
      intro c; obtain ⟨e, he⟩ := hρ
      rw [Nat.testBit_xor]
      have : ρ.val.testBit 0 = false := by
        rw [Nat.testBit_zero, he]; simp [Nat.add_mod]; omega
      rw [this]; cases c <;> simp
    have hρhi : ∀ (c : Bool) (b : ℕ), 1 ≤ b → (ρ.val ^^^ (if c then 1 else 0)).testBit b =
        ρ.val.testBit b := by
      intro c b hb
      rw [Nat.testBit_xor]
      cases c
      · simp
      · simp only [ite_true]
        have : (1 : ℕ).testBit b = false := by
          rw [Nat.testBit_lt_two_pow]; calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
        rw [this]; simp
    -- `P` before `j0` agrees, `P j0` differs
    have hPprev : (if j0 = 0 then false else t.val.testBit (n / k - j0)) =
        (if j0 = 0 then false else t'.val.testBit (n / k - j0)) := by
      split_ifs with h
      · rfl
      · have := hPeq (j0 - 1) (by omega)
        rwa [show n / k - 1 - (j0 - 1) = n / k - j0 by omega] at this
    have hPj0 : ∀ (u : Rank (n / k)), u.val.testBit p =
        ((if j0 = 0 then false else u.val.testBit (n / k - j0)) ^^ grayWord u ⟨j0, hj0m⟩) := by
      intro u
      rcases Nat.eq_zero_or_pos j0 with h0 | hpos
      · simp only [h0, ite_true, Bool.false_xor]
        rw [show p = n / k - 1 by omega, rank_bit_top u (by omega)]
      · simp only [show j0 ≠ 0 by omega, ite_false]
        have := rank_bit_succ u (j0 - 1) (by omega)
        have e : (⟨j0 - 1 + 1, by omega⟩ : Fin (n / k)) = ⟨j0, hj0m⟩ :=
          Fin.ext (Nat.sub_add_cancel hpos)
        rw [e, show n / k - 1 - (j0 - 1 + 1) = p by omega,
          show n / k - 1 - (j0 - 1) = n / k - j0 by omega] at this
        rw [this, Bool.xor_comm]
    have hi0d : i0 / k = j0 := hdiv _ (by omega)
    have hi0m : i0 % k = k - 1 := hmod _ (by omega)
    apply lt_of_top_diff (p := n - 1 - i0)
    · rw [substitute_rank_bits hk hkn ρ hρ t r hr i0 hi0n]
      simp only [hi0d, hi0m, show k - 1 - (k - 1) = 0 by omega, hρ0]
      rw [← hPj0 t]; exact htp
    · rw [substitute_rank_bits hk hkn ρ hρ t' r' hr' i0 hi0n]
      simp only [hi0d, hi0m, show k - 1 - (k - 1) = 0 by omega, hρ0]
      rw [← hPj0 t']; exact htp'
    · intro j hj
      by_cases hjn : n ≤ j
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by norm_num) hjn)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le r'.isLt (Nat.pow_le_pow_right (by norm_num) hjn))]
      push Not at hjn
      set i := n - 1 - j with hidef
      have hii : i < i0 := by omega
      have hin : i < n := by omega
      rw [show j = n - 1 - i by omega, substitute_rank_bits hk hkn ρ hρ t r hr i hin,
        substitute_rank_bits hk hkn ρ hρ t' r' hr' i hin]
      have hq : i / k ≤ j0 := by
        rw [Nat.div_le_iff_le_mul_add_pred hk0]; nlinarith
      rcases Nat.lt_or_ge (i / k) j0 with hlt' | hge
      · -- an earlier block: everything agrees
        have hc := hceq (i / k) hlt'
        have hP : (if i / k = 0 then false else t.val.testBit (n / k - i / k)) =
            (if i / k = 0 then false else t'.val.testBit (n / k - i / k)) := by
          split_ifs with h
          · rfl
          · have hlt2 : i / k - 1 < j0 := lt_of_le_of_lt (Nat.sub_le _ _) hlt'
            have := hPeq (i / k - 1) hlt2
            have h1 : 1 ≤ i / k := Nat.pos_of_ne_zero h
            have h2 : i / k < n / k := lt_trans hlt' hj0m
            have e : n / k - 1 - (i / k - 1) = n / k - i / k := by
              generalize i / k = z at h1 h2 ⊢; generalize n / k = M at h2 ⊢; omega
            rwa [e] at this
        rw [hP, hc]
      · -- the block `j0`, before its last letter: only `ρ` matters
        have hq0 : i / k = j0 := le_antisymm hq hge
        have hs : i % k < k - 1 := by
          have h1 := Nat.div_add_mod i k
          rw [hq0] at h1
          have h2 : i0 = k * j0 + (k - 1) := by rw [hi0, mul_comm]
          have h3 := Nat.mod_lt i hk0
          generalize k * j0 = A at h1 h2
          omega
        have hE : ∀ (u : Rank (n / k)), (ρ.val ^^^ (if grayWord u ⟨i / k,
            Nat.div_lt_div_of_lt_of_dvd hkn hin⟩ then 1 else 0)).testBit (k - 1 - i % k) =
            ρ.val.testBit (k - 1 - i % k) := fun u => hρhi _ _ (by omega)
        rw [hE t, hE t']
        congr 1
        simp only [hq0]; exact hPprev
  constructor
  · intro hlt
    rcases lt_trichotomy t t' with h | h | h
    · exact h
    · subst h
      have : r = r' := grayWord_injective n (hr.trans hr'.symm)
      exact absurd hlt (by rw [this]; exact lt_irrefl _)
    · exact absurd hlt (not_lt.mpr (key t' t r' r hr' hr h).le)
  · exact key t t' r r' hr hr'

lemma mod_mul_aux {k m r X : ℕ} (hr : r < k) (hm : 0 < m) :
    (r + k * X) % (k * m) = r + k * (X % m) := by
  have hX := Nat.div_add_mod X m
  have hlt : r + k * (X % m) < k * m := by
    have := Nat.mod_lt X hm
    have h' : k * (X % m) + k ≤ k * m := by
      have := Nat.mul_le_mul_left k (show X % m + 1 ≤ m by omega)
      rw [Nat.mul_add, mul_one] at this; exact this
    omega
  rw [show r + k * X = (r + k * (X % m)) + k * m * (X / m) by
    conv_lhs => rw [← hX]
    ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Rotating a substituted word by a multiple of `k` rotates the preimage. -/
lemma rotate_substitute {n k : ℕ} (hk : 0 < k) (hkn : k ∣ n) (hn : 0 < n) (lam : Word k)
    (u : Word (n / k)) (i : ℕ) (hi : i < n / k) :
    rotate ⟨i * k, by
        obtain ⟨m, hm⟩ := hkn
        have : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk
        have h' : i * k + k ≤ k * m := by
          have := Nat.mul_le_mul_right k (show i + 1 ≤ m by omega)
          rw [Nat.add_mul, one_mul, mul_comm m k] at this; exact this
        omega⟩ (substitute hk hkn lam u) =
      substitute hk hkn lam (rotate ⟨i, hi⟩ u) := by
  obtain ⟨m, hm⟩ := id hkn
  have hmk : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm; omega
    · exact h
  funext p
  simp only [rotate, substitute]
  have hp := Nat.div_add_mod p.val k
  have hpk := Nat.mod_lt p.val hk
  have key : (p.val + i * k) % n = p.val % k + k * ((p.val / k + i) % m) := by
    have e : p.val + i * k = p.val % k + k * (p.val / k + i) := by
      conv_lhs => rw [← hp]
      ring
    have := mod_mul_aux (X := p.val / k + i) hpk hm0
    rw [← hm] at this
    rw [e, this]
  have h1 : (p.val + i * k) % n / k = (p.val / k + i) % m := by
    rw [key, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hpk, zero_add]
  have h2 : (p.val + i * k) % n % k = p.val % k := by
    rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpk]
  have e1 : (⟨(p.val + i * k) % n / k, Nat.div_lt_div_of_lt_of_dvd hkn (Nat.mod_lt _ hn)⟩ :
      Fin (n / k)) = ⟨(p.val / k + i) % (n / k), Nat.mod_lt _ (by omega)⟩ := by
    ext; simp only; rw [h1, hmk]
  have e2 : (⟨(p.val + i * k) % n % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨p.val % k, hpk⟩ := Fin.ext h2
  rw [e1, e2]
  rfl

/-- **Representatives pull back** (part of Degni–Drisko Theorem 7.4): if `f_λ(u)` is a
representative, so is `u`. -/
theorem isRep_of_substitute {n k : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) (hn : 0 < n) (ρ : Rank k)
    (hρ : Even ρ.val) (t : Rank (n / k)) (r : Rank n)
    (hr : grayWord r = substitute (by omega) hkn (grayWord ρ) (grayWord t))
    (hrep : IsRepresentativeRank r) : IsRepresentativeRank t := by
  intro s' ⟨i, hi⟩
  obtain ⟨r', hr'⟩ :=
    (grayWord_bijective n).2 (substitute (by omega) hkn (grayWord ρ) (grayWord s'))
  have hik : i.val * k < n := by
    obtain ⟨m, hm⟩ := id hkn
    have : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m (by omega)
    have h' : i.val * k + k ≤ k * m := by
      have := Nat.mul_le_mul_right k (show i.val + 1 ≤ m by have := i.isLt; omega)
      rw [Nat.add_mul, one_mul, mul_comm m k] at this; exact this
    omega
  have hrot : grayWord r' = rotate ⟨i.val * k, hik⟩ (grayWord r) := by
    rw [hr', hr, hi, rotate_substitute (by omega) hkn hn _ _ i.val i.isLt]
  have hle : r' ≤ r := hrep r' ⟨⟨i.val * k, hik⟩, hrot⟩
  by_contra hlt
  push Not at hlt
  have := (substitute_lt_iff hk hkn ρ hρ t s' r r' hr hr').mpr hlt
  exact absurd hle (not_le.mpr this)

/-- The first block of a rotation of a substituted word by `0 < s < k` is a rotation of a block
word. -/
lemma firstBlock_rotate_substitute {n k : ℕ} (hk : 0 < k) (hkn : k ∣ n) (hkn' : k < n)
    (lam : Word k) (u : Word (n / k)) (s : ℕ) (hs : s < k) (p : Fin k) :
    rotate ⟨s, by omega⟩ (substitute hk hkn lam u) ⟨p.val, by omega⟩ =
      rotate ⟨s, hs⟩ (if u ⟨0, Nat.div_pos hkn'.le hk⟩ then bar lam else lam) p := by
  obtain ⟨m, hm⟩ := id hkn
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · rw [mul_zero] at hm; omega
    · simp at hm; omega
    · omega
  have hmk : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk
  have h2k : 2 * k ≤ n := by rw [hm]; nlinarith
  simp only [rotate, substitute]
  have hp := p.isLt
  simp only [Nat.mod_eq_of_lt (show p.val + s < n by omega)]
  rcases Nat.lt_or_ge (p.val + s) k with h | h
  · have h1 : (p.val + s) / k = 0 := Nat.div_eq_of_lt h
    have h2 : (p.val + s) % k = p.val + s := Nat.mod_eq_of_lt h
    simp only [h1, h2]
  · have h1 : (p.val + s) / k = 1 := by
      rw [show p.val + s = (p.val + s - k) + k * 1 by omega, Nat.add_mul_div_left _ _ hk,
        Nat.div_eq_of_lt (by omega)]
    have h2 : (p.val + s) % k = p.val + s - k := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    simp only [h1, h2]
    -- the letter `p + s - k < k - 1` is not the last, so `λ` and `λ̄` agree there
    have hne : p.val + s - k + 1 ≠ k := by omega
    have hb : ∀ c : Bool, (if c then bar lam else lam) ⟨p.val + s - k, by omega⟩ =
        lam ⟨p.val + s - k, by omega⟩ := by
      intro c; cases c
      · rfl
      · simp only [ite_true]; unfold bar; simp [hne]
    rw [hb, hb]

/-- If `a ≤ b` and `a` begins with `1`, so does `b`. -/
lemma first_letter_mono {m : ℕ} (hm : 0 < m) (a b : Rank m) (hab : a ≤ b)
    (ha : grayWord a ⟨0, hm⟩ = true) : grayWord b ⟨0, hm⟩ = true := by
  by_contra hb
  have hb' : grayWord b ⟨0, hm⟩ = false := by simpa using hb
  have hlt : b < a := by
    apply (lt_iff_bit_of_first_diff b a 0 hm (fun t ht => absurd ht (by omega))
      (by rw [ha, hb']; simp)).mpr
    rw [Nat.sub_zero, rank_bit_top b hm]; exact hb'
  exact absurd hab (not_le.mpr hlt)

/-- A representative that begins with `0` is `0^m`. -/
lemma rep_first_false {m : ℕ} (hm : 0 < m) (t : Rank m) (ht : IsRepresentativeRank t)
    (h0 : grayWord t ⟨0, hm⟩ = false) : t.val = 0 := by
  have hall : ∀ i : Fin m, grayWord t i = false := by
    intro i
    obtain ⟨t', ht'⟩ := (grayWord_bijective m).2 (rotate i (grayWord t))
    have hle : t' ≤ t := ht t' ⟨i, ht'⟩
    by_contra hi
    have hi' : grayWord t i = true := by simpa using hi
    have h1 : grayWord t' ⟨0, hm⟩ = true := by
      rw [ht']; simp only [rotate, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]; exact hi'
    have := first_letter_mono hm t' t hle h1
    rw [h0] at this; exact absurd this (by simp)
  have : grayWord t = grayWord (⟨0, Nat.two_pow_pos m⟩ : Rank m) := by
    funext i; rw [hall i, grayWord_zero (by omega) i]
  exact congrArg Fin.val (grayWord_injective m this)

/-- A prime of length at least `2` begins with `1`. -/
lemma prime_first_true {m : ℕ} (hm : 2 ≤ m) (t : Rank m) (ht : IsPrime t) :
    grayWord t ⟨0, by omega⟩ = true := by
  by_contra h1
  have ht0 : t.val = 0 := rep_first_false (by omega) t ht.1 (by simpa using h1)
  have htz : t = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext ht0
  apply ht.2 ⟨1, by omega⟩ (by simp)
  funext q; simp only [rotate]; rw [htz, grayWord_zero (by omega), grayWord_zero (by omega)]

/-- A rotation by a non-multiple of `k` strictly lowers the rank of a substituted word `f_λ(u)`
whose preimage `u` begins with `1`, when `λ` is a representative of even rank and `λ̄` is prime. -/
theorem substitute_rot_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) (hkn' : k < n) (ρ : Rank k)
    (hρ : Even ρ.val) (hlam : IsRepresentativeRank ρ)
    (hlam' : IsPrime (⟨ρ.val ^^^ 1, xor01_lt hk ρ true⟩ : Rank k))
    (t : Rank (n / k)) (r : Rank n)
    (hr : grayWord r = substitute (by omega) hkn (grayWord ρ) (grayWord t))
    (ht1 : ∀ h : 0 < n / k, grayWord t ⟨0, h⟩ = true) (s : Rank n) (c : Fin n)
    (hc : grayWord s = rotate c (grayWord r)) (hcm : c.val % k ≠ 0) : s < r := by
  have hk0 : 0 < k := by omega
  have hn : 0 < n := by omega
  set ρ' : Rank k := ⟨ρ.val ^^^ 1, xor01_lt hk ρ true⟩ with hρ'def
  have hρ'v : ρ'.val = ρ.val + 1 := by simp only [hρ'def]; exact Nat.xor_one_of_even hρ
  have hbar : bar (grayWord ρ) = grayWord ρ' := bar_grayWord hk ρ
  have hdm1 := Nat.div_mul_le_self c.val k
  have hdm2 : c.val % k + c.val / k * k = c.val := by
    have := Nat.mod_add_div c.val k; rw [mul_comm] at this; exact this
  have hcl := c.isLt
  set i := c.val / k with hidef
  set s' := c.val % k with hsdef
  have hik : i * k < n := by omega
  have hi : i < n / k := by
    obtain ⟨m, hm⟩ := id hkn
    have : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk0
    rw [this]
    have h' : i * k < m * k := by rw [mul_comm m k]; omega
    exact Nat.lt_of_mul_lt_mul_right h'
  have hcs : (s' + i * k) % n = c.val := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  -- `t''` is the rotation of `t` by `i`
  obtain ⟨t'', ht''⟩ := (grayWord_bijective (n / k)).2 (rotate ⟨i, hi⟩ (grayWord t))
  have hsk : s' < k := Nat.mod_lt _ hk0
  have hw : grayWord s =
      rotate ⟨s', by omega⟩ (substitute hk0 hkn (grayWord ρ) (grayWord t'')) := by
    rw [hc, hr, ht'', ← rotate_substitute hk0 hkn hn _ _ i hi, rotate_rotate]
    congr 1; exact Fin.ext hcs.symm
  have hpos : 0 < s' := Nat.pos_of_ne_zero hcm
  set B0 := (if grayWord t'' ⟨0, Nat.div_pos (by omega) hk0⟩ then bar (grayWord ρ) else grayWord ρ)
    with hB0
  obtain ⟨κ, hκ⟩ := (grayWord_bijective k).2 (rotate ⟨s', hsk⟩ B0)
  have htop : s.val >>> (n - k) = κ.val := by
    apply (firstBlock_iff (by omega) s κ).mp
    intro p
    rw [hκ]
    have := firstBlock_rotate_substitute hk0 hkn hkn' (grayWord ρ) (grayWord t'') s' hsk p
    rw [← this]
    exact congrFun hw ⟨p.val, by omega⟩
  have hκlt : κ.val < ρ'.val := by
    by_cases hc0 : grayWord t'' ⟨0, Nat.div_pos (by omega) hk0⟩
    · have hB : B0 = grayWord ρ' := by simp only [hB0, hc0, ite_true]; exact hbar
      rw [hB] at hκ
      have h1 : κ ≤ ρ' := hlam'.1 κ ⟨⟨s', hsk⟩, hκ⟩
      have h2 : κ ≠ ρ' := by
        intro h; apply hlam'.2 ⟨s', hsk⟩ (by simp; omega); rw [← hκ, h]
      exact lt_of_le_of_ne h1 (fun h => h2 (Fin.ext h))
    · have hB : B0 = grayWord ρ := by simp only [hB0, hc0, Bool.false_eq_true, ite_false]
      rw [hB] at hκ
      have h1 : κ ≤ ρ := hlam κ ⟨⟨s', hsk⟩, hκ⟩
      have : κ.val ≤ ρ.val := h1
      omega
  have hrtop : r.val >>> (n - k) = ρ'.val := by
    apply (firstBlock_iff (by omega) r ρ').mp
    intro p; rw [hr]; simp only [substitute]
    have e1 : (⟨p.val / k, Nat.div_lt_div_of_lt_of_dvd hkn (by omega : p.val < n)⟩ :
        Fin (n / k)) = ⟨0, Nat.div_pos (by omega) hk0⟩ := Fin.ext (Nat.div_eq_of_lt p.isLt)
    have e2 : (⟨p.val % k, Nat.mod_lt _ hk0⟩ : Fin k) = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
    rw [e1, e2]; simp [ht1 (Nat.div_pos (by omega) hk0), hbar]
  by_contra hle; push Not at hle
  have : r.val >>> (n - k) ≤ s.val >>> (n - k) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right hle
  omega

/-- **Representatives push forward** (paper Lemma 2.4(d), part of Degni–Drisko Theorem 7.4): if
`λ` is a representative of even rank and `λ̄` is prime, and `u` is a representative, so is
`f_λ(u)`. -/
theorem isRep_substitute {n k : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) (hkn' : k < n) (ρ : Rank k)
    (hρ : Even ρ.val) (hlam : IsRepresentativeRank ρ)
    (hlam' : IsPrime (⟨ρ.val ^^^ 1, xor01_lt hk ρ true⟩ : Rank k))
    (t : Rank (n / k)) (r : Rank n)
    (hr : grayWord r = substitute (by omega) hkn (grayWord ρ) (grayWord t))
    (ht : IsRepresentativeRank t) : IsRepresentativeRank r := by
  have hk0 : 0 < k := by omega
  have hn : 0 < n := by omega
  set ρ' : Rank k := ⟨ρ.val ^^^ 1, xor01_lt hk ρ true⟩ with hρ'def
  have hρ'v : ρ'.val = ρ.val + 1 := by simp only [hρ'def]; exact Nat.xor_one_of_even hρ
  have hbar : bar (grayWord ρ) = grayWord ρ' := bar_grayWord hk ρ
  intro s ⟨c, hc⟩
  have hdm1 := Nat.div_mul_le_self c.val k
  have hdm2 : c.val % k + c.val / k * k = c.val := by
    have := Nat.mod_add_div c.val k; rw [mul_comm] at this; exact this
  have hcl := c.isLt
  set i := c.val / k with hidef
  set s' := c.val % k with hsdef
  have hik : i * k < n := by omega
  have hi : i < n / k := by
    obtain ⟨m, hm⟩ := id hkn
    have : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk0
    rw [this]
    have h' : i * k < m * k := by rw [mul_comm m k]; omega
    exact Nat.lt_of_mul_lt_mul_right h'
  have hcs : (s' + i * k) % n = c.val := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  -- `t''` is the rotation of `t` by `i`
  obtain ⟨t'', ht''⟩ := (grayWord_bijective (n / k)).2 (rotate ⟨i, hi⟩ (grayWord t))
  have ht''le : t'' ≤ t := ht t'' ⟨⟨i, hi⟩, ht''⟩
  have hsk : s' < k := Nat.mod_lt _ hk0
  have hw : grayWord s =
      rotate ⟨s', by omega⟩ (substitute hk0 hkn (grayWord ρ) (grayWord t'')) := by
    rw [hc, hr, ht'', ← rotate_substitute hk0 hkn hn _ _ i hi, rotate_rotate]
    congr 1; exact Fin.ext hcs.symm
  rcases Nat.eq_zero_or_pos s' with h0 | hpos
  · -- a rotation by a multiple of `k`
    have : grayWord s = substitute hk0 hkn (grayWord ρ) (grayWord t'') := by
      rw [hw]
      have e : (⟨s', by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext h0
      rw [e, rotate_zero _ hn]
    by_contra hlt; push Not at hlt
    have := (substitute_lt_iff hk hkn ρ hρ t t'' r s hr this).mp hlt
    exact absurd ht''le (not_le.mpr this)
  · -- a rotation by `0 < s' < k`
    by_cases ht1 : grayWord t ⟨0, Nat.div_pos (by omega) hk0⟩ = true
    · exact (substitute_rot_lt hk hkn hkn' ρ hρ hlam hlam' t r hr (fun _ => ht1) s c hc
        (by omega)).le
    · -- `t = 0^m`, so `r = λ^m`
      have hm0 : 0 < n / k := Nat.div_pos (by omega) hk0
      have ht0 : t.val = 0 := rep_first_false hm0 t ht (by simpa using ht1)
      have htz : t = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext ht0
      have hz : ∀ q : Fin (n / k), grayWord t'' q = false := by
        intro q; rw [ht'']; simp only [rotate]; rw [htz]; exact grayWord_zero (by omega) _
      have hz' : ∀ q : Fin (n / k), grayWord t q = false := by
        intro q; rw [htz]; exact grayWord_zero (by omega) _
      have hrl : ∀ (p : ℕ) (hp : p < n), grayWord r ⟨p, hp⟩ =
          grayWord ρ ⟨p % k, Nat.mod_lt _ hk0⟩ := by
        intro p hp; rw [hr]; simp only [substitute, hz', Bool.false_eq_true, ite_false]
      obtain ⟨κ, hκ⟩ := (grayWord_bijective k).2 (rotate ⟨s', hsk⟩ (grayWord ρ))
      have hκle : κ ≤ ρ := hlam κ ⟨⟨s', hsk⟩, hκ⟩
      have hsl : ∀ (p : ℕ) (hp : p < n), grayWord s ⟨p, hp⟩ =
          grayWord ρ ⟨(p + s') % k, Nat.mod_lt _ hk0⟩ := by
        intro p hp
        rw [hw]; simp only [rotate, substitute, hz, Bool.false_eq_true, ite_false]
        exact word_congr _ _ _ (Nat.mod_mod_of_dvd _ hkn)
      rcases lt_or_eq_of_le hκle with hlt | heq
      · -- the first block of `s` is below `λ`
        apply le_of_lt
        apply lt_of_prefix_lt (by omega) s r κ ρ
        · intro p hp
          rw [hsl p (by omega), hκ]; simp only [rotate]
        · intro p hp
          rw [hrl p (by omega)]; exact word_congr _ _ _ (Nat.mod_eq_of_lt hp)
        · exact hlt
      · -- the rotation fixes `λ`, so it fixes `λ^m`
        apply le_of_eq
        apply grayWord_injective
        funext ⟨p, hp⟩
        rw [hsl p hp, hrl p hp]
        have hfix := congrFun hκ ⟨p % k, Nat.mod_lt _ hk0⟩
        rw [heq] at hfix
        simp only [rotate] at hfix
        rw [hfix]
        exact word_congr _ _ _ (by rw [Nat.mod_add_mod])

/-- **Primes push forward** (part of Degni–Drisko Theorem 7.4), when both block words are prime
representatives: if `u` is a prime representative, so is `f_λ(u)`. -/
theorem isPrime_substitute {n k : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) (hkn' : k < n) (ρ : Rank k)
    (hρ : Even ρ.val) (hlam : IsRepresentativeRank ρ)
    (hlam' : IsPrime (⟨ρ.val ^^^ 1, xor01_lt hk ρ true⟩ : Rank k))
    (t : Rank (n / k)) (r : Rank n)
    (hr : grayWord r = substitute (by omega) hkn (grayWord ρ) (grayWord t))
    (ht : IsPrime t) : IsPrime r := by
  have hk0 : 0 < k := by omega
  have hn : 0 < n := by omega
  refine ⟨isRep_substitute hk hkn hkn' ρ hρ hlam hlam' t r hr ht.1, fun c hc0 hfix => ?_⟩
  rcases Nat.eq_zero_or_pos (c.val % k) with hm | hm
  · -- a multiple of `k`: then `u` is fixed by a nontrivial rotation
    have hik : c.val / k * k = c.val := by
      have := Nat.mod_add_div c.val k; rw [hm, zero_add, mul_comm] at this; exact this
    have hi : c.val / k < n / k := by
      obtain ⟨m, hmn⟩ := id hkn
      have : n / k = m := by rw [hmn]; exact Nat.mul_div_cancel_left m hk0
      rw [this]
      have h' : c.val / k * k < m * k := by rw [hik, mul_comm m k, ← hmn]; exact c.isLt
      exact Nat.lt_of_mul_lt_mul_right h'
    have hi0 : c.val / k ≠ 0 := by
      intro h; rw [h, zero_mul] at hik; exact hc0 hik.symm
    apply ht.2 ⟨c.val / k, hi⟩ hi0
    obtain ⟨t'', ht''⟩ := (grayWord_bijective (n / k)).2 (rotate ⟨c.val / k, hi⟩ (grayWord t))
    have hrot := rotate_substitute hk0 hkn hn (grayWord ρ) (grayWord t) (c.val / k) hi
    have e : (⟨c.val / k * k, by rw [hik]; exact c.isLt⟩ : Fin n) = c := Fin.ext hik
    rw [e, ← hr, hfix, hr] at hrot
    -- `substitute` is injective in its argument
    have hinj : ∀ u u' : Word (n / k),
        substitute hk0 hkn (grayWord ρ) u = substitute hk0 hkn (grayWord ρ) u' → u = u' := by
      intro u u' h
      funext j
      have hjk : j.val * k + (k - 1) < n := by
        obtain ⟨m, hmn⟩ := id hkn
        have : n / k = m := by rw [hmn]; exact Nat.mul_div_cancel_left m hk0
        have h' : j.val * k + k ≤ k * m := by
          have := Nat.mul_le_mul_right k (show j.val + 1 ≤ m by have := j.isLt; omega)
          rw [Nat.add_mul, one_mul, mul_comm m k] at this; exact this
        omega
      have := congrFun h ⟨j.val * k + (k - 1), hjk⟩
      simp only [substitute] at this
      have hd : (j.val * k + (k - 1)) / k = j.val := by
        rw [show j.val * k + (k - 1) = (k - 1) + k * j.val by ring, Nat.add_mul_div_left _ _ hk0,
          Nat.div_eq_of_lt (by omega), zero_add]
      have hmo : (j.val * k + (k - 1)) % k = k - 1 := by
        rw [show j.val * k + (k - 1) = (k - 1) + k * j.val by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      have e1 : (⟨(j.val * k + (k - 1)) / k,
          Nat.div_lt_div_of_lt_of_dvd hkn hjk⟩ : Fin (n / k)) = j :=
        Fin.ext hd
      have e2 : (⟨(j.val * k + (k - 1)) % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
        Fin.ext hmo
      rw [e1, e2] at this
      have hb := bar_ne_iff (grayWord ρ) ⟨k - 1, by omega⟩
      cases hu : u j <;> cases hu' : u' j <;> simp only [hu, hu', ite_true, ite_false,
        Bool.false_eq_true] at this
      · rfl
      · exfalso; exact (hb.mpr (by simp; omega)) this.symm
      · exfalso; exact (hb.mpr (by simp; omega)) this
      · rfl
    exact (hinj _ _ hrot).symm
  · -- not a multiple of `k`: the rotation strictly lowers the rank
    have hm2 : 2 ≤ n / k := by
      obtain ⟨m, hm⟩ := hkn
      rw [hm, Nat.mul_div_cancel_left m (by omega)]
      rcases m with _ | _ | m
      · rw [mul_zero] at hm; omega
      · simp at hm; omega
      · omega
    have := substitute_rot_lt hk hkn hkn' ρ hρ hlam hlam' t r hr
      (fun _ => prime_first_true hm2 t ht) r c hfix.symm (by omega)
    exact lt_irrefl _ this

/-- **Steps inside a block.** If `r > s` are consecutive representatives of length `n` that are
both images under `f_λ` (block word `λ = grayWord ρ`, with `λ` and `λ̄` prime representatives),
then their preimages `t > t'` are consecutive representatives of length `n / k`, and `r, s` differ
in one bit exactly when `t, t'` do. -/
theorem block_step {n k : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) (hkn' : k < n) (ρ : Rank k)
    (hρ : Even ρ.val) (hlam : IsRepresentativeRank ρ)
    (hlam' : IsPrime (⟨ρ.val ^^^ 1, xor01_lt hk ρ true⟩ : Rank k))
    (r s : Rank n) (t t' : Rank (n / k))
    (hr : grayWord r = substitute (by omega) hkn (grayWord ρ) (grayWord t))
    (hs : grayWord s = substitute (by omega) hkn (grayWord ρ) (grayWord t'))
    (hcons : ConsecutiveInReverseOrder r s) :
    ConsecutiveInReverseOrder t t' ∧
      (DifferInOneBit (grayWord r) (grayWord s) ↔ DifferInOneBit (grayWord t) (grayWord t')) := by
  have hk0 : 0 < k := by omega
  have hn : 0 < n := by omega
  obtain ⟨hlt, hrr, hsr, hnone⟩ := hcons
  refine ⟨⟨(substitute_lt_iff hk hkn ρ hρ t' t s r hs hr).mp hlt,
    isRep_of_substitute hk hkn hn ρ hρ t r hr hrr, isRep_of_substitute hk hkn hn ρ hρ t' s hs hsr,
    fun t'' h1 h2 ht'' => ?_⟩, ?_⟩
  · obtain ⟨r'', hr''⟩ := (grayWord_bijective n).2 (substitute hk0 hkn (grayWord ρ) (grayWord t''))
    have hrep'' := isRep_substitute hk hkn hkn' ρ hρ hlam hlam' t'' r'' hr'' ht''
    exact hnone r'' ((substitute_lt_iff hk hkn ρ hρ t' t'' s r'' hs hr'').mpr h1)
      ((substitute_lt_iff hk hkn ρ hρ t'' t r'' r hr'' hr).mpr h2) hrep''
  · rw [hr, hs]; exact differInOneBit_substitute hk0 hkn _ _ _

/-- `f_λ` preserves the parity of the rank (`λ` of even rank). -/
theorem substitute_rank_parity {n k : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) (hn : 0 < n) (ρ : Rank k)
    (hρ : Even ρ.val) (t : Rank (n / k)) (r : Rank n)
    (hr : grayWord r = substitute (by omega) hkn (grayWord ρ) (grayWord t)) :
    r.val.testBit 0 = t.val.testBit 0 := by
  have hk0 : 0 < k := by omega
  obtain ⟨m, hm⟩ := id hkn
  have hmk : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk0
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm; omega
    · exact h
  have h := substitute_rank_bits hk hkn ρ hρ t r hr (n - 1) (by omega)
  rw [show n - 1 - (n - 1) = 0 by omega] at h
  have hd : (n - 1) / k = m - 1 := by
    rw [show n - 1 = (k - 1) + k * (m - 1) by rw [hm]; cases m with
      | zero => omega
      | succ m => simp [Nat.mul_succ]; omega,
      Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt (by omega), zero_add]
  have hmo : (n - 1) % k = k - 1 := by
    rw [show n - 1 = (k - 1) + k * (m - 1) by rw [hm]; cases m with
      | zero => omega
      | succ m => simp [Nat.mul_succ]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hρ0 : ∀ c : Bool, (ρ.val ^^^ (if c then 1 else 0)).testBit 0 = c := by
    intro c; obtain ⟨e, he⟩ := hρ
    rw [Nat.testBit_xor]
    have : ρ.val.testBit 0 = false := by
      rw [Nat.testBit_zero, he]; simp [Nat.add_mod]; omega
    rw [this]; cases c <;> simp
  simp only [hd, hmo, show k - 1 - (k - 1) = 0 by omega, hρ0] at h
  rw [h]
  -- the last rank bit of `t`
  rcases Nat.eq_zero_or_pos (m - 1) with h0 | hpos
  · have hm1 : m = 1 := by omega
    have e0 : (⟨m - 1, by omega⟩ : Fin (n / k)) = ⟨0, by omega⟩ := Fin.ext h0
    simp only [h0, ite_true, Bool.false_xor]
    have := rank_bit_top t (by omega)
    rw [show n / k - 1 = 0 by omega] at this
    rw [this]
  · simp only [show m - 1 ≠ 0 by omega, ite_false]
    have := rank_bit_succ t (m - 2) (by omega)
    have e : (⟨m - 2 + 1, by omega⟩ : Fin (n / k)) = ⟨m - 1, by omega⟩ :=
      Fin.ext (show m - 2 + 1 = m - 1 by omega)
    rw [e, show n / k - 1 - (m - 2 + 1) = 0 by omega,
      show n / k - 1 - (m - 2) = n / k - (m - 1) by omega] at this
    rw [this, Bool.xor_comm]

/-- The rank bit at word position `i` is the parity of the first `i + 1` letters. -/
lemma rank_bit_count {n : ℕ} (r : Rank n) (i : ℕ) (hi : i < n) :
    r.val.testBit (n - 1 - i) = true ↔
      Odd ((List.ofFn fun j : Fin (i + 1) => grayWord r ⟨j.val, by omega⟩).count true) := by
  induction i with
  | zero =>
    simp only [Nat.sub_zero, List.ofFn_succ, List.ofFn_zero, Fin.val_zero]
    rw [rank_bit_top r (by omega)]
    cases grayWord r ⟨0, _⟩ <;> simp
  | succ i ih =>
    rw [rank_bit_succ r i hi, List.ofFn_succ', List.concat_eq_append, List.count_append]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih' := ih (by omega)
    cases hg : grayWord r ⟨i + 1, hi⟩ <;> cases hb : r.val.testBit (n - 1 - i) <;>
      simp only [hb, List.count_singleton, beq_self_eq_true, ite_true, Bool.false_xor,
        Bool.true_xor, Bool.not_true, Bool.not_false, true_iff, false_iff, Bool.false_eq_true,
        beq_iff_eq, ite_false, add_zero, Nat.odd_add_one, not_not] at ih' ⊢ <;>
      exact ih'

/-- **Odd weight is odd rank.** -/
theorem oddWeight_iff {n : ℕ} (hn : 0 < n) (r : Rank n) :
    OddWeight (grayWord r) ↔ r.val % 2 = 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h := rank_bit_count r n' (by omega)
  rw [show n' + 1 - 1 - n' = 0 by omega, Nat.testBit_zero] at h
  unfold OddWeight
  have e : (List.ofFn fun j : Fin (n' + 1) => grayWord r ⟨j.val, by omega⟩) =
      List.ofFn (grayWord r) := rfl
  rw [e] at h
  rw [← h]
  constructor
  · intro h1; simpa using h1
  · intro h1; simpa using h1

/-- Degni–Drisko's exceptions: proper powers of odd-weight primes. -/
def IsException {n : ℕ} (w : Word n) : Prop :=
  ∃ (d e : ℕ) (π : Rank d), 2 ≤ e ∧ IsPrime π ∧ OddWeight (grayWord π) ∧ IsPowerOf w (grayWord π) e

/-- **Exceptions map to exceptions** under `f_λ` (when `λ`, `λ̄` are prime representatives). -/
theorem substitute_exception {n k : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) (ρ : Rank k)
    (hρ : Even ρ.val) (hlam : IsRepresentativeRank ρ)
    (hlam' : IsPrime (⟨ρ.val ^^^ 1, xor01_lt hk ρ true⟩ : Rank k))
    (t : Rank (n / k)) (r : Rank n)
    (hr : grayWord r = substitute (by omega) hkn (grayWord ρ) (grayWord t))
    (hex : IsException (grayWord t)) : IsException (grayWord r) := by
  have hk0 : 0 < k := by omega
  obtain ⟨d, e, π, he, hπ, hodd, hd0, hde, hpow⟩ := hex
  obtain ⟨m, hm⟩ := id hkn
  have hmk : n / k = m := by rw [hm]; exact Nat.mul_div_cancel_left m hk0
  obtain ⟨D, hD⟩ : ∃ D, D = d * k := ⟨_, rfl⟩
  have hDk : D / k = d := by rw [hD]; exact Nat.mul_div_cancel d hk0
  have hkD : k ∣ D := ⟨d, by rw [hD]; ring⟩
  have hD0 : 0 < D := by rw [hD]; exact Nat.mul_pos hd0 hk0
  have hnD : n = D * e := by rw [hm, hD, ← hmk, hde]; ring
  subst hDk
  obtain ⟨π', hπ'⟩ := (grayWord_bijective D).2 (substitute hk0 hkD (grayWord ρ) (grayWord π))
  refine ⟨D, e, π', he, ?_, ?_, hD0, hnD, fun i => ?_⟩
  · rcases Nat.lt_or_ge k D with hlt | hge
    · exact isPrime_substitute hk hkD hlt ρ hρ hlam hlam' π π' hπ' hπ
    · -- `D = k`: `π` is the length-1 word `1`, so `π' = λ̄`
      have hDeq : D = k := le_antisymm (Nat.le_of_dvd (by omega) hkD |>.trans le_rfl |> fun _ =>
        hge) (Nat.le_of_dvd hD0 hkD)
      subst hDeq
      have h1 : D / D = 1 := Nat.div_self hD0
      have hπ1 : π.val = 1 := by
        have hπl := π.isLt
        have ho := (oddWeight_iff hd0 π).mp hodd
        have : 2 ^ (D / D) = 2 := by rw [h1]; rfl
        omega
      have hword : grayWord π' = grayWord (⟨ρ.val ^^^ 1, xor01_lt hk ρ true⟩ : Rank D) := by
        rw [hπ', ← bar_grayWord hk ρ]
        funext i
        simp only [substitute]
        have hi0 : i.val / D = 0 := Nat.div_eq_of_lt i.isLt
        have hb : grayWord π ⟨i.val / D, Nat.div_lt_div_of_lt_of_dvd hkD i.isLt⟩ = true := by
          rw [grayWord_apply]; simp only [hi0, hπ1]
          rw [h1]; decide
        rw [hb]; simp only [↓reduceIte]
        congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [grayWord_injective D hword]; exact hlam'
  · have hp := substitute_rank_parity hk hkD hD0 ρ hρ π π' hπ'
    rw [Nat.testBit_zero, Nat.testBit_zero] at hp
    rw [oddWeight_iff hD0]
    have ho := (oddWeight_iff hd0 π).mp hodd
    have : decide (π'.val % 2 = 1) = true := by rw [hp]; simpa using ho
    simpa using this
  · -- the power structure: `f_λ(π^e) = f_λ(π)^e`
    rw [hr, hπ']
    simp only [substitute]
    have hDkD : D = k * (D / k) := (Nat.mul_div_cancel' hkD).symm
    have e1 : i.val % D / k = i.val / k % (D / k) := by
      conv_lhs => rw [hDkD]
      exact Nat.mod_mul_right_div_self _ _ _
    have e2 : i.val % D % k = i.val % k := by
      conv_lhs => rw [hDkD]
      exact Nat.mod_mul_right_mod _ _ _
    have hp := hpow ⟨i.val / k, Nat.div_lt_div_of_lt_of_dvd hkn i.isLt⟩
    rw [hp]
    have f1 : (⟨i.val / k % (D / k), Nat.mod_lt _ (Nat.div_pos (Nat.le_of_dvd hD0 hkD) hk0)⟩ :
        Fin (D / k)) = ⟨i.val % D / k, Nat.div_lt_div_of_lt_of_dvd hkD (Nat.mod_lt _ hD0)⟩ :=
      Fin.ext e1.symm
    have f2 : (⟨i.val % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨i.val % D % k, Nat.mod_lt _ hk0⟩ :=
      Fin.ext e2.symm
    rw [f1, f2]

/-- The word `10` (rank 3) is a prime representative of length 2. -/
lemma isPrime_ten : IsPrime (⟨3, by norm_num⟩ : Rank 2) := by
  refine ⟨?_, fun k hk hfix => ?_⟩
  · rw [isRep_iff (by norm_num)]
    right; right
    refine ⟨⟨1, rfl⟩, ?_⟩
    change IsLeader (2 ^ 2 + 1) (2 ^ 2 - 3)
    refine ⟨by norm_num, fun j => ?_⟩
    have := sd_pos_of_coprime (M := 5) (x := 1) (k := j) ⟨2, rfl⟩ le_rfl (by norm_num)
    norm_num at this ⊢; omega
  · rw [rotate_eq_iff (by norm_num)] at hfix
    have hk1 : k.val = 1 := by have := k.isLt; omega
    rw [hk1] at hfix
    revert hfix; decide

/-- The word of rank `ρ ρ ⋯ ρ` (base `2^j`) is `λ^m`, i.e. `f_λ(0^m)`, for `ρ` even. -/
theorem grayWord_repeat {n j : ℕ} (hj : 1 ≤ j) (hjd : j ∣ n) (ρ : Rank j) (hρ : Even ρ.val)
    (hR : repeatBlock j ρ.val (n / j) < 2 ^ n) :
    grayWord (⟨repeatBlock j ρ.val (n / j), hR⟩ : Rank n) =
      substitute (by omega) hjd (grayWord ρ) (fun _ => false) := by
  obtain ⟨m, hm⟩ := id hjd
  have hmk : n / j = m := by rw [hm]; exact Nat.mul_div_cancel_left m (by omega)
  have hρ0 : ρ.val.testBit 0 = false := by
    obtain ⟨e, he⟩ := hρ; rw [Nat.testBit_zero, he]; simp [Nat.add_mod]; omega
  have hρj : ρ.val.testBit j = false := Nat.testBit_lt_two_pow ρ.isLt
  funext i
  simp only [substitute, Bool.false_eq_true, ite_false]
  rw [grayWord_apply, grayWord_apply, testBit_gcode, testBit_gcode]
  simp only
  have hi := i.isLt
  have hd := Nat.div_add_mod i.val j
  have hml := Nat.mod_lt i.val (show 0 < j by omega)
  have hi' : i.val < j * m := lt_of_lt_of_eq i.isLt hm
  have hq : i.val / j < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hi')
  have e1 : j * (m - 1 - i.val / j) + j * (i.val / j) + j = j * m := by
    rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
  -- the bit at `n - 1 - i`
  have hA : (repeatBlock j ρ.val (n / j)).testBit (n - 1 - i.val) = ρ.val.testBit (j - 1 -
      i.val % j) := by
    rw [repeatBlock_testBit (by omega) ρ.isLt _ _ (by rw [hmk]; omega)]
    congr 1
    rw [show n - 1 - i.val = (j - 1 - i.val % j) + j * (m - 1 - i.val / j) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  -- the bit at `n - i`
  have hB : (repeatBlock j ρ.val (n / j)).testBit (n - 1 - i.val + 1) =
      ρ.val.testBit (j - 1 - i.val % j + 1) := by
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · simp only [h0, Nat.zero_mod, Nat.sub_zero]
      rw [show n - 1 + 1 = n by omega, show j - 1 + 1 = j by omega,
        Nat.testBit_lt_two_pow hR, hρj]
    · rw [repeatBlock_testBit (by omega) ρ.isLt _ _ (by rw [hmk]; omega)]
      rcases Nat.eq_zero_or_pos (i.val % j) with hz | hz
      · rw [hz, show j - 1 - 0 + 1 = j by omega, hρj]
        have : (n - 1 - i.val + 1) % j = 0 := by
          rw [show n - 1 - i.val + 1 = j * (m - i.val / j) by
            have e2 : j * (m - i.val / j) + j * (i.val / j) = j * m := by
              rw [← Nat.mul_add]; congr 1; omega
            omega]
          simp
        rw [this, hρ0]
      · congr 1
        rw [show n - 1 - i.val + 1 = (j - 1 - i.val % j + 1) + j * (m - 1 - i.val / j) by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hA, hB]

/-- The word of rank `(ρ+1) 2^(n-j) + (b b ⋯ b)` (`b = 2^j - 1 - ρ`, `m - 1` copies) is
`λ̄ λ^{m-1} = f_λ(1 0^{m-1})`, for `ρ` even. -/
theorem grayWord_first {n j : ℕ} (hj : 1 ≤ j) (hjd : j ∣ n) (hjn : j < n) (ρ : Rank j)
    (hρ : Even ρ.val)
    (hR : 2 ^ (n - j) * (ρ.val + 1) + repeatBlock j (2 ^ j - 1 - ρ.val) (n / j - 1) < 2 ^ n) :
    grayWord (⟨2 ^ (n - j) * (ρ.val + 1) + repeatBlock j (2 ^ j - 1 - ρ.val) (n / j - 1), hR⟩ :
      Rank n) = substitute (by omega) hjd (grayWord ρ) (fun q => decide (q.val = 0)) := by
  obtain ⟨m, hm⟩ := id hjd
  have hj0 : 0 < j := by omega
  have hmk : n / j = m := by rw [hm]; exact Nat.mul_div_cancel_left m hj0
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · rw [mul_zero] at hm; omega
    · simp at hm; omega
    · omega
  have hρl := ρ.isLt
  have hbl : 2 ^ j - 1 - ρ.val < 2 ^ j := by omega
  obtain ⟨e0, he0⟩ := hρ
  have hρ1 : ρ.val + 1 < 2 ^ j := by
    have e2 : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hnj : n - j = j * (m - 1) := by
    rw [hm]; rcases m with _ | m
    · simp
    · simp [Nat.mul_succ]
  set L := repeatBlock j (2 ^ j - 1 - ρ.val) (n / j - 1) with hLdef
  have hLlt : L < 2 ^ (n - j) := by rw [hnj, hLdef, hmk]; exact repeatBlock_lt hbl _
  have hlow : ∀ P, P < n - j →
      (2 ^ (n - j) * (ρ.val + 1) + L).testBit P = !ρ.val.testBit (P % j) := by
    intro P hP
    rw [Nat.testBit_two_pow_mul_add _ hLlt]
    simp only [hP, ↓reduceIte]
    rw [hLdef, repeatBlock_testBit hj0 hbl _ _ (by rw [hmk]; omega),
      testBit_compl ρ.isLt (Nat.mod_lt _ hj0)]
  have hhigh : ∀ P, n - j ≤ P →
      (2 ^ (n - j) * (ρ.val + 1) + L).testBit P = (ρ.val + 1).testBit (P - (n - j)) := by
    intro P hP
    rw [Nat.testBit_two_pow_mul_add _ hLlt]
    simp only [show ¬ P < n - j by omega, ↓reduceIte]
  have hρ0 : ρ.val.testBit 0 = false := by
    rw [Nat.testBit_zero, he0]; simp [Nat.add_mod]; omega
  have hρj : ρ.val.testBit j = false := Nat.testBit_lt_two_pow ρ.isLt
  have hρ1j : (ρ.val + 1).testBit j = false := Nat.testBit_lt_two_pow hρ1
  have hρ10 : (ρ.val + 1).testBit 0 = true := by
    rw [Nat.testBit_zero, he0]; simp [Nat.add_mod]; omega
  funext i
  simp only [substitute]
  rw [grayWord_apply, testBit_gcode]
  simp only
  have hi := i.isLt
  have hi' : i.val < j * m := lt_of_lt_of_eq i.isLt hm
  have hd := Nat.div_add_mod i.val j
  have hml := Nat.mod_lt i.val hj0
  have hq : i.val / j < m := (Nat.div_lt_iff_lt_mul hj0).mpr (by rw [mul_comm]; exact hi')
  have e1 : j * (m - 1 - i.val / j) + j * (i.val / j) + j = j * m := by
    rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
  rcases Nat.eq_zero_or_pos (i.val / j) with hq0 | hqpos
  · -- block 0: the letter of `λ̄`
    have hij : i.val < j := by rw [hq0, mul_zero, zero_add] at hd; omega
    have hmod : i.val % j = i.val := Nat.mod_eq_of_lt hij
    simp only [hq0, decide_true, ite_true]
    rw [bar_grayWord hj ρ, grayWord_apply, testBit_gcode]
    simp only [hmod, Nat.xor_one_of_even ⟨e0, he0⟩]
    rw [hhigh _ (by omega), show n - 1 - i.val - (n - j) = j - 1 - i.val by omega]
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · rw [h0, show n - 1 - 0 + 1 = n by omega, Nat.testBit_lt_two_pow hR,
        show j - 1 - 0 + 1 = j by omega, hρ1j]
    · rw [hhigh _ (by omega), show n - 1 - i.val + 1 - (n - j) = j - 1 - i.val + 1 by omega]
  · -- a later block: the letter of `λ`
    have hjq : j ≤ j * (i.val / j) := Nat.le_mul_of_pos_right _ hqpos
    simp only [show i.val / j ≠ 0 by omega, decide_false, Bool.false_eq_true, ite_false]
    rw [grayWord_apply, testBit_gcode]
    simp only
    have hP : n - 1 - i.val < n - j := by omega
    rw [hlow _ hP]
    have hPm : (n - 1 - i.val) % j = j - 1 - i.val % j := by
      rw [show n - 1 - i.val = (j - 1 - i.val % j) + j * (m - 1 - i.val / j) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hPm]
    rcases Nat.eq_zero_or_pos (i.val % j) with hz | hz
    · rw [hz, show j - 1 - 0 + 1 = j by omega, hρj]
      rcases eq_or_lt_of_le (show n - 1 - i.val + 1 ≤ n - j by omega) with he | hlt
      · rw [he, hhigh _ le_rfl, Nat.sub_self, hρ10]
        cases ρ.val.testBit (j - 1 - 0) <;> rfl
      · rw [hlow _ hlt]
        have : (n - 1 - i.val + 1) % j = 0 := by
          rw [show n - 1 - i.val + 1 = j * (m - i.val / j) by
            have e2 : j * (m - i.val / j) + j * (i.val / j) = j * m := by
              rw [← Nat.mul_add]; congr 1; omega
            omega]
          simp
        rw [this, hρ0]
        cases ρ.val.testBit (j - 1 - 0) <;> rfl
    · have hlt : n - 1 - i.val + 1 < n - j := by omega
      rw [hlow _ hlt]
      have : (n - 1 - i.val + 1) % j = j - 1 - i.val % j + 1 := by
        rw [show n - 1 - i.val + 1 = (j - 1 - i.val % j + 1) + j * (m - 1 - i.val / j) by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [this]
      cases ρ.val.testBit (j - 1 - i.val % j) <;> cases ρ.val.testBit (j - 1 - i.val % j +
          1) <;> rfl

/-- The length-1 word `1` is a prime. -/
lemma isPrime_one : IsPrime (⟨1, by norm_num⟩ : Rank 1) := by
  refine ⟨fun s ⟨k, hk⟩ => ?_, fun k hk => absurd (by have := k.isLt; omega) hk⟩
  have := s.isLt; simp at this; change s.val ≤ 1; omega

/-- **`1^n` is an exception** (`n ≥ 2`): it is `1` repeated `n` times. -/
theorem allOnes_exception {n : ℕ} (hn : 2 ≤ n) (r : Rank n) (hr : ∀ i, grayWord r i = true) :
    IsException (grayWord r) := by
  refine ⟨1, n, ⟨1, by norm_num⟩, hn, isPrime_one, ?_, Nat.one_pos, by ring, fun i => ?_⟩
  · unfold OddWeight; decide
  · rw [hr i]
    have e : (⟨i.val % 1, Nat.mod_lt _ Nat.one_pos⟩ : Fin 1) = ⟨0,
        Nat.one_pos⟩ := Fin.ext (Nat.mod_one _)
    rw [e]; decide

end GrayNecklaces
