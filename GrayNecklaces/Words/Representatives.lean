module

public import GrayNecklaces.Words.Ranks

/-!
# Representatives and leaders

Paper Lemma 2.1 (`isRep_iff`): a nonzero rank is a representative exactly when its leader is a
signed leader modulo `2^n ∓ 1`, and then the leader is odd with `3σ ≤ M` (`IsLeader.bounds`). Also
the XOR identities behind height-1 adjacency (paper Theorem 9.1).
-/

@[expose] public section

namespace GrayNecklaces

/-- Mirror images about an odd multiple of `2^e` have XOR `2^(e+1) - 1`. -/
lemma reflect_xor {σ τ e c : ℕ} (hc : Odd c) (hsum : σ + τ = 2 * (c * 2 ^ e))
    (hlo : c * 2 ^ e ≤ σ + 2 ^ e) (hσ : σ < c * 2 ^ e) :
    σ ^^^ (τ - 1) = 2 ^ (e + 1) - 1 := by
  obtain ⟨β, rfl⟩ := hc
  have hP : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; ring
  have hQ1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have e1 : (2 * β + 1) * 2 ^ e = 2 * (β * 2 ^ e) + 2 ^ e := by ring
  have e2 : 2 ^ (e + 1) * β = 2 * (β * 2 ^ e) := by rw [hP]; ring
  rw [e1] at hsum hlo hσ
  set L1 := σ - 2 * (β * 2 ^ e) with hL1
  have hσeq : σ = 2 ^ (e + 1) * β + L1 := by omega
  have hτeq : τ - 1 = 2 ^ (e + 1) * β + (2 ^ (e + 1) - (L1 + 1)) := by omega
  have hL1lt : L1 < 2 ^ (e + 1) := by omega
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, hσeq, hτeq, Nat.testBit_two_pow_mul_add _ hL1lt,
    Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one]
  split_ifs with ht
  · rw [Nat.testBit_two_pow_sub_succ hL1lt]
    simp [ht]
  · simp [ht]

/-! ### Leaders and representatives -/

lemma IsLeader.bounds {M σ : ℕ} (hM : Odd M) (h : IsLeader M σ) : Odd σ ∧ 3 * σ ≤ M := by
  have h0 := h.2 0
  simp only [pow_zero, one_mul] at h0
  have h2 : 2 * σ ≤ M := by have := sd_le_half M σ; omega
  refine ⟨h.odd hM h2, ?_⟩
  have h1 := h.2 1
  simp only [pow_one] at h1
  have h2' : 2 * σ < M := by obtain ⟨m, hm⟩ := hM; omega
  have := sd_le_sub M (2 * σ)
  rw [Nat.mod_eq_of_lt h2'] at this
  omega

lemma two_pow_odd_mod_three {p : ℕ} (hp : Odd p) : 2 ^ p % 3 = 2 := by
  obtain ⟨m, rfl⟩ := hp
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

lemma rot1_zero (n : ℕ) : rot1 n 0 = 0 := by simp [rot1]

lemma isRep_iff {p : ℕ} (hp : 1 ≤ p) (x : Rank p) :
    IsRepresentativeRank x ↔ x.val = 0 ∨
      (Even x.val ∧ 2 ≤ x.val ∧ IsLeader (2 ^ p - 1) (2 ^ p - 1 - x.val)) ∨
      (Odd x.val ∧ IsLeader (2 ^ p + 1) (2 ^ p - x.val)) := by
  rw [isRepresentativeRank_iff hp]
  have hx := x.isLt
  rcases Nat.even_or_odd x.val with hev | hodd
  · obtain ⟨v, hv⟩ := hev
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · subst h0
      have : x.val = 0 := by omega
      rw [this]
      simp only [true_or, iff_true]
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', show (rot1 p)^[k] 0 = 0 by omega, rot1_zero]
    · rw [hv, show v + v = 2 * v by ring]
      rw [isRep_even_iff hp (by omega) (by omega)]
      have : ¬ Odd (2 * v) := by rw [Nat.not_odd_iff_even]; exact even_two_mul v
      simp only [this, false_and, or_false]
      constructor
      · intro h; right; exact ⟨even_two_mul v, by omega, h⟩
      · rintro (h | ⟨_, _, h⟩)
        · omega
        · exact h
  · obtain ⟨w, hw⟩ := hodd
    have e : x.val = 2 * (w + 1) - 1 := by omega
    rw [e, isRep_odd_iff hp (by omega) (by omega)]
    have h1 : ¬ (2 * (w + 1) - 1 = 0) := by omega
    have h2 : ¬ Even (2 * (w + 1) - 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨w, by omega⟩
    have h3 : Odd (2 * (w + 1) - 1) := ⟨w, by omega⟩
    simp only [h1, h2, h3, false_and, false_or, true_and]
    rw [show 2 ^ p + 1 - 2 * (w + 1) = 2 ^ p - (2 * (w + 1) - 1) by omega]

/-- The largest positive leader. -/
lemma sigmaMax_leader {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) :
    IsLeader (2 ^ p - 1) ((2 ^ p - 2) / 6) := by
  have hmod := two_pow_odd_mod_three hp
  have hP : 2 ^ p = 4 * 2 ^ (p - 2) := by
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hP1 : 2 ^ (p - 1) = 2 * 2 ^ (p - 2) := by rw [← pow_succ']; congr 1; omega
  have hP2pos : 2 ≤ 2 ^ (p - 2) := two_le_two_pow (by omega)
  set x := (2 ^ p - 2) / 6 with hx
  set P2 := 2 ^ (p - 2)
  have h3x : 3 * x = 2 * P2 - 1 := by omega
  refine ⟨by omega, fun j => ?_⟩
  rw [sd_pow_mod_sub]
  set i := j % p
  have hip : i < p := Nat.mod_lt _ (by omega)
  rcases Nat.eq_zero_or_pos i with hi | hi
  · rw [hi, pow_zero, one_mul, sd_eq_self (by omega)]
  set M := 2 ^ p - 1 with hMdef
  have hA : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
  have hAle : 2 ^ (i - 1) ≤ P2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  set A := 2 ^ (i - 1)
  have hA1 : 1 ≤ A := Nat.one_le_two_pow
  have hAnd : ¬ 3 ∣ A := by
    intro h; have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h); omega
  have key : (3 : ℤ) * (2 ^ i * x : ℕ) = A * (M - 1 : ℤ) := by
    have h3xZ : (3 : ℤ) * x = 2 * P2 - 1 := by
      have : 3 * x + 1 = 2 * P2 := by omega
      have : (3 * x + 1 : ℤ) = 2 * P2 := by exact_mod_cast this
      linarith
    have hMZ : (M : ℤ) = 4 * P2 - 1 := by
      have : M + 1 = 4 * P2 := by omega
      have : (M + 1 : ℤ) = 4 * P2 := by exact_mod_cast this
      linarith
    have hAZ : (2 : ℤ) ^ i = 2 * A := by exact_mod_cast hA
    push_cast; rw [hAZ, hMZ]
    linear_combination (2 * (A : ℤ)) * h3xZ
  have hdm := Nat.div_add_mod (2 ^ i * x) M
  have hρ : (2 ^ i * x) % M < M := Nat.mod_lt _ (by omega)
  unfold sd
  generalize (2 ^ i * x) / M = qq at hdm
  generalize (2 ^ i * x) % M = ρ at hdm hρ ⊢
  have hdmZ : ((2 ^ i * x : ℕ) : ℤ) = M * qq + ρ := by exact_mod_cast hdm.symm
  set c : ℤ := A - 3 * qq
  have hc : (3 * ρ + A : ℤ) = c * M := by
    simp only [c]; rw [hdmZ] at key; linear_combination key
  have hM0 : 0 < M := by omega
  have hMpos : (0 : ℤ) < M := by exact_mod_cast hM0
  have hc1 : 1 ≤ c := by
    by_contra hh; push Not at hh
    have : c * M ≤ 0 := by nlinarith
    omega
  have hc3 : c ≤ 3 := by
    by_contra hh; push Not at hh
    have : 4 * (M : ℤ) ≤ c * M := by nlinarith
    have : (A : ℤ) < M := by omega
    omega
  have hcases : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hcases with h | h | h
  · rw [h] at hc
    have : 3 * ρ + A = M := by omega
    have : ρ ≤ M - ρ := by omega
    rw [min_eq_left this]; omega
  · rw [h] at hc
    have : 3 * ρ + A = 2 * M := by omega
    rcases le_total ρ (M - ρ) with h' | h'
    · rw [min_eq_left h']; omega
    · rw [min_eq_right h']; omega
  · rw [h] at hc
    exact absurd ⟨M - ρ, by omega⟩ hAnd

lemma compl_xor {N x y : ℕ} (n : ℕ) (hN : N = 2 ^ n) (hx : x < N) (hy : y < N) :
    (N - 1 - x) ^^^ (N - 1 - y) = x ^^^ y := by
  subst hN
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, Nat.testBit_xor]
  by_cases ht : t < n
  · rw [testBit_compl hx ht, testBit_compl hy ht]
    cases x.testBit t <;> cases y.testBit t <;> rfl
  · have h1 : ∀ z : ℕ, z < 2 ^ n → z.testBit t = false := fun z hz =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1 _ (by omega), h1 _ (by omega), h1 _ hx, h1 _ hy]

lemma odd_xor_pred {r : ℕ} (hr : Odd r) : r ^^^ (r - 1) = 2 ^ 1 - 1 := by
  obtain ⟨m, rfl⟩ := hr
  rw [show 2 * m + 1 - 1 = 2 ^ 1 * m + 0 by rw [pow_one]; omega,
    show 2 * m + 1 = 2 ^ 1 * m + 1 by ring]
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ (by norm_num),
    Nat.testBit_two_pow_mul_add _ (by norm_num), Nat.testBit_two_pow_sub_one]
  split_ifs with ht
  · have : t = 0 := by omega
    subst this; simp
  · simp [ht]

end GrayNecklaces
