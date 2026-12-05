module

public import GrayNecklaces.Words.Substitution
public import GrayNecklaces.Windows.Deletion

/-!
# Good windows

Paper Section 3. A window `(a, k)` is *good* when its block word `λ = grayWord(2^k - 1 - a)` is
prime, or when it is `(1, 2)`. Then `a` is a signed leader with exact period `k`, `λ̄` is a prime
representative (bar lemma).
-/

@[expose] public section

namespace GrayNecklaces

/-- The block word's rank `2^k - 1 - a`. -/
def blockRank (a k : ℕ) : Rank k := ⟨2 ^ k - 1 - a, by have := Nat.one_le_two_pow (n := k); omega⟩

/-- A good window: the block word is prime, or the window is `(1, 2)`. -/
def IsGood (a k : ℕ) : Prop :=
  2 ≤ k ∧ Odd a ∧ 3 * a < 2 ^ k ∧ (IsPrime (blockRank a k) ∨ (a = 1 ∧ k = 2))

lemma leader_three_one : IsLeader 3 1 := by
  refine ⟨by norm_num, fun j => ?_⟩
  unfold sd
  have h : 2 ^ j % 3 = 1 ∨ 2 ^ j % 3 = 2 := by
    have : ¬ 3 ∣ 2 ^ j := fun h => by
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega
    omega
  rw [mul_one]; omega

section Good

variable {a k : ℕ} (g : IsGood a k)
include g

lemma IsGood.four_le : 4 ≤ 2 ^ k := four_le_two_pow g.1

lemma IsGood.even : Even (2 ^ k - 1 - a) := by
  have h4 := g.four_le
  obtain ⟨t, ht⟩ := g.2.1
  have e : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; have := g.1; omega
  exact ⟨2 ^ (k - 1) - 1 - t, by omega⟩

/-- The block word is a representative. -/
lemma IsGood.rep : IsRepresentativeRank (blockRank a k) := by
  rcases g.2.2.2 with hp | ⟨rfl, rfl⟩
  · exact hp.1
  · rw [isRep_iff (by norm_num)]
    right; left
    exact ⟨⟨1, rfl⟩, le_rfl, leader_three_one⟩

/-- `a` is a signed leader modulo `2^k - 1`. -/
lemma IsGood.leader : IsLeader (2 ^ k - 1) a := by
  have h4 := g.four_le
  have h3 := g.2.2.1
  rcases (isRep_iff (by have := g.1; omega) (blockRank a k)).mp g.rep with h0 | ⟨-, -, hL⟩ | ⟨hod,
      -⟩
  · simp only [blockRank] at h0; omega
  · simp only [blockRank] at hL
    rwa [show 2 ^ k - 1 - (2 ^ k - 1 - a) = a by omega] at hL
  · exact absurd g.even (by simpa [blockRank] using hod)

/-- `a` has exact period `k` under doubling modulo `2^k - 1`. -/
lemma IsGood.prim : ∀ i, 0 < i → i < k → ¬ (2 ^ k - 1) ∣ (2 ^ i - 1) * a := by
  intro i hi0 hik hd
  rcases g.2.2.2 with hp | ⟨rfl, rfl⟩
  · have h4 := g.four_le
    have h3 := g.2.2.1
    set D := 2 ^ k - 1 with hD
    obtain ⟨v, hv⟩ : ∃ v, 2 ^ k - 1 - a = 2 * v := by
      obtain ⟨v, hv⟩ := g.even; exact ⟨v, by omega⟩
    have h2v : 2 * v + a = D := by omega
    have hDodd : Odd D := Nat.Even.sub_odd Nat.one_le_two_pow
      (Nat.even_pow.mpr ⟨even_two, by have := g.1; omega⟩) odd_one
    -- `D ∣ (2^i - 1) v`
    have h1 : D ∣ (2 ^ i - 1) * (2 * v) := by
      have hD' : D ∣ (2 ^ i - 1) * D := dvd_mul_left D _
      have : (2 ^ i - 1) * (2 * v) = (2 ^ i - 1) * D - (2 ^ i - 1) * a := by
        rw [← Nat.mul_sub, show D - a = 2 * v by omega]
      rw [this]; exact Nat.dvd_sub hD' hd
    have h2 : D ∣ (2 ^ i - 1) * v := by
      rw [show (2 ^ i - 1) * (2 * v) = 2 * ((2 ^ i - 1) * v) by ring] at h1
      exact (Nat.Coprime.dvd_of_dvd_mul_left
        (Nat.Coprime.symm ((Nat.coprime_two_left).mpr hDodd)) h1)
    have hmod : 2 ^ i * v % D = v := by
      obtain ⟨c, hc⟩ := h2
      have : 2 ^ i * v = D * c + v := by
        have := Nat.one_le_two_pow (n := i)
        rw [← hc, Nat.sub_mul, one_mul]
        have : v ≤ 2 ^ i * v := Nat.le_mul_of_pos_left v (by positivity)
        omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hsd : sd D (2 ^ i * v) = v := by
      unfold sd; rw [hmod]; exact min_eq_left (by omega)
    apply hp.2 ⟨i, hik⟩ (by simp only; omega)
    rw [rotate_eq_iff (by have := g.1; omega)]
    simp only [blockRank]
    rw [hv, rot1_iterate_even (by have := g.1; omega) (by omega), ← hD, hsd]
  · interval_cases i; norm_num at hd

lemma IsGood.goodWin {p : ℕ} (hkp : k < p) : GoodWin p a k :=
  ⟨⟨g.1, hkp, g.2.1, g.2.2.1⟩, g.leader, g.prim⟩

/-- `λ̄` is a prime representative (bar lemma). -/
lemma IsGood.barPrime :
    IsPrime (⟨(blockRank a k).val ^^^ 1, xor01_lt (by have := g.1; omega) _ true⟩ : Rank k) := by
  have hs : (blockRank a k).val ^^^ 1 = (blockRank a k).val + 1 := Nat.xor_one_of_even g.even
  rcases g.2.2.2 with hp | ⟨rfl, rfl⟩
  · exact bar_prime (blockRank a k) _ hp g.even hs
  · have : (⟨(blockRank 1 2).val ^^^ 1, xor01_lt (by norm_num) _ true⟩ : Rank 2) =
        ⟨3, by norm_num⟩ := Fin.ext (by simp [blockRank])
    rw [this]; exact isPrime_ten

end Good

end GrayNecklaces
