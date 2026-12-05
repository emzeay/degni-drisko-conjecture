module

public import GrayNecklaces.Words.SignedDoubling

/-!
# Repeated blocks in base `2^j`

`repeatBlock j x m` is the number whose base-`2^j` digits are `x` repeated `m` times.
-/

@[expose] public section

namespace GrayNecklaces

/-- `x` repeated `m` times in base `2^j`. -/
def repeatBlock (j x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 ^ j * repeatBlock j x m + x

lemma repeatBlock_lt {j x : ℕ} (hx : x < 2 ^ j) (m : ℕ) : repeatBlock j x m < 2 ^ (j * m) := by
  induction m with
  | zero => simp [repeatBlock]
  | succ m ih =>
    simp only [repeatBlock]
    rw [show j * (m + 1) = j + j * m by ring, pow_add]
    have : 2 ^ j * repeatBlock j x m + x < 2 ^ j * (repeatBlock j x m + 1) := by nlinarith
    calc 2 ^ j * repeatBlock j x m + x < 2 ^ j * (repeatBlock j x m + 1) := this
      _ ≤ 2 ^ j * 2 ^ (j * m) := Nat.mul_le_mul_left _ ih

lemma repeatBlock_testBit {j x : ℕ} (_hj : 0 < j) (hx : x < 2 ^ j) (m p : ℕ) (hp : p < j * m) :
    (repeatBlock j x m).testBit p = x.testBit (p % j) := by
  induction m generalizing p with
  | zero => simp at hp
  | succ m ih =>
    simp only [repeatBlock]
    rw [Nat.testBit_two_pow_mul_add _ hx]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · rw [ih (p - j) (by rw [Nat.mul_succ] at hp; omega)]
      have e : (p - j) % j = p % j := by
        conv_rhs => rw [show p = (p - j) + j by omega]
        rw [Nat.add_mod_right]
      rw [e]

lemma repeatBlock_mul {j x : ℕ} (m : ℕ) : repeatBlock j x m * (2 ^ j - 1) = x * (2 ^ (j * m) - 1) :=
    by
  induction m with
  | zero => simp [repeatBlock]
  | succ m ih =>
    simp only [repeatBlock]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (j * m) := Nat.one_le_two_pow
    zify [h1, h2, Nat.one_le_two_pow (n := j * (m + 1))] at ih ⊢
    rw [show j * (m + 1) = j + j * m by ring, pow_add]
    linear_combination (2 : ℤ) ^ j * ih

end GrayNecklaces
