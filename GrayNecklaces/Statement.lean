module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Ring.Parity

/-!
# The statements

This file states the definitions and the theorems' conclusions; it proves nothing.

* `Conjecture312 n`: Degni and Drisko's Conjecture 3.12 at length `n`.
* `Conjecture76 n`: their Conjecture 7.6 on height-1 primes at length `n`.
* `OddPrimeDegniDrisko`: Conjecture 3.12 at every odd prime length, where the only excepted power
  is `1^p`.

Words are `Fin n → Bool` with the most significant letter first, and `grayWord r` is the word at
rank `r` of the binary reflected Gray code.

Source: C. Degni and A. A. Drisko, *Gray-ordered binary necklaces*, Electron. J. Combin. 14 (2007),
#R7, p. 11 (Conjecture 3.12) and Section 7, pp. 20–21 (height and Conjecture 7.6).

Conventions:
* A *Gray necklace* of length `n` is the word `grayWord r` of a representative rank `r`
  (`IsRepresentativeRank r`): the word that comes first in reversed BRGC order in its rotation
  class, which is Degni and Drisko's Gray order.
* A *prime* (p. 20; their Section 3) is an aperiodic Gray necklace: no nontrivial rotation fixes it.
* `bar λ` flips the last bit of `λ` (their λ̄).
* `⟨λ, λ̄⟩` is the semigroup of concatenations of copies of `λ` and `λ̄`.

Definition (p. 20): "A prime π has height 1 if π ∉ ⟨λ, λ̄⟩ for all primes λ ∉ {1, 0, π, π̄}." A word
of length `n` can lie in `⟨λ, λ̄⟩` only when `|λ|` divides `n`, and for `|λ| = n` the only elements
are `λ` and `λ̄`. So it is equivalent to quantify over primes `λ` of length `d` with `2 ≤ d < n`;
length-1 primes are `1` and `0`, which are excluded.

Conjecture 7.6 (p. 21): "Let α ∈ Vⁿ be a height-1 prime Gray necklace, and let β ∈ Vⁿ be the least
height-1 prime Gray necklace greater than α in the Gray order. Then ham(α, β) = 1." Gray order
ascending is rank descending, so `β` is the next height-1 prime of lower rank.
-/

@[expose] public section

namespace GrayNecklaces

/-- The bits of a word of length `n`, with the most significant bit at index zero. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- A rank in the standard binary reflected Gray listing. -/
abbrev Rank (n : ℕ) := Fin (2 ^ n)

/-- The word at standard binary reflected Gray rank `r`, which is `r xor (r >>> 1)` read most
significant bit first. -/
def grayWord {n : ℕ} (r : Rank n) : Word n :=
  fun i => (r.val ^^^ (r.val >>> 1)).testBit (n - 1 - i.val)

/-- Rotation that moves the first `k` bits of a word to the end. -/
def rotate {n : ℕ} (k : Fin n) (w : Word n) : Word n :=
  fun i => w ⟨(i.val + k.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- `r` is the greatest standard rank among the rotations of its word.  That word is the one
retained from its rotation class, since it comes first in reversed BRGC order. -/
def IsRepresentativeRank {n : ℕ} (r : Rank n) : Prop :=
  ∀ s : Rank n, (∃ k : Fin n, grayWord s = rotate k (grayWord r)) → s ≤ r

/-- Retained ranks `r > s` that are consecutive in reversed BRGC order, with no retained rank
strictly between them. -/
def ConsecutiveInReverseOrder {n : ℕ} (r s : Rank n) : Prop :=
  s < r ∧ IsRepresentativeRank r ∧ IsRepresentativeRank s ∧
    ∀ t : Rank n, s < t → t < r → ¬ IsRepresentativeRank t

/-- Exactly one coordinate differs. -/
def DifferInOneBit {n : ℕ} (u v : Word n) : Prop :=
  ∃ i : Fin n, u i ≠ v i ∧ ∀ j : Fin n, j ≠ i → u j = v j

/-- The step from `1^n` to `0^n`, the one exception the conjecture allows at odd prime length. -/
def IsTerminalPair {n : ℕ} (u v : Word n) : Prop :=
  (∀ i, u i = true) ∧ (∀ i, v i = false)

/-- The odd-prime case of Degni and Drisko's Conjecture 3.12.  At odd prime length, consecutive
retained words differ in exactly one bit, except for the step from `1^p` to `0^p`. -/
def OddPrimeDegniDrisko : Prop :=
  ∀ (p : ℕ), p.Prime → Odd p → ∀ r s : Rank p,
    ConsecutiveInReverseOrder r s →
    IsTerminalPair (grayWord r) (grayWord s) ∨ DifferInOneBit (grayWord r) (grayWord s)

/-- Their λ̄: flip the last bit. -/
def bar {d : ℕ} (w : Word d) : Word d :=
  fun i => if i.val + 1 = d then !w i else w i

/-- A prime Gray necklace: a representative whose word no nontrivial rotation fixes. -/
def IsPrime {n : ℕ} (r : Rank n) : Prop :=
  IsRepresentativeRank r ∧ ∀ k : Fin n, k.val ≠ 0 → rotate k (grayWord r) ≠ grayWord r

/-- `w ∈ ⟨λ, λ̄⟩`: `w` is a concatenation of blocks of length `d`, each equal to `λ` or `λ̄`,
the choice for block `b` being `c b`. -/
def InSemigroup {n d : ℕ} (w : Word n) (lam : Word d) : Prop :=
  ∃ hd : 0 < d, d ∣ n ∧ ∃ c : ℕ → Bool, ∀ i : Fin n,
    w i = (if c (i.val / d) then bar lam else lam) ⟨i.val % d, Nat.mod_lt _ hd⟩

/-- Height-1 primes (p. 20). The length-1 primes `1` and `0` have height 0 (p. 20: "The primes 1
and 0 have height 0"), hence `2 ≤ n`. -/
def IsHeight1 {n : ℕ} (r : Rank n) : Prop :=
  IsPrime r ∧ 2 ≤ n ∧ ∀ d : ℕ, 2 ≤ d → d < n → ∀ ρ : Rank d, IsPrime ρ →
    ¬ InSemigroup (grayWord r) (grayWord ρ)

/-- **Conjecture 7.6 at length `n`.** Consecutive height-1 primes, in Gray order, differ in
exactly one bit. -/
def Conjecture76 (n : ℕ) : Prop :=
  ∀ r s : Rank n, IsHeight1 r → IsHeight1 s → s < r →
    (∀ t : Rank n, s < t → t < r → ¬ IsHeight1 t) →
    DifferInOneBit (grayWord r) (grayWord s)

/-- `w = β^k`: the word `w` of length `n` is `k = n/d` copies of the word `β` of length `d`. -/
def IsPowerOf {n d : ℕ} (w : Word n) (β : Word d) (k : ℕ) : Prop :=
  ∃ hd : 0 < d, n = d * k ∧ ∀ i : Fin n, w i = β ⟨i.val % d, Nat.mod_lt _ hd⟩

/-- A word has odd weight. -/
def OddWeight {d : ℕ} (β : Word d) : Prop := Odd ((List.ofFn β).count true)

/-- **Conjecture 3.12 at length `n`** (p. 11): "Let α ∈ Vⁿ be a Gray necklace which is not a power
of an odd prime Gray necklace, and let β ∈ Vⁿ be the least Gray necklace greater than α in the
Gray order. Then ham(α, β) = 1."

We read "power" as a proper power `π^k` with `k ≥ 2`, where `π` is an odd-weight prime Gray
necklace of length `n/k`. At length 1, `IsPrime` holds for both words `0` and `1` (no nontrivial
rotations), matching Degni and Drisko's primes `0` and `1`; so `1^n` is excepted. The reading
`k ≥ 2` is the paper's own: p. 7 describes the exceptional steps as "α = β^k for some odd necklace
β and some k > 1", and p. 11 says "If the powers (greater than one) of odd primes are the only such
cases". Gray order ascending is rank descending. -/
def Conjecture312 (n : ℕ) : Prop :=
  ∀ r s : Rank n, IsRepresentativeRank r → IsRepresentativeRank s → s < r →
    (∀ t : Rank n, s < t → t < r → ¬ IsRepresentativeRank t) →
    (¬ ∃ (d k : ℕ) (π : Rank d), 2 ≤ k ∧ IsPrime π ∧ OddWeight (grayWord π) ∧
        IsPowerOf (grayWord r) (grayWord π) k) →
    DifferInOneBit (grayWord r) (grayWord s)

end GrayNecklaces
