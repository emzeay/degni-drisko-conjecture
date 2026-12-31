# The Degni–Drisko conjecture

A proof of **Degni and Drisko's conjecture** on binary necklaces in reflected Gray code order, at every length, formalized in Lean 4.

This is a preliminary manuscript, an early draft shared for feedback. The exposition may change as the argument is revised and simplified. Lean's kernel has checked the formal proof with no hypotheses. External independent mathematical review has *not* been completed.

The draft in [proof-ai-generated.pdf](proof-ai-generated.pdf) states the theorem and gives the mathematical proof. The verification commands and a guide to the Lean modules are below.

**AI disclosure.** The manuscript was generated with substantial AI assistance. AI tools also assisted with mathematical exploration, checking arguments, and developing the Lean formalization. Citations and attribution to prior work may be incomplete. Corrections and additional references are welcome.

**Earlier release.** This supersedes [degni-drisko-odd-primes](https://github.com/emzeay/degni-drisko-odd-primes), an earlier proof of the odd-prime case that assumed two results of Tiozzo. Nothing here depends on it.

## Statement

Let $n\ge1$. From every necklace (rotation class) of binary words of length $n$, retain the word that comes first in reversed binary reflected Gray order, which Degni and Drisko call the Gray order. If a retained word is not a power $\beta^k$, $k\ge2$, of an odd prime necklace $\beta$ and is not the last word, then it differs in exactly one bit from the next retained word in that order.

This is Conjecture 3.12 of [Degni and Drisko (2007)](https://doi.org/10.37236/926). In their terms a necklace is odd when it has an odd number of ones, and prime when it is aperiodic. We read "power" as a proper power ($k\ge2$), as on their pages 7 and 11. They checked the conjecture by computer for every $n\le 37$. Along the way the proof gives their Conjecture 7.6, that consecutive height-1 primes differ in one bit.

The main declarations are `GrayNecklaces.conjecture312` in [GrayNecklaces/Main.lean](GrayNecklaces/Main.lean) and `GrayNecklaces.conjecture76` in [GrayNecklaces/Blocks/Height.lean](GrayNecklaces/Blocks/Height.lean). Their conclusions `Conjecture312` and `Conjecture76` are defined in [GrayNecklaces/Statement.lean](GrayNecklaces/Statement.lean).

## Consequences

At an odd prime length $p$ the only excepted power is $1^p$, so consecutive necklaces differ in one bit except for the final step $1^p\to0^p$ (`GrayNecklaces.oddPrimeDegniDrisko`). This answers two open problems from [Mütze's survey of combinatorial Gray codes](https://arxiv.org/abs/2202.01280) at odd prime lengths. Lean proves the Gray code for P17 and the hypothesis of Dzoba's theorem for P13, with no hypotheses, in [GrayNecklaces/Corollaries/](GrayNecklaces/Corollaries/).

- **Gray codes for necklaces (Problem P17).** Savage asked whether the necklaces of every odd length admit a 1-Gray code, a listing of all necklaces, each once, in which consecutive necklaces have representatives differing in one bit. Degni and Drisko observed that their conjecture at a prime length gives one, by moving $0^n$ to the front of their list. The result is a Gray path from $0^n$ to $1^n$. `GrayNecklaces.NecklaceGrayCode.necklaceGrayCode` proves this at every odd prime length. At composite odd lengths the conjecture does not give such a code, because the steps after powers of odd primes are not one-bit steps, so the problem remains open there.
- **Optimal single-track Gray codes (Problem P13).** A single-track Gray code of length $n$ and period $P$ is a cyclic Gray code of $P$ distinct $n$-bit words in which every column is a cyclic shift of the first. At prime length the longest possible period is $2^n-2$, and whether it is attained at every prime $n\ge3$ is Problem P13. [Dzoba's Theorem A](https://arxiv.org/abs/2610.24758) derives such a code for every prime $n\ge7$ from the Degni–Drisko property in a least-rank form, and gives explicit codes for $n=3,5$. `GrayNecklaces.SingleTrack.ddProperty` proves that form at every odd prime. With his theorem, this gives an optimal single-track Gray code at every odd prime length.

Dzoba formalized Theorem A in Lean, in the ancillary files of version 1 of his preprint, with the hypothesis `STGC.DDProperty n`. [SingleTrack.lean](GrayNecklaces/Corollaries/SingleTrack.lean) states that property with its own definitions, written to match his:

| This repository | Dzoba's Lean files | Meaning | Definition |
|---|---|---|---|
| `CWord n` | `Word n` | words `ZMod n → Bool`, position 0 most significant | identical |
| `rot k w` | `rot k w` | rotation, `(rot k w) i = w (i + k)` | identical |
| `IsConst w` | `IsConst w` | all bits equal | identical |
| `prefixParity w i` | `prefPar w i` | parity of the bits at positions `0, …, i` | equivalent, written differently |
| `rank w` | `rank w` | position in the binary reflected Gray code, from the prefix parities | equivalent, written differently |
| `IsFirstOcc w` | `IsFirstOcc w` | nonconstant, and of least rank among its rotations | identical |
| `NecklaceAdj u v` | `NecklaceAdj u v` | some rotation of `v` is at Hamming distance one from `u` | identical |
| `DDProperty n` | `DDProperty n` | consecutive first occurrences in rank order are adjacent | identical |

Our `prefixParity w i` is `w 0 xor … xor w i`, where his takes the parity of the number of ones among positions `0, …, i`. Our `rank` builds the binary number from these parities by the recursion `r ↦ 2r + digit`, where his sums `2^(n-1-i)` over the positions with odd parity. We have checked in Lean, against a local copy of his development, that our `DDProperty n` is equivalent to his `STGC.DDProperty n`. That check imports his code, so it is kept out of this repository.

## Verification

Install [Lean and its toolchain manager, elan](https://lean-lang.org/install/). From the repository root, run:

```sh
lake exe cache get
lake build
lake env lean --trust=0 GrayNecklaces/Audit.lean
```

The project pins Lean **4.36.0** and mathlib through `lean-toolchain` and `lake-manifest.json`. The build takes a few minutes on top of mathlib, with no warnings from mathlib's style linters (all but its copyright-header check are switched on). The audit prints the signatures of the five main declarations and reports the following standard Lean axioms for each:

```text
[propext, Classical.choice, Quot.sound]
```

The signatures it prints are:

```text
GrayNecklaces.conjecture312 : ∀ (n : ℕ), GrayNecklaces.Conjecture312 n
@GrayNecklaces.conjecture76 : ∀ {n : ℕ}, 3 ≤ n → GrayNecklaces.Conjecture76 n
GrayNecklaces.oddPrimeDegniDrisko : GrayNecklaces.OddPrimeDegniDrisko
@GrayNecklaces.NecklaceGrayCode.necklaceGrayCode : ∀ {p : ℕ},
  Nat.Prime p → Odd p → ∃ m f, GrayNecklaces.NecklaceGrayCode.IsNecklaceGrayCode p m f ∧ f 0 = fun x => false
GrayNecklaces.SingleTrack.ddProperty : ∀ (p : ℕ) [inst : NeZero p],
  Nat.Prime p → Odd p → GrayNecklaces.SingleTrack.DDProperty p
```

None of them takes a hypothesis. To trust the result, a reader checks the conclusions in [GrayNecklaces/Statement.lean](GrayNecklaces/Statement.lean) (about 140 lines). It defines Gray words, rotation and representatives, states Degni and Drisko's definitions of primes, height and the semigroup $\langle\lambda,\bar\lambda\rangle$ with page references to their paper, and states both conjectures and the odd-prime statement `OddPrimeDegniDrisko`. For the corollaries, the reader also checks `IsNecklaceGrayCode` in [NecklaceGrayCode.lean](GrayNecklaces/Corollaries/NecklaceGrayCode.lean) and the definitions in the table above. The reader then checks the signatures and the axiom report. The rest is checked by Lean's kernel.

## Reading the proof

Start with [proof-ai-generated.pdf](proof-ai-generated.pdf). Rotating a word acts on its rank by signed doubling, so a representative corresponds to a signed leader modulo $2^n\mp1$. Dyadic windows delete the non-leaders, and a cylinder lemma translates between windows and words. Two short lemmas about words give the facts about maximal windows. The survivors of the window sieve are the height-1 necklaces, and consecutive survivors reflect across their dyadic split, which a covering lemma for a capped tent map proves. Every other necklace lies in the block of a maximal window, which is the image of a shorter list under Degni and Drisko's substitution $f_\lambda$. A boundary lemma handles the steps into and out of each block, and the main theorem follows by induction on $n$.

The folders of [GrayNecklaces/](GrayNecklaces/) follow the sections of the manuscript, and each file's documentation gives the numbers of the lemmas it proves. They are listed below in the order Lean builds them, which differs slightly from the order of the sections.

1. [Statement.lean](GrayNecklaces/Statement.lean): the definitions and the conclusions.
2. [Words/](GrayNecklaces/Words/) (Section 2): [signed doubling and the tent map](GrayNecklaces/Words/SignedDoubling.lean), [rotation in ranks](GrayNecklaces/Words/Ranks.lean), [representatives and leaders](GrayNecklaces/Words/Representatives.lean) (Lemma 2.1), [Gray order](GrayNecklaces/Words/Order.lean) (Lemma 2.2), [the bar lemma](GrayNecklaces/Words/Bar.lean) (Lemma 2.3) and [the substitution](GrayNecklaces/Words/Substitution.lean) (Lemma 2.4).
3. [Windows/](GrayNecklaces/Windows/) (Sections 3 and 4): windows, deletion and maximal windows, [the cylinder lemma](GrayNecklaces/Windows/Cylinder.lean) (Lemma 3.1), [good windows](GrayNecklaces/Windows/Good.lean), [renormalization and deletion](GrayNecklaces/Windows/Renormalization.lean) (Lemmas 3.2 and 3.3), [good superwindows](GrayNecklaces/Windows/Superwindow.lean) (Lemma 4.1), [no crossing](GrayNecklaces/Windows/NoCrossing.lean) (Lemmas 4.2 and 4.3) and [the window facts](GrayNecklaces/Windows/Facts.lean) (Theorem 4.4).
4. [Tent/](GrayNecklaces/Tent/) (Section 7): the capped tent map and [the covering lemma](GrayNecklaces/Tent/Covering.lean) (Lemma 7.1).
5. [Reflection/](GrayNecklaces/Reflection/) (Sections 5–8): survivors, the deleted run and its central window, reflection when all finer scales are small, the mask, the first large window, and [the reflection theorem](GrayNecklaces/Reflection/Theorem.lean) (Theorem 6.1).
6. [Blocks/](GrayNecklaces/Blocks/) (Sections 9 and 12): [height-1 adjacency](GrayNecklaces/Blocks/Adjacency.lean) (Theorem 9.1), [blocks and periodic necklaces](GrayNecklaces/Blocks/Blocks.lean) (Theorem 9.2(iii), the main step of 9.2(ii), Lemma 12.1), [the steps inside and at the edges of a block](GrayNecklaces/Blocks/Steps.lean) (Theorem 9.2(i)–(ii), Corollary 9.3) and [height-1 primes](GrayNecklaces/Blocks/Height.lean) (Theorems 12.2 and 12.3).
7. [Boundary/](GrayNecklaces/Boundary/) (Section 10): the boundary lemma (Theorem 10.1 and Lemmas 10.2–10.7) in [Out.lean](GrayNecklaces/Boundary/Out.lean) for the step out of a block and [In.lean](GrayNecklaces/Boundary/In.lean) for the step into one, and [the period-2 window](GrayNecklaces/Boundary/PeriodTwo.lean) (Theorem 10.8).
8. [Main.lean](GrayNecklaces/Main.lean) (Section 11): the induction that proves Conjecture 3.12.
9. [OddPrime.lean](GrayNecklaces/OddPrime.lean) and [Corollaries/](GrayNecklaces/Corollaries/) (Section 12): odd prime lengths and Problems P17 and P13.

## Related work

Tuvi Etzion independently constructed optimal single-track Gray codes at every odd prime length using self-dual sequences. His [preliminary manuscript](https://github.com/etziontuvi/Optimal-single-track-Gray-codes) also announces a proof of the prime-length case of the Degni–Drisko conjecture, to appear in the full version.

## Attribution and license

Maung Aung (ORCID: [0009-0004-8832-8728](https://orcid.org/0009-0004-8832-8728))

Source and documentation are licensed under the [Apache License, Version 2.0](LICENSE).
