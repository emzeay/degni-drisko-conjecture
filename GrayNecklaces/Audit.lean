import GrayNecklaces

/-!
Axiom audit for the main theorems. Run with `lake env lean --trust=0 GrayNecklaces/Audit.lean` after
`lake build`.
-/

-- Degni and Drisko's Conjecture 3.12, at every length.
#check @GrayNecklaces.conjecture312
#print axioms GrayNecklaces.conjecture312

-- Their Conjecture 7.6 on height-1 primes, at every length `n ≥ 3`.
#check @GrayNecklaces.conjecture76
#print axioms GrayNecklaces.conjecture76

-- Conjecture 3.12 at odd prime lengths, in the form used by the corollaries.
#check @GrayNecklaces.oddPrimeDegniDrisko
#print axioms GrayNecklaces.oddPrimeDegniDrisko

-- Problem P17 at odd prime lengths: a Gray code for necklaces.
#check @GrayNecklaces.NecklaceGrayCode.necklaceGrayCode
#print axioms GrayNecklaces.NecklaceGrayCode.necklaceGrayCode

-- Problem P13 at odd prime lengths: the hypothesis of Dzoba's Theorem A.
#check @GrayNecklaces.SingleTrack.ddProperty
#print axioms GrayNecklaces.SingleTrack.ddProperty
