module

public import GrayNecklaces.Blocks.Steps

/-!
# The words of the boundary lemma

Paper Section 10. For a maximal window `(b, j)` with `j ∣ n`, `j < n`, block word `λ = grayWord(2^j
- 1 - b)` and `m = n / j`, let `ν` be the representative of length `j` immediately after `λ` in Gray
order. The boundary lemma (proved in `Boundary/Out.lean`, `Boundary/In.lean` and
`Boundary/PeriodTwo.lean`) says that the representative after `λ^m` is `λ^{m-1} ν`
(`prefixPowerThen`) and the one before `λ̄ λ^{m-1}` is `λ̄ λ^{m-2} ν` (`barPowerThen`); both steps
are one-bit steps when `λ → ν` is (`differInOneBit_prefixPower`, `differInOneBit_barPower`). For the
period-2 window `(1, 2)` the step into the block ends at `periodTwoEntry`
(`boundaryPeriodTwo`).
-/

@[expose] public section

namespace GrayNecklaces

/-- The word `λ^{m-1} ν` of length `n`, where `λ, ν` have length `j ∣ n`. -/
def prefixPowerThen {n j : ℕ} (hj : 0 < j) (lam nu : Word j) : Word n :=
  fun i => if i.val + j < n then lam ⟨i.val % j, Nat.mod_lt _ hj⟩
    else nu ⟨i.val % j, Nat.mod_lt _ hj⟩

/-- `λ^{m-1} ν` and `λ^m` differ in one bit when `ν` and `λ` do. -/
lemma differInOneBit_prefixPower {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (hjn : j ≤ n)
    (lam nu : Word j) (h : DifferInOneBit lam nu) (r s : Word n)
    (hr : ∀ i : Fin n, r i = lam ⟨i.val % j, Nat.mod_lt _ hj⟩)
    (hs : s = prefixPowerThen hj lam nu) : DifferInOneBit r s := by
  obtain ⟨p, hp, hpu⟩ := h
  obtain ⟨m, hm⟩ := id hjd
  have hpos : n - j + p.val < n := by have := p.isLt; omega
  have hmod : ∀ i : Fin n, n - j ≤ i.val → i.val % j = i.val - (n - j) := by
    intro i hi
    have hnj : n - j = j * (m - 1) := by
      rw [hm]; rcases m with _ | m
      · simp
      · simp [Nat.mul_succ]
    rw [show i.val = (i.val - (n - j)) + j * (m - 1) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  refine ⟨⟨n - j + p.val, hpos⟩, ?_, fun i hi => ?_⟩
  · rw [hr, hs]; unfold prefixPowerThen
    simp only [show ¬ (n - j + p.val + j < n) by omega, ite_false]
    have e : (⟨(n - j + p.val) % j, Nat.mod_lt _ hj⟩ : Fin j) = p := by
      ext; simp only; rw [hmod ⟨n - j + p.val, hpos⟩ (by simp)]; simp
    rw [e]; exact hp
  · rw [hr, hs]; unfold prefixPowerThen
    split_ifs with hlt
    · rfl
    · apply hpu
      intro he; apply hi
      ext; simp only
      have h1 : i.val % j = p.val := congrArg Fin.val he
      have := hmod i (by omega)
      omega

/-- The word `λ̄ λ^{m-2} ν` of length `n` (first block `λ̄`, last block `ν`, `λ` between). -/
def barPowerThen {n j : ℕ} (hj : 0 < j) (lam nu : Word j) : Word n :=
  fun i => if i.val < j then bar lam ⟨i.val % j, Nat.mod_lt _ hj⟩
    else if i.val + j < n then lam ⟨i.val % j, Nat.mod_lt _ hj⟩
    else nu ⟨i.val % j, Nat.mod_lt _ hj⟩

/-- `λ̄ λ^{m-2} ν` and `λ̄ λ^{m-1}` differ in one bit when `ν` and `λ` do (`m ≥ 2`). -/
lemma differInOneBit_barPower {n j : ℕ} (hj : 0 < j) (hjd : j ∣ n) (hjn : j < n)
    (lam nu : Word j) (h : DifferInOneBit lam nu) :
    DifferInOneBit (barPowerThen (n := n) hj lam nu) (barPowerThen (n := n) hj lam lam) := by
  obtain ⟨p, hp, hpu⟩ := h
  obtain ⟨m, hm⟩ := id hjd
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · rw [mul_zero] at hm; omega
    · simp at hm; omega
    · omega
  have hpos : n - j + p.val < n := by have := p.isLt; omega
  have hmod : ∀ i : Fin n, n - j ≤ i.val → i.val % j = i.val - (n - j) := by
    intro i hi
    have hnj : n - j = j * (m - 1) := by
      rw [hm]; rcases m with _ | m
      · simp
      · simp [Nat.mul_succ]
    rw [show i.val = (i.val - (n - j)) + j * (m - 1) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  have hbig : j ≤ n - j := by
    have : j * 2 ≤ j * m := Nat.mul_le_mul_left j hm2
    omega
  refine ⟨⟨n - j + p.val, hpos⟩, ?_, fun i hi => ?_⟩
  · unfold barPowerThen
    simp only [show ¬ (n - j + p.val < j) by omega, show ¬ (n - j + p.val + j < n) by omega,
      ite_false]
    have e : (⟨(n - j + p.val) % j, Nat.mod_lt _ hj⟩ : Fin j) = p := by
      ext; simp only; rw [hmod ⟨n - j + p.val, hpos⟩ (by simp)]; simp
    rw [e]; exact fun h' => hp h'.symm
  · unfold barPowerThen
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact (hpu _ (by
        intro he; apply hi
        ext; simp only
        have h3 : i.val % j = p.val := congrArg Fin.val he
        have := hmod i (by omega)
        omega)).symm

/-- The word `10 1^a 0 1^c` of length `a + c + 3`. -/
def periodTwoEntry {n : ℕ} (a : ℕ) : Word n :=
  fun i => !(i.val = 1 || i.val = a + 2)

end GrayNecklaces
