import CriticalPairTransfer

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

/-- A polynomial in the input length and the sizes of the two verifiers and separator. -/
def pairParityPolynomialBound {R : Type*} [Semiring R] (n g h k : R) : R :=
  (n+1)^3 * (2*(n+2)^3 + 1044*n^2 + 3016*n + 2206 + 20*g + 20*h + 12*k) + 6*(n+1)

theorem pairParityNegationBudget_le_polynomial {m p r g h k : ℕ}
    (shape : 6*m+p+1 = 2*2^r) :
    pairParityNegationBudget m p r g h k ≤ pairParityPolynomialBound (6*m+p) g h k := by
  let n := 6*m+p
  let H := hammingWeightThresholdBudget n
  let source (a : ℕ) := g+h+25*a+6*H+4*n+25
  let cut := k+2*H+4
  let aux (a : ℕ) := criticalCutThresholdBudget n (source a) cut
  have sourceEq : pairParityGateBudget m p g h = source m := by
    unfold pairParityGateBudget twoCheckpointGateBudget source H n
    ring
  have count : 2^r ≤ n+1 := by dsimp [n]; omega
  have previous : 2^r-1 ≤ n+1 := (Nat.sub_le _ _).trans count
  have size : m ≤ n := by dsimp [n]; omega
  change saturatedNegationGateBudget n (2^r) (pairParityGateBudget m p g h)
    (criticalCutThresholdBudget n (pairParityGateBudget m p g h) cut) ≤
      pairParityPolynomialBound n g h k
  rw [sourceEq]
  calc
    _ ≤ (n+1)*bandGateBudget n 2 (nearFischerSaturatedThresholdBudget n (source n) (aux n))+
        (n+1)*bandGateBudget n 2 (nearFischerSaturatedGuardBudget n (source n) (aux n))+
        4*(n+1)+2*(n+1) := by
      dsimp only [saturatedNegationGateBudget, bandGateBudget, nearFischerSaturatedThresholdBudget,
        nearFischerSaturatedGuardBudget, nearFischerThresholdBudget, aux, criticalCutThresholdBudget, source]
      gcongr
    _ = _ := by
      dsimp only [pairParityPolynomialBound, bandGateBudget, nearFischerSaturatedThresholdBudget,
        nearFischerSaturatedGuardBudget, nearFischerThresholdBudget, aux, criticalCutThresholdBudget,
        source, cut, H, hammingWeightThresholdBudget]
      ring

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
