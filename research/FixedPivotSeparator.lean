import CriticalPairTransfer

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb)

variable {m p r s : ℕ} {V W : PairVerifier m}

def fixedPivotSeparatorBudget (m r s : ℕ) : ℕ := m+2+2*(s+r)+3

/-- All pivot words use a single rank test in the critical cut. -/
theorem criticalCutOfRank_pivot_eq_threshold (p : ℕ) (V W : PairVerifier m)
    (R : (Fin (6*m+p) → Bool) → ℕ) (z : Fin m → Bool) (positive : 0 < m) :
    criticalCutOfRank (pairParity p V W) R (pivotWord p z) =
      rankThreshold R ((3*m+1)/2-1) (pivotWord p z) := by
  have parity : pairParity p V W (pivotWord p z) = decide ((3*m)%2=0) := by
    simpa only [OnParity, pivotWord_weight] using pairParity_pivot p V W z positive
  apply Bool.eq_iff_iff.mpr
  simp only [criticalCutOfRank, rankThreshold, pivotWord_weight, parity, decide_eq_true_eq]
  by_cases even : (3*m)%2=0 <;> simp [even, Bool.toNat] <;> omega

/-- Restricting to the pivot layer avoids building a cut circuit on the whole cube. -/
theorem fixedPivotSeparator_of_pairParity_negationComputes (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) (source : NegationComputes s r (pairParity p V W)) :
    ∃ d, Separates V W d ∧ Cb (Fin m) (fixedPivotSeparatorBudget m r s) d := by
  obtain ⟨R, mono, rises, room, tests, _⟩ := monotone_rank_guards_of_negationComputes source
  obtain ⟨bottom, top⟩ := pairParity_endpoints p V W positive (by omega)
  have cut := criticalCutOfRank_valid (pairParity p V W) R bottom top shape mono rises room
  let index := (3*m+1)/2-1
  let d (z : Fin m → Bool) := rankThreshold R index (pivotWord p z)
  have valid := separates_of_pairParity_cut positive cut
  have atPivot (z : Fin m → Bool) :
      d z = criticalCutOfRank (pairParity p V W) R (pivotWord p z) :=
    (criticalCutOfRank_pivot_eq_threshold p V W R z positive).symm
  refine ⟨d, ⟨fun z u accepts => (atPivot z).trans (valid.1 z u accepts),
    fun z v accepts => (atPivot z).trans (valid.2 z v accepts)⟩, ?_⟩
  have compiled := cb_pivotWord_comp ((tests index).toCb)
  exact compiled.mono (by unfold fixedPivotSeparatorBudget; omega)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
