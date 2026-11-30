import CriticalPairPaths
import CriticalPairSeparator
import CriticalCutEquivalence

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb)

variable {m p r s g h k : ℕ} {V W : PairVerifier m}

def DisjointWitnesses (V W : PairVerifier m) : Prop :=
  ∀ z u v, V z u = true → W z v = false

theorem exists_critical_padding {m : ℕ} (positive : 0 < m) :
    ∃ p r : ℕ, 6*m+p+1 = 2*2^r ∧ 6*m+p < 12*m := by
  let r := (6*m).log2
  have above : 6*m < 2*2^r := by
    simpa only [r,pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n := 6*m))
  have below : 2^r ≤ 6*m := Nat.log2_self_le (by omega)
  refine ⟨2*2^r-(6*m+1),r,?_,?_⟩ <;> omega

/-- Existence at the critical negation budget is exactly disjointness. -/
theorem exists_pairParity_negation_iff (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r) :
    (∃ s, NegationComputes s r (pairParity p V W)) ↔ DisjointWitnesses V W := by
  obtain ⟨bottom,top⟩ := pairParity_endpoints p V W positive (by omega)
  rw [exists_negationComputes_iff_no_parity_path shape bottom top]
  constructor
  · intro noPath z u v accepted
    apply Bool.eq_false_of_not_eq_true
    intro both
    exact noPath ((pairParity_full_path_iff p V W positive).mpr ⟨z,u,v,accepted,both⟩)
  · intro disjoint path
    obtain ⟨z,u,v,left,right⟩ := (pairParity_full_path_iff p V W positive).mp path
    simp [disjoint z u v left] at right

theorem separates_of_pairParity_cut (positive : 0 < m) {c : (Fin (6*m+p) → Bool) → Bool}
    (cut : CriticalCut (pairParity p V W) c) : Separates V W (fun z => c (pivotWord p z)) :=
  ⟨fun z u accepts => cut.true_of_parity_prefix ((pairParity_prefix_iff p V W z positive).mpr ⟨u,accepts⟩),
    fun z v accepts => cut.false_of_parity_suffix ((pairParity_suffix_iff p V W z positive).mpr ⟨v,accepts⟩)⟩

theorem pairParity_cut_of_separator (positive : 0 < m) {d : (Fin m → Bool) → Bool}
    (separates : Separates V W d) : CriticalCut (pairParity p V W) (separatorCut p d) := by
  apply separatorCut_criticalCut p positive
    (fun X agree weight => ((onParity_pairParity_iff p V W X).mp agree).1 weight)
    (fun X agree weight => ((onParity_pairParity_iff p V W X).mp agree).2.2 weight)
    (fun _ => pairParity_oneHot p V W)
    separates

def extractedSeparatorBudget (m p r s : ℕ) : ℕ :=
  m+2+criticalCutCircuitBudget (6*m+p) (2*(s+r)+3)

/-- Every bounded-NOT implementation provides an ordinary small separator
for the two verifier languages. -/
theorem separator_of_pairParity_negationComputes (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r)
    (source : NegationComputes s r (pairParity p V W)) :
    ∃ d, Separates V W d ∧ Cb (Fin m) (extractedSeparatorBudget m p r s) d := by
  obtain ⟨bottom,top⟩ := pairParity_endpoints p V W positive (by omega)
  obtain ⟨c,cut,circuit⟩ := criticalCut_of_negationComputes shape bottom top source
  exact ⟨_,separates_of_pairParity_cut positive cut,cb_pivotWord_comp circuit⟩

def pairParityNegationBudget (m p r g h k : ℕ) : ℕ :=
  let n := 6*m+p
  let source := pairParityGateBudget m p g h
  let cut := k+2*hammingWeightThresholdBudget n+4
  saturatedNegationGateBudget n (2^r) source (criticalCutThresholdBudget n source cut)

/-- A circuit for any separator and ordinary verifier circuits suffice to
implement the whole parity function at the critical NOT budget. -/
theorem pairParity_negation_compiles_of_separator (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r)
    (left : VerifierCircuit g V) (right : VerifierCircuit h W)
    {d : (Fin m → Bool) → Bool} (separates : Separates V W d) (circuit : Cb (Fin m) k d) :
    NegationComputes (pairParityNegationBudget m p r g h k) r (pairParity p V W) := by
  have bottom := (pairParity_endpoints p V W positive (by omega)).1
  exact negation_compiles_of_criticalCut shape le_rfl bottom (pairParity_cut_of_separator positive separates)
    (cb_pairParity p left right) (cb_separatorCut p circuit)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
