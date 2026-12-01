import ParityCutProbeExtension
import NeutralMiddleProbe

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

variable {m : ℕ}

/-- One neutral probe per data bit, using distinct data words. -/
def dataBitProbe (p : ℕ) (i : Fin m) : CutWord (6*m+p) :=
  neutralProbe p (fun j => decide (j = i))

theorem dataBitProbe_injective (p : ℕ) : Function.Injective (dataBitProbe (m:=m) p) := by
  intro i j same
  have data := neutralProbe_injective p same
  by_contra different
  have bit := congrFun data i
  simp [different] at bit

def readMiddleData (p : ℕ) (c : CutWord (6*m+p) → Bool) : Fin m → Bool :=
  fun i => c (dataBitProbe p i)

private theorem pairParity_false_right_no_path (p : ℕ) (V : PairVerifier m) (positive : 0 < m) :
    ¬ ParityReach (pairParity p V (fun _ _ => false)) (fun _ => false) (fun _ => true) := by
  intro full
  obtain ⟨_,_,_,_,accepts⟩ :=
    (pairParity_full_path_iff p V (fun _ _ => false) positive).mp full
  contradiction

/-- A witnessless pivot may be marked false together with arbitrary
prescribed values for the neutral middle probes. -/
theorem witnessless_pivot_has_middle_cut (p : ℕ) (V : PairVerifier m) (positive : 0 < m)
    (z : Fin m → Bool) (witnessless : ¬ ∃ u, V z u = true) :
    ∃ c, CriticalCut (pairParity p V (fun _ _ => false)) c ∧
      readMiddleData p c = z ∧ c (pivotWord p z) = false := by
  let f := pairParity p V (fun _ _ => false)
  let P : Set (CutWord (6*m+p)) := {X | ∃ i, z i = true ∧ X = dataBitProbe p i}
  let Q : Set (CutWord (6*m+p)) := {X | ∃ i, z i = false ∧ X = dataBitProbe p i} ∪
    {pivotWord p z}
  have noBottom (Y : CutWord (6*m+p)) (marked : Y ∈ Q) :
      ¬ ParityReach f (fun _ => false) Y := by
    rcases marked with ⟨i,_,rfl⟩ | pivot
    · exact neutralProbe_no_prefix p positive V (fun _ _ => false) _
    · rw [Set.mem_singleton_iff.mp pivot]
      exact fun path => witnessless ((pairParity_prefix_iff p V (fun _ _ => false) z positive).mp path)
  have noTop (X : CutWord (6*m+p)) (marked : X ∈ P) :
      ¬ ParityReach f X (fun _ => true) := by
    obtain ⟨i,_,rfl⟩ := marked
    exact neutralProbe_no_suffix p positive V _
  have layer (X : CutWord (6*m+p)) (first : X ∈ P)
      (Y : CutWord (6*m+p)) (second : Y ∈ Q) : hammingWeight X = hammingWeight Y := by
    obtain ⟨i,_,rfl⟩ := first
    rcases second with ⟨j,_,rfl⟩ | pivot
    · simp [dataBitProbe,neutralProbe_weight]
    · rw [Set.mem_singleton_iff.mp pivot]
      simp [dataBitProbe,neutralProbe_weight,pivotWord_weight]
  have distinct (X : CutWord (6*m+p)) (first : X ∈ P) : X ∉ Q := by
    obtain ⟨i,one,rfl⟩ := first
    rintro (⟨j,zero,same⟩ | pivot)
    · have equal := dataBitProbe_injective p same
      subst j
      exact Bool.noConfusion (one.symm.trans zero)
    · exact neutralProbe_ne_pivotWord p positive _ z (Set.mem_singleton_iff.mp pivot)
  obtain ⟨c,valid,accepts,rejects⟩ :=
    criticalCut_extends_layer_marks (pairParity_false_right_no_path p V positive) noTop noBottom layer distinct
  refine ⟨c,valid,?_,rejects _ (Or.inr rfl)⟩
  funext i
  unfold readMiddleData
  cases bit : z i
  · exact rejects _ (Or.inl ⟨i,bit,rfl⟩)
  · exact accepts _ ⟨i,bit,rfl⟩

/-- The first round reads a word from neutral middle probes. The second
round reads its pivot. All cuts return true exactly under the quantified
witness condition. Both rounds query the same weight layer. -/
theorem all_middle_readouts_true_iff (p : ℕ) (V : PairVerifier m) (positive : 0 < m) :
    (∀ c, CriticalCut (pairParity p V (fun _ _ => false)) c →
      c (pivotWord p (readMiddleData p c)) = true) ↔ ∀ z, ∃ u, V z u = true := by
  constructor
  · intro forced z
    by_contra missing
    obtain ⟨c,valid,same,no⟩ := witnessless_pivot_has_middle_cut p V positive z missing
    have yes := forced c valid
    rw [same,no] at yes
    contradiction
  · intro witnesses c valid
    exact valid.true_of_parity_prefix
      ((pairParity_prefix_iff p V (fun _ _ => false) (readMiddleData p c) positive).mpr (witnesses _))

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
