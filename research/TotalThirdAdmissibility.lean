import PromisedThirdCompiler
import TotalPairParityObstruction

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

variable {m p t : ℕ} {V W : PairVerifier m}

/-- On the full cube at the critical arity, the calibrated uniform triple
exists exactly when the two verifier languages are disjoint. -/
theorem pairParity_total_third_feasible_iff (positive : 0 < m)
    (shape : 6*m+p+1 = 6*(2^t-1)) :
    (∃ s, PromisedThirdTriple (fun _ => True) (pairParity p V W) s t) ↔
      ¬ (∃ z u v, V z u = true ∧ W z v = true) := by
  classical
  have tPositive : 0 < t := by
    cases t with
    | zero => simp at shape
    | succ t => omega
  have scoreShape : 6*m+p+1 = 2*(3*(2^t-1)) := by omega
  have bottom : pairParity p V W (fun _ => false) = true := by
    simpa [OnParity,hammingWeight] using (pairParity_bottom p V W positive)
  rw [promisedThirdTriple_iff_drop_bound tPositive trivial bottom]
  constructor
  · intro bound common
    have obstruction := (pairParity_total_max_chain_iff positive scoreShape).mpr common
    exact lt_irrefl _ (bound _ obstruction)
  · intro disjoint q chain
    let d (z : Fin m → Bool) : Bool := decide (∃ u, V z u = true)
    have separates : Separates V W d := by
      constructor
      · intro z u yes
        exact decide_eq_true ⟨u,yes⟩
      · intro z v yes
        exact decide_eq_false (fun ⟨u,left⟩ => disjoint ⟨z,u,v,left,yes⟩)
    exact pairParity_total_drop_bound positive scoreShape separates q chain

theorem pairParity_total_third_feasible_iff_disjoint (positive : 0 < m)
    (shape : 6*m+p+1 = 6*(2^t-1)) :
    (∃ s, PromisedThirdTriple (fun _ => True) (pairParity p V W) s t) ↔
      DisjointWitnesses V W := by
  rw [pairParity_total_third_feasible_iff positive shape]
  constructor
  · intro disjoint z u v left
    exact Bool.eq_false_of_not_eq_true (fun right => disjoint ⟨z,u,v,left,right⟩)
  · rintro disjoint ⟨z,u,v,left,right⟩
    simp [disjoint z u v left] at right

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
