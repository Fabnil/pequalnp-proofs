import LayeredCutGraph
import ParityLayerCut

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {n a : ℕ} {f d : LayeredWord n → Bool}

/-- Put the parity-cube edge relation on its Hamming-weight layers. -/
noncomputable def parityLayerGraph (f : LayeredWord n → Bool) : LayeredCutGraph n n := by
  classical
  exact {
    start := fun X => decide (X = fun _ => false)
    finish := fun X => decide (X = fun _ => true)
    edge := fun i X Y => decide (hammingWeight X = i.val ∧ ParityStep f X Y)
  }

theorem parityLayerGraphCut_of_criticalCut (valid : CriticalCut f d) :
    LayeredGraphCut (parityLayerGraph f) (fun _ X => d X) := by
  classical
  constructor
  · intro X starts
    have equal : X = (fun _ => false) := by simpa [parityLayerGraph] using starts
    simpa only [equal] using valid.bottom
  · intro X finish
    have equal : X = (fun _ => true) := by simpa [parityLayerGraph] using finish
    simpa only [equal] using valid.top
  · intro i X Y checked
    have edge : ParityStep f X Y := by simpa [parityLayerGraph] using (of_decide_eq_true checked).2
    exact valid.step edge.1 edge.2.1 edge.2.2.1 edge.2.2.2

theorem criticalCut_of_parityLayerGraphCut {c : Fin (n+1) → LayeredWord n → Bool}
    (valid : LayeredGraphCut (parityLayerGraph f) c) : CriticalCut f (parityLayerCut c) := by
  classical
  apply parityLayerCut_valid c
  · exact valid.accepts _ (by simp [parityLayerGraph])
  · exact valid.rejects _ (by simp [parityLayerGraph])
  · intro X Y edge
    have below : hammingWeight X < n := by
      have room := (cubeLayer Y).isLt
      change hammingWeight Y < n+1 at room
      have rises := edge.2.1
      omega
    let i : Fin n := ⟨hammingWeight X,below⟩
    have left : i.castSucc = cubeLayer X := Fin.ext rfl
    have right : i.succ = cubeLayer Y := Fin.ext edge.2.1.symm
    have legal : (parityLayerGraph f).edge i X Y = true := by simp [parityLayerGraph,i,edge]
    simpa only [left,right] using valid.step i legal

theorem parityLayerGraph_no_path_iff (f : LayeredWord n → Bool) :
    ¬ (parityLayerGraph f).HasFullPath ↔
      ¬ ParityReach f (fun _ => false) (fun _ => true) := by
  rw [← layeredGraphCut_exists_iff, ← exists_criticalCut_iff_no_parity_path]
  constructor
  · rintro ⟨_,valid⟩
    exact ⟨_,criticalCut_of_parityLayerGraphCut valid⟩
  · rintro ⟨_,valid⟩
    exact ⟨_,parityLayerGraphCut_of_criticalCut valid⟩

/-- The inverse reduction uses the existing layer multiplexer. -/
theorem cb_criticalCut_of_parityLayerGraphCut {c : Fin (n+1) → LayeredWord n → Bool}
    (valid : LayeredGraphCut (parityLayerGraph f) c) (fits : ∀ i, Cb (Fin n) a (c i)) :
    CriticalCut f (parityLayerCut c) ∧ Cb (Fin n) (parityLayerCutBudget n a) (parityLayerCut c) :=
  ⟨criticalCut_of_parityLayerGraphCut valid,cb_parityLayerCut c fits⟩

end PEqualNP.ResolutionCover.SliceComparator
