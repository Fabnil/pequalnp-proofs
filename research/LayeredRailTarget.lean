import LayeredCutGraph
import LayeredRailGeometry
import LayeredRailWeights
import ParityReachInterval

namespace PEqualNP.ResolutionCover.SliceComparator

variable {m L p : ℕ}

/-- A live bank keeps one true rail per coordinate. At a transition
weight both adjacent banks are live and the graph edge is checked. -/
def layerRailLegal (G : LayeredCutGraph m L) (X : LayerRailWord m L p) : Prop :=
  (hammingWeight X = m → G.start (layerDecode 0 X) = true) ∧
  (hammingWeight X = railStateWeight m L → G.finish (layerDecode (Fin.last L) X) = true) ∧
  (∀ j : Fin (L+1), m ≤ hammingWeight X → hammingWeight X ≤ railStateWeight m L →
    railBankLive m j.val (hammingWeight X) → layerOneHot j X) ∧
  (∀ i : Fin L, hammingWeight X = railEdgeWeight m i.val →
    G.edge i (layerDecode i.castSucc X) (layerDecode i.succ X) = true)

/-- Flip the parity bit precisely where a state or transition check fails. -/
noncomputable def layerRailTarget (G : LayeredCutGraph m L) (X : LayerRailWord m L p) : Bool := by
  classical
  exact if layerRailLegal G X then decide (hammingWeight X%2=0)
    else !(decide (hammingWeight X%2=0))

theorem onParity_layerRailTarget_iff (G : LayeredCutGraph m L) (X : LayerRailWord m L p) :
    OnParity (layerRailTarget G) X ↔ layerRailLegal G X := by
  classical
  unfold OnParity layerRailTarget
  split
  · simp_all
  · cases decide (hammingWeight X%2=0) <;> simp_all

theorem layerRailWord_at_stateWeight (p : ℕ) (i : Fin (L+1)) (z : Fin m → Bool) :
    hammingWeight (layerRailWord p i z) = railStateWeight m i.val := by
  rw [railStateWeight_form]
  exact layerRailWord_weight p i z

theorem layerBridgeWord_at_edgeWeight (p : ℕ) (i : Fin L) (x y : Fin m → Bool) :
    hammingWeight (layerBridgeWord p i x y) = railEdgeWeight m i.val := by
  rw [railEdgeWeight_form]
  exact layerBridgeWord_weight p i x y

theorem railEdgeWeight_le_last (i : Fin L) : railEdgeWeight m i.val ≤ railStateWeight m L := by
  have mono : (2*m)*(i.val+1) ≤ (2*m)*L := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt i.isLt)
  unfold railEdgeWeight railStateWeight
  omega

theorem railStateWeight_lt_cube (positive : 0 < m) :
    railStateWeight m L < 2*m*(L+1)+p :=
  (railStateWeight_lt_next_bank positive).trans_le (Nat.le_add_right _ _)

theorem layerRailTarget_bottom (G : LayeredCutGraph m L) (positive : 0 < m) :
    layerRailTarget (p:=p) G (fun _ => false) = true := by
  have legal : layerRailLegal (p:=p) G (fun _ => false) := by
    have last : 0 < railStateWeight m L := by unfold railStateWeight; omega
    simp only [layerRailLegal,hammingWeight, Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
    refine ⟨by omega,by omega,fun _ low => by omega,fun i equal => ?_⟩
    have above : 0 < railEdgeWeight m i.val := by
      unfold railEdgeWeight
      exact Nat.mul_pos (by omega) (Nat.succ_pos _)
    omega
  simpa [OnParity,hammingWeight] using (onParity_layerRailTarget_iff G _).mpr legal

end PEqualNP.ResolutionCover.SliceComparator
