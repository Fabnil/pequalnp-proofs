import BalancedSliceArithmetic
import FixedCoverExtension
import PaddedConnectedBoard

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PerfectCover (Triple)
open ConnectedGap

/-- The number of isolated mandatory triples is chosen before the components
are connected. The enlarged board has enough extra rows for exact balance. -/
theorem exists_balanced_connected_extension (B : Finset Triple) {h : ℕ} (positive : 0<B.card)
    (spare : HasSpareComponents B) (degree : ∀ i j, (degreeFiber B i j).card≤3) (long : NoShort h B) :
    ∃ D : Finset Triple, Nonempty (FixedCoverExtension B D) ∧
      2*B.card≤D.card ∧ D.card≤3*B.card+4 ∧ Even D.card ∧
      BoardConnected D ∧ NoShort h D ∧ (∀ i j, (degreeFiber D i j).card≤3) := by
  obtain ⟨c,port,count,occurs,_,slack,separated,covers⟩ := component_ports_exists B spare
  obtain ⟨m,upper,even,lower,_⟩ := exists_half_padding B.card c positive count
  let ports := paddedPorts B m port
  obtain ⟨occurs',distinct',slack',separated',covers'⟩ :=
    padded_ports_properties B m port occurs slack separated covers
  let A := padBoard B m
  let D := extendBoard A ports
  have size : D.card = B.card+2*c+1+3*m := paddedConnected_card (c:=c) B m ports occurs'
  let extra := FixedCoverExtension.isolated (old_subset_padBoard B m) (padBoard_added_isolated B m)
  let extend := FixedCoverExtension.bridge A ports occurs'
  have geometry := paddedConnected_geometry (c:=c) B m ports occurs' distinct' slack' separated' covers' degree long
  exact ⟨D,⟨extra.trans extend⟩,size.symm ▸ lower,size.symm ▸ upper,size.symm ▸ even,geometry⟩

end PEqualNP.ResolutionCover.BalancedSlice
