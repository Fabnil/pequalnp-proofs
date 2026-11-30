import PaddedConnectedBoard
import FixedCoverExtension

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PerfectCover (Triple incident)

private noncomputable def freshLabels (B : Finset Triple) (m : ℕ) : Finset ℕ :=
  (Finset.range m).image (fun i => fresh B + i)

private theorem mem_freshLabels (B : Finset Triple) (m j : ℕ) :
    j ∈ freshLabels B m ↔ ∃ k : Fin m, j = fresh B+k.val := by
  classical
  simp only [freshLabels, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k,valid,eq⟩
    exact ⟨⟨k,valid⟩,eq.symm⟩
  · rintro ⟨k,eq⟩
    exact ⟨k.val,k.isLt,eq.symm⟩

private theorem shore_card_of_fresh (B D : Finset Triple) (m : ℕ)
    (labels : ∀ i j, incident D (i,j) ↔ incident B (i,j) ∨
        ∃ k : Fin m, j = fresh B+k.val) (i : Fin 3) :
    (D.image (fun t => t i)).card = (B.image (fun t => t i)).card+m := by
  classical
  have equiv : D.image (fun t => t i) = B.image (fun t => t i) ∪ freshLabels B m := by
    ext j
    rw [Finset.mem_union, mem_freshLabels]
    simpa only [Finset.mem_image, incident] using labels i j
  have disjoint : Disjoint (B.image (fun t => t i)) (freshLabels B m) := by
    apply Finset.disjoint_left.mpr
    intro j before freshMem
    obtain ⟨t,ht,hit⟩ := Finset.mem_image.mp before
    obtain ⟨k,added⟩ := (mem_freshLabels B m j).mp freshMem
    have small := old_lt_fresh ht i
    omega
  have count : (freshLabels B m).card = m := by
    unfold freshLabels
    rw [Finset.card_image_of_injective _ (fun _ _ eq => Nat.add_left_cancel eq)]
    simp
  rw [equiv, Finset.card_union_of_disjoint disjoint, count]

private theorem padBoard_shore_card (B : Finset Triple) (m : ℕ) (i : Fin 3) :
    ((padBoard B m).image (fun t => t i)).card = (B.image (fun t => t i)).card+m := by
  apply shore_card_of_fresh
  intro bank j
  constructor
  · rintro ⟨t,mem,same⟩
    rcases (mem_padBoard B m).mp mem with old | ⟨k,rfl⟩
    · exact .inl ⟨t,old,same⟩
    · exact .inr ⟨k,same.symm⟩
  · rintro (⟨t,mem,same⟩ | ⟨k,rfl⟩)
    · exact ⟨t,old_subset_padBoard B m mem,same⟩
    · exact ⟨forcedRow B k.val,paddingRow_mem B m k,rfl⟩

/-- Extra forced rows can make every perfect cover use exactly half of the
triples, while connecting the board and retaining its previous cover choices. -/
theorem exists_half_connected_extension (B : Finset Triple) {h q : ℕ}
    (surplus : 2*q+1 ≤ B.card) (qPos : 0<q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (spare : HasSpareComponents B) (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (long : NoShort h B) :
    ∃ (D : Finset Triple) (q' : ℕ) (_E : FixedCoverExtension B D),
      B.card ≤ D.card ∧ D.card ≤ 6*B.card+1 ∧ BoardConnected D ∧ NoShort h D ∧
      3 ≤ q' ∧ D.card = 2*q' ∧ (∀ i : Fin 3, (D.image (fun t => t i)).card = q') ∧
      (∀ i j, (degreeFiber D i j).card ≤ 3) := by
  let m := B.card-2*q-1
  obtain ⟨c,port,cCap,occurs,distinct,slack,separated,covers⟩ := exists_padded_ports B m spare
  let A := padBoard B m
  let D := extendBoard A port
  let q' := q+c+1+2*m
  have card : D.card = B.card+2*c+1+3*m := paddedConnected_card B m port occurs
  obtain ⟨x,inB⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  obtain ⟨j,_,_,_,_⟩ := covers x (old_subset_padBoard B m inB)
  have portsPositive : 0<c+m := Nat.zero_lt_of_lt j.isLt
  have mCap : m ≤ B.card := by dsimp [m]; omega
  have half : D.card = 2*q' := by rw [card]; dsimp [q',m]; omega
  have parts (i : Fin 3) : (D.image (fun t => t i)).card = q' := by
    have newly := shore_card_of_fresh A D (c+m+1) (incident_extend_labels A port occurs) i
    change (D.image (fun t => t i)).card = ((padBoard B m).image (fun t => t i)).card+(c+m+1) at newly
    rw [newly,padBoard_shore_card,banks]
    dsimp [q']
    omega
  obtain ⟨connected,girth,small⟩ := paddedConnected_geometry B m port occurs distinct slack separated covers degree long
  let enter := FixedCoverExtension.isolated (old_subset_padBoard B m) (padBoard_added_isolated B m)
  let connect := FixedCoverExtension.bridge A port occurs
  exact ⟨D,q',enter.trans connect,by omega,by omega,connected,girth,by dsimp [q']; omega,half,parts,small⟩

end PEqualNP.ResolutionCover.ConnectedGap
