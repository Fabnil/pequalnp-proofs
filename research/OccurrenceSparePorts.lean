import BoardConnectivity

namespace PEqualNP.ResolutionCover.ConnectedGap

open PerfectCover (Triple occurrenceBoard trimBoard trim_subset)
open HighGirth (coverBoard coverDemand)
open PEqualNP.SparseTriples (Formula)
open PEqualNP.SparseDegree (width count E)
open PEqualNP.Outside.L_meta_61145
  (Switch SlotIn IsPort Gadget LocalTriple CoverTag encodeEmb boardOf concreteCover
   piece piece_off piece_bound diagonal part partCount part_subset mem_part tagCount map_tagCount)

variable {v m h s : ℕ} {len : Fin m → ℕ}

private theorem private_label_degree (hs : 0<s) (K : Switch h s) (F : Formula v m len)
    (i : Fin 3) (j : ℕ) (low : width v len+count ∅ F≤j)
    (high : j<width v len+3*s*count ∅ F) :
    (degreeFiber (coverBoard hs K F) i j).card≤2 := by
  classical
  let emb := encodeEmb (E := E ∅ F) hs K
  have fiber : degreeFiber (coverBoard hs K F) i j =
      @Finset.filter Triple (fun t => t i=j) (fun _ => Classical.propDecidable _)
        (Finset.univ.map emb) := by
    ext t
    simp only [degreeFiber, coverBoard, boardOf, Finset.mem_filter, emb]
  obtain ⟨g,b,w,inRange,interior,rule⟩ := (concreteCover (E := E ∅ F) hs K).private_every i j low high
  have allRows : part K (Finset.univ : Finset (CoverTag (E ∅ F) K)) g = K.board := by
    apply Finset.Subset.antisymm (part_subset K _ g)
    intro t ht
    exact (mem_part K _ g ⟨t,ht⟩).mpr (Finset.mem_univ _)
  rw [fiber, map_tagCount, rule, partCount, allRows]
  exact le_of_eq (by simpa only [ite_eq_right interior] using K.degrees b w inRange)

private theorem piece_port (hs : 0<s) (K : Switch h s) (F : Formula v m len)
    (g : Gadget (E ∅ F)) (t : LocalTriple K) (i : Fin 3) (off : i≠g.1) :
    (degreeFiber (occurrenceBoard hs K F) i (piece hs K g t i)).card≤2 := by
  have subset : degreeFiber (occurrenceBoard hs K F) i (piece hs K g t i) ⊆
      degreeFiber (coverBoard hs K F) i (piece hs K g t i) := by
    apply Finset.filter_subset_filter
    exact trim_subset _ _
  exact (Finset.card_le_card subset).trans
    (private_label_degree hs K F i _ (piece_off hs K g t off) (piece_bound hs K g t i))

private theorem occurrence_row_kind (hs : 0<s) (K : Switch h s) (F : Formula v m len)
    {x : Triple} (mem : x∈occurrenceBoard hs K F) :
    (∃ (g : Gadget (E ∅ F)) (t : LocalTriple K), x=piece hs K g t) ∨
      ∃ r : Fin (count ∅ F), x=diagonal (width v len) r := by
  change x∈trimBoard (coverBoard hs K F) (coverDemand s F) at mem
  have kept : x∈Finset.univ.map (encodeEmb (E := E ∅ F) hs K) := trim_subset _ _ mem
  obtain ⟨tag,_,rfl⟩ := Finset.mem_map.mp kept
  cases tag with
  | inl u => exact Or.inl ⟨u.1,u.2,rfl⟩
  | inr r => exact Or.inr ⟨r,rfl⟩

/-- Every component of a trimmed switch board has a label of degree at most two. -/
theorem occurrence_has_spare_components (hs : 0<s) (K : Switch h s) (F : Formula v m len) :
    HasSpareComponents (occurrenceBoard hs K F) := by
  classical
  let B := occurrenceBoard hs K F
  have other : ∀ i : Fin 3, ∃ j, j≠i := by decide
  intro x mem
  rcases occurrence_row_kind hs K F mem with ⟨g,t,row⟩ | ⟨r,row⟩
  · obtain ⟨i,ne⟩ := other g.1
    refine ⟨x,mem,Relation.ReflTransGen.refl,i,?_⟩
    rw [row]
    exact piece_port hs K F g t i ne
  · by_cases pieceNeighbor : ∃ y∈B, y 0=x 0 ∧
        ∃ (g : Gadget (E ∅ F)) (t : LocalTriple K), y=piece hs K g t
    · obtain ⟨y,hy,shares,g,t,yPiece⟩ := pieceNeighbor
      obtain ⟨i,ne⟩ := other g.1
      refine ⟨y,hy,rowReach_of_shared mem hy shares.symm,i,?_⟩
      rw [yPiece]
      exact piece_port hs K F g t i ne
    · refine ⟨x,mem,Relation.ReflTransGen.refl,0,?_⟩
      apply (show (degreeFiber B 0 (x 0)).card≤1 from ?_).trans (by decide)
      apply Finset.card_le_one.mpr
      have only (y : Triple) (hy : y∈degreeFiber B 0 (x 0)) : y=x := by
        have meets : y∈B ∧ y 0=x 0 := Finset.mem_filter.mp hy
        rcases occurrence_row_kind hs K F meets.1 with ⟨g,t,yPiece⟩ | ⟨r',yDiag⟩
        · exact (pieceNeighbor ⟨y,meets.1,meets.2,g,t,yPiece⟩).elim
        · funext i
          rw [row,yDiag]
          simpa only [row,yDiag,diagonal] using meets.2
      intro y hy z hz
      exact (only y hy).trans (only z hz).symm

end PEqualNP.ResolutionCover.ConnectedGap
