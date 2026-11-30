import SwitchAffineFlags
import OccurrenceModes
import SubboardCovers

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.Outside.L_meta_61145
  (Switch Old boardOf encodeEmb diagonal)
open PEqualNP.SparseTriples (Formula cycleTrip)
open PEqualNP.SparseDegree (count E enum width menu toIndex fromIndex from_to mem_toIndex old_iff)
open HighGirth
  (coverBoard coverDemand girthLift girthLift_subset mem_girthLift_diag lift_vertex_exact
    liftedFlagAffine liftedFlagAffine_apply_cover)
open Polytope (point satPoints satPolytope matchingPolytope)

variable {v m h s : ℕ} {len : Fin m → ℕ}

abbrev SourceModel (F : Formula v m len) := {a : Fin v → Bool // Satisfies a (sourceCNF F)}

theorem SourceModel.rawFit {F : Formula v m len} (a : SourceModel F) :
    PEqualNP.SparseTriples.Satisfies ∅ F (fun _ => false) a.val :=
  ⟨by simp, (source_satisfies F a.val).mp a.property⟩

/-- The canonical raw cover, indexed before the switches are installed. -/
noncomputable def canonicalOldRows (F : Formula v m len) (a : SourceModel F) :
    Finset (Fin (count ∅ F)) :=
  toIndex ∅ F (PEqualNP.SparseTriples.selected F a.rawFit)

noncomputable def canonicalOldPoint (F : Formula v m len) (a : SourceModel F) :
    Fin (count ∅ F) → ℝ :=
  point (fun r => decide (r ∈ canonicalOldRows F a))

theorem canonicalOldRows_old (F : Formula v m len) (a : SourceModel F) :
    Old (E ∅ F) (menu (len := len) (fun _ : Fin v => false)) (canonicalOldRows F a) := by
  have good := PEqualNP.SparseTriples.selected_solves F a.rawFit
  apply (old_iff ∅ F (fun _ => false) _).mpr
  change PEqualNP.SparseTriples.Covers (fun _ => false) (fromIndex ∅ F (canonicalOldRows F a))
  rw [canonicalOldRows, from_to ∅ F _ good.1]
  exact good.2.1

noncomputable def canonicalLiftRows (hs : 0 < s) (S : Switch h s)
    (F : Formula v m len) (a : SourceModel F) : Finset Triple :=
  girthLift (E := E ∅ F) hs S (canonicalOldRows F a)

private theorem canonicalLiftRows_count (hs : 0 < s) (S : Switch h s)
    (F : Formula v m len) (a : SourceModel F) (i : Fin 3) (j : ℕ) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (degreeFiber (canonicalLiftRows hs S F a) i j).card =
      if coverDemand s F (i,j) then 1 else 0 := by
  classical
  have old := canonicalOldRows_old F a
  let W := canonicalLiftRows hs S F a
  have fiber : degreeFiber W i j =
      @Finset.filter Triple (fun t => t i=j) (fun _ => Classical.propDecidable _) W := by
    ext t
    simp only [mem_degreeFiber,Finset.mem_filter]
  rw [fiber]
  exact lift_vertex_exact (E := E ∅ F) hs S _ (canonicalOldRows F a) i j
    (fun k _ => old i k) (fun r _ => by rw [old i]; split <;> omega)

private theorem canonicalLiftRows_kept (hs : 0 < s) (S : Switch h s)
    (F : Formula v m len) (a : SourceModel F) :
    canonicalLiftRows hs S F a ⊆ occurrenceBoard hs S F := by
  intro t member
  apply mem_trimBoard.mpr
  refine ⟨girthLift_subset (E := E ∅ F) hs S _ member,fun i => ?_⟩
  by_contra absent
  have counted := canonicalLiftRows_count hs S F a i (t i)
  rw [ite_eq_right absent] at counted
  have seen : t ∈ degreeFiber (canonicalLiftRows hs S F a) i (t i) :=
    mem_degreeFiber.mpr ⟨member,rfl⟩
  have positive := Finset.card_pos.mpr ⟨t,seen⟩
  omega

noncomputable def canonicalTrimmedFlags (hs : 0 < s) (S : Switch h s)
    (F : Formula v m len) (a : SourceModel F) : ↥(occurrenceBoard hs S F) → Bool :=
  fun t => decide (t.val ∈ canonicalLiftRows hs S F a)

theorem canonicalTrimmedFlags_satisfies (hs : 0 < s) (S : Switch h s)
    (F : Formula v m len) (a : SourceModel F) :
    Satisfies (canonicalTrimmedFlags hs S F a) (perfectCNF (occurrenceBoard hs S F)) := by
  let B := occurrenceBoard hs S F
  let W := canonicalLiftRows hs S F a
  apply (perfect_iff_unique B _).mpr
  intro i j occurs
  have asked := (trim_full_of_source_sat hs S F ⟨a.val,a.property⟩ (i,j)).mp occurs
  have one : (degreeFiber W i j).card = 1 := by
    have total := canonicalLiftRows_count hs S F a i j
    rwa [ite_eq_left asked] at total
  obtain ⟨t,has,unique⟩ := Finset.card_eq_one_iff_existsUnique.mp one
  have ht := mem_degreeFiber.mp has
  refine ⟨⟨t,canonicalLiftRows_kept hs S F a ht.1⟩,⟨ht.2,decide_eq_true ht.1⟩,?_⟩
  intro u hu
  apply Subtype.ext
  exact unique u.val (mem_degreeFiber.mpr ⟨of_decide_eq_true hu.2,hu.1⟩)

theorem canonicalTrimmedFlags_read (hs : 0 < s) (S : Switch h s)
    (F : Formula v m len) (a : SourceModel F) (i : Fin v) :
    canonicalTrimmedFlags hs S F a (tap hs S F i) = a.val i := by
  let r : Fin (count ∅ F) :=
    (enum ∅ F).symm ⟨cycleTrip F (.inl i) true,
      PEqualNP.SparseTriples.mem_board.mpr (Or.inl ⟨.inl i,true,rfl⟩)⟩
  have row : (enum ∅ F r).val = cycleTrip F (.inl i) true := by simp [r]
  apply Bool.eq_iff_iff.mpr
  change decide (diagonal (width v len) r ∈
    girthLift (E := E ∅ F) hs S (canonicalOldRows F a)) = true ↔ a.val i = true
  rw [decide_eq_true_eq, mem_girthLift_diag, canonicalOldRows, mem_toIndex, row,
    PEqualNP.SparseTriples.selected_cycle_mem]
  exact eq_comm

/-- The affine flag map restricted to the board after deleting unwanted rows. -/
noncomputable def trimmedFlagAffine (hs : 0 < s) (S : Switch h s) (F : Formula v m len) :
    (Fin (count ∅ F) → ℝ) →ᵃ[ℝ] (↥(occurrenceBoard hs S F) → ℝ) :=
  liftedFlagAffine (E := E ∅ F) hs S (trim_subset (coverBoard hs S F) (coverDemand s F))

theorem trimmedFlagAffine_apply_canonical (hs : 0 < s) (S : Switch h s)
    (F : Formula v m len) (a : SourceModel F) :
    trimmedFlagAffine hs S F (canonicalOldPoint F a) = point (canonicalTrimmedFlags hs S F a) :=
  liftedFlagAffine_apply_cover hs S _ (canonicalOldRows_old F a)

theorem canonicalTrimmedFlags_vertices (hs : 0 < s) (S : Switch h s)
    (F : Formula v m len) (possible : Satisfiable (sourceCNF F)) :
    Set.range (fun a : SourceModel F => point (canonicalTrimmedFlags hs S F a)) =
      satPoints (perfectCNF (occurrenceBoard hs S F)) := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨canonicalTrimmedFlags hs S F a,canonicalTrimmedFlags_satisfies hs S F a,rfl⟩
  · rintro ⟨f,valid,rfl⟩
    let a : SourceModel F := ⟨fun i => f (tap hs S F i),
      perfect_reads_source_of_sat hs S F possible f valid⟩
    have same : canonicalTrimmedFlags hs S F a = f :=
      (source_lifts_perfect_unique hs S F a.val a.property).unique
        ⟨canonicalTrimmedFlags_satisfies hs S F a,canonicalTrimmedFlags_read hs S F a⟩
        ⟨valid,fun _ => rfl⟩
    exact ⟨a,congrArg point same⟩

/-- Any affine description of the old canonical flags induces an exact
affine description of the trimmed matching polytope. -/
theorem trimmed_matchingPolytope_affine_image {U I : Type} (hs : 0 < s)
    (S : Switch h s) (F : Formula v m len) (possible : Satisfiable (sourceCNF F))
    (vertices : I → U → ℝ) (source : I → SourceModel F) (onto : Function.Surjective source)
    (A : (U → ℝ) →ᵃ[ℝ] (Fin (count ∅ F) → ℝ))
    (tracks : ∀ i, A (vertices i) = canonicalOldPoint F (source i)) :
    (trimmedFlagAffine hs S F).comp A '' convexHull ℝ (Set.range vertices) =
      matchingPolytope (occurrenceBoard hs S F) := by
  let L := (trimmedFlagAffine hs S F).comp A
  have pointwise (i : I) : L (vertices i) = point (canonicalTrimmedFlags hs S F (source i)) := by
    change trimmedFlagAffine hs S F (A (vertices i)) = _
    rw [tracks, trimmedFlagAffine_apply_canonical]
  have images : L '' (Set.range vertices) = satPoints (perfectCNF (occurrenceBoard hs S F)) := by
    rw [← canonicalTrimmedFlags_vertices hs S F possible]
    ext z
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨source i,(pointwise i).symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨i,eq⟩ := onto a
      exact ⟨vertices i,Set.mem_range_self i,(pointwise i).trans
        (congrArg (fun model => point (canonicalTrimmedFlags hs S F model)) eq)⟩
  change L '' convexHull ℝ (Set.range vertices) = _
  rw [AffineMap.image_convexHull, images]
  rfl

end PEqualNP.ResolutionCover.PerfectCover
