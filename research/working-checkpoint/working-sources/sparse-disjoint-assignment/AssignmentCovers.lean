import PermanentAssignmentRows

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145

variable {h s : ℕ}

noncomputable def assignmentBoard (hs : 0 < s) (K : Switch h s) (n : ℕ) : Finset Triple :=
  boardOf (encodeEmb (E := permRows n) hs K)

abbrev AssignmentCover (hs : 0 < s) (K : Switch h s) (n : ℕ) :=
  {W : Finset Triple // W ⊆ assignmentBoard hs K n ∧ BoardValid (3*s*(n*n)) (fullMenu n) W}

/-- The marked triple for each matrix entry is its diagonal row tag. -/
noncomputable def assignmentMark (hs : 0 < s) (K : Switch h s) (n : ℕ) :
    (Fin n × Fin n) ↪ ↥(assignmentBoard hs K n) where
  toFun a := ⟨diagonal n ((pairAt n).symm a),
    Finset.mem_map.mpr ⟨Sum.inr ((pairAt n).symm a), Finset.mem_univ _, rfl⟩⟩
  inj' := fun _ _ eq => (pairAt n).symm.injective (diag_inj n (congrArg Subtype.val eq))

private noncomputable def assignmentReadEquiv (hs : 0 < s) (K : Switch h s) (n : ℕ) :
    AssignmentCover hs K n ≃ {R : Finset (Fin (n*n)) // Old (permRows n) (fullMenu n) R} := by
  have correctness := all_covers (concreteCover (E := permRows n) hs K) hs
    (fun _ => rfl) (fullMenu n)
  let read (W : AssignmentCover hs K n) :
      {R : Finset (Fin (n*n)) // Old (permRows n) (fullMenu n) R} :=
    ⟨readBoard n (n*n) W.val, (correctness.2 W.val W.property.1 W.property.2).1⟩
  refine Equiv.ofBijective read ⟨?_, ?_⟩
  · intro W Z equal
    have same : readBoard n (n*n) W.val = readBoard n (n*n) Z.val := congrArg Subtype.val equal
    obtain ⟨R, _, unique⟩ := correctness.1 _ (read W).property
    exact Subtype.ext ((unique W.val ⟨W.property.1, W.property.2, rfl⟩).trans
      (unique Z.val ⟨Z.property.1, Z.property.2, same.symm⟩).symm)
  · intro R
    obtain ⟨W, exactCover, _⟩ := correctness.1 R.val R.property
    exact ⟨⟨W, exactCover.1, exactCover.2.1⟩, Subtype.ext exactCover.2.2⟩

/-- The entire valid cover is determined by the assignment permutation read
from its marked triples. -/
noncomputable def assignmentCoverEquiv (hs : 0 < s) (K : Switch h s) (n : ℕ) :
    AssignmentCover hs K n ≃ Equiv.Perm (Fin n) :=
  (assignmentReadEquiv hs K n).trans (perm_row_equiv n)

theorem assignment_mark_iff (hs : 0 < s) (K : Switch h s) (n : ℕ)
    (W : AssignmentCover hs K n) (a : Fin n × Fin n) :
    (assignmentMark hs K n a).val ∈ W.val ↔ a.2 = (assignmentCoverEquiv hs K n W) a.1 := by
  classical
  let p := assignmentCoverEquiv hs K n W
  have read : readBoard n (n*n) W.val = rowsOfPerm n p := by
    have same := congrArg Subtype.val ((perm_row_equiv n).symm_apply_apply (assignmentReadEquiv hs K n W))
    exact same.symm
  change diagonal n ((pairAt n).symm a) ∈ W.val ↔ a.2 = p a.1
  calc
    _ ↔ (pairAt n).symm a ∈ readBoard n (n*n) W.val := by
      simp [readBoard]
      rfl
    _ ↔ _ := by rw [read, mem_rowsOfPerm, (pairAt n).apply_symm_apply]

end PEqualNP.ResolutionCover.SparseAssignment
