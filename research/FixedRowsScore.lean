import ExtendAffineProbe

namespace PEqualNP.ResolutionCover.ConnectedGap.FixedCoverExtension

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF boardEmbedding)
open Polytope (point weightedScore)
open scoped BigOperators

variable {B D : Finset Triple}

/-- Added rows which are selected by every cover of the extension. -/
noncomputable def selectedAddedRows (E : FixedCoverExtension B D) : Finset ↥D := by
  classical
  exact Finset.univ.filter fun t => t.val ∉ B ∧ E.fixed t = true

private theorem oldRows_eq_map (E : FixedCoverExtension B D) :
    Finset.univ.filter (fun t : ↥D => t.val ∈ B) = Finset.univ.map (boardEmbedding E.included) := by
  classical
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro member
    exact ⟨⟨t.val, member⟩, Subtype.ext rfl⟩
  · rintro ⟨old, rfl⟩
    exact old.property

theorem card_old_add_selectedAddedRows_le (E : FixedCoverExtension B D) :
    B.card + (E.selectedAddedRows).card ≤ D.card := by
  classical
  let old := Finset.univ.map (boardEmbedding E.included)
  have disjoint : Disjoint old E.selectedAddedRows := by
    change Disjoint (Finset.univ.map (boardEmbedding E.included)) E.selectedAddedRows
    rw [← oldRows_eq_map E]
    refine Finset.disjoint_left.mpr fun t first second => ?_
    exact (Finset.mem_filter.mp second).2.1 (Finset.mem_filter.mp first).2
  have count := Finset.card_le_card (Finset.subset_univ (old ∪ E.selectedAddedRows))
  rw [Finset.card_union_of_disjoint disjoint] at count
  simpa [old] using count

/-- Each perfect-cover score splits into its restricted score and the weight of
the fixed selected rows of the extension, for arbitrary real weights. -/
theorem score_eq_old_add_selectedAddedRows (E : FixedCoverExtension B D) (w : ↥D → ℝ)
    (flags : ↥D → Bool) (valid : Satisfies flags (perfectCNF D)) :
    weightedScore w (point flags) =
      weightedScore (w ∘ boardEmbedding E.included) (point (E.restrict flags)) +
        ∑ t ∈ E.selectedAddedRows, w t := by
  classical
  have fixed := ((E.covers_iff flags).mp valid).2
  have piece (t : ↥D) :
      w t * point flags t = (if t.val ∈ B then w t * point flags t else 0) +
        (if t.val ∉ B ∧ E.fixed t = true then w t else 0) := by
    by_cases old : t.val ∈ B
    · simp [old]
    · have same := fixed t old
      cases h : E.fixed t <;> simp [old, h, same, point]
  calc
    weightedScore w (point flags) =
        (∑ t : ↥D, if t.val ∈ B then w t * point flags t else 0) +
          ∑ t : ↥D, if t.val ∉ B ∧ E.fixed t = true then w t else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => piece t)
    _ = _ := by
      rw [← Finset.sum_filter, ← Finset.sum_filter, oldRows_eq_map E, Finset.sum_map]
      rfl

end PEqualNP.ResolutionCover.ConnectedGap.FixedCoverExtension
