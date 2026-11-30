import SeparatedBoardUnion
import FixedCoverExtension

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple boardEmbedding incident perfectCNF perfect_iff_unique)

private theorem equal_selected_of_shared {D : Finset Triple} {flags : ↥D → Bool}
    (valid : Satisfies flags (perfectCNF D)) {t u : ↥D} (i : Fin 3)
    (pickedT : flags t = true) (pickedU : flags u = true) (shared : t.val i = u.val i) : t = u := by
  obtain ⟨_, _, only⟩ := (perfect_iff_unique D flags).mp valid i (t.val i) ⟨t.val, t.property, rfl⟩
  exact (only t ⟨rfl, pickedT⟩).trans (only u ⟨shared.symm, pickedU⟩).symm

/-- A protected shore fixes how many rows a cover takes from `R`. If an
exposed shore has at most that many labels, those rows must fill it. -/
private theorem exposed_shore_filled {R D : Finset Triple} (included : R ⊆ D) (exposed protectedBank : Fin 3)
    (locked : ∀ t ∈ D, t protectedBank ∈ R.image (fun u => u protectedBank) → t ∈ R)
    (size : (R.image (fun t => t exposed)).card ≤ (R.image (fun t => t protectedBank)).card)
    {flags : ↥D → Bool} (valid : Satisfies flags (perfectCNF D))
    {j : ℕ} (present : j ∈ R.image (fun t => t exposed)) :
    ∃ t : ↥D, t.val ∈ R ∧ flags t = true ∧ t.val exposed = j := by
  classical
  let selected := (Finset.univ : Finset ↥D).filter fun t => t.val ∈ R ∧ flags t = true
  have chosen (t : ↥D) (ht : t ∈ selected) : t.val ∈ R ∧ flags t = true := (Finset.mem_filter.mp ht).2
  have sub (i : Fin 3) : selected.image (fun t : ↥D => t.val i) ⊆ R.image (fun t => t i) := by
    intro a hit
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hit
    exact Finset.mem_image_of_mem _ (chosen t ht).1
  have image_count (i : Fin 3) : (selected.image (fun t : ↥D => t.val i)).card = selected.card := by
    apply Finset.card_image_of_injOn
    intro t ht u hu shared
    exact equal_selected_of_shared valid i (chosen t ht).2 (chosen u hu).2 shared
  have protected_full : selected.image (fun t : ↥D => t.val protectedBank) =
      R.image (fun t => t protectedBank) := by
    apply Finset.Subset.antisymm (sub protectedBank)
    intro a hit
    obtain ⟨u, hu, atLabel⟩ := Finset.mem_image.mp hit
    obtain ⟨t, covered, _⟩ := (perfect_iff_unique D flags).mp valid protectedBank a ⟨u, included hu, atLabel⟩
    have stays : t.val ∈ R := locked t.val t.property (covered.1.symm ▸ hit)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, stays, covered.2⟩, covered.1⟩
  have exposed_full : selected.image (fun t : ↥D => t.val exposed) = R.image (fun t => t exposed) := by
    apply Finset.eq_of_subset_of_card_le (sub exposed)
    rw [image_count exposed, ← image_count protectedBank, protected_full]
    exact size
  rw [← exposed_full] at present
  obtain ⟨t, ht, atLabel⟩ := Finset.mem_image.mp present
  exact ⟨t, (chosen t ht).1, (chosen t ht).2, atLabel⟩

/-- Separate reservoirs can be joined by rows using a single exposed shore
from each reservoir. A protected shore forces all inserted rows off. -/
def protectedPaddingExtension (R : Fin 3 → Finset Triple) {D : Finset Triple}
    (included : Finset.univ.biUnion R ⊆ D)
    (separated : ∀ i j, i ≠ j → SeparatedLabels (R i) (R j))
    (banks : ∀ i j : Fin 3,
      ((R i).image (fun t => t j)).card = ((R i).image (fun t => t i)).card)
    (exposes : ∀ t ∈ D \ (Finset.univ.biUnion R), ∀ i : Fin 3, t i ∈ (R i).image (fun u => u i)) :
    FixedCoverExtension (Finset.univ.biUnion R) D := by
  classical
  let A := Finset.univ.biUnion R
  have contains (i : Fin 3) : R i ⊆ A := by
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩
  have locked (t : Triple) (ht : t ∈ D) (hit : t 1 ∈ (R 0).image (fun u => u 1)) : t ∈ R 0 := by
    obtain ⟨u, hu, label⟩ := Finset.mem_image.mp hit
    by_cases old : t ∈ A
    · obtain ⟨k, _, tk⟩ := Finset.mem_biUnion.mp old
      by_cases first : k = 0
      · subst k
        exact tk
      · exact (separated 0 k (Ne.symm first) u hu t tk 1 label).elim
    · obtain ⟨v, hv, other⟩ := Finset.mem_image.mp (exposes t (Finset.mem_sdiff.mpr ⟨ht, old⟩) 1)
      exact (separated 0 1 (by decide) u hu v hv 1 (label.trans other.symm)).elim
  have off {flags : ↥D → Bool} (valid : Satisfies flags (perfectCNF D)) (t : ↥D) (outside : t.val ∉ A) :
      flags t = false := by
    cases bit : flags t with
    | false => rfl
    | true =>
      have target := exposes t.val (Finset.mem_sdiff.mpr ⟨t.property, outside⟩) 0
      obtain ⟨u, old, selected, shared⟩ := exposed_shore_filled ((contains 0).trans included) 0 1
        locked (banks 0 1).ge valid target
      have same : u = t := equal_selected_of_shared valid 0 selected bit shared
      exact (outside (same ▸ contains 0 old)).elim
  have labels {i : Fin 3} {j : ℕ} (present : incident D (i, j)) : incident A (i, j) := by
    obtain ⟨t, ht, atLabel⟩ := present
    by_cases old : t ∈ A
    · exact ⟨t, old, atLabel⟩
    · obtain ⟨u, hu, shared⟩ := Finset.mem_image.mp (exposes t (Finset.mem_sdiff.mpr ⟨ht, old⟩) i)
      exact ⟨u, contains i hu, shared.trans atLabel⟩
  refine ⟨included, fun _ => false, ?_⟩
  intro flags
  constructor
  · intro valid
    refine ⟨(perfect_iff_unique A _).mpr ?_, off valid⟩
    intro i j present
    obtain ⟨t, ht, atLabel⟩ := present
    obtain ⟨u, covered, only⟩ := (perfect_iff_unique D flags).mp valid i j ⟨t, included ht, atLabel⟩
    have prior : u.val ∈ A := by
      by_contra outside
      exact Bool.noConfusion ((off valid u outside).symm.trans covered.2)
    refine ⟨⟨u.val, prior⟩, covered, ?_⟩
    intro v selected
    exact Subtype.ext (congrArg (fun w : ↥D => w.val) (only (boardEmbedding included v) selected))
  · rintro ⟨valid, unselected⟩
    apply (perfect_iff_unique D flags).mpr
    intro i j present
    obtain ⟨t, covered, only⟩ := (perfect_iff_unique A _).mp valid i j (labels present)
    refine ⟨boardEmbedding included t, covered, ?_⟩
    intro u selected
    have prior : u.val ∈ A := by
      by_contra outside
      exact Bool.noConfusion ((unselected u outside).symm.trans selected.2)
    let v : ↥A := ⟨u.val, prior⟩
    exact Subtype.ext (congrArg (fun w : ↥A => w.val) (only v selected))

end PEqualNP.ResolutionCover.ConnectedGap
