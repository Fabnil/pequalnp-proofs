import UniformMatching

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF matchingFiber incident)
open scoped BigOperators

private theorem card_selected_fibers (B : Finset Triple) (b : ↥B → Bool) (i : Fin 3) :
    (Finset.univ.filter (fun t : ↥B => b t = true)).card =
      ∑ j ∈ B.image (fun t => t i),
        (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card := by
  let selected : Finset ↥B := Finset.univ.filter (fun t => b t = true)
  let labels := B.image (fun t => t i)
  have maps : (selected : Set ↥B).MapsTo (fun t => t.val i) labels := by
    intro t _
    exact Finset.mem_image_of_mem (fun u : Triple => u i) t.property
  change selected.card = _
  rw [Finset.card_eq_sum_card_fiberwise maps]
  simp only [selected,labels,Finset.filter_filter]

/-- A selection with at most one row at each label uses no more rows than labels. -/
theorem card_selected_le_of_stars (B : Finset Triple) (b : ↥B → Bool) (i : Fin 3)
    (stars : ∀ j : ℕ, (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card ≤ 1) :
    (Finset.univ.filter (fun t : ↥B => b t = true)).card ≤ (B.image (fun t => t i)).card := by
  rw [card_selected_fibers B b i]
  calc
    _ ≤ ∑ _ ∈ B.image (fun t => t i), 1 := Finset.sum_le_sum fun j _ => stars j
    _ = _ := by simp

/-- A selection of the full part size is perfect if each label has at most one selected row. -/
theorem matching_of_star_bounds (B : Finset Triple) (b : ↥B → Bool) (k : ℕ)
    (parts : ∀ i : Fin 3, (B.image (fun t => t i)).card = k)
    (card : (Finset.univ.filter (fun t : ↥B => b t = true)).card = k)
    (stars : ∀ (i : Fin 3) (j : ℕ),
      (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card ≤ 1) :
    Satisfies b (perfectCNF B) := by
  classical
  have one (i : Fin 3) (j : ℕ) (present : j ∈ B.image (fun t => t i)) :
      (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card = 1 := by
    have total : (∑ j' ∈ B.image (fun t => t i),
        (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j')).card) =
          ∑ _ ∈ B.image (fun t => t i), 1 := by
      rw [← card_selected_fibers B b i,card]
      simpa using (parts i).symm
    exact (Finset.sum_eq_sum_iff_of_le (fun j' _ => stars i j')).mp total j present
  apply (satisfies_cover_iff b (matchingFiber B) (incident B)).mpr
  rintro ⟨i,j⟩
  have same : (matchingFiber B (i,j)).filter (fun t => b t = true) =
      Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j) := by
    simp only [matchingFiber,Finset.filter_filter,and_comm]
  rw [same]
  by_cases present : incident B (i,j)
  · rw [ite_eq_left present]
    exact one i j (Finset.mem_image.mpr present)
  · rw [ite_eq_right present]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro t _ hit
    exact present ⟨t.val,t.property,hit.2⟩

end PEqualNP.ResolutionCover
