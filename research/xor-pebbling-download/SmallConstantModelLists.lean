import Mathlib

namespace SmallConstantModelLists

/-- If every coordinate is the sole different coordinate of some two models,
there is at least one more model than the number of coordinates. -/
theorem card_ge_coordinates_add_one {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset (I → ZMod 2)) (base : I → ZMod 2) (base_mem : base ∈ S)
    (edge : ∀ i : I, ∃ x ∈ S, ∃ y ∈ S, x - y = Pi.single i 1) :
    Fintype.card I + 1 ≤ S.card := by
  classical
  let T := (S.erase base).image fun x => x - base
  let U := Submodule.span (ZMod 2) (↑T : Set (I → ZMod 2))
  have centered_mem {x : I → ZMod 2} (hx : x ∈ S) : x - base ∈ U := by
    by_cases h : x = base
    · simp [h, U]
    · exact Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h, hx⟩))
  have single_mem (i : I) : Pi.single i (1 : ZMod 2) ∈ U := by
    obtain ⟨x, hx, y, hy, he⟩ := edge i
    rw [← he]
    have h : (x - base) - (y - base) = x - y := by abel
    rw [← h]
    exact U.sub_mem (centered_mem hx) (centered_mem hy)
  have top : U = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun (ZMod 2) I).span_eq]
    exact Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      change (Pi.basisFun (ZMod 2) I) i ∈ U
      simpa only [Pi.basisFun_apply] using single_mem i)
  have hdim := finrank_span_finset_le_card (R := ZMod 2) T
  change Module.finrank (ZMod 2) U ≤ T.card at hdim
  rw [top, finrank_top, Module.finrank_pi] at hdim
  have ht : T.card ≤ (S.erase base).card := Finset.card_image_le
  have hs : (S.erase base).card + 1 = S.card := Finset.card_erase_add_one base_mem
  omega

end SmallConstantModelLists

#print axioms SmallConstantModelLists.card_ge_coordinates_add_one
