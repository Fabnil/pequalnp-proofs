namespace RectangleReadPairs
theorem rowCount : ∀ p : Fin 31, (Finset.univ.filter fun l => incident p l).card = 6 :=
  RectangleJointDonor.Area.matrix_row_degree
theorem columnCount : ∀ l : Fin 31, (Finset.univ.filter fun p => incident p l).card = 6 :=
  RectangleJointDonor.Area.matrix_col_degree
theorem commonLineCount : ∀ p q : Fin 31, p ≠ q →
    (Finset.univ.filter fun l => incident p l ∧ incident q l).card = 1 :=
  RectangleJointDonor.Area.matrix_row_join
theorem commonPointCount : ∀ l m : Fin 31, l ≠ m →
    (Finset.univ.filter fun p => incident p l ∧ incident p m).card = 1 :=
  RectangleJointDonor.Area.matrix_col_join
end RectangleReadPairs

namespace RectangleReadPairs
theorem listCover {P L : Type*} (inc : P → L → Prop)
    (C : List (Finset P × Finset L))
    (zero : ∀ r ∈ C, ZeroRectangle inc r)
    (cover : ∀ p l, ¬inc p l → ∃ r ∈ C, p ∈ r.1 ∧ l ∈ r.2) :
    (∀ i : Fin C.length, ZeroRectangle inc (C.get i)) ∧ CoversZeros inc C.get := by
  have zer (i : Fin C.length) : ZeroRectangle inc (C.get i) :=
    zero _ (List.getElem_mem i.isLt)
  have cov : CoversZeros inc C.get := by
    intro p l absent
    obtain ⟨r, hr, rp, rl⟩ := cover p l absent
    obtain ⟨i, hi, value⟩ := List.mem_iff_getElem.mp hr
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · change p ∈ C[i].1
      rwa [value]
    · change l ∈ C[i].2
      rwa [value]
  exact ⟨zer,cov⟩


end RectangleReadPairs
