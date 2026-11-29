import GirthBase

namespace PEqualNP.WeightedMatching

open scoped BigOperators

variable {α β A : Type*}

noncomputable def labelOrOne [One A] (mark : α ↪ β) (b : β) : α ⊕ A := by
  classical
  exact if hit : ∃ a, mark a = b then .inl (Classical.choose hit) else .inr 1

noncomputable def extendWeight [One A] (mark : α ↪ β) (w : α → A) (b : β) : A :=
  (labelOrOne (A := A) mark b).elim w id

theorem labelOrOne_mark [One A] (mark : α ↪ β) (a : α) :
    labelOrOne (A := A) mark (mark a) = .inl a := by
  classical
  have hit : ∃ c, mark c = mark a := ⟨a,rfl⟩
  unfold labelOrOne
  rw [dite_eq_left hit,mark.injective (Classical.choose_spec hit)]

theorem extendWeight_mark [One A] (mark : α ↪ β) (w : α → A) (a : α) :
    extendWeight mark w (mark a) = w a := by
  rw [extendWeight,labelOrOne_mark]
  rfl

theorem extendWeight_other [One A] (mark : α ↪ β) (w : α → A) {b : β}
    (miss : ¬ ∃ a, mark a = b) :
    extendWeight mark w b = 1 := by
  classical
  unfold extendWeight labelOrOne
  rw [dite_eq_right miss]
  rfl

theorem labelOrOne_substitution {R : Type*} [CommSemiring R] (mark : α ↪ β) (b : β) :
    (labelOrOne (A := R) mark b).elim MvPolynomial.X MvPolynomial.C =
      extendWeight mark MvPolynomial.X b := by
  classical
  unfold extendWeight labelOrOne
  split <;> simp

noncomputable def markedIn [Fintype α] (mark : α ↪ β) (W : Finset β) : Finset α := by
  classical
  exact Finset.univ.filter (fun a => mark a ∈ W)

theorem mem_markedIn [Fintype α] (mark : α ↪ β) (W : Finset β) (a : α) :
    a ∈ markedIn mark W ↔ mark a ∈ W := by
  classical
  simp [markedIn]

/-- Marked elements contribute their weights. All other elements contribute one. -/
theorem prod_extendWeight [Fintype α] [CommMonoid A]
    (mark : α ↪ β) (w : α → A) (W : Finset β) :
    (∏ b ∈ W, extendWeight mark w b) = ∏ a ∈ markedIn mark W, w a := by
  classical
  have sub : (markedIn mark W).map mark ⊆ W := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    exact (mem_markedIn mark W a).mp ha
  have unit (b : β) (member : b ∈ W) (outside : b ∉ (markedIn mark W).map mark) :
      extendWeight mark w b = 1 := by
    apply extendWeight_other mark w
    rintro ⟨a,rfl⟩
    exact outside (Finset.mem_map.mpr ⟨a,(mem_markedIn mark W a).mpr member,rfl⟩)
  calc
    _ = ∏ b ∈ (markedIn mark W).map mark, extendWeight mark w b :=
      (Finset.prod_subset sub unit).symm
    _ = _ := by simp only [Finset.prod_map,extendWeight_mark]

end PEqualNP.WeightedMatching
