import GirthBase

namespace PEqualNP.ResolutionCover.HighGirth

open PEqualNP.Outside.L_meta_61145

variable {n m g s : Nat} {E : Fin m → Fin 3 → Fin n}

/-- A switch is active when the suffix of its original fiber contains a selected row. -/
noncomputable def phase (E : Fin m → Fin 3 → Fin n) (R : Finset (Fin m)) : Mode E :=
  fun K => decide (0 < Chain.Tail (mark E K.1 K.2.1 R) K.2.2.castSucc)

theorem phase_agree (E : Fin m → Fin 3 → Fin n) (K : Gadget E) {R Z : Finset (Fin m)}
    (agree : ∀ r, E r K.1 = K.2.1 → (r ∈ R ↔ r ∈ Z)) :
    phase E R K = phase E Z K := by
  have marks : mark E K.1 K.2.1 R = mark E K.1 K.2.1 Z := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [mark, decide_eq_true_eq]
    exact agree _ (rowAt_label E K.1 ⟨K.2.1,a⟩)
  simp only [phase, marks]

noncomputable def girthLift (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m)) : Finset Triple :=
  (taggedMix S R (phase E R)).map (encodeEmb hs S)

theorem girthLift_subset (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m)) :
    girthLift (E := E) hs S R ⊆ boardOf (encodeEmb (E := E) hs S) :=
  Finset.map_subset_map.mpr (Finset.subset_univ _)

theorem mem_girthLift_tag (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (tag : EncTag E S) :
    encodeEmb hs S tag ∈ girthLift (E := E) hs S R ↔ tag ∈ taggedMix S R (phase E R) := by
  unfold girthLift
  constructor
  · intro hit
    obtain ⟨u,hu,same⟩ := Finset.mem_map.mp hit
    exact (encodeEmb hs S).injective same ▸ hu
  · intro hit
    exact Finset.mem_map.mpr ⟨tag,hit,rfl⟩

theorem mem_girthLift_diag (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m)) (r : Fin m) :
    diagonal n r ∈ girthLift (E := E) hs S R ↔ r ∈ R := by
  classical
  exact (mem_girthLift_tag (E := E) hs S R (.inr r)).trans (by simp [taggedMix])

theorem mem_girthLift_piece (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (K : Gadget E) (t : LocalTriple S) :
    piece hs S K t ∈ girthLift (E := E) hs S R ↔ t.val ∈ chosen S (phase E R K) := by
  classical
  exact (mem_girthLift_tag hs S R (.inl (K,t))).trans (by simp [taggedMix])

/-- The selection of a lifted row is determined by one fiber of the original board. -/
theorem lift_row_local (hs : 0 < s) (S : Switch g s) (t : Triple)
    (ht : t ∈ boardOf (encodeEmb (E := E) hs S)) :
    ∃ (i : Fin 3) (a : Fin n), ∀ R Z : Finset (Fin m),
      (∀ r, E r i = a → (r ∈ R ↔ r ∈ Z)) →
      (t ∈ girthLift (E := E) hs S R ↔ t ∈ girthLift (E := E) hs S Z) := by
  change t ∈ Finset.univ.map (encodeEmb (E := E) hs S) at ht
  obtain ⟨tag,_,rfl⟩ := Finset.mem_map.mp ht
  rcases tag with ⟨K,u⟩ | r
  · refine ⟨K.1,K.2.1,fun R Z agree => ?_⟩
    change piece hs S K u ∈ girthLift (E := E) hs S R ↔
      piece hs S K u ∈ girthLift (E := E) hs S Z
    simp only [mem_girthLift_piece, phase_agree E K agree]
  · refine ⟨0,E r 0,fun R Z agree => ?_⟩
    exact (mem_girthLift_diag (E := E) hs S R r).trans
      ((agree r rfl).trans (mem_girthLift_diag (E := E) hs S Z r).symm)

end PEqualNP.ResolutionCover.HighGirth
