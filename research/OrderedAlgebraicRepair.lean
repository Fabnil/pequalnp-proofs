import Mathlib

namespace PEqualNP.Research.OrderedAlgebraicRepair

open scoped BigOperators

variable {Cell : Type*} [DecidableEq Cell]
variable {R : Type*} [CommRing R]

noncomputable def mark (S Y : Finset Cell) : R := if S ⊆ Y then 1 else 0

private theorem alternating_nonempty_subsets (U : Finset Cell) (nonempty : U.Nonempty) :
    (∑ T ∈ U.powerset.erase ∅, -(-1 : R) ^ T.card) = 1 := by
  have zeroInt : (∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card) = 0 :=
    Finset.sum_powerset_neg_one_pow_card_of_nonempty nonempty
  have zeroRing : (∑ T ∈ U.powerset, (-1 : R) ^ T.card) = 0 := by
    simpa only [map_sum, map_pow, map_neg, map_one, map_zero] using congrArg (Int.castRingHom R) zeroInt
  rw [Finset.sum_neg_distrib, Finset.sum_erase_eq_sub (Finset.empty_mem_powerset U), zeroRing]
  simp

/-- If the negative literals of a clause are all false on `S`, then the monomial
for `S` on a model can be expanded over nonempty subsets of its positive literals. -/
theorem clause_expansion (S Y A B : Finset Cell) (negative : A ⊆ S)
    (accepts : A ⊆ Y → (B ∩ Y).Nonempty) :
    mark S Y = ∑ T ∈ B.powerset.erase ∅, (-(-1 : R) ^ T.card) * mark (S ∪ T) Y := by
  classical
  by_cases seed : S ⊆ Y
  · have allowed : ((B.powerset.erase ∅).filter fun T => T ⊆ Y) = (B ∩ Y).powerset.erase ∅ := by
      ext T
      simp [Finset.mem_powerset, and_assoc]
    calc
      mark S Y = 1 := by simp [mark, seed]
      _ = ∑ T ∈ (B ∩ Y).powerset.erase ∅, -(-1 : R) ^ T.card :=
        (alternating_nonempty_subsets _ (accepts (negative.trans seed))).symm
      _ = ∑ T ∈ B.powerset.erase ∅, (-(-1 : R) ^ T.card) * mark (S ∪ T) Y := by
        rw [← allowed, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro T _
        by_cases hit : T ⊆ Y <;> simp [mark, Finset.union_subset_iff, seed, hit]
  · have noExtension (T : Finset Cell) : ¬ S ∪ T ⊆ Y :=
      fun h => seed (Finset.union_subset_iff.mp h).1
    simp [mark, seed, noExtension]

abbrev Model (X : Finset Cell) (accept : Finset Cell → Prop) :=
  {Y : Finset Cell // Y ⊆ X ∧ accept Y}

def smallMarks (X : Finset Cell) (accept : Finset Cell → Prop) (b : ℕ) :
    Set (Model X accept → R) :=
  {f | ∃ S : Model X accept, S.val.card ≤ b ∧ f = fun Y => mark S.val Y.val}

/-- Once long reachable subsets are excluded, recursive clause substitution puts
every reachable monomial in the span of indicators of the small accepting sets. -/
theorem reachable_mark_mem_span (X : Finset Cell) (accept reachable : Finset Cell → Prop) (b : ℕ)
    (size : ∀ S, reachable S → S ⊆ X → accept S → S.card ≤ b)
    (split : ∀ S, reachable S → S ⊆ X → ¬ accept S →
      ∃ A B : Finset Cell, A ⊆ S ∧ Disjoint B S ∧
        (∀ Y : Model X accept, A ⊆ Y.val → (B ∩ Y.val).Nonempty) ∧
        ∀ T ⊆ B, T.Nonempty → S ∪ T ⊆ X → reachable (S ∪ T))
    (S : Finset Cell) (trace : reachable S) :
    (fun Y : Model X accept => mark (R := R) S Y.val) ∈ Submodule.span R (smallMarks X accept b) := by
  classical
  by_cases below : S ⊆ X
  · by_cases good : accept S
    · exact Submodule.subset_span ⟨⟨S, below, good⟩, size S trace below good, rfl⟩
    · obtain ⟨A, B, neg, disjoint, trueInModel, extend⟩ := split S trace below good
      let choices := (B ∩ X).powerset.erase ∅
      have expansion : (fun Y : Model X accept => mark (R := R) S Y.val) =
          ∑ T ∈ choices, (-(-1 : R) ^ T.card) • (fun Y : Model X accept => mark (S ∪ T) Y.val) := by
        funext Y
        rw [Finset.sum_apply]
        exact clause_expansion S Y.val A (B ∩ X) neg (fun h => by
          obtain ⟨a, mem⟩ := trueInModel Y h
          obtain ⟨inB, inY⟩ := Finset.mem_inter.mp mem
          exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨inB, Y.prop.1 inY⟩, inY⟩⟩)
      rw [expansion]
      apply Submodule.sum_mem
      intro T ht
      have both : T ⊆ B ∩ X := Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2
      have nonempty : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp ht).1
      have childBelow : S ∪ T ⊆ X := Finset.union_subset_iff.mpr
        ⟨below, (Finset.subset_inter_iff.mp both).2⟩
      have childTrace := extend T (Finset.subset_inter_iff.mp both).1 nonempty childBelow
      have grows : S.card < (S ∪ T).card := by
        obtain ⟨a, mem⟩ := nonempty
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_union_left, fun equal => ?_⟩
        have inS : a ∈ S := equal ▸ Finset.mem_union_right S mem
        exact Finset.disjoint_left.mp disjoint ((Finset.subset_inter_iff.mp both).1 mem) inS
      exact Submodule.smul_mem _ _ (reachable_mark_mem_span X accept reachable b size split _ childTrace)
  · have zero : (fun Y : Model X accept => mark (R := R) S Y.val) = 0 := by
      funext Y
      exact ite_eq_right (fun h => below (h.trans Y.prop.1))
    rw [zero]
    exact Submodule.zero_mem _
termination_by X.card - S.card
decreasing_by have bound := Finset.card_le_card childBelow; omega

/-- Membership in the span of small model indicators makes those models a hitting
set for nonvanishing. A smallest nonzero coefficient gives a witness. -/
theorem small_model_of_span_nonzero (X : Finset Cell) (accept : Finset Cell → Prop) (b : ℕ)
    (f : Model X accept → R) (span : f ∈ Submodule.span R (smallMarks X accept b))
    (nonzero : ∃ Y, f Y ≠ 0) : ∃ S : Model X accept, S.val.card ≤ b ∧ f S ≠ 0 := by
  classical
  let leaves := X.powerset.filter fun S => accept S ∧ S.card ≤ b
  have representation : ∃ c : Finset Cell → R, ∀ Y,
      f Y = ∑ U ∈ leaves, c U * mark U Y.val := by
    clear nonzero
    induction span using Submodule.span_induction with
    | mem g member =>
      obtain ⟨S, bound, rfl⟩ := member
      have inside : S.val ∈ leaves := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr S.prop.1, S.prop.2, bound⟩
      refine ⟨fun U => if U = S.val then 1 else 0, fun Y => ?_⟩
      rw [Finset.sum_eq_single_of_mem _ inside]
      · simp
      · intro U _ different
        simp [different]
    | zero => exact ⟨fun _ => 0, by simp⟩
    | add g h hg hh repg reph =>
      obtain ⟨cg, eg⟩ := repg
      obtain ⟨ch, eh⟩ := reph
      exact ⟨fun U => cg U + ch U, fun Y => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, eg Y, eh Y]⟩
    | smul r g hg repg =>
      obtain ⟨cg, eg⟩ := repg
      exact ⟨fun U => r * cg U, fun Y => by
        simp only [Pi.smul_apply, smul_eq_mul, eg Y, Finset.mul_sum, mul_assoc]⟩
  obtain ⟨c, repr⟩ := representation
  let support := leaves.filter fun S => c S ≠ 0
  have existsSupport : support.Nonempty := by
    obtain ⟨Y, hy⟩ := nonzero
    by_contra empty
    apply hy
    rw [repr Y]
    apply Finset.sum_eq_zero
    intro U mem
    have coeff : c U = 0 := by
      by_contra active
      exact empty ⟨U, Finset.mem_filter.mpr ⟨mem, active⟩⟩
    simp [coeff]
  obtain ⟨S, memSupport, minCard⟩ := Finset.exists_min_image support Finset.card existsSupport
  obtain ⟨memLeaf, coeffS⟩ := Finset.mem_filter.mp memSupport
  obtain ⟨memBase, acceptS, sizeS⟩ := Finset.mem_filter.mp memLeaf
  let Y : Model X accept := ⟨S, Finset.mem_powerset.mp memBase, acceptS⟩
  refine ⟨Y, sizeS, ?_⟩
  rw [repr Y, Finset.sum_eq_single_of_mem S memLeaf]
  · simpa [mark, Y] using coeffS
  · intro U mem different
    by_cases contained : U ⊆ S
    · have smaller : U.card < S.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨contained, different⟩)
      have coeffU : c U = 0 := by
        by_contra active
        exact (not_le_of_gt smaller) (minCard U (Finset.mem_filter.mpr ⟨mem, active⟩))
      simp [coeffU]
    · simp [mark, Y, contained]

/-- A polynomial supported on reachable monomials is nonzero at a small
model whenever it is nonzero anywhere in the restricted model domain. -/
theorem small_model_of_polynomial_nonzero (X : Finset Cell) (accept reachable : Finset Cell → Prop)
    (b : ℕ) (size : ∀ S, reachable S → S ⊆ X → accept S → S.card ≤ b)
    (split : ∀ S, reachable S → S ⊆ X → ¬ accept S →
      ∃ A B : Finset Cell, A ⊆ S ∧ Disjoint B S ∧
        (∀ Y : Model X accept, A ⊆ Y.val → (B ∩ Y.val).Nonempty) ∧
        ∀ T ⊆ B, T.Nonempty → S ∪ T ⊆ X → reachable (S ∪ T))
    (seeds : Finset (Finset Cell)) (c : Finset Cell → R)
    (reaches : ∀ S ∈ seeds, reachable S)
    (nonzero : ∃ Y : Model X accept, (∑ S ∈ seeds, c S * mark S Y.val) ≠ 0) :
    ∃ Y : Model X accept, Y.val.card ≤ b ∧ (∑ S ∈ seeds, c S * mark S Y.val) ≠ 0 := by
  let f : Model X accept → R := fun Y => ∑ S ∈ seeds, c S * mark S Y.val
  have span : f ∈ Submodule.span R (smallMarks X accept b) := by
    have linear : f = ∑ S ∈ seeds, c S • (fun Y : Model X accept => mark S Y.val) := by
      funext Y
      rw [Finset.sum_apply]
      rfl
    rw [linear]
    exact Submodule.sum_mem _ (fun S member => Submodule.smul_mem _ _
      (reachable_mark_mem_span X accept reachable b size split S (reaches S member)))
  exact small_model_of_span_nonzero X accept b f span nonzero

end PEqualNP.Research.OrderedAlgebraicRepair

#print axioms PEqualNP.Research.OrderedAlgebraicRepair.clause_expansion
#print axioms PEqualNP.Research.OrderedAlgebraicRepair.reachable_mark_mem_span
#print axioms PEqualNP.Research.OrderedAlgebraicRepair.small_model_of_span_nonzero
#print axioms PEqualNP.Research.OrderedAlgebraicRepair.small_model_of_polynomial_nonzero
