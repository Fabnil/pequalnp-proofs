import Mathlib

namespace PEqualNP.Research.OrderedBlockDegree

open scoped BigOperators

variable {Cell Block Value : Type*} [DecidableEq Cell] [AddCommMonoid Value]

/-- Evaluate the square-free coefficients at a set of marked cells. -/
def evaluate (coeff : Finset Cell → Value) (marks : Finset Cell) : Value :=
  ∑ support ∈ marks.powerset, coeff support

private theorem evaluate_union (coeff : Finset Cell → Value) {left right : Finset Cell}
    (separate : Disjoint left right) :
    evaluate coeff (left ∪ right) =
      ∑ A ∈ left.powerset, evaluate (fun B => coeff (A ∪ B)) right := by
  unfold evaluate
  rw [← Finset.sum_product left.powerset right.powerset (fun p => coeff (p.1 ∪ p.2))]
  symm
  refine Finset.sum_bij' (fun p _ => p.1 ∪ p.2) (fun S _ => (S ∩ left, S ∩ right))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb))
  · intro S _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.inter_subset_right),
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have leftSub := Finset.mem_powerset.mp ha
    have rightSub := Finset.mem_powerset.mp hb
    have noLeft : p.2 ∩ left = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (separate.symm.mono_left rightSub)
    have noRight : p.1 ∩ right = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (separate.mono_left leftSub)
    simp [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr leftSub,
      Finset.inter_eq_left.mpr rightSub, noLeft, noRight]
  · intro S hS
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)]
  · intro p _
    rfl

omit [DecidableEq Cell] in
private theorem coeff_zero_of_evaluations_zero (coeff : Finset Cell → Value)
    (support : Finset Cell) (zero : ∀ S ⊆ support, evaluate coeff S = 0) :
    coeff support = 0 := by
  have atSupport := zero support (Finset.Subset.rfl)
  unfold evaluate at atSupport
  rw [Finset.sum_eq_single_of_mem support (Finset.mem_powerset.mpr Finset.Subset.rfl)] at atSupport
  · exact atSupport
  · intro S hs different
    have below := Finset.mem_powerset.mp hs
    have smaller : S.card < support.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨below, different⟩)
    exact coeff_zero_of_evaluations_zero coeff S (fun T ht => zero T (ht.trans below))
termination_by support.card

omit [DecidableEq Cell] in
/-- If every subassignment of small weight has value zero, every corresponding
square-free coefficient is zero. -/
theorem coeff_zero_of_low_weight_ball (coeff : Finset Cell → Value)
    {cells : Finset Cell} {minimum : ℕ}
    (vanishes : ∀ X ⊆ cells, X.card < minimum → evaluate coeff X = 0)
    {S : Finset Cell} (below : S ⊆ cells) (small : S.card < minimum) : coeff S = 0 :=
  coeff_zero_of_evaluations_zero coeff S fun X hX =>
    vanishes X (hX.trans below) ((Finset.card_le_card hX).trans_lt small)

private theorem slice_evaluate_zero (coeff : Finset Cell → Value) {outside marks : Finset Cell}
    (separate : Disjoint outside marks)
    (zero : ∀ X ⊆ outside, evaluate coeff (X ∪ marks) = 0) :
    evaluate (fun T => coeff (outside ∪ T)) marks = 0 := by
  apply coeff_zero_of_evaluations_zero
    (fun A => evaluate (fun T => coeff (A ∪ T)) marks) outside
  intro X below
  have drop : Disjoint X marks := separate.mono_left below
  change (∑ A ∈ X.powerset, evaluate (fun T => coeff (A ∪ T)) marks) = 0
  rw [← evaluate_union coeff drop]
  exact zero X below

/-- Cylinder support on disjoint blocks imposes the sum of the local degree bounds. -/
theorem exists_large_support_of_cylinders (blocks : Finset Block) (cells : Finset Cell)
    (part : Block → Finset Cell) (target : Block → Finset Cell → Prop)
    (minimum : Block → ℕ) (coeff : Finset Cell → Value)
    (partsInCells : ∀ b ∈ blocks, part b ⊆ cells)
    (partsDisjoint : (↑blocks : Set Block).PairwiseDisjoint part)
    (localDegree : ∀ b ∈ blocks, ∀ localCoeff : Finset Cell → Value,
      (∃ S ⊆ part b, localCoeff S ≠ 0) →
      (∀ X ⊆ part b, ¬ target b X → evaluate localCoeff X = 0) →
      ∃ S ⊆ part b, minimum b ≤ S.card ∧ localCoeff S ≠ 0)
    (globalZero : ∀ b ∈ blocks, ∀ X ⊆ cells,
      ¬ target b (X ∩ part b) → evaluate coeff X = 0)
    (nonzero : ∃ S ⊆ cells, coeff S ≠ 0) :
    ∃ S ⊆ cells, coeff S ≠ 0 ∧ (∑ b ∈ blocks, minimum b) ≤ S.card := by
  classical
  let supports := cells.powerset.filter (fun S => coeff S ≠ 0)
  have inhabited : supports.Nonempty := by
    obtain ⟨S, below, nz⟩ := nonzero
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr below, nz⟩⟩
  obtain ⟨S, selected, maxCard⟩ := Finset.exists_max_image supports Finset.card inhabited
  obtain ⟨subsetCells, coeffNZ⟩ := Finset.mem_filter.mp selected
  have Ssub := Finset.mem_powerset.mp subsetCells
  have localCard : ∀ b ∈ blocks, minimum b ≤ (S ∩ part b).card := by
    intro b member
    have apart : Disjoint (S \ part b) (part b) := by
      rw [Finset.disjoint_left]
      exact fun _ hm => (Finset.mem_sdiff.mp hm).2
    let localCoeff := fun T => coeff ((S \ part b) ∪ T)
    have localNZ : ∃ T ⊆ part b, localCoeff T ≠ 0 := by
      refine ⟨S ∩ part b, Finset.inter_subset_right, ?_⟩
      simpa only [localCoeff, Finset.sdiff_union_inter] using coeffNZ
    have localZero : ∀ X ⊆ part b, ¬ target b X → evaluate localCoeff X = 0 := by
      intro X Xsub Xbad
      apply slice_evaluate_zero coeff (apart.mono_right Xsub)
      intro A Asub
      have Asep : Disjoint A (part b) := apart.mono_left Asub
      have restrict : (A ∪ X) ∩ part b = X := by
        simp [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp Asep,
          Finset.inter_eq_left.mpr Xsub]
      refine globalZero b member (A ∪ X) (Finset.union_subset ?_ (Xsub.trans (partsInCells b member))) ?_
      · exact Asub.trans (Finset.sdiff_subset.trans Ssub)
      · simpa only [restrict] using Xbad
    obtain ⟨T, Tsub, Tlarge, Tnz⟩ := localDegree b member localCoeff localNZ localZero
    have other : (S \ part b) ∪ T ∈ supports := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset ?_ ?_), Tnz⟩
      · exact Finset.sdiff_subset.trans Ssub
      · exact Tsub.trans (partsInCells b member)
    have bound := maxCard ((S \ part b) ∪ T) other
    rw [Finset.card_union_of_disjoint (apart.mono_right Tsub)] at bound
    conv_rhs at bound => rw [← Finset.sdiff_union_inter S (part b),
      Finset.card_union_of_disjoint (apart.mono_right Finset.inter_subset_right)]
    omega
  refine ⟨S, Ssub, coeffNZ, ?_⟩
  have disjointParts : (↑blocks : Set Block).PairwiseDisjoint (fun b => S ∩ part b) := by
    intro i hi j hj distinct
    exact (partsDisjoint hi hj distinct).mono Finset.inter_subset_right Finset.inter_subset_right
  have contained : blocks.biUnion (fun b => S ∩ part b) ⊆ S := by
    intro x hx
    obtain ⟨b, _, belongs⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_of_mem_inter_left belongs
  calc
    (∑ b ∈ blocks, minimum b) ≤ ∑ b ∈ blocks, (S ∩ part b).card := Finset.sum_le_sum localCard
    _ = (blocks.biUnion fun b => S ∩ part b).card := (Finset.card_biUnion disjointParts).symm
    _ ≤ S.card := Finset.card_le_card contained

end PEqualNP.Research.OrderedBlockDegree

#print axioms PEqualNP.Research.OrderedBlockDegree.coeff_zero_of_low_weight_ball
#print axioms PEqualNP.Research.OrderedBlockDegree.exists_large_support_of_cylinders
