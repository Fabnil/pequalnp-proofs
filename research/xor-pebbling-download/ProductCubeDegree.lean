import Mathlib

namespace ProductCubeDegree

open FinsetFamily

variable {I A : Type*} [DecidableEq I] [AddCommGroup A]

/-- Evaluating a multilinear expansion at the Boolean mask with support `X`. -/
def maskEval (c : Finset I → A) (X : Finset I) : A :=
  ∑ M ∈ X.powerset, c M

theorem coefficient_eq_on_block (c d : Finset I → A) (B : Finset I)
    (same : ∀ X ⊆ B, maskEval c X = maskEval d X)
    (M : Finset I) (hM : M ⊆ B) : c M = d M := by
  induction n : M.card using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    have smaller : ∑ U ∈ M.ssubsets, c U = ∑ U ∈ M.ssubsets, d U := by
      apply Finset.sum_congr rfl
      intro U hU
      have strict := Finset.mem_ssubsets.mp hU
      exact ih U.card (by simpa only [← n] using Finset.card_lt_card strict)
        U (strict.le.trans hM) rfl
    have total := same M hM
    unfold maskEval at total
    rw [← Finset.sum_erase_add _ c (Finset.mem_powerset_self M),
      ← Finset.sum_erase_add _ d (Finset.mem_powerset_self M)] at total
    unfold Finset.ssubsets at smaller
    rw [smaller] at total
    exact add_left_cancel total

/-- Coefficients after fixing the outside coordinates to the mask `Y`. -/
def fiberCoeff (c : Finset I → A) (Y U : Finset I) : A :=
  ∑ V ∈ Y.powerset, c (U ∪ V)

private theorem union_inter_eq_of_subsets {X Y P Q : Finset I}
    (outside : Disjoint X Y) (hP : P ⊆ X) (hQ : Q ⊆ Y) :
    (P ∪ Q) ∩ X = P := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨h, hx⟩ => h.elim id (fun hq => (Finset.disjoint_left.mp outside hx (hQ hq)).elim),
    fun hp => ⟨Or.inl hp, hP hp⟩⟩

theorem maskEval_fiber (c : Finset I → A) {X Y : Finset I} (outside : Disjoint X Y) :
    maskEval c (X ∪ Y) = maskEval (fiberCoeff c Y) X := by
  rw [maskEval, Finset.powerset_union]
  change (∑ U ∈ (X.powerset ×ˢ Y.powerset).image (fun z => z.1 ∪ z.2), c U) = _
  rw [Finset.sum_image, Finset.sum_product]
  · rfl
  · intro a ha b hb equal
    obtain ⟨haX, haY⟩ := Finset.mem_product.mp ha
    obtain ⟨hbX, hbY⟩ := Finset.mem_product.mp hb
    have left := congrArg (fun U : Finset I => U ∩ X) equal
    rw [union_inter_eq_of_subsets outside (Finset.mem_powerset.mp haX) (Finset.mem_powerset.mp haY),
      union_inter_eq_of_subsets outside (Finset.mem_powerset.mp hbX) (Finset.mem_powerset.mp hbY)] at left
    have right := congrArg (fun U : Finset I => U ∩ Y) equal
    change (a.1 ∪ a.2) ∩ Y = (b.1 ∪ b.2) ∩ Y at right
    rw [Finset.union_comm a.1 a.2, Finset.union_comm b.1 b.2,
      union_inter_eq_of_subsets outside.symm (Finset.mem_powerset.mp haY) (Finset.mem_powerset.mp haX),
      union_inter_eq_of_subsets outside.symm (Finset.mem_powerset.mp hbY) (Finset.mem_powerset.mp hbX)] at right
    exact Prod.ext left right

/-- If all fibers over `B` have degree at most `k`, no nonzero global
coefficient can use more than `k` coordinates of `B`. -/
theorem coefficient_eq_zero_of_fiber_degree (c : Finset I → A) (B : Finset I) (k : ℕ)
    (degree : ∀ Y, Disjoint B Y →
      ∃ d : Finset I → A, (∀ X ⊆ B, maskEval c (X ∪ Y) = maskEval d X) ∧
        ∀ X ⊆ B, k < X.card → d X = 0)
    (M : Finset I) (high : k < (M ∩ B).card) : c M = 0 := by
  let U := M ∩ B
  let V := M \ B
  have inside : U ⊆ B := Finset.inter_subset_right
  have zero (Y : Finset I) (hY : Y ⊆ V) : maskEval (fun T => c (U ∪ T)) Y = 0 := by
    have outside : Disjoint B Y :=
      (disjoint_sdiff_self_right : Disjoint B (M \ B)).mono_right hY
    obtain ⟨d, hd, dZero⟩ := degree Y outside
    have same : ∀ X ⊆ B, maskEval (fiberCoeff c Y) X = maskEval d X := by
      intro X hX
      rw [← maskEval_fiber c (outside.mono_left hX)]
      exact hd X hX
    exact (coefficient_eq_on_block _ _ _ same U inside).trans (dZero U inside high)
  have final := coefficient_eq_on_block (fun T => c (U ∪ T)) (fun _ => 0) V
    (fun Y hY => (zero Y hY).trans (by simp [maskEval])) V Finset.Subset.rfl
  have un : U ∪ V = M := by
    ext x
    simp [U, V]
  simpa only [un] using final

variable [Fintype I]

/-- The total degree bound is the sum of uniform fiber degree bounds on the
coordinate groups of any partition. -/
theorem total_degree_le_sum_of_fiber_degrees {J : Type*} [Fintype J] [DecidableEq J]
    (group : I → J) (c : Finset I → A) (bound : J → ℕ)
    (degree : ∀ j Y, Disjoint (Finset.univ.filter fun i => group i = j) Y →
      ∃ d : Finset I → A,
        (∀ X ⊆ Finset.univ.filter (fun i => group i = j), maskEval c (X ∪ Y) = maskEval d X) ∧
        ∀ X ⊆ Finset.univ.filter (fun i => group i = j), bound j < X.card → d X = 0)
    (M : Finset I) (nonzero : c M ≠ 0) : M.card ≤ ∑ j, bound j := by
  have each (j : J) : (M.filter fun i => group i = j).card ≤ bound j := by
    by_contra! high
    have inter : M ∩ (Finset.univ.filter fun i => group i = j) =
        M.filter fun i => group i = j := by
      ext i
      simp
    rw [← inter] at high
    exact nonzero (coefficient_eq_zero_of_fiber_degree _ _ _ (degree j) _ high)
  rw [Finset.card_eq_sum_card_fiberwise (f := group) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_le_sum fun j _ => each j

end ProductCubeDegree

#print axioms ProductCubeDegree.total_degree_le_sum_of_fiber_degrees
