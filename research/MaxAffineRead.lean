import MaxAffinePaths

namespace PEqualNP.ResolutionCover.ExplicitReal

open scoped BigOperators

variable {V : Type} {s : ℕ}

private theorem sum_map_le_of_le {A : Type*} (xs : List A) (f h : A → ℝ)
    (ordered : ∀ a ∈ xs, f a ≤ h a) : (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons a tail ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (ordered a List.mem_cons_self)
      (ih (fun b hb => ordered b (List.mem_cons_of_mem _ hb)))

private theorem eval_affine_le_of_children (C : Circuit V s) (high w : V → ℝ) (g : Fin s)
    {bias : ℚ} {terms : List (Fin g.val × Weight)} (shape : C.gates g = .affine bias terms)
    (ordered : ∀ a ∈ terms, eval C high (child g a.1) ≤ eval C w (child g a.1)) :
    eval C high g ≤ eval C w g := by
  conv_lhs => rw [eval,shape]
  conv_rhs => rw [eval,shape]
  apply add_le_add le_rfl
  apply sum_map_le_of_le
  intro a member
  have nonnegative : (0:ℝ) ≤ (a.2.val:ℝ) := by exact_mod_cast a.2.property
  exact mul_le_mul_of_nonneg_left (ordered a member) nonnegative

/-- Fixing at most 2^d input coordinates maintains the value at the chosen
input as a lower bound, where d is the affine depth. -/
theorem exists_affine_read_certificate (C : Circuit V s) (admissible : BinaryMaxAffine C)
    (high : V → ℝ) (g : Fin s) :
    ∃ S : Finset V, S.card ≤ 2^(affineDepth C g) ∧
      ∀ w, (∀ v ∈ S, w v = high v) → eval C high g ≤ eval C w g := by
  classical
  cases shape : C.gates g
  case input v =>
    refine ⟨{v},?_,?_⟩
    · simp [affineDepth_input C g shape]
    · intro w agree
      conv_lhs => rw [eval,shape]
      conv_rhs => rw [eval,shape]
      exact (agree v (Finset.mem_singleton_self v)).symm.le
  case affine bias terms =>
    have arity : terms.length ≤ 2 := by simpa [shape,Gate.IsBinaryMaxAffine] using admissible g
    have parts (i : Fin terms.length) :=
      exists_affine_read_certificate C admissible high (child g (terms.get i).1)
    choose support cost retains using parts
    let S := Finset.univ.biUnion support
    let d := affineDepth C g - 1
    have full : affineDepth C g = d+1 := by
      have positive := affineDepth_affine_pos C g shape
      dsimp [d]
      omega
    have childBound (i : Fin terms.length) : (support i).card ≤ 2^d := by
      have strict := affineDepth_affine_child_lt C g shape (List.get_mem terms i)
      have shallow : affineDepth C (child g (terms.get i).1) ≤ d := by omega
      exact (cost i).trans (Nat.pow_le_pow_right (by decide) shallow)
    have limited : S.card ≤ 2^(affineDepth C g) := calc
      _ ≤ ∑ i, (support i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin terms.length, 2^d := Finset.sum_le_sum fun i _ => childBound i
      _ = terms.length * 2^d := by simp
      _ ≤ 2*2^d := Nat.mul_le_mul_right _ arity
      _ = _ := by rw [full,pow_succ,Nat.mul_comm]
    refine ⟨S,limited,?_⟩
    intro w agree
    apply eval_affine_le_of_children C high w g shape
    intro a member
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
    exact retains i w fun v hv => agree v (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩)
  case maximum a b =>
    have winner : ∃ i : Fin g.val, affineDepth C (child g i) ≤ affineDepth C g ∧
        eval C high g = eval C high (child g i) ∧
        ∀ w, eval C w (child g i) ≤ eval C w g := by
      rcases le_total (eval C high (child g a)) (eval C high (child g b)) with ab | ba
      · refine ⟨b,?_,?_,?_⟩
        · rw [affineDepth_maximum C g shape]
          exact le_max_right _ _
        · conv_lhs => rw [eval,shape]
          exact max_eq_right ab
        · intro w
          conv_rhs => rw [eval,shape]
          exact le_max_right _ _
      · refine ⟨a,?_,?_,?_⟩
        · rw [affineDepth_maximum C g shape]
          exact le_max_left _ _
        · conv_lhs => rw [eval,shape]
          exact max_eq_left ba
        · intro w
          conv_rhs => rw [eval,shape]
          exact le_max_left _ _
    obtain ⟨i,shallow,attains,dominates⟩ := winner
    obtain ⟨S,cost,retains⟩ := exists_affine_read_certificate C admissible high (child g i)
    exact ⟨S,cost.trans (Nat.pow_le_pow_right (by decide) shallow),
      fun w agree => attains.le.trans ((retains w agree).trans (dominates w))⟩
  all_goals
    have impossible := admissible g
    simp [shape,Gate.IsBinaryMaxAffine] at impossible
termination_by g.val
decreasing_by all_goals exact child_lt _ _

end PEqualNP.ResolutionCover.ExplicitReal
