import ExplicitRealBasis

namespace PEqualNP.ResolutionCover.ExplicitReal

variable {V : Type} {s j : ℕ}

/-- Inputs, affine gates with at most two references, and binary maximum. -/
def Gate.IsBinaryMaxAffine : Gate V j → Prop
  | .input _ => True
  | .affine _ terms => terms.length ≤ 2
  | .maximum _ _ => True
  | _ => False

def BinaryMaxAffine (C : Circuit V s) : Prop := ∀ g, (C.gates g).IsBinaryMaxAffine

def Gate.isMaximum : Gate V j → Bool
  | .maximum _ _ => true
  | _ => false

/-- On a binary max-affine circuit, count the affine gates on a longest
dependency path ending at the specified gate. -/
noncomputable def affineDepth (C : Circuit V s) (g : Fin s) : ℕ :=
  match C.gates g with
  | .affine _ terms => (terms.toFinset.sup (fun a => affineDepth C (child g a.1))) + 1
  | .maximum a b => max (affineDepth C (child g a)) (affineDepth C (child g b))
  | _ => 0
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem affineDepth_input (C : Circuit V s) (g : Fin s) {v : V}
    (shape : C.gates g = .input v) : affineDepth C g = 0 := by
  rw [affineDepth,shape]

theorem affineDepth_affine (C : Circuit V s) (g : Fin s)
    {bias : ℚ} {terms : List (Fin g.val × Weight)} (shape : C.gates g = .affine bias terms) :
    affineDepth C g = (terms.toFinset.sup (fun a => affineDepth C (child g a.1))) + 1 := by
  conv_lhs => rw [affineDepth,shape]

theorem affineDepth_maximum (C : Circuit V s) (g : Fin s) {a b : Fin g.val}
    (shape : C.gates g = .maximum a b) :
    affineDepth C g = max (affineDepth C (child g a)) (affineDepth C (child g b)) := by
  conv_lhs => rw [affineDepth,shape]

theorem affineDepth_affine_pos (C : Circuit V s) (g : Fin s)
    {bias : ℚ} {terms : List (Fin g.val × Weight)} (shape : C.gates g = .affine bias terms) :
    0 < affineDepth C g := by
  rw [affineDepth_affine C g shape]
  exact Nat.zero_lt_succ _

theorem affineDepth_affine_child_lt (C : Circuit V s) (g : Fin s)
    {bias : ℚ} {terms : List (Fin g.val × Weight)} (shape : C.gates g = .affine bias terms)
    {a : Fin g.val × Weight} (member : a ∈ terms) :
    affineDepth C (child g a.1) < affineDepth C g := by
  rw [affineDepth_affine C g shape]
  exact Nat.lt_succ_of_le (Finset.le_sup
    (f := fun term : Fin g.val × Weight => affineDepth C (child g term.1))
    (List.mem_toFinset.mpr member))

/-- The distinct boundary gates seen after expanding only maximum gates. -/
def maxLeaves (C : Circuit V s) (g : Fin s) : Finset (Fin s) :=
  match C.gates g with
  | .maximum a b => maxLeaves C (child g a) ∪ maxLeaves C (child g b)
  | _ => {g}
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem maxLeaves_properties (C : Circuit V s) (g : Fin s) {leaf : Fin s}
    (member : leaf ∈ maxLeaves C g) :
    (C.gates leaf).isMaximum = false ∧ leaf ≤ g ∧ affineDepth C leaf ≤ affineDepth C g := by
  cases shape : C.gates g
  case maximum a b =>
    rw [maxLeaves,shape,Finset.mem_union] at member
    rw [affineDepth_maximum C g shape]
    rcases member with left | right
    · obtain ⟨nonmax,index,depth⟩ := maxLeaves_properties C (child g a) left
      exact ⟨nonmax,index.trans (child_lt g a).le,depth.trans (le_max_left _ _)⟩
    · obtain ⟨nonmax,index,depth⟩ := maxLeaves_properties C (child g b) right
      exact ⟨nonmax,index.trans (child_lt g b).le,depth.trans (le_max_right _ _)⟩
  all_goals
    rw [maxLeaves,shape,Finset.mem_singleton] at member
    subst leaf
    exact ⟨by simp [shape,Gate.isMaximum],le_rfl,le_rfl⟩
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem maxLeaves_nonmax (C : Circuit V s) (g : Fin s) {leaf : Fin s}
    (member : leaf ∈ maxLeaves C g) : (C.gates leaf).isMaximum = false :=
  (maxLeaves_properties C g member).1

theorem maxLeaves_index_le (C : Circuit V s) (g : Fin s) {leaf : Fin s}
    (member : leaf ∈ maxLeaves C g) : leaf ≤ g :=
  (maxLeaves_properties C g member).2.1

theorem maxLeaves_depth_le (C : Circuit V s) (g : Fin s) {leaf : Fin s}
    (member : leaf ∈ maxLeaves C g) : affineDepth C leaf ≤ affineDepth C g :=
  (maxLeaves_properties C g member).2.2

theorem maxLeaves_card_le (C : Circuit V s) (g : Fin s) : (maxLeaves C g).card ≤ s := by
  simpa using Finset.card_le_card (Finset.subset_univ (maxLeaves C g))

theorem maxLeaves_eval_le (C : Circuit V s) (w : V → ℝ) (g : Fin s) {leaf : Fin s}
    (member : leaf ∈ maxLeaves C g) : eval C w leaf ≤ eval C w g := by
  cases shape : C.gates g
  case maximum a b =>
    rw [maxLeaves,shape,Finset.mem_union] at member
    conv_rhs => rw [eval,shape]
    rcases member with left | right
    · exact (maxLeaves_eval_le C w (child g a) left).trans (le_max_left _ _)
    · exact (maxLeaves_eval_le C w (child g b) right).trans (le_max_right _ _)
  all_goals
    rw [maxLeaves,shape,Finset.mem_singleton] at member
    subst leaf
    exact le_rfl
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- At every input, some boundary gate attains the value of the maximum component. -/
theorem exists_maxLeaf_eval_eq (C : Circuit V s) (w : V → ℝ) (g : Fin s) :
    ∃ leaf ∈ maxLeaves C g, eval C w leaf = eval C w g := by
  cases shape : C.gates g
  case maximum a b =>
    rcases le_total (eval C w (child g a)) (eval C w (child g b)) with ab | ba
    · obtain ⟨leaf,member,eq⟩ := exists_maxLeaf_eval_eq C w (child g b)
      refine ⟨leaf,?_,?_⟩
      · rw [maxLeaves,shape]
        exact Finset.mem_union.mpr (.inr member)
      · conv_rhs => rw [eval,shape]
        exact eq.trans (max_eq_right ab).symm
    · obtain ⟨leaf,member,eq⟩ := exists_maxLeaf_eval_eq C w (child g a)
      refine ⟨leaf,?_,?_⟩
      · rw [maxLeaves,shape]
        exact Finset.mem_union.mpr (.inl member)
      · conv_rhs => rw [eval,shape]
        exact eq.trans (max_eq_left ba).symm
  all_goals
    refine ⟨g,?_,rfl⟩
    rw [maxLeaves,shape]
    exact Finset.mem_singleton_self _
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem maxLeaves_nonempty (C : Circuit V s) (g : Fin s) : (maxLeaves C g).Nonempty := by
  obtain ⟨leaf,member,_⟩ := exists_maxLeaf_eval_eq C (fun _ => 0) g
  exact ⟨leaf,member⟩

end PEqualNP.ResolutionCover.ExplicitReal
