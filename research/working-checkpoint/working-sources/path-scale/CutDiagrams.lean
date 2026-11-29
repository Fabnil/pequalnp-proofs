import CutForms

namespace PEqualNP.ResolutionCover.PathScale

variable {V : Type} {s : ℕ} {gates : Finset (Fin s)}

/-- A bipartite affine cut at each of the counted minima, in topological
order. Operands can read only earlier minima. -/
structure Diagram (V : Type) {s : ℕ} (gates : Finset (Fin s)) where
  left : ↥gates → CutForm V ↥gates
  right : ↥gates → CutForm V ↥gates
  output : CutForm V ↥gates

noncomputable def Diagram.gateValue [Fintype V] (D : Diagram V gates)
    (x : V → Bool) (g : ↥gates) : ℝ :=
  let prior := fun h : ↥gates =>
    if h.val.val < g.val.val then D.gateValue x h else 0
  min ((D.left g).eval x prior) ((D.right g).eval x prior)
termination_by g.val.val

noncomputable def Diagram.earlierValues [Fintype V] (D : Diagram V gates)
    (x : V → Bool) (g : ↥gates) (h : ↥gates) : ℝ :=
  if h.val.val < g.val.val then D.gateValue x h else 0

theorem Diagram.gateValue_eq [Fintype V] (D : Diagram V gates) (x : V → Bool) (g : ↥gates) :
    D.gateValue x g =
      min ((D.left g).eval x (D.earlierValues x g)) ((D.right g).eval x (D.earlierValues x g)) := by
  rw [gateValue]
  rfl

noncomputable def Diagram.eval [Fintype V] (D : Diagram V gates) (x : V → Bool) : ℝ :=
  D.output.eval x (D.gateValue x)

theorem Diagram.gateValue_nonneg [Fintype V] (D : Diagram V gates) (x : V → Bool)
    (g : ↥gates) : 0 ≤ D.gateValue x g := by
  rw [gateValue_eq]
  have available (h : ↥gates) : 0 ≤ D.earlierValues x g h := by
    unfold earlierValues
    split
    · rename_i earlier
      exact D.gateValue_nonneg x h
    · exact le_rfl
  exact le_min ((D.left g).eval_nonneg x _ available) ((D.right g).eval_nonneg x _ available)
termination_by g.val.val

theorem Diagram.earlierValues_nonneg [Fintype V] (D : Diagram V gates) (x : V → Bool)
    (g h : ↥gates) : 0 ≤ D.earlierValues x g h := by
  unfold earlierValues
  split
  · exact D.gateValue_nonneg x h
  · exact le_rfl

structure Diagram.Compatible (D : Diagram V gates) (scale : ↥gates → ℝ) (ρ : ℝ) : Prop where
  positive : ∀ h, 0 < scale h
  left : ∀ g, (D.left g).rescalesBetween (scale g) scale ρ
  right : ∀ g, (D.right g).rescalesBetween (scale g) scale ρ
  output : D.output.rescalesBetween 1 scale ρ

noncomputable def Diagram.rescaleCap (D : Diagram V gates) (T : ℝ) (cutoff : 0 ≤ T)
    (scale : ↥gates → ℝ) (positive : ∀ h, 0 < scale h) : Diagram V gates where
  left g := (D.left g).rescaleCap T (scale g) cutoff (positive g).le scale positive
  right g := (D.right g).rescaleCap T (scale g) cutoff (positive g).le scale positive
  output := D.output.rescaleCap T 1 cutoff zero_le_one scale positive

private theorem mul_min_nonneg_left {factor : ℝ} (nonneg : 0 ≤ factor) (x y : ℝ) :
    factor*min x y = min (factor*x) (factor*y) := by
  rcases le_total x y with order | order
  · rw [min_eq_left order, min_eq_left (mul_le_mul_of_nonneg_left order nonneg)]
  · rw [min_eq_right order, min_eq_right (mul_le_mul_of_nonneg_left order nonneg)]

/-- The normalization preserves the clipped output on every Boolean input.
The scale hypotheses concern only dependencies between computed minima. -/
theorem Diagram.cap_rescale_eq [Fintype V] (D : Diagram V gates) (T ρ : ℝ) (cutoff : 0 ≤ T)
    (scale : ↥gates → ℝ) (compat : D.Compatible scale ρ) (x : V → Bool) :
    cap T (D.eval x) = cap T ((D.rescaleCap T cutoff scale compat.positive).eval x) := by
  let K := D.rescaleCap T cutoff scale compat.positive
  have agrees : ∀ g : ↥gates, cap T (scale g * D.gateValue x g) = cap T (K.gateValue x g) := by
    suffices ∀ i : ℕ, ∀ g : ↥gates, g.val.val = i →
        cap T (scale g * D.gateValue x g) = cap T (K.gateValue x g) by
      exact fun g => this g.val.val g rfl
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro g index
      have earlier (h : ↥gates) :
          cap T (scale h * D.earlierValues x g h) = cap T (K.earlierValues x g h) := by
        by_cases seen : h.val.val < g.val.val
        · simpa only [earlierValues, ite_eq_left seen] using ih h.val.val (index ▸ seen) h rfl
        · simp only [earlierValues, ite_eq_right seen, mul_zero]
      rw [gateValue_eq D, gateValue_eq K, mul_min_nonneg_left (compat.positive g).le, cap_min, cap_min]
      have left := (D.left g).cap_rescale_eq T (scale g) ρ cutoff (compat.positive g).le
        scale compat.positive (compat.left g) x _ _ (D.earlierValues_nonneg x g)
        (K.earlierValues_nonneg x g) earlier
      have right := (D.right g).cap_rescale_eq T (scale g) ρ cutoff (compat.positive g).le
        scale compat.positive (compat.right g) x _ _ (D.earlierValues_nonneg x g)
        (K.earlierValues_nonneg x g) earlier
      exact congrArg₂ min left right
  change cap T (D.output.eval x (D.gateValue x)) =
    cap T ((D.output.rescaleCap T 1 cutoff zero_le_one scale compat.positive).eval x (K.gateValue x))
  simpa only [one_mul] using D.output.cap_rescale_eq T 1 ρ cutoff zero_le_one
    scale compat.positive compat.output x _ _ (D.gateValue_nonneg x) (K.gateValue_nonneg x) agrees

theorem Diagram.eval_rescale_eq_of_lt [Fintype V] (D : Diagram V gates) (T ρ : ℝ) (cutoff : 0 ≤ T)
    (scale : ↥gates → ℝ) (compat : D.Compatible scale ρ) (x : V → Bool) (small : D.eval x < T) :
    (D.rescaleCap T cutoff scale compat.positive).eval x = D.eval x := by
  have saturated := D.cap_rescale_eq T ρ cutoff scale compat x
  let K := D.rescaleCap T cutoff scale compat.positive
  have smallK : K.eval x ≤ T := by
    by_contra! large
    change min T (D.eval x) = min T (K.eval x) at saturated
    rw [min_eq_right small.le, min_eq_left large.le] at saturated
    exact (ne_of_lt small) saturated
  change min T (D.eval x) = min T (K.eval x) at saturated
  rw [min_eq_right small.le, min_eq_right smallK] at saturated
  exact saturated.symm

end PEqualNP.ResolutionCover.PathScale
