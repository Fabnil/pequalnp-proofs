import QuantizedNegationMatchingLowerBound

namespace PEqualNP.ResolutionCover.MonotoneReal

variable {U : Type} {t : ℕ}

/-- Compose every input with the same increasing affine map. Reflection
of the old circuit lets us reuse the shifted-input prefix construction. -/
theorem affine_shift_input_real [Fintype U] (D : Circuit U t) (b scale : ℝ)
    (scaleNonneg : 0 ≤ scale) :
    ∃ (v : ℕ) (E : Circuit U v), v ≤ t + 2*Fintype.card U + 1 ∧
      ∀ w : U → ℝ, E.eval w E.output = D.eval (fun i => b+scale*w i) D.output := by
  obtain ⟨v,E,size,same⟩ := reflect_shifted_input_real D.reflect (-b-scale) scale scaleNonneg
  refine ⟨v,E,size,fun w => ?_⟩
  rw [same w, eval_reflect, neg_neg]
  have samples : (fun i => -((-b-scale)+scale*(1-w i))) = fun i => b+scale*w i := by
    funext i
    ring
  rw [samples]
  rfl

end PEqualNP.ResolutionCover.MonotoneReal
