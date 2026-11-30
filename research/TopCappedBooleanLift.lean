import TopCappedRails

namespace PEqualNP.ResolutionCover.ExplicitReal.MaxAffineLift

open BooleanLift (tappedBits decodeWeights)
open MonotoneReal (bitValue)
open RationalSimulation (DescriptionBound)
open PEqualNP.MetaComplexity (HasCircuitSize)
open scoped BigOperators

/-- The capped rails lift any Boolean circuit on the rank-q input slice.
At every binary input, including the upper corner, the output remains a bit. -/
theorem exists_top_capped_boolean_lift {V : Type} [Fintype V] {n g : ℕ}
    (taps : Fin n → Bool ⊕ V) {f : (Fin n → Bool) → Bool}
    (small : HasCircuitSize n f g) (q : ℕ) (qCap : q ≤ Fintype.card V) :
    ∃ (s : ℕ) (C : Circuit V s), BinaryMaxAffine C ∧ IntegralUnitParameters C 1 ∧
      DescriptionBound C (TopCappedRails.budget (Fintype.card V)+8*g) ∧
      (∀ w, (∀ v, w v=1 ∨ w v=2) → (∑ v, w v)=((Fintype.card V+q:ℕ):ℝ) →
        eval C w C.output = bitValue (f (tappedBits taps (decodeWeights w)))) ∧
      ∀ w, (∀ v, w v=1 ∨ w v=2) → eval C w C.output=0 ∨ eval C w C.output=1 := by
  let P := TopCappedRails.build V q qCap
  let pos (i : Fin n) := (taps i).elim (fun b => if b then P.one else P.zero) P.pos
  let neg (i : Fin n) := (taps i).elim (fun b => if b then P.zero else P.one) P.neg
  obtain ⟨s,C,shape,integral,cost,evals,bits⟩ := exists_boolean_lift_from_rails
    P.C pos neg P.zero small P.shape P.integral (by decide) P.description P.eval_zero
  refine ⟨s,C,shape,integral,cost,?_,?_⟩
  · intro w binary total
    apply evals
    intro i
    cases h : taps i with
    | inl b =>
      cases b <;> simp [pos,neg,h,tappedBits,bitValue,P.eval_zero,P.eval_one]
    | inr v =>
      have lit : (w v-1 = bitValue (decodeWeights w v)) ∧
          (2-w v = bitValue (!(decodeWeights w v))) := by
        rcases binary v with one | two
        · norm_num [decodeWeights,bitValue,one]
        · norm_num [decodeWeights,bitValue,two]
      simpa [pos,neg,h,tappedBits,P.eval_pos,P.eval_neg w binary total] using lit
  · intro w binary
    apply bits
    intro i
    cases h : taps i with
    | inl b =>
      cases b <;> simp [pos,neg,h,P.eval_zero,P.eval_one]
    | inr v =>
      have positive : w v-1=0 ∨ w v-1=1 := by
        rcases binary v with one | two
        · norm_num [one]
        · norm_num [two]
      exact ⟨by simpa [pos,h,P.eval_pos] using positive,
        by simpa [neg,h] using P.eval_neg_binary w binary v⟩

end PEqualNP.ResolutionCover.ExplicitReal.MaxAffineLift
