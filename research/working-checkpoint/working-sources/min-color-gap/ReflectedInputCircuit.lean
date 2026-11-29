import PoweredRelativeMatching

namespace PEqualNP.ResolutionCover.MonotoneReal

variable {U : Type} {t : ℕ}

private noncomputable def reflectGate {j : ℕ} : Gate U j → Gate U j
  | .input i => .input i
  | .constant c => .constant (-c)
  | .unary f mono i =>
    .unary (fun x => -f (-x)) (fun _ _ h => neg_le_neg (mono (neg_le_neg h))) i
  | .binary f mono l r =>
    .binary (fun x => -f (-x.1, -x.2))
      (fun _ _ h => neg_le_neg (mono ⟨neg_le_neg h.1, neg_le_neg h.2⟩)) l r

/-- Negate both the input and output of each operation to preserve monotonicity. -/
noncomputable def Circuit.reflect (D : Circuit U t) : Circuit U t where
  gates g := reflectGate (D.gates g)
  output := D.output

theorem eval_reflect (D : Circuit U t) (w : U → ℝ) (g : Fin t) :
    D.reflect.eval w g = -(D.eval (fun i => -(w i)) g) := by
  have gate : D.reflect.gates g = reflectGate (D.gates g) := rfl
  rw [D.reflect.eval_step w g, D.eval_step _ g, gate]
  cases D.gates g with
  | input i => simp only [reflectGate, neg_neg]
  | constant _ => rfl
  | unary f mono i =>
    change -f (-(D.reflect.eval w (child g i))) = -(f (D.eval _ (child g i)))
    rw [eval_reflect D w (child g i), neg_neg]
  | binary f mono l r =>
    change -f (-(D.reflect.eval w (child g l)), -(D.reflect.eval w (child g r))) =
      -(f (D.eval _ (child g l), D.eval _ (child g r)))
    rw [eval_reflect D w (child g l), eval_reflect D w (child g r), neg_neg, neg_neg]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

private noncomputable def reflectedArgument (b scale z : ℝ) : ℝ :=
  -(b + scale * (1 - z))

private theorem monotone_reflectedArgument (b scale : ℝ) (nonneg : 0 ≤ scale) :
    Monotone (reflectedArgument b scale) := by
  intro x y xy
  exact neg_le_neg (add_le_add (le_refl b) (mul_le_mul_of_nonneg_left (sub_le_sub_left xy 1) nonneg))

private noncomputable def reflectedArguments [Fintype U] (b scale : ℝ) (nonneg : 0 ≤ scale) :
    Circuit U (Fintype.card U + 1 + Fintype.card U) where
  gates := Fin.addCases (motive := fun g => Gate U g.val) (inputAndZero (V := U)).gates
    (fun i => .unary (reflectedArgument b scale) (monotone_reflectedArgument b scale nonneg)
      (Fin.castAdd i.val (inputNode U ((Fintype.equivFin U).symm i))))
  output := Fin.castAdd (Fintype.card U) (inputAndZero (V := U)).output

private noncomputable def reflectedInputTap [Fintype U] (u : U) :
    Fin (Fintype.card U + 1 + Fintype.card U) :=
  Fin.natAdd (Fintype.card U + 1) (Fintype.equivFin U u)

private theorem eval_reflectedArgument [Fintype U] (b scale : ℝ) (nonneg : 0 ≤ scale)
    (w : U → ℝ) (u : U) :
    (reflectedArguments b scale nonneg).eval w (reflectedInputTap u) = reflectedArgument b scale (w u) := by
  let P := reflectedArguments (U := U) b scale nonneg
  have gate : P.gates (reflectedInputTap u) = .unary (reflectedArgument b scale)
      (monotone_reflectedArgument b scale nonneg)
      (Fin.castAdd (Fintype.equivFin U u).val (inputNode U u)) := by
    simp only [P, reflectedArguments, reflectedInputTap, Fin.addCases_right, Equiv.symm_apply_apply]
  have raw : P.gates (Fin.castAdd (Fintype.card U) (inputNode U u)) = .input u := by
    simp only [P, reflectedArguments, Fin.addCases_left]
    simp [inputAndZero, inputNode]
  change P.eval w (reflectedInputTap u) = _
  rw [P.eval_step w (reflectedInputTap u), gate]
  change reflectedArgument b scale (P.eval w (Fin.castAdd (Fintype.card U) (inputNode U u))) = _
  rw [P.eval_step w _, raw]

theorem reflect_shifted_input_real [Fintype U] (D : Circuit U t) (b scale : ℝ)
    (scaleNonneg : 0 ≤ scale) :
    ∃ (v : ℕ) (E : Circuit U v), v ≤ t + 2*Fintype.card U + 1 ∧
      ∀ w : U → ℝ, E.eval w E.output = -(D.eval (fun i => b + scale*(1 - w i)) D.output) := by
  let P := reflectedArguments (U := U) b scale scaleNonneg
  refine ⟨_, D.reflect.withInputPrefix P reflectedInputTap, by omega, fun w => ?_⟩
  change (D.reflect.withInputPrefix P reflectedInputTap).eval w
    (Fin.natAdd (Fintype.card U + 1 + Fintype.card U) D.output) = _
  rw [eval_withInputPrefix, eval_reflect]
  have weights : (fun i => -(P.eval w (reflectedInputTap i))) = fun i => b + scale*(1 - w i) := by
    funext i
    change -((reflectedArguments b scale scaleNonneg).eval w (reflectedInputTap i)) = _
    rw [eval_reflectedArgument, reflectedArgument, neg_neg]
  rw [weights]

/-- A monotone circuit can exchange complemented binary inputs and negated output
after a nonnegative affine change of the input weights. -/
theorem reflect_shifted_input [Fintype U] (D : Circuit U t) (b scale : ℝ) (scaleNonneg : 0 ≤ scale) :
    ∃ (v : ℕ) (E : Circuit U v), v ≤ t + 2*Fintype.card U + 1 ∧
      ∀ x : U → Bool, E.eval (binary x) E.output =
        -(D.eval (fun u => b + scale*bitValue (!(x u))) D.output) := by
  obtain ⟨v, E, size, correct⟩ := reflect_shifted_input_real D b scale scaleNonneg
  refine ⟨v, E, size, fun x => ?_⟩
  rw [correct]
  have weights : (fun i => b + scale*(1 - binary x i)) = fun i => b + scale*bitValue (!(x i)) := by
    funext i
    cases bit : x i <;> simp [binary, bitValue, bit]
  rw [weights]

end PEqualNP.ResolutionCover.MonotoneReal
