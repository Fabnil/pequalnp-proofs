import MinPlusCircuit

namespace PEqualNP.ResolutionCover.MinPlus

variable {V : Type} {s : ℕ}

/-- Multiply the value of every constant gate by the same natural scale. -/
def Circuit.scaleConstants (C : Circuit V s) (scale : ℕ) : Circuit V s where
  gates g := match C.gates g with
    | .constant a => .constant (scale*a)
    | gate => gate
  output := C.output

@[simp] theorem Circuit.scaleConstants_output (C : Circuit V s) (scale : ℕ) :
    (C.scaleConstants scale).output = C.output := rfl

@[simp] theorem Circuit.scaleConstants_one (C : Circuit V s) : C.scaleConstants 1 = C := by
  cases C with
  | mk gates output =>
    apply congrArg (fun gs : (g : Fin s) → Gate V g.val => Circuit.mk gs output)
    funext g
    cases source : gates g <;> simp [source]

noncomputable def Circuit.evalScaled (C : Circuit V s) (scale : ℕ) (x : V → ℝ) (g : Fin s) : ℝ :=
  (C.scaleConstants scale).eval x g

@[simp] theorem Circuit.evalScaled_one (C : Circuit V s) (x : V → ℝ) (g : Fin s) :
    C.evalScaled 1 x g = C.eval x g := by simp [Circuit.evalScaled]

theorem Circuit.evalScaled_eq_def (C : Circuit V s) (scale : ℕ) (x : V → ℝ) (g : Fin s) :
    C.evalScaled scale x g = match C.gates g with
      | .input v => x v
      | .constant a => ((scale*a : ℕ) : ℝ)
      | .minimum l r => min (C.evalScaled scale x (child g l)) (C.evalScaled scale x (child g r))
      | .add l r => C.evalScaled scale x (child g l) + C.evalScaled scale x (child g r) := by
  rw [Circuit.evalScaled, Circuit.eval.eq_def]
  cases source : C.gates g <;> simp [Circuit.scaleConstants, Circuit.evalScaled, source]

/-- Scaling the inputs and the constants together scales every gate value. -/
theorem Circuit.evalScaled_mul_input (C : Circuit V s) (scale : ℕ) (x : V → ℝ) (g : Fin s) :
    C.evalScaled scale (fun v => (scale : ℝ)*x v) g = (scale : ℝ)*C.eval x g := by
  have earlier (a : Fin g.val) := C.evalScaled_mul_input scale x (child g a)
  rw [Circuit.evalScaled_eq_def, Circuit.eval.eq_def C x g]
  cases source : C.gates g with
  | input v => rfl
  | constant a => exact Nat.cast_mul _ _
  | minimum l r =>
    have castNonneg : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
    simp only [earlier l, earlier r, mul_min_of_nonneg _ _ castNonneg]
  | add l r => simp only [earlier l, earlier r, mul_add]
termination_by g.val
decreasing_by exact child_lt _ _

end PEqualNP.ResolutionCover.MinPlus
