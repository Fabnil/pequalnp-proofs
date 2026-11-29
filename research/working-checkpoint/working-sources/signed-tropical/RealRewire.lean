import RealCircuit

namespace PEqualNP.SignedTropical

variable {v w s j : ℕ}

/-- Specialize inputs to Boolean constants or identify them with new inputs. -/
def projectWeights (σ : Fin v → Bool ⊕ Fin w) (x : Fin w → ℝ) : Fin v → ℝ :=
  fun i => (σ i).elim (fun b => if b then 1 else 0) x

def Gate.rewire (g : Gate v j) (σ : Fin v → Bool ⊕ Fin w) : Gate w j :=
  match g with
  | .input i => (σ i).elim (fun b => .constant (if b then 1 else 0)) .input
  | .constant c => .constant c
  | .maximum l r => .maximum l r
  | .add l r => .add l r
  | .scale c positive z => .scale c positive z

def Circuit.rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) : Circuit w s :=
  ⟨fun g => (C.gates g).rewire σ,C.output⟩

@[simp] theorem Circuit.gates_rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) (g : Fin s) :
    (C.rewire σ).gates g = (C.gates g).rewire σ := rfl

@[simp] theorem Circuit.output_rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) :
    (C.rewire σ).output = C.output := rfl

@[simp] theorem Circuit.isMaximum_rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) (g : Fin s) :
    (C.rewire σ).isMaximum g = C.isMaximum g := by
  simp only [Circuit.isMaximum,Circuit.gates_rewire]
  cases C.gates g with
  | input i => cases h : σ i <;> simp [Gate.rewire,h]
  | constant _ => rfl
  | maximum _ _ => rfl
  | add _ _ => rfl
  | scale _ _ _ => rfl

@[simp] theorem Circuit.maxCount_rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) :
    (C.rewire σ).maxCount = C.maxCount := by
  simp [Circuit.maxCount,Circuit.maximumGates]

theorem eval_rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) (x : Fin w → ℝ) (g : Fin s) :
    eval (C.rewire σ) x g = eval C (projectWeights σ x) g := by
  rw [eval_step (C.rewire σ) x g,eval_step C (projectWeights σ x) g,Circuit.gates_rewire]
  cases C.gates g with
  | input i => cases h : σ i <;> simp [Gate.rewire,projectWeights,h]
  | constant _ => rfl
  | maximum l r => exact congrArg₂ max (eval_rewire C σ x (child g l)) (eval_rewire C σ x (child g r))
  | add l r => exact congrArg₂ (· + ·) (eval_rewire C σ x (child g l)) (eval_rewire C σ x (child g r))
  | scale c _ z => exact congrArg (c * ·) (eval_rewire C σ x (child g z))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem projectWeights_binary (σ : Fin v → Bool ⊕ Fin w) (x : Fin w → Bool) :
    projectWeights σ (binary x) = binary (fun i => (σ i).elim id x) := by
  funext i
  cases h : σ i <;> simp [projectWeights,binary,h]

theorem eval_rewire_binary (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) (x : Fin w → Bool)
    (g : Fin s) : eval (C.rewire σ) (binary x) g = eval C (binary (fun i => (σ i).elim id x)) g := by
  rw [eval_rewire,projectWeights_binary]

end PEqualNP.SignedTropical
