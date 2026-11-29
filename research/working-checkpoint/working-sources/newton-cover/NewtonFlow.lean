import PerfectCoverPolytopes

namespace PEqualNP.ResolutionCover.NewtonFlow

open scoped Pointwise BigOperators

variable {V : Type} {s : Nat}

/-- A monotone gate at position j. Its operands, if any, are earlier positions. -/
inductive Gate (V : Type) (j : Nat)
  | zero
  | monomial (a : V →₀ ℕ)
  | add (l r : Fin j)
  | mul (l r : Fin j)

/-- A topologically ordered DAG with one designated output. -/
structure Circuit (V : Type) (s : Nat) where
  gates : (g : Fin s) → Gate V g.val
  output : Fin s

def child (g : Fin s) (i : Fin g.val) : Fin s :=
  ⟨i.val,i.isLt.trans g.isLt⟩

theorem child_lt (g : Fin s) (i : Fin g.val) : (child g i).val < g.val := i.isLt

namespace Circuit

noncomputable def monomials (C : Circuit V s) (g : Fin s) : Set (V →₀ ℕ) :=
  match C.gates g with
  | .zero => ∅
  | .monomial a => {a}
  | .add l r => C.monomials (child g l) ∪ C.monomials (child g r)
  | .mul l r => C.monomials (child g l) + C.monomials (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

def leftChild (C : Circuit V s) (g : Fin s) : Option (Fin s) :=
  match C.gates g with
  | .add l _ | .mul l _ => some (child g l)
  | _ => none

def rightChild (C : Circuit V s) (g : Fin s) : Option (Fin s) :=
  match C.gates g with
  | .add _ r | .mul _ r => some (child g r)
  | _ => none

noncomputable def exponent (a : V →₀ ℕ) : V → ℝ := fun i => a i

noncomputable def leafExponent (C : Circuit V s) (g : Fin s) : V → ℝ :=
  match C.gates g with
  | .monomial a => exponent a
  | _ => 0

noncomputable def newton (C : Circuit V s) (g : Fin s) : Set (V → ℝ) :=
  convexHull ℝ (exponent '' C.monomials g)

end Circuit

/-- Gate usages and the usages of the two outgoing operand occurrences. -/
abbrev Flow (s : Nat) := Fin s × Fin 3 → ℝ

def use (z : Flow s) (g : Fin s) : ℝ := z (g,0)
def leftUse (z : Flow s) (g : Fin s) : ℝ := z (g,1)
def rightUse (z : Flow s) (g : Fin s) : ℝ := z (g,2)

noncomputable def incoming (C : Circuit V s) (z : Flow s) (g : Fin s) : ℝ :=
  ∑ p : Fin s,
    ((if C.leftChild p = some g then leftUse z p else 0) +
    (if C.rightChild p = some g then rightUse z p else 0))

noncomputable def impulse (root g : Fin s) : ℝ := if g = root then 1 else 0

def gateEquations (C : Circuit V s) (z : Flow s) (g : Fin s) : Prop :=
  match C.gates g with
  | .zero => use z g = 0 ∧ leftUse z g = 0 ∧ rightUse z g = 0
  | .monomial _ => leftUse z g = 0 ∧ rightUse z g = 0
  | .add _ _ => leftUse z g + rightUse z g = use z g
  | .mul _ _ => leftUse z g = use z g ∧ rightUse z g = use z g

/-- Conservation counts both operand occurrences, including when they read the same gate. -/
def Feasible (C : Circuit V s) (root : Fin s) (z : Flow s) : Prop :=
  (∀ i, 0 ≤ z i) ∧
  (∀ g, gateEquations C z g) ∧
  ∀ g, use z g = impulse root g + incoming C z g

noncomputable def flowPoint (C : Circuit V s) (z : Flow s) : V → ℝ :=
  ∑ g : Fin s, use z g • C.leafExponent g

@[simp] theorem exponent_add (a b : V →₀ ℕ) :
    Circuit.exponent (a+b) = Circuit.exponent a+Circuit.exponent b := by
  funext i
  simp [Circuit.exponent]

theorem incoming_add (C : Circuit V s) (z w : Flow s) (g : Fin s) :
    incoming C (z+w) g = incoming C z g + incoming C w g := by
  unfold incoming
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hl : C.leftChild p = some g <;> by_cases hr : C.rightChild p = some g <;>
    simp [hl,hr,leftUse,rightUse]
  ring

theorem flowPoint_add (C : Circuit V s) (z w : Flow s) :
    flowPoint C (z+w) = flowPoint C z + flowPoint C w := by
  simp [flowPoint,use,add_smul,Finset.sum_add_distrib]

@[simp] theorem incoming_zero (C : Circuit V s) (g : Fin s) : incoming C 0 g = 0 := by
  simp [incoming,leftUse,rightUse]

@[simp] theorem flowPoint_zero (C : Circuit V s) : flowPoint C 0 = 0 := by
  simp [flowPoint,use]

end PEqualNP.ResolutionCover.NewtonFlow
