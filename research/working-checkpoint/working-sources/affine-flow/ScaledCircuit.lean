import PerfectCoverTernaryRelaxations

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

export NewtonFlow (Flow use leftUse rightUse impulse)

variable {V : Type} {s : ℕ}

/-- The real max-plus model with finite signed constants and positive scales.
Inputs are indexed by the coordinate type of the target polytope. -/
inductive Gate (V : Type) (j : ℕ) where
  | input (i : V)
  | constant (c : ℝ)
  | maximum (l r : Fin j)
  | add (l r : Fin j)
  | scale (c : ℝ) (positive : 0 < c) (z : Fin j)

structure Circuit (V : Type) (s : ℕ) where
  gates : (g : Fin s) → Gate V g.val
  output : Fin s

def child (g : Fin s) (i : Fin g.val) : Fin s :=
  ⟨i.val, i.isLt.trans g.isLt⟩

theorem child_lt (g : Fin s) (i : Fin g.val) : (child g i).val < g.val := i.isLt

noncomputable def eval (C : Circuit V s) (w : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input i => w i
  | .constant c => c
  | .maximum l r => max (eval C w (child g l)) (eval C w (child g r))
  | .add l r => eval C w (child g l) + eval C w (child g r)
  | .scale c _ z => c * eval C w (child g z)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

def Circuit.leftChild (C : Circuit V s) (g : Fin s) : Option (Fin s) :=
  match C.gates g with
  | .maximum l _ | .add l _ | .scale _ _ l => some (child g l)
  | _ => none

def Circuit.rightChild (C : Circuit V s) (g : Fin s) : Option (Fin s) :=
  match C.gates g with
  | .maximum _ r | .add _ r => some (child g r)
  | _ => none

theorem left_before (C : Circuit V s) (p g : Fin s) (h : C.leftChild p = some g) :
    g.val < p.val := by
  cases op : C.gates p with
  | input i => simp [Circuit.leftChild, op] at h
  | constant c => simp [Circuit.leftChild, op] at h
  | maximum l r =>
    have same : child p l = g := by simpa [Circuit.leftChild, op] using h
    exact same ▸ child_lt p l
  | add l r =>
    have same : child p l = g := by simpa [Circuit.leftChild, op] using h
    exact same ▸ child_lt p l
  | scale c pos l =>
    have same : child p l = g := by simpa [Circuit.leftChild, op] using h
    exact same ▸ child_lt p l

theorem right_before (C : Circuit V s) (p g : Fin s) (h : C.rightChild p = some g) :
    g.val < p.val := by
  cases op : C.gates p with
  | input i => simp [Circuit.rightChild, op] at h
  | constant c => simp [Circuit.rightChild, op] at h
  | maximum l r =>
    have same : child p r = g := by simpa [Circuit.rightChild, op] using h
    exact same ▸ child_lt p r
  | add l r =>
    have same : child p r = g := by simpa [Circuit.rightChild, op] using h
    exact same ▸ child_lt p r
  | scale c pos l => simp [Circuit.rightChild, op] at h

def Circuit.isMaximum (C : Circuit V s) (g : Fin s) : Bool :=
  match C.gates g with
  | .maximum _ _ => true
  | _ => false

def Circuit.maximumGates (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter (fun g => C.isMaximum g = true)

@[simp] theorem Circuit.mem_maximumGates (C : Circuit V s) (g : Fin s) :
    g ∈ C.maximumGates ↔ C.isMaximum g = true := by
  simp [Circuit.maximumGates]

/-- Both operand occurrences are summed, including repeated operands. -/
noncomputable def incoming (C : Circuit V s) (z : Flow s) (g : Fin s) : ℝ :=
  ∑ p : Fin s,
    ((if C.leftChild p = some g then leftUse z p else 0) +
      (if C.rightChild p = some g then rightUse z p else 0))

def gateEquations (C : Circuit V s) (z : Flow s) (g : Fin s) : Prop :=
  match C.gates g with
  | .input _ | .constant _ => leftUse z g = 0 ∧ rightUse z g = 0
  | .maximum _ _ => leftUse z g + rightUse z g = use z g
  | .add _ _ => leftUse z g = use z g ∧ rightUse z g = use z g
  | .scale c _ _ => leftUse z g = c * use z g ∧ rightUse z g = 0

structure Feasible (C : Circuit V s) (root : Fin s) (z : Flow s) : Prop where
  split : ∀ g ∈ C.maximumGates, 0 ≤ leftUse z g ∧ 0 ≤ rightUse z g
  localEq : ∀ g, gateEquations C z g
  mass : ∀ g, use z g = impulse root g + incoming C z g

/-- The none coordinate records the intercept and the some coordinates record slopes. -/
noncomputable def Circuit.leafVector (C : Circuit V s) (g : Fin s) : Option V → ℝ := by
  classical
  exact match C.gates g with
  | .input i => fun t => if t = some i then 1 else 0
  | .constant c => fun t => if t = none then c else 0
  | _ => 0

noncomputable def flowPoint (C : Circuit V s) (z : Flow s) : Option V → ℝ :=
  ∑ g : Fin s, use z g • C.leafVector g

noncomputable def flowPolytope (C : Circuit V s) (root : Fin s) : Set (Option V → ℝ) :=
  flowPoint C '' {z | Feasible C root z}

noncomputable def affineEval [Fintype V] (w : V → ℝ) (p : Option V → ℝ) : ℝ :=
  p none + Polytope.weightedScore w (fun i => p (some i))

end PEqualNP.ResolutionCover.ScaledMaxPlus
