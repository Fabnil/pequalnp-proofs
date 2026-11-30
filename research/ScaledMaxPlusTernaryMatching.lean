import PerfectCoverTernaryRelaxations

/-!
# Ternary costs for scaled max-plus with signed constants

The circuit model adapts the real gates from SignedTropicalPerfectMatching to
an arbitrary coordinate type. A gate-use flow gives affine forms of the input
weights. Its formulation has two inequalities per maximum gate, one for each
choice of operand. The flow with an optimal choice at each maximum attains the
circuit value, including with shared or repeated operands.

For each perfect matching, its binary mask and its double, together with the
zero input, force an attaining affine form to have intercept zero. The slopes
then define a relaxation satisfying the earlier ternary objective tests. This
gives a maximum-gate lower bound on the same sparse high-girth boards.
-/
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

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open Polytope (LinearFormulation readCoordinates)
open scoped BigOperators

variable {V : Type} {s : Nat}

private noncomputable def incomingLinear (C : Circuit V s) (g : Fin s) :
    Flow s →ₗ[ℝ] ℝ :=
  ∑ p : Fin s,
    ((if C.leftChild p = some g then (LinearMap.proj (p, 1) : Flow s →ₗ[ℝ] ℝ) else 0) +
     (if C.rightChild p = some g then (LinearMap.proj (p, 2) : Flow s →ₗ[ℝ] ℝ) else 0))

@[simp] private theorem incomingLinear_apply (C : Circuit V s) (g : Fin s) (z : Flow s) :
    incomingLinear C g z = incoming C z g := by
  simp only [incomingLinear, incoming, LinearMap.sum_apply, LinearMap.add_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp [leftUse, rightUse]

private noncomputable def localLinear (C : Circuit V s) (g : Fin s) (j : Fin 2) :
    Flow s →ₗ[ℝ] ℝ :=
  let u : Flow s →ₗ[ℝ] ℝ := LinearMap.proj (g, 0)
  let l : Flow s →ₗ[ℝ] ℝ := LinearMap.proj (g, 1)
  let r : Flow s →ₗ[ℝ] ℝ := LinearMap.proj (g, 2)
  match C.gates g with
  | .input _ | .constant _ => if j = 0 then l else r
  | .maximum _ _ => if j = 0 then l + r - u else 0
  | .add _ _ => if j = 0 then l - u else r - u
  | .scale c _ _ => if j = 0 then l - c • u else r

private theorem localLinear_iff (C : Circuit V s) (z : Flow s) (g : Fin s) :
    (∀ j, localLinear C g j z = 0) ↔ gateEquations C z g := by
  constructor
  · intro h
    have at0 := h 0
    have at1 := h 1
    cases hg : C.gates g <;>
      simp_all [localLinear, gateEquations, sub_eq_zero, use, leftUse, rightUse, smul_eq_mul]
  · intro h j
    fin_cases j <;> cases hg : C.gates g <;>
      simp_all [localLinear, gateEquations, use, leftUse, rightUse, smul_eq_mul]

private noncomputable def inequality (C : Circuit V s) (i : ↥(C.maximumGates) × Fin 2) :
    Flow s →ᵃ[ℝ] ℝ :=
  (-LinearMap.proj (i.1.val, i.2.succ) : Flow s →ₗ[ℝ] ℝ).toAffineMap

private noncomputable def equation (C : Circuit V s) (root : Fin s)
    (i : Fin s × Option (Fin 2)) : Flow s →ᵃ[ℝ] ℝ :=
  match i.2 with
  | none =>
    (LinearMap.proj (i.1, 0) - incomingLinear C i.1).toAffineMap -
      AffineMap.const ℝ (Flow s) (impulse root i.1)
  | some j => (localLinear C i.1 j).toAffineMap

private noncomputable def projectionLinear (C : Circuit V s) : Flow s →ₗ[ℝ] (Option V → ℝ) :=
  ∑ g : Fin s, (LinearMap.proj (g, 0)).smulRight (C.leafVector g)

@[simp] private theorem projectionLinear_apply (C : Circuit V s) (z : Flow s) :
    projectionLinear C z = flowPoint C z := by
  simp [projectionLinear, flowPoint, use]

private theorem affineFeasible_iff (C : Circuit V s) (root : Fin s) (z : Flow s) :
    ((∀ i, inequality C i z ≤ 0) ∧ ∀ j, equation C root j z = 0) ↔ Feasible C root z := by
  constructor
  · rintro ⟨inequalities, equations⟩
    have split (g : Fin s) (hg : g ∈ C.maximumGates) :
        0 ≤ leftUse z g ∧ 0 ≤ rightUse z g := by
      refine ⟨?_, ?_⟩
      · simpa [inequality, leftUse] using inequalities (⟨g, hg⟩, 0)
      · simpa [inequality, rightUse] using inequalities (⟨g, hg⟩, 1)
    have localOK (g : Fin s) : gateEquations C z g :=
      (localLinear_iff C z g).mp (fun j => equations (g, some j))
    have mass (g : Fin s) : use z g = impulse root g + incoming C z g := by
      have h := equations (g, none)
      simp [equation] at h
      unfold use
      linarith
    exact ⟨split, localOK, mass⟩
  · rintro ⟨split, localOK, mass⟩
    constructor
    · rintro ⟨g, j⟩
      have nonnegative := split g.val g.property
      fin_cases j
      · simpa [inequality, leftUse] using nonnegative.1
      · simpa [inequality, rightUse] using nonnegative.2
    · rintro ⟨g, j⟩
      cases j with
      | none =>
        have h := mass g
        simp [equation]
        unfold use at h
        linarith
      | some j => exact (localLinear_iff C z g).mpr (localOK g) j

-- Transport the flow coordinates and constraint indices to the formulation's Fin types.
private noncomputable def reindexFormulation
    {I J W : Type} [Fintype I] [Fintype J] [Fintype W] {P : Set (Option V → ℝ)}
    (ineq : I → (W → ℝ) →ᵃ[ℝ] ℝ) (eqs : J → (W → ℝ) →ᵃ[ℝ] ℝ)
    (project : (W → ℝ) →ᵃ[ℝ] (Option V → ℝ))
    (same : project '' {z | (∀ i, ineq i z ≤ 0) ∧ ∀ j, eqs j z = 0} = P) :
    LinearFormulation P (Fintype.card I) := by
  let wires := Fintype.equivFin W
  let inequalities := Fintype.equivFin I
  let equations := Fintype.equivFin J
  let read := (readCoordinates wires).toAffineMap
  let le := fun i => (ineq (inequalities.symm i)).comp read
  let eq := fun j => (eqs (equations.symm j)).comp read
  have constraints (x : Fin (Fintype.card W) → ℝ) :
      (∀ i, le i x ≤ 0) ∧ (∀ j, eq j x = 0) ↔
        (∀ i, ineq i (read x) ≤ 0) ∧ ∀ j, eqs j (read x) = 0 := by
    constructor
    · rintro ⟨le', eq'⟩
      exact ⟨fun i => by simpa [le] using le' (inequalities i),
        fun j => by simpa [eq] using eq' (equations j)⟩
    · rintro ⟨le', eq'⟩
      exact ⟨fun i => le' (inequalities.symm i), fun j => eq' (equations.symm j)⟩
  refine { dimension := Fintype.card W, equations := Fintype.card J,
           le := le, eq := eq, projection := project.comp read, projects := ?_ }
  rw [← same]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨read x, (constraints x).mp hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    let x : Fin (Fintype.card W) → ℝ := fun w => z (wires.symm w)
    have decoded : read x = z := by
      funext w
      change z (wires.symm (wires w)) = z w
      rw [Equiv.symm_apply_apply]
    refine ⟨x, (constraints x).mpr (by simpa only [decoded, Set.mem_ofPred_eq] using hz), ?_⟩
    change project (read x) = project z
    rw [decoded]

/-- Only split constraints at maximum gates contribute inequalities. -/
theorem affine_flow_formulation (C : Circuit V s) (root : Fin s) :
    Nonempty (LinearFormulation (flowPolytope C root) (2*C.maximumGates.card)) := by
  have exactImage : (projectionLinear C).toAffineMap ''
      {z | (∀ i, inequality C i z ≤ 0) ∧ ∀ j, equation C root j z = 0} = flowPolytope C root := by
    rw [show ((projectionLinear C).toAffineMap : Flow s → Option V → ℝ) = flowPoint C
      from funext (projectionLinear_apply C)]
    simp only [affineFeasible_iff, flowPolytope]
  have result :=
    reindexFormulation (inequality C) (equation C root) (projectionLinear C).toAffineMap exactImage
  have count : Fintype.card (↥(C.maximumGates) × Fin 2) = 2*C.maximumGates.card := by
    rw [Fintype.card_prod, Fintype.card_coe C.maximumGates, Fintype.card_fin, Nat.mul_comm]
  rw [← count]
  exact ⟨result⟩

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

variable {V : Type} {s : ℕ}

private theorem maximum_split {C : Circuit V s} {root : Fin s} {z : Flow s}
    (feasible : Feasible C root z) {g : Fin s} {l r : Fin g.val}
    (gate : C.gates g = .maximum l r) : 0 ≤ leftUse z g ∧ 0 ≤ rightUse z g :=
  feasible.split g ((C.mem_maximumGates g).2 (by simp [Circuit.isMaximum, gate]))

/-- Only the maximum gates impose sign inequalities. The other sign constraints
follow from conservation and the gate equations in reverse topological order. -/
theorem flow_nonneg (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (g : Fin s) :
    0 ≤ use z g ∧ 0 ≤ leftUse z g ∧ 0 ≤ rightUse z g := by
  suffices steps : ∀ d (p : Fin s), s - p.val = d →
      0 ≤ use z p ∧ 0 ≤ leftUse z p ∧ 0 ≤ rightUse z p from steps _ g rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d smaller =>
    intro p depth
    have mass_nonneg : 0 ≤ use z p := by
      rw [feasible.mass p]
      apply add_nonneg
      · unfold impulse
        split <;> norm_num
      · unfold incoming
        refine Finset.sum_nonneg fun q _ => add_nonneg ?_ ?_
        · split
          · rename_i reads
            have earlier := left_before C q p reads
            have bound := q.isLt
            have less : s - q.val < d := by omega
            exact (smaller _ less q rfl).2.1
          · exact le_rfl
        · split
          · rename_i reads
            have earlier := right_before C q p reads
            have bound := q.isLt
            have less : s - q.val < d := by omega
            exact (smaller _ less q rfl).2.2
          · exact le_rfl
    refine ⟨mass_nonneg, ?_⟩
    have rates := feasible.localEq p
    cases gate : C.gates p with
    | input i =>
      simp only [gateEquations, gate] at rates
      simp [rates.1, rates.2]
    | constant c =>
      simp only [gateEquations, gate] at rates
      simp [rates.1, rates.2]
    | maximum l r => exact maximum_split feasible gate
    | add l r =>
      simp only [gateEquations, gate] at rates
      rw [rates.1, rates.2]
      exact ⟨mass_nonneg, mass_nonneg⟩
    | scale c positive t =>
      simp only [gateEquations, gate] at rates
      rw [rates.1, rates.2]
      exact ⟨mul_nonneg positive.le mass_nonneg, le_rfl⟩

theorem flow_slopes_nonneg (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (i : V) : 0 ≤ flowPoint C z (some i) := by
  classical
  simp only [flowPoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun g _ => mul_nonneg (flow_nonneg C root z feasible g).1 ?_
  cases gate : C.gates g <;> simp [Circuit.leafVector, gate]
  split <;> norm_num

/-- The local contribution of the leaf and the two operand occurrences. -/
noncomputable def localValue [Fintype V] (C : Circuit V s) (z : Flow s) (w : V → ℝ)
    (g : Fin s) : ℝ :=
  use z g * affineEval w (C.leafVector g) +
    leftUse z g * (C.leftChild g).elim 0 (eval C w) +
    rightUse z g * (C.rightChild g).elim 0 (eval C w)

private noncomputable def edgeValue (C : Circuit V s) (z : Flow s) (x : Fin s → ℝ)
    (g : Fin s) : ℝ :=
  leftUse z g * (C.leftChild g).elim 0 x + rightUse z g * (C.rightChild g).elim 0 x

private theorem leaf_eval_sum [Fintype V] (C : Circuit V s) (z : Flow s) (w : V → ℝ) :
    affineEval w (flowPoint C z) = ∑ g : Fin s, use z g * affineEval w (C.leafVector g) := by
  simp only [flowPoint, affineEval, Polytope.weightedScore, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
  congr 1
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem local_sum [Fintype V] (C : Circuit V s) (z : Flow s) (w : V → ℝ) :
    (∑ g : Fin s, localValue C z w g) =
      affineEval w (flowPoint C z) + ∑ g : Fin s, edgeValue C z (eval C w) g := by
  calc
    _ = ∑ g : Fin s, (use z g * affineEval w (C.leafVector g) + edgeValue C z (eval C w) g) :=
      Finset.sum_congr rfl fun g _ => by simp only [localValue, edgeValue, add_assoc]
    _ = _ := by rw [Finset.sum_add_distrib, ← leaf_eval_sum]

private theorem use_option_sum (o : Option (Fin s)) (amount : ℝ) (x : Fin s → ℝ) :
    (∑ g : Fin s, (if o = some g then amount else 0) * x g) = amount * o.elim 0 x := by
  cases o with
  | none => simp
  | some g =>
    rw [Finset.sum_eq_single g]
    · simp
    · intro q _ different
      simp [Ne.symm different]
    · simp

private theorem incoming_eval_sum (C : Circuit V s) (z : Flow s) (x : Fin s → ℝ) :
    (∑ g : Fin s, incoming C z g * x g) = ∑ p : Fin s, edgeValue C z x p := by
  simp only [incoming, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [add_mul, Finset.sum_add_distrib, use_option_sum, edgeValue]

private theorem impulse_eval_sum (root : Fin s) (x : Fin s → ℝ) :
    (∑ g : Fin s, impulse root g * x g) = x root := by
  rw [Finset.sum_eq_single root]
  · simp [impulse]
  · intro g _ different
    simp [impulse, different]
  · simp

private theorem mass_eval_sum (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (x : Fin s → ℝ) :
    (∑ g : Fin s, use z g * x g) = x root + ∑ g : Fin s, edgeValue C z x g := by
  calc
    _ = ∑ g : Fin s, (impulse root g * x g + incoming C z g * x g) :=
      Finset.sum_congr rfl fun g _ => by rw [feasible.mass g, add_mul]
    _ = _ := by rw [Finset.sum_add_distrib, impulse_eval_sum, incoming_eval_sum]

private theorem input_eval [Fintype V] (C : Circuit V s) (w : V → ℝ) (g : Fin s) (i : V)
    (gate : C.gates g = .input i) : affineEval w (C.leafVector g) = w i := by
  classical
  simp [affineEval, Polytope.weightedScore, Circuit.leafVector, gate, mul_ite]

private theorem local_nonmaximum [Fintype V] (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (w : V → ℝ) (g : Fin s)
    (notMax : ∀ l r : Fin g.val, C.gates g ≠ .maximum l r) :
    localValue C z w g = use z g * eval C w g := by
  rw [eval]
  have rates := feasible.localEq g
  cases gate : C.gates g with
  | input i =>
    simp [localValue, Circuit.leftChild, Circuit.rightChild, gate, input_eval C w g i gate]
  | constant c =>
    simp [localValue, Circuit.leftChild, Circuit.rightChild, Circuit.leafVector, gate,
      affineEval, Polytope.weightedScore]
  | maximum l r => exact (notMax l r gate).elim
  | add l r =>
    simp only [gateEquations, gate] at rates
    simp [localValue, Circuit.leftChild, Circuit.rightChild, Circuit.leafVector, gate,
      affineEval, Polytope.weightedScore, rates.1, rates.2, mul_add]
  | scale c positive t =>
    simp only [gateEquations, gate] at rates
    simp [localValue, Circuit.leftChild, Circuit.rightChild, Circuit.leafVector, gate,
      affineEval, Polytope.weightedScore, rates.1, mul_assoc, mul_left_comm, mul_comm]

private theorem local_le [Fintype V] (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (w : V → ℝ) (g : Fin s) :
    localValue C z w g ≤ use z g * eval C w g := by
  by_cases h : ∃ l r : Fin g.val, C.gates g = .maximum l r
  · obtain ⟨l, r, gate⟩ := h
    have split := maximum_split feasible gate
    have rate : leftUse z g + rightUse z g = use z g := by
      simpa only [gateEquations, gate] using feasible.localEq g
    let a := eval C w (child g l)
    let b := eval C w (child g r)
    have value : eval C w g = max a b := by rw [eval, gate]
    calc
      _ = leftUse z g * a + rightUse z g * b := by
        simp [localValue, Circuit.leftChild, Circuit.rightChild, Circuit.leafVector, gate,
          affineEval, Polytope.weightedScore, a, b]
      _ ≤ leftUse z g * max a b + rightUse z g * max a b :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) split.1)
          (mul_le_mul_of_nonneg_left (le_max_right a b) split.2)
      _ = _ := by rw [← add_mul, rate, value]
  · exact (local_nonmaximum C root z feasible w g fun l r gate => h ⟨l, r, gate⟩).le

theorem flow_sound [Fintype V] (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (w : V → ℝ) :
    affineEval w (flowPoint C z) ≤ eval C w root := by
  have totals : (∑ g : Fin s, localValue C z w g) ≤ ∑ g : Fin s, use z g * eval C w g :=
    Finset.sum_le_sum fun g _ => local_le C root z feasible w g
  rw [local_sum, mass_eval_sum C root z feasible (eval C w)] at totals
  exact (add_le_add_iff_right _).mp totals

theorem flow_attains_of_local [Fintype V] (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (w : V → ℝ)
    (tight : ∀ g, localValue C z w g = use z g * eval C w g) :
    affineEval w (flowPoint C z) = eval C w root := by
  have totals : (∑ g : Fin s, localValue C z w g) = ∑ g : Fin s, use z g * eval C w g :=
    Finset.sum_congr rfl fun g _ => tight g
  rw [local_sum, mass_eval_sum C root z feasible (eval C w)] at totals
  exact add_right_cancel totals

theorem flow_attains_of_maxima [Fintype V] (C : Circuit V s) (root : Fin s) (z : Flow s)
    (feasible : Feasible C root z) (w : V → ℝ)
    (tight : ∀ (g : Fin s) (l r : Fin g.val), C.gates g = .maximum l r →
      localValue C z w g = use z g * eval C w g) :
    affineEval w (flowPoint C z) = eval C w root := by
  apply flow_attains_of_local C root z feasible w
  intro g
  by_cases h : ∃ l r : Fin g.val, C.gates g = .maximum l r
  · obtain ⟨l, r, gate⟩ := h
    exact tight g l r gate
  · exact local_nonmaximum C root z feasible w g fun l r gate => h ⟨l, r, gate⟩

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

variable {V : Type} {s : Nat}

/-- Per-unit demand for the operands. A maximum sends its demand to an operand
attaining the maximum, choosing the left one on ties. -/
private noncomputable def ratios (C : Circuit V s) (w : V → ℝ) (g : Fin s) : ℝ × ℝ :=
  match C.gates g with
  | .input _ | .constant _ => (0, 0)
  | .maximum l r =>
    if eval C w (child g r) ≤ eval C w (child g l) then (1, 0) else (0, 1)
  | .add _ _ => (1, 1)
  | .scale c _ _ => (c, 0)

private theorem ratios_nonneg (C : Circuit V s) (w : V → ℝ) (g : Fin s) :
    0 ≤ (ratios C w g).1 ∧ 0 ≤ (ratios C w g).2 := by
  cases shape : C.gates g with
  | input i => simp [ratios, shape]
  | constant c => simp [ratios, shape]
  | maximum l r =>
    simp only [ratios, shape]
    split <;> simp
  | add l r => simp [ratios, shape]
  | scale c positive z => simp [ratios, shape, positive.le]

/-- Compute demand backwards. The two operand positions contribute independently,
including when both point to the same gate. -/
private noncomputable def demand (C : Circuit V s) (root : Fin s) (w : V → ℝ) (g : Fin s) : ℝ :=
  impulse root g + ∑ p : Fin s,
    if _earlier : g.val < p.val then
      let u := demand C root w p
      (if C.leftChild p = some g then u * (ratios C w p).1 else 0) +
        (if C.rightChild p = some g then u * (ratios C w p).2 else 0)
    else 0
termination_by s - g.val
decreasing_by have := p.isLt; omega

private theorem demand_nonneg (C : Circuit V s) (root : Fin s) (w : V → ℝ) (g : Fin s) :
    0 ≤ demand C root w g := by
  rw [demand]
  apply add_nonneg
  · unfold impulse
    split <;> norm_num
  · apply Finset.sum_nonneg
    intro p _
    by_cases earlier : g.val < p.val
    · have nonneg := demand_nonneg C root w p
      have operand := ratios_nonneg C w p
      simp only [dite_eq_left earlier]
      apply add_nonneg
      · split
        · exact mul_nonneg nonneg operand.1
        · exact le_rfl
      · split
        · exact mul_nonneg nonneg operand.2
        · exact le_rfl
    · simp [earlier]
termination_by s - g.val
decreasing_by have := p.isLt; omega

private noncomputable def optimalFlow (C : Circuit V s) (root : Fin s) (w : V → ℝ) : Flow s :=
  fun p =>
    let u := demand C root w p.1
    if p.2 = 0 then u else if p.2 = 1 then u * (ratios C w p.1).1
    else u * (ratios C w p.1).2

@[simp] private theorem optimal_use (C : Circuit V s) (root g : Fin s) (w : V → ℝ) :
    use (optimalFlow C root w) g = demand C root w g := by
  simp [optimalFlow, use]

@[simp] private theorem optimal_left (C : Circuit V s) (root g : Fin s) (w : V → ℝ) :
    leftUse (optimalFlow C root w) g = demand C root w g * (ratios C w g).1 := by
  simp [optimalFlow, leftUse]

@[simp] private theorem optimal_right (C : Circuit V s) (root g : Fin s) (w : V → ℝ) :
    rightUse (optimalFlow C root w) g = demand C root w g * (ratios C w g).2 := by
  simp [optimalFlow, rightUse]

private theorem optimal_mass (C : Circuit V s) (root g : Fin s) (w : V → ℝ) :
    use (optimalFlow C root w) g = impulse root g + incoming C (optimalFlow C root w) g := by
  simp only [optimal_use]
  rw [demand, incoming]
  refine congrArg (impulse root g + ·) (Finset.sum_congr rfl fun p _ => ?_)
  by_cases earlier : g.val < p.val
  · simp [earlier]
  · have noLeft : C.leftChild p ≠ some g := fun h => earlier (left_before C p g h)
    have noRight : C.rightChild p ≠ some g := fun h => earlier (right_before C p g h)
    simp [earlier, noLeft, noRight]

private theorem optimal_local (C : Circuit V s) (root g : Fin s) (w : V → ℝ) :
    gateEquations C (optimalFlow C root w) g := by
  cases shape : C.gates g with
  | input i => simp [gateEquations, ratios, shape]
  | constant c => simp [gateEquations, ratios, shape]
  | maximum l r =>
    simp only [gateEquations, shape, optimal_use, optimal_left, optimal_right, ratios]
    split <;> simp
  | add l r => simp [gateEquations, ratios, shape]
  | scale c positive z => simp [gateEquations, ratios, shape, mul_comm]

private theorem optimum_max_value [Fintype V] (C : Circuit V s) (root g : Fin s)
    (w : V → ℝ) (l r : Fin g.val) (shape : C.gates g = .maximum l r) :
    localValue C (optimalFlow C root w) w g = use (optimalFlow C root w) g * eval C w g := by
  have leaf : C.leafVector g = 0 := by simp [Circuit.leafVector, shape]
  have zero : affineEval w (0 : Option V → ℝ) = 0 := by simp [affineEval, Polytope.weightedScore]
  have gate : eval C w g = max (eval C w (child g l)) (eval C w (child g r)) := by
    rw [eval, shape]
  by_cases left : eval C w (child g r) ≤ eval C w (child g l)
  · simp [localValue, leaf, zero, ratios, shape, left, Circuit.leftChild, Circuit.rightChild, gate]
  · simp [localValue, leaf, zero, ratios, shape, left, Circuit.leftChild, Circuit.rightChild,
      gate, max_eq_right (le_of_lt (lt_of_not_ge left))]

theorem flow_attains [Fintype V] (C : Circuit V s) (root : Fin s) (w : V → ℝ) :
    ∃ z : Flow s, Feasible C root z ∧ affineEval w (flowPoint C z) = eval C w root := by
  let z := optimalFlow C root w
  have feasible : Feasible C root z := by
    refine ⟨fun g _ => ?_, fun g => optimal_local C root g w, fun g => optimal_mass C root g w⟩
    have u := demand_nonneg C root w g
    have operands := ratios_nonneg C w g
    exact ⟨by simpa [z] using mul_nonneg u operands.1, by simpa [z] using mul_nonneg u operands.2⟩
  refine ⟨z, feasible, ?_⟩
  apply flow_attains_of_maxima C root z feasible w
  exact fun g l r h => optimum_max_value C root g w l r h

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open Polytope (LinearFormulation weightedScore ternaryWeight TernaryUpper MatchingMaskTests
  matchingPolytope point maskedScore readCoordinates)
open scoped BigOperators

variable {V : Type} {n s : ℕ}

/-- The linear objective supported on a single coordinate. -/
noncomputable def coordinateWeight (i : V) : V → ℝ := by
  classical
  exact fun j => if j = i then 1 else 0

theorem weightedScore_coordinateWeight [Fintype V] (i : V) (x : V → ℝ) :
    weightedScore (coordinateWeight i) x = x i := by
  classical
  simp [weightedScore, coordinateWeight, ite_mul]

theorem weightedScore_scale [Fintype V] (c : ℝ) (w x : V → ℝ) :
    weightedScore (c • w) x = c * weightedScore w x := by
  simp [weightedScore, Finset.mul_sum, mul_assoc]

theorem weightedScore_mask [Fintype V] (b : V → Bool) (x : V → ℝ) :
    weightedScore (point b) x = maskedScore b x := by
  unfold weightedScore maskedScore Polytope.selectedCoordinates
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hb : b i <;> simp [point, hb]

/-- These one-sided tests use only ternary weight inputs. -/
structure TernaryMatchingChecks (B : Finset Triple) (k : ℕ) (tap : Pair n ↪ ↥B)
    (C : Circuit ↥B s) : Prop where
  zero : eval C (fun _ => 0) C.output ≤ 0
  single : ∀ i, eval C (coordinateWeight i) C.output ≤ 1
  ones : eval C (fun _ => 1) C.output ≤ (k : ℝ)
  cover : ∀ b, Satisfies b (perfectCNF B) →
    (k : ℝ) ≤ eval C (point b) C.output ∧ eval C ((2 : ℝ) • point b) C.output ≤ 2*(k : ℝ)
  ternary : ∀ a, eval C (ternaryWeight tap a) C.output ≤ (k : ℝ)+1

/-- Take the slopes of feasible affine forms having intercept zero. -/
noncomputable def zeroInterceptSlopes (C : Circuit V s) (root : Fin s) : Set (V → ℝ) :=
  readCoordinates (some : V → Option V) '' (flowPolytope C root ∩ {p | p none = 0})

theorem zeroIntercept_formulation (C : Circuit V s) (root : Fin s) :
    Nonempty (LinearFormulation (zeroInterceptSlopes C root) (2*C.maximumGates.card)) := by
  obtain ⟨E⟩ := affine_flow_formulation C root
  let intercept : (Option V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj none
  let cut := E.cut intercept.toAffineMap 0
  exact ⟨cut.project (readCoordinates (some : V → Option V)).toAffineMap rfl⟩

private theorem zeroIntercept_upper [Fintype V] (C : Circuit V s) (root : Fin s) (w x : V → ℝ)
    (hx : x ∈ zeroInterceptSlopes C root) : weightedScore w x ≤ eval C w root := by
  obtain ⟨p, ⟨feasible, bias⟩, rfl⟩ := hx
  change p none = 0 at bias
  obtain ⟨z, hz, rfl⟩ := feasible
  simpa [affineEval, readCoordinates, bias] using flow_sound C root z hz w

private theorem zeroIntercept_nonneg (C : Circuit V s) (root : Fin s) (x : V → ℝ)
    (hx : x ∈ zeroInterceptSlopes C root) (i : V) : 0 ≤ x i := by
  obtain ⟨p, ⟨feasible, _⟩, rfl⟩ := hx
  obtain ⟨z, hz, rfl⟩ := feasible
  exact flow_slopes_nonneg C root z hz i

/-- Checking a mask and its double forces an attaining affine form to have
zero intercept when the value at the zero weighting is at most zero. -/
theorem zeroIntercept_attains [Fintype V] (C : Circuit V s) (root : Fin s) (w : V → ℝ) (k : ℝ)
    (zero : eval C (fun _ => 0) root ≤ 0)
    (once : k ≤ eval C w root) (twice : eval C ((2 : ℝ) • w) root ≤ 2*k) :
    ∃ x ∈ zeroInterceptSlopes C root, k ≤ weightedScore w x := by
  obtain ⟨z, hz, attained⟩ := flow_attains C root w
  let p := flowPoint C z
  let x : V → ℝ := fun i => p (some i)
  have nonpos : p none ≤ 0 := by
    have bound := (flow_sound C root z hz (fun _ => 0)).trans zero
    simpa [affineEval, weightedScore, p] using bound
  have lower : k ≤ p none + weightedScore w x := once.trans_eq attained.symm
  have upper : p none + 2*weightedScore w x ≤ 2*k := by
    have bound := (flow_sound C root z hz ((2 : ℝ) • w)).trans twice
    simpa only [affineEval, weightedScore_scale, p, x] using bound
  have bias : p none = 0 := by linarith
  refine ⟨x, ⟨p, ⟨⟨z, hz, rfl⟩, bias⟩, rfl⟩, ?_⟩
  simpa only [bias, zero_add] using lower

/-- The tested circuit gives a relaxation obeying all hard objectives, with
two inequalities per maximum gate. -/
theorem ternary_checks_relaxation (B : Finset Triple) (k : ℕ) (tap : Pair n ↪ ↥B)
    (C : Circuit ↥B s) (checks : TernaryMatchingChecks B k tap C) :
    ∃ P : Set (↥B → ℝ), Nonempty (LinearFormulation P (2*C.maximumGates.card)) ∧
      MatchingMaskTests B k P ∧ TernaryUpper tap (k : ℝ) P := by
  refine ⟨zeroInterceptSlopes C C.output, zeroIntercept_formulation C C.output, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx i
    refine ⟨zeroIntercept_nonneg C C.output x hx i, ?_⟩
    have bound := (zeroIntercept_upper C C.output (coordinateWeight i) x hx).trans (checks.single i)
    simpa only [weightedScore_coordinateWeight] using bound
  · intro x hx
    exact (zeroIntercept_upper C C.output (fun _ => 1) x hx).trans checks.ones
  · intro b hb
    obtain ⟨x, hx, score⟩ := zeroIntercept_attains C C.output (point b) (k : ℝ) checks.zero
      (checks.cover b hb).1 (checks.cover b hb).2
    exact ⟨x, hx, (weightedScore_mask b x) ▸ score⟩
  · intro a x hx _
    exact (zeroIntercept_upper C C.output (ternaryWeight tap a) x hx).trans (checks.ternary a)

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open Polytope (weightedScore ternaryWeight TernaryUpper matchingPolytope point)
open scoped BigOperators

variable {V : Type} {n s : ℕ}

def IsTernary (w : V → ℝ) : Prop := ∀ i, w i = 0 ∨ w i = 1 ∨ w i = 2

/-- On every ternary input the output is the attained maximum over perfect matchings. -/
def ExactTernaryOptimization (B : Finset Triple) (C : Circuit ↥B s) : Prop :=
  ∀ w, IsTernary w →
    (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ eval C w C.output) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ eval C w C.output = weightedScore w (point b)

private theorem point_ternary (b : V → Bool) : IsTernary (point b) := by
  intro i
  cases h : b i <;> simp [point, h]

private theorem double_point_ternary (b : V → Bool) : IsTernary ((2 : ℝ) • point b) := by
  intro i
  cases h : b i <;> norm_num [point, h]

private theorem coordinateWeight_ternary (i : V) : IsTernary (coordinateWeight i) := by
  classical
  intro j
  by_cases same : j = i <;> simp [coordinateWeight, same]

private theorem weightedScore_point_self [Fintype V] (b : V → Bool) :
    weightedScore (point b) (point b) = weightedScore (fun _ => 1) (point b) := by
  unfold weightedScore
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : b i <;> simp [point, h]

private theorem weightedScore_point_le [Fintype V] (b d : V → Bool) :
    weightedScore (point b) (point d) ≤ weightedScore (fun _ => 1) (point d) := by
  unfold weightedScore
  refine Finset.sum_le_sum fun i _ => ?_
  cases hb : b i <;> cases hd : d i <;> norm_num [point, hb, hd]

private theorem point_in_matching (B : Finset Triple) (b : ↥B → Bool)
    (hb : Satisfies b (perfectCNF B)) : point b ∈ matchingPolytope B :=
  subset_convexHull ℝ _ ⟨b, hb, rfl⟩

theorem exact_ternary_implies_checks (B : Finset Triple) (k : ℕ) (tap : Pair n ↪ ↥B)
    (bank : (B.image (fun t => t 0)).card = k)
    (upperMatching : TernaryUpper tap (k : ℝ) (matchingPolytope B))
    (C : Circuit ↥B s) (correct : ExactTernaryOptimization B C) :
    TernaryMatchingChecks B k tap C := by
  have total (b : ↥B → Bool) (hb : Satisfies b (perfectCNF B)) :
      weightedScore (fun _ => 1) (point b) = (k : ℝ) := by
    rw [Polytope.matching_total B _ (point_in_matching B b hb), bank]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, _, exactValue⟩ := (correct (fun _ => 0) (fun _ => Or.inl rfl)).2
    simp [exactValue, weightedScore]
  · intro i
    obtain ⟨b, _, exactValue⟩ := (correct (coordinateWeight i) (coordinateWeight_ternary i)).2
    rw [exactValue, weightedScore_coordinateWeight]
    cases h : b i <;> norm_num [point, h]
  · obtain ⟨b, valid, exactValue⟩ := (correct (fun _ => 1) (fun _ => Or.inr (Or.inl rfl))).2
    rw [exactValue, total b valid]
  · intro b valid
    constructor
    · have lower := (correct (point b) (point_ternary b)).1 b valid
      rwa [weightedScore_point_self, total b valid] at lower
    · obtain ⟨d, hd, exactValue⟩ :=
        (correct ((2 : ℝ) • point b) (double_point_ternary b)).2
      rw [exactValue, weightedScore_scale]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (weightedScore_point_le b d).trans_eq (total d hd)
  · intro a
    obtain ⟨b, valid, exactValue⟩ :=
      (correct (ternaryWeight tap a) (Polytope.ternaryWeight_values tap a)).2
    rw [exactValue]
    exact upperMatching a _ (point_in_matching B b valid) (total b valid)

/-- Sparse perfect 3DM requires exponentially many maximum gates even for
signed constants and arbitrary positive scales. The input tests are ternary. -/
theorem matching_ternary_maximum_lower_bound (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ) (tap : Pair n ↪ ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), (TernaryMatchingChecks B k tap C ∨ ExactTernaryOptimization B C) →
        (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  obtain ⟨B, k, tap, minCard, maxCard, girth, kpos, parts, degree, feasible, upper, _, hard⟩ :=
    Polytope.matching_ternary_relaxation_lower_bound n h nPos hTwo
  refine ⟨B, k, tap, minCard, maxCard, girth, kpos, parts, degree, feasible, ?_⟩
  intro s C assumption
  have checks := assumption.elim id (exact_ternary_implies_checks B k tap (parts 0) upper C)
  obtain ⟨P, ⟨E⟩, masks, caps⟩ := ternary_checks_relaxation B k tap C checks
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hard (2*C.maximumGates.card) P E (Or.inr masks) caps

/-- At logarithmic incidence girth the exponent has order at least the cube
root of the number of triples. -/
theorem matching_ternary_maximum_growing_girth (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ) (tap : Pair (2^h) ↪ ↥B),
      (2^h)^2 ≤ B.card ∧ B.card ≤ 3234*(2^h)^3 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), (TernaryMatchingChecks B k tap C ∨ ExactTernaryOptimization B C) →
        (3/2 : ℝ)^(2^h) ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  let n : ℕ := 2^h
  have npos : 0 < n := by dsimp [n]; positivity
  obtain ⟨B, k, tap, lower, upper, girth, kpos, parts, degree, sat, hard⟩ :=
    matching_ternary_maximum_lower_bound n h npos hTwo
  have bound : 294*n*(n+10*n*n) ≤ 3234*n^3 := by
    have le : n ≤ n*n := by nlinarith [Nat.succ_le_of_lt npos]
    calc
      _ ≤ 294*n*(n*n+10*n*n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
      _ = _ := by ring
  exact ⟨B, k, tap, (show n^2 ≤ n+n*n by simp [pow_two]).trans lower,
    upper.trans bound, girth, kpos, parts, degree, sat, hard⟩

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

variable {V : Type} {s : ℕ}

/-- A homogeneous circuit with natural scaling factors. Positivity of the
scale is already part of the gate representation. -/
def NatMaxPlus (C : Circuit V s) : Prop := ∀ g,
  match C.gates g with
  | .constant c => c = 0
  | .scale c _ _ => ∃ n : ℕ, c = (n : ℝ)
  | _ => True

/-- All scales are natural. Constants may be arbitrary real numbers. -/
def NaturalScales (C : Circuit V s) : Prop :=
  ∀ (g : Fin s) (c : ℝ) (positive : 0<c) (a : Fin g.val),
    C.gates g = .scale c positive a → ∃ n : ℕ, c = (n : ℝ)

theorem NatMaxPlus.naturalScales {C : Circuit V s} (shape : NatMaxPlus C) : NaturalScales C := by
  intro g c positive a gate
  have natural := shape g
  rw [gate] at natural
  exact natural

private def HasNatValue (x : ℝ) : Prop := ∃ n : ℕ, x = (n : ℝ)

private theorem nat_value_zero : HasNatValue 0 := ⟨0,by simp⟩
private theorem nat_value_one : HasNatValue 1 := ⟨1,by simp⟩

private theorem nat_value_add {a b : ℝ} (ha : HasNatValue a) (hb : HasNatValue b) :
    HasNatValue (a+b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m+n,by simp⟩

private theorem nat_value_mul {a b : ℝ} (ha : HasNatValue a) (hb : HasNatValue b) :
    HasNatValue (a*b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m*n,by simp⟩

private theorem nat_value_sum {I : Type} (S : Finset I) (f : I → ℝ)
    (h : ∀ i∈S, HasNatValue (f i)) : HasNatValue (∑ i∈S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using nat_value_zero
  | @insert i S absent ih =>
    rw [Finset.sum_insert absent]
    exact nat_value_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem ratios_nat (C : Circuit V s) (scales : NaturalScales C) (w : V → ℝ) (g : Fin s) :
    HasNatValue (ratios C w g).1 ∧ HasNatValue (ratios C w g).2 := by
  cases gate : C.gates g with
  | input _ | constant _ =>
    simpa only [ratios,gate] using And.intro nat_value_zero nat_value_zero
  | maximum l r =>
    simp only [ratios,gate]
    split
    · exact ⟨nat_value_one,nat_value_zero⟩
    · exact ⟨nat_value_zero,nat_value_one⟩
  | add _ _ =>
    simpa only [ratios,gate] using And.intro nat_value_one nat_value_one
  | scale c positive ref =>
    simpa only [ratios,gate] using (show HasNatValue c ∧ HasNatValue 0 from
      ⟨scales g c positive ref gate,nat_value_zero⟩)

private theorem demand_nat (C : Circuit V s) (scales : NaturalScales C)
    (root : Fin s) (w : V → ℝ) (g : Fin s) : HasNatValue (demand C root w g) := by
  rw [demand]
  apply nat_value_add
  · unfold impulse
    split
    · exact nat_value_one
    · exact nat_value_zero
  · apply nat_value_sum
    intro p _
    by_cases earlier : g.val < p.val
    · have hp := demand_nat C scales root w p
      obtain ⟨left,right⟩ := ratios_nat C scales w p
      simp only [dite_eq_left earlier]
      apply nat_value_add
      · split
        · exact nat_value_mul hp left
        · exact nat_value_zero
      · split
        · exact nat_value_mul hp right
        · exact nat_value_zero
    · rw [dite_eq_right earlier]
      exact nat_value_zero
termination_by s - g.val
decreasing_by have := p.isLt; omega

/-- The intercept vanishes for every flow, independently of feasibility. -/
theorem flowPoint_none_of_natMaxPlus (C : Circuit V s) (shape : NatMaxPlus C) (z : Flow s) :
    flowPoint C z none = 0 := by
  classical
  simp only [flowPoint,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro g _
  have leaf : C.leafVector g none = 0 := by
    cases gate : C.gates g with
    | constant c =>
      have zero : c=0 := by
        have h := shape g
        rw [gate] at h
        exact h
      simp [Circuit.leafVector,gate,zero]
    | input _ | maximum _ _ | add _ _ | scale _ _ _ => simp [Circuit.leafVector,gate]
  rw [leaf,mul_zero]

private theorem optimal_slopes_nat (C : Circuit V s) (scales : NaturalScales C)
    (root : Fin s) (w : V → ℝ) (v : V) : HasNatValue (flowPoint C (optimalFlow C root w) (some v)) := by
  classical
  simp only [flowPoint,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,optimal_use]
  apply nat_value_sum
  intro g _
  apply nat_value_mul (demand_nat C scales root w g)
  cases gate : C.gates g with
  | input i =>
    by_cases equal : v=i
    · simpa [Circuit.leafVector,gate,equal] using nat_value_one
    · simpa [Circuit.leafVector,gate,equal] using nat_value_zero
  | constant _ | maximum _ _ | add _ _ | scale _ _ _ =>
    simpa [Circuit.leafVector,gate] using nat_value_zero

/-- At any real input there is an attaining flow with natural slopes,
including when the constants are real. -/
theorem flow_attains_natural_slopes [Fintype V] (C : Circuit V s) (scales : NaturalScales C)
    (root : Fin s) (w : V → ℝ) :
    ∃ (z : Flow s) (p : V → ℕ), Feasible C root z ∧
      affineEval w (flowPoint C z) = eval C w root ∧
      ∀ v, flowPoint C z (some v) = (p v : ℝ) := by
  classical
  let z := optimalFlow C root w
  have feasible : Feasible C root z := by
    refine ⟨fun g _ => ?_, fun g => optimal_local C root g w, fun g => optimal_mass C root g w⟩
    have u := demand_nonneg C root w g
    have rates := ratios_nonneg C w g
    exact ⟨by simpa [z] using mul_nonneg u rates.1, by simpa [z] using mul_nonneg u rates.2⟩
  choose p coeff using fun v => optimal_slopes_nat C scales root w v
  refine ⟨z,p,feasible,?_,coeff⟩
  apply flow_attains_of_maxima C root z feasible w
  exact fun g l r h => optimum_max_value C root g w l r h

/-- At any real input, an attaining flow can be chosen with natural slopes. -/
theorem flow_attains_integral [Fintype V] (C : Circuit V s) (shape : NatMaxPlus C)
    (root : Fin s) (w : V → ℝ) :
    ∃ (z : Flow s) (p : V → ℕ), Feasible C root z ∧
      affineEval w (flowPoint C z) = eval C w root ∧
      ∀ v, flowPoint C z (some v) = (p v : ℝ) :=
  flow_attains_natural_slopes C shape.naturalScales root w

/-- Feasible flows use each leaf with nonnegative multiplicity. -/
theorem all_flow_intercepts_nonneg_of_constants (C : Circuit V s)
    (constants : ∀ (g : Fin s) (c : ℝ), C.gates g = .constant c → 0≤c)
    (root : Fin s) (z : Flow s) (valid : Feasible C root z) :
    0≤flowPoint C z none := by
  classical
  simp only [flowPoint,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_nonneg fun g _ => mul_nonneg (flow_nonneg C root z valid g).1 ?_
  cases gate : C.gates g with
  | constant c => simpa [Circuit.leafVector,gate] using constants g c gate
  | input _ | maximum _ _ | add _ _ | scale _ _ _ => simp [Circuit.leafVector,gate]

/-- The value at zero weights bounds each feasible intercept from above. -/
theorem flow_intercept_le_eval_zero [Fintype V] (C : Circuit V s)
    (root : Fin s) (z : Flow s) (valid : Feasible C root z) :
    flowPoint C z none ≤ eval C (fun _ => 0) root := by
  simpa [affineEval,Polytope.weightedScore] using flow_sound C root z valid (fun _ => 0)

/-- With integer constants, integer weights give an integer circuit value. -/
theorem eval_integral_of_natural_scales (C : Circuit V s) (scales : NaturalScales C)
    (constants : ∀ (g : Fin s) (c : ℝ), C.gates g = .constant c → ∃ k : ℤ, c=(k:ℝ))
    (root : Fin s) (w : V → ℝ) (weights : ∀ v, ∃ k : ℤ, w v=(k:ℝ)) :
    ∃ k : ℤ, eval C w root = (k:ℝ) := by
  cases gate : C.gates root with
  | input v =>
    rw [eval,gate]
    exact weights v
  | constant c =>
    rw [eval,gate]
    exact constants root c gate
  | maximum l r =>
    rw [eval,gate]
    change ∃ k : ℤ, max (eval C w (child root l)) (eval C w (child root r)) = (k:ℝ)
    rcases le_total (eval C w (child root l)) (eval C w (child root r)) with le|ge
    · rw [max_eq_right le]
      exact eval_integral_of_natural_scales C scales constants (child root r) w weights
    · rw [max_eq_left ge]
      exact eval_integral_of_natural_scales C scales constants (child root l) w weights
  | add l r =>
    obtain ⟨a,ha⟩ := eval_integral_of_natural_scales C scales constants (child root l) w weights
    obtain ⟨b,hb⟩ := eval_integral_of_natural_scales C scales constants (child root r) w weights
    refine ⟨a+b,?_⟩
    rw [eval,gate]
    change eval C w (child root l) + eval C w (child root r) = _
    rw [ha,hb,Int.cast_add]
  | scale c positive z =>
    obtain ⟨n,hn⟩ := scales root c positive z gate
    obtain ⟨a,ha⟩ := eval_integral_of_natural_scales C scales constants (child root z) w weights
    refine ⟨(n:ℤ)*a,?_⟩
    rw [eval,gate]
    change c * eval C w (child root z) = _
    rw [hn,ha,Int.cast_mul,Int.cast_natCast]
termination_by root.val
decreasing_by all_goals exact child_lt _ _

end PEqualNP.ResolutionCover.ScaledMaxPlus
