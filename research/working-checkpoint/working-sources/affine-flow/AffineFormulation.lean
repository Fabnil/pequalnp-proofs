import ScaledCircuit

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
