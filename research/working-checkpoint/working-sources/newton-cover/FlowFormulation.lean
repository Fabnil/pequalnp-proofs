import NewtonFlow

namespace PEqualNP.ResolutionCover.NewtonFlow

open Polytope (LinearFormulation readCoordinates)
open scoped BigOperators

variable {V : Type} {s : Nat}

def isAddition (C : Circuit V s) (g : Fin s) : Bool :=
  match C.gates g with
  | .add _ _ => true
  | _ => false

def additions (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter (fun g => isAddition C g)

private theorem left_before (C : Circuit V s) (p g : Fin s)
    (h : C.leftChild p = some g) : g.val < p.val := by
  cases hg : C.gates p with
  | zero => simp [Circuit.leftChild,hg] at h
  | monomial _ => simp [Circuit.leftChild,hg] at h
  | add l _ =>
    have he : child p l = g := by simpa [Circuit.leftChild,hg] using h
    exact he ▸ child_lt p l
  | mul l _ =>
    have he : child p l = g := by simpa [Circuit.leftChild,hg] using h
    exact he ▸ child_lt p l

private theorem right_before (C : Circuit V s) (p g : Fin s)
    (h : C.rightChild p = some g) : g.val < p.val := by
  cases hg : C.gates p with
  | zero => simp [Circuit.rightChild,hg] at h
  | monomial _ => simp [Circuit.rightChild,hg] at h
  | add _ r =>
    have he : child p r = g := by simpa [Circuit.rightChild,hg] using h
    exact he ▸ child_lt p r
  | mul _ r =>
    have he : child p r = g := by simpa [Circuit.rightChild,hg] using h
    exact he ▸ child_lt p r

private theorem operand_nonnegative (C : Circuit V s) (z : Flow s)
    (plus : ∀ g ∈ additions C, 0 ≤ leftUse z g ∧ 0 ≤ rightUse z g)
    (localOK : ∀ g, gateEquations C z g) (g : Fin s) (gnn : 0 ≤ use z g) :
    0 ≤ leftUse z g ∧ 0 ≤ rightUse z g := by
  have e := localOK g
  cases hg : C.gates g with
  | zero =>
    have zeros : use z g = 0 ∧ leftUse z g = 0 ∧ rightUse z g = 0 := by
      simpa [gateEquations,hg] using e
    simp [zeros.2.1,zeros.2.2]
  | monomial _ =>
    have zeros : leftUse z g = 0 ∧ rightUse z g = 0 := by
      simpa [gateEquations,hg] using e
    simp [zeros.1,zeros.2]
  | add _ _ =>
    apply plus g
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simp [isAddition,hg]
  | mul _ _ =>
    have same : leftUse z g = use z g ∧ rightUse z g = use z g := by
      simpa [gateEquations,hg] using e
    exact ⟨same.1.symm ▸ gnn,same.2.symm ▸ gnn⟩

private theorem usage_nonnegative (C : Circuit V s) (root : Fin s) (z : Flow s)
    (plus : ∀ g ∈ additions C, 0 ≤ leftUse z g ∧ 0 ≤ rightUse z g)
    (localOK : ∀ g, gateEquations C z g)
    (mass : ∀ g, use z g = impulse root g + incoming C z g) (g : Fin s) :
    0 ≤ use z g := by
  rw [mass g]
  apply add_nonneg (by unfold impulse; split <;> norm_num)
  apply Finset.sum_nonneg
  intro p _
  apply add_nonneg
  · split
    · have earlier := left_before C p g (by assumption)
      exact (operand_nonnegative C z plus localOK p
        (usage_nonnegative C root z plus localOK mass p)).1
    · exact le_rfl
  · split
    · have earlier := right_before C p g (by assumption)
      exact (operand_nonnegative C z plus localOK p
        (usage_nonnegative C root z plus localOK mass p)).2
    · exact le_rfl
termination_by s-g.val
decreasing_by all_goals have _h := p.isLt; omega

private noncomputable def incomingLinear (C : Circuit V s) (g : Fin s) :
    Flow s →ₗ[ℝ] ℝ :=
  ∑ p : Fin s,
    ((if C.leftChild p = some g then (LinearMap.proj (p,1) : Flow s →ₗ[ℝ] ℝ) else 0) +
     (if C.rightChild p = some g then (LinearMap.proj (p,2) : Flow s →ₗ[ℝ] ℝ) else 0))

@[simp] private theorem incomingLinear_apply (C : Circuit V s) (g : Fin s) (z : Flow s) :
    incomingLinear C g z = incoming C z g := by
  classical
  simp only [incomingLinear,incoming,LinearMap.sum_apply,LinearMap.add_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp [leftUse,rightUse]

private def localLinear (C : Circuit V s) (g : Fin s) (j : Fin 3) :
    Flow s →ₗ[ℝ] ℝ :=
  let u : Flow s →ₗ[ℝ] ℝ := LinearMap.proj (g,0)
  let l : Flow s →ₗ[ℝ] ℝ := LinearMap.proj (g,1)
  let r : Flow s →ₗ[ℝ] ℝ := LinearMap.proj (g,2)
  match C.gates g with
  | .zero => if j = 0 then u else if j = 1 then l else r
  | .monomial _ => if j = 0 then l else if j = 1 then r else 0
  | .add _ _ => if j = 0 then l+r-u else 0
  | .mul _ _ => if j = 0 then l-u else if j = 1 then r-u else 0

private noncomputable def inequality (C : Circuit V s) (i : ↥(additions C) × Fin 2) :
    Flow s →ᵃ[ℝ] ℝ :=
  (-LinearMap.proj (i.1.val,i.2.succ) : Flow s →ₗ[ℝ] ℝ).toAffineMap

private noncomputable def equation (C : Circuit V s) (root : Fin s) (i : Fin s × Option (Fin 3)) :
    Flow s →ᵃ[ℝ] ℝ :=
  match i.2 with
  | none =>
    (LinearMap.proj (i.1,0)-incomingLinear C i.1).toAffineMap -
      AffineMap.const ℝ (Flow s) (impulse root i.1)
  | some j => (localLinear C i.1 j).toAffineMap

private noncomputable def projection (C : Circuit V s) : Flow s →ₗ[ℝ] (V → ℝ) :=
  ∑ g : Fin s, (LinearMap.proj (g,0)).smulRight (C.leafExponent g)

@[simp] private theorem projection_apply (C : Circuit V s) (z : Flow s) :
    projection C z = flowPoint C z := by
  simp [projection,flowPoint,use]

private theorem localLinear_iff (C : Circuit V s) (z : Flow s) (g : Fin s) :
    (∀ j, localLinear C g j z = 0) ↔ gateEquations C z g := by
  constructor
  · intro h
    have at0 := h 0
    have at1 := h 1
    have at2 := h 2
    cases hg : C.gates g <;> simp_all [localLinear,gateEquations,sub_eq_zero,use,leftUse,rightUse]
  · intro h j
    fin_cases j <;> cases hg : C.gates g <;>
      simp_all [localLinear,gateEquations,use,leftUse,rightUse]

private theorem affineFeasible_iff (C : Circuit V s) (root : Fin s) (z : Flow s) :
    ((∀ i, inequality C i z ≤ 0) ∧ ∀ j, equation C root j z = 0) ↔ Feasible C root z := by
  constructor
  · rintro ⟨ineq,eqs⟩
    have plus (g : Fin s) (hg : g ∈ additions C) :
        0 ≤ leftUse z g ∧ 0 ≤ rightUse z g := by
      refine ⟨?_,?_⟩
      · simpa [inequality,leftUse] using ineq (⟨g,hg⟩,0)
      · simpa [inequality,rightUse] using ineq (⟨g,hg⟩,1)
    have localOK (g : Fin s) : gateEquations C z g :=
      (localLinear_iff C z g).mp (fun j => eqs (g,some j))
    have mass (g : Fin s) : use z g = impulse root g + incoming C z g := by
      have hg := eqs (g,none)
      simp [equation] at hg
      unfold use
      linarith
    refine ⟨?_,localOK,mass⟩
    rintro ⟨g,k⟩
    have useOK := usage_nonnegative C root z plus localOK mass g
    have operands := operand_nonnegative C z plus localOK g useOK
    fin_cases k
    · exact useOK
    · exact operands.1
    · exact operands.2
  · rintro ⟨nonnegative,localOK,mass⟩
    constructor
    · rintro ⟨g,k⟩
      fin_cases k
      · simpa [inequality] using nonnegative (g.val,1)
      · simpa [inequality] using nonnegative (g.val,2)
    · rintro ⟨g,k⟩
      cases k with
      | none =>
        have same := mass g
        simp [equation]
        unfold use at same
        linarith
      | some j => exact (localLinear_iff C z g).mpr (localOK g) j

theorem feasible_convex (C : Circuit V s) (root : Fin s) : Convex ℝ {z | Feasible C root z} := by
  have definition : {z | Feasible C root z} =
      (⋂ i, (inequality C i) ⁻¹' Set.Iic 0) ∩ (⋂ j, (equation C root j) ⁻¹' ({0} : Set ℝ)) := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage,
      Set.mem_Iic,Set.mem_singleton_iff,affineFeasible_iff]
  rw [definition]
  exact (convex_iInter fun i => (convex_Iic _).affine_preimage _).inter
    (convex_iInter fun j => (convex_singleton _).affine_preimage _)

theorem flowImage_convex (C : Circuit V s) (root : Fin s) :
    Convex ℝ (flowPoint C '' {z | Feasible C root z}) := by
  have fn : ((projection C).toAffineMap : Flow s → V → ℝ) = flowPoint C :=
    funext (projection_apply C)
  rw [← fn]
  exact (feasible_convex C root).affine_image (projection C).toAffineMap

private noncomputable def reindexFormulation
    {I J W : Type} [Fintype I] [Fintype J] [Fintype W] {P : Set (V → ℝ)}
    (ineq : I → (W → ℝ) →ᵃ[ℝ] ℝ) (eqs : J → (W → ℝ) →ᵃ[ℝ] ℝ)
    (project : (W → ℝ) →ᵃ[ℝ] (V → ℝ))
    (same : project '' {z | (∀ i, ineq i z ≤ 0) ∧ ∀ j, eqs j z = 0} = P) :
    LinearFormulation P (Fintype.card I) := by
  let wires := Fintype.equivFin W
  let inequations := Fintype.equivFin I
  let equations := Fintype.equivFin J
  let read := (readCoordinates wires).toAffineMap
  let le := fun i => (ineq (inequations.symm i)).comp read
  let eq := fun j => (eqs (equations.symm j)).comp read
  have headers (x : Fin (Fintype.card W) → ℝ) :
      (∀ i, le i x ≤ 0) ∧ (∀ j, eq j x = 0) ↔
        (∀ i, ineq i (read x) ≤ 0) ∧ ∀ j, eqs j (read x) = 0 := by
    constructor
    · rintro ⟨le',eq'⟩
      exact ⟨fun i => by simpa [le] using le' (inequations i),
        fun j => by simpa [eq] using eq' (equations j)⟩
    · rintro ⟨le',eq'⟩
      exact ⟨fun i => le' (inequations.symm i),fun j => eq' (equations.symm j)⟩
  refine { dimension := Fintype.card W, equations := Fintype.card J,
           le := le, eq := eq, projection := project.comp read, projects := ?_ }
  rw [← same]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨read x,(headers x).mp hx,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    let x : Fin (Fintype.card W) → ℝ := fun w => z (wires.symm w)
    have decoded : read x = z := by
      funext w
      change z (wires.symm (wires w)) = z w
      rw [Equiv.symm_apply_apply]
    refine ⟨x,(headers x).mpr (by simpa only [decoded,Set.mem_ofPred_eq] using hz),?_⟩
    change project (read x) = project z
    rw [decoded]

theorem formulation_of_flowImage (C : Circuit V s) (root : Fin s) {P : Set (V → ℝ)}
    (same : flowPoint C '' {z | Feasible C root z} = P) :
    Nonempty (LinearFormulation P (2*(additions C).card)) := by
  have exactImage :
      (projection C).toAffineMap '' {z | (∀ i, inequality C i z ≤ 0) ∧ ∀ j, equation C root j z = 0} = P := by
    rw [show ((projection C).toAffineMap : Flow s → V → ℝ) = flowPoint C
          from funext (projection_apply C)]
    simpa only [affineFeasible_iff] using same
  have result := reindexFormulation (inequality C) (equation C root) (projection C).toAffineMap exactImage
  simpa [Fintype.card_prod,Fintype.card_coe,Nat.mul_comm] using Nonempty.intro result

end PEqualNP.ResolutionCover.NewtonFlow
