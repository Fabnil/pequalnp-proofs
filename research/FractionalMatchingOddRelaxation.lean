import PerfectMatchingOddRelaxations

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open Polytope (LinearFormulation point readCoordinates)
open scoped BigOperators Classical

private def incidentEdges {n : ℕ} (v : Fin n) : Finset (Edge n) :=
  Finset.univ.filter (fun e => e.val.1 = v ∨ e.val.2 = v)

@[simp] private theorem mem_incidentEdges {n : ℕ} {v : Fin n} {e : Edge n} :
    e ∈ incidentEdges v ↔ Incident v e := by simp [incidentEdges, Incident]

/-- Nonnegative edge weights of degree one at every vertex. -/
def fractionalDegreePolytope (m : ℕ) : Set (Edge (m+1) → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ v, (∑ e ∈ incidentEdges v, x e) = 1}

private noncomputable def degreeMap {n : ℕ} (v : Fin n) : (Edge n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e ∈ incidentEdges v, LinearMap.proj e

private theorem degreeMap_apply {n : ℕ} (v : Fin n) (x : Edge n → ℝ) :
    degreeMap v x = ∑ e ∈ incidentEdges v, x e := by
  simp only [degreeMap, LinearMap.sum_apply, LinearMap.proj_apply]

private theorem fractionalDegree_convex (m : ℕ) : Convex ℝ (fractionalDegreePolytope m) := by
  have same : fractionalDegreePolytope m =
      (⋂ e, (LinearMap.proj e : (Edge (m+1) → ℝ) →ₗ[ℝ] ℝ) ⁻¹' Set.Ici 0) ∩
      (⋂ v, (degreeMap v) ⁻¹' {1}) := by
    ext x
    simp only [fractionalDegreePolytope, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, Set.mem_singleton_iff,
      LinearMap.proj_apply, degreeMap_apply]
  rw [same]
  apply Convex.inter
  · apply convex_iInter
    intro e
    exact (convex_Ici (0:ℝ)).linear_preimage
      (LinearMap.proj e : (Edge (m+1) → ℝ) →ₗ[ℝ] ℝ)
  · apply convex_iInter
    intro v
    exact (convex_singleton (1:ℝ)).linear_preimage (degreeMap v)

/-- Each perfect matching has degree one, so its convex hull lies in the
fractional degree polytope. -/
theorem perfectMatchingPolytope_subset_fractionalDegree (m : ℕ) :
    PerfectMatchingPolytope m ⊆ fractionalDegreePolytope m := by
  apply convexHull_min _ (fractionalDegree_convex m)
  rintro _ ⟨b,rfl⟩
  refine ⟨fun e => by cases h : b.val e <;> norm_num [point,h],?_⟩
  intro v
  obtain ⟨e,fit,unique⟩ := b.property v
  have single : (incidentEdges v).filter (fun f => b.val f = true) = {e} := by
    ext f
    rw [Finset.mem_filter, mem_incidentEdges, Finset.mem_singleton]
    exact ⟨unique f, fun h => h ▸ fit⟩
  simp [point, Finset.sum_boole, single]

/-- One inequality per edge and one equation per vertex give a formulation
of the fractional degree polytope. -/
noncomputable def fractionalDegreeFormulation (m : ℕ) :
    LinearFormulation (fractionalDegreePolytope m) (Fintype.card (Edge (m+1))) := by
  classical
  let N := Fintype.card (Edge (m+1))
  let wire := Fintype.equivFin (Edge (m+1))
  let inequalities (i : Fin N) : (Fin N → ℝ) →ᵃ[ℝ] ℝ :=
    (-(LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ)).toAffineMap
  let equations (v : Fin (m+1)) : (Fin N → ℝ) →ᵃ[ℝ] ℝ :=
    (∑ e ∈ incidentEdges v,
      (LinearMap.proj (wire e) : (Fin N → ℝ) →ₗ[ℝ] ℝ)).toAffineMap -
        AffineMap.const ℝ (Fin N → ℝ) 1
  let project : (Fin N → ℝ) →ᵃ[ℝ] (Edge (m+1) → ℝ) :=
    (readCoordinates wire).toAffineMap
  have eqValue (v : Fin (m+1)) (z : Fin N → ℝ) :
      equations v z = (∑ e ∈ incidentEdges v, z (wire e))-1 := by
    simp [equations, LinearMap.sum_apply]
  refine ⟨N,m+1,inequalities,equations,project,?_⟩
  ext x
  constructor
  · rintro ⟨z,⟨nonneg,degree⟩,rfl⟩
    refine ⟨fun e => neg_nonpos.mp (nonneg (wire e)),?_⟩
    intro v
    have h := degree v
    rw [eqValue] at h
    exact sub_eq_zero.mp h
  · intro hx
    let z (i : Fin N) := x (wire.symm i)
    have agrees (e : Edge (m+1)) : z (wire e) = x e := by simp [z]
    refine ⟨z,⟨?_,?_⟩,funext agrees⟩
    · intro i
      obtain ⟨e,rfl⟩ := wire.surjective i
      change -z (wire e) ≤ 0
      rw [agrees]
      exact neg_nonpos.mpr (hx.1 e)
    · intro v
      rw [eqValue]
      simp only [agrees, hx.2 v, sub_self]

private theorem internal_edge_count_twice {n : ℕ} (U : Finset (Fin n)) {e : Edge n}
    (inside : e ∈ internalEdges U) (z : ℝ) :
    (∑ v ∈ U, if Incident v e then z else 0) = 2*z := by
  classical
  have both := mem_internalEdges.mp inside
  have endpoints : U.filter (fun v => Incident v e) = {e.val.1,e.val.2} := by
    apply Finset.ext
    intro v
    constructor
    · intro hit
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases (Finset.mem_filter.mp hit).2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · intro hit
      rw [Finset.mem_insert, Finset.mem_singleton] at hit
      rcases hit with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨both.1,Or.inl rfl⟩
      · exact Finset.mem_filter.mpr ⟨both.2,Or.inr rfl⟩
  rw [← Finset.sum_filter, endpoints]
  simp [ne_of_lt e.property, two_mul]

/-- Internal edges use two degrees of the given vertex set. -/
theorem fractionalDegree_internal_le {m : ℕ} (U : Finset (Fin (m+1)))
    {x : Edge (m+1) → ℝ} (member : x ∈ fractionalDegreePolytope m) :
    (∑ e ∈ internalEdges U, x e) ≤ (U.card:ℝ)/2 := by
  classical
  have compare (v : Fin (m+1)) :
      (∑ e ∈ internalEdges U, if Incident v e then x e else 0) ≤
        ∑ e ∈ incidentEdges v, x e := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ he => mem_incidentEdges.mpr (Finset.mem_filter.mp he).2) (fun e _ _ => member.1 e)
  have double : 2*(∑ e ∈ internalEdges U, x e) ≤ (U.card:ℝ) := calc
    _ = ∑ e ∈ internalEdges U, 2*x e := Finset.mul_sum ..
    _ = ∑ e ∈ internalEdges U, ∑ v ∈ U, if Incident v e then x e else 0 :=
      Finset.sum_congr rfl (fun e he => (internal_edge_count_twice U he (x e)).symm)
    _ = ∑ v ∈ U, ∑ e ∈ internalEdges U, if Incident v e then x e else 0 := Finset.sum_comm
    _ ≤ ∑ v ∈ U, ∑ e ∈ incidentEdges v, x e := Finset.sum_le_sum fun v _ => compare v
    _ = (U.card:ℝ) := by simp [member.2]
  linarith only [double]

/-- A half-unit shift suffices for every odd-set inequality. -/
theorem fractionalDegree_shifted_odd_set_le {m : ℕ} {ρ : ℝ}
    (U : Finset (Fin (m+1))) (half : (1:ℝ)/2 ≤ ρ)
    {x : Edge (m+1) → ℝ} (member : x ∈ fractionalDegreePolytope m) :
    (∑ e ∈ internalEdges U, x e) ≤ ((U.card:ℝ)-1)/2+ρ := by
  linarith only [fractionalDegree_internal_le U member, half]

theorem PerfectMatchingOddRelaxationBound.le_edge_card {m L : ℕ} {ρ : ℝ}
    (hard : PerfectMatchingOddRelaxationBound m ρ L) (half : (1:ℝ)/2 ≤ ρ) :
    L ≤ Fintype.card (Edge (m+1)) :=
  hard _ (fractionalDegreePolytope m) (fractionalDegreeFormulation m)
    (perfectMatchingPolytope_subset_fractionalDegree m)
    (fun U _ _ member => fractionalDegree_shifted_odd_set_le U half member)

end PEqualNP.ResolutionCover.MatchingStarCNF
