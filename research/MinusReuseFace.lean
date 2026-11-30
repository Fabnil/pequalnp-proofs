import MinusProbeWitnesses
import InterceptHalfLowerBound

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF)
open BalancedSlice
open Polytope (LinearFormulation matchingPolytope point selectedCoordinates weightedScore satPoints)
open scoped BigOperators

variable {s : ℕ} {B : Finset Triple}

noncomputable def zeroMinusSlopeFace {V : Type} [Fintype V] (C : Circuit V s) (q : ℕ) : Set (V → ℝ) :=
  taggedInputSlope '' ((minusTaggedPolytope C ∩ {x | x minusCoordinate=0}) ∩
    {x | taggedSlopeMass x=(q:ℝ)})

theorem zeroMinusSlopeFace_formulation {V : Type} [Fintype V] (C : Circuit V s) (q : ℕ) :
    Nonempty (LinearFormulation (zeroMinusSlopeFace C q) (2*C.maximumGates.card)) := by
  obtain ⟨F⟩ := minusTaggedPolytope_formulation C
  let neg : (V ⊕ Bool → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj minusCoordinate
  let F₁ := F.cut neg.toAffineMap 0
  let F₂ := F₁.cut taggedSlopeMass.toAffineMap (q:ℝ)
  exact ⟨F₂.project taggedInputSlope.toAffineMap rfl⟩

private theorem tagged_nonnegative_bias {V : Type} (p : (V ⊕ Bool) →₀ ℕ)
    (zero : p minusCoordinate=0) :
    -(0:ℝ) ≤ (p (.inr true):ℝ)-(p minusCoordinate:ℝ) := by
  simp [zero]

/-- With a negative-use-free attainer on each cover's own probe, two
equations in the signed flow polytope recover the matching polytope. -/
theorem zeroMinusSlopeFace_eq_matchingPolytope (C : Circuit ↥B s) (shape : SharedMinusUnit C)
    {q : ℕ} {ε : ℝ} (accurate : 2*ε<1) (room : q+3≤B.card)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3)
    (possible : Satisfiable (perfectCNF B))
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (witnesses : MinusProbeWitnesses C 0) : zeroMinusSlopeFace C q = matchingPolytope B := by
  classical
  have margin : ε+0<1 := by linarith only [accurate]
  have cap (w : ↥B → ℝ) (legal : RankInput B q w) : eval C w C.output≤2*(q:ℝ)+ε := by
    obtain ⟨b,fit,bound⟩ := (approx w legal).2
    exact bound.trans (add_le_add_left (rank_cover_score_le_top banks legal b fit) _)
  have fit w legal := (approx w legal).2
  obtain ⟨F⟩ := zeroMinusSlopeFace_formulation C q
  apply le_antisymm
  · rintro _ ⟨x,⟨⟨member,zero⟩,mass⟩,rfl⟩
    change x minusCoordinate=0 at zero
    change taggedSlopeMass x=(q:ℝ) at mass
    obtain ⟨I,inst,w,p,nonneg,total,legal,center⟩ := minusTaggedPolytope_combination member
    let X (i : I) := NewtonFlow.Circuit.exponent (p i)
    have zero_sum : (∑ i, w i*X i minusCoordinate)=0 := by
      rw [← finite_combination_evaluation, show (∑ i,w i • X i)=x from center,zero]
    have no_minus (i : I) (pos : 0<w i) : p i minusCoordinate=0 := by
      have term := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (nonneg j) (Nat.cast_nonneg (p j minusCoordinate)))).mp
          zero_sum i (Finset.mem_univ i)
      exact_mod_cast (mul_eq_zero.mp term).resolve_left pos.ne'
    have mass_limit (i : I) (pos : 0<w i) : (∑ j, p i (.inl j))≤q := by
      have bias := tagged_nonnegative_bias (p i) (no_minus i pos)
      exact rank_affine_mass_le cap (by omega) _ bias margin
        (fun u _ => tagged_monomial_affine_le C shape (legal i) u)
    have mass_sum : (∑ i,w i*taggedSlopeMass (X i))=(q:ℝ) := by
      rw [← mass, ← center, map_sum]
      simp only [map_smul, smul_eq_mul, X]
    have limit_real (i : I) (pos : 0<w i) : taggedSlopeMass (X i)≤(q:ℝ) := by
      rw [taggedSlopeMass_apply]
      change (∑ j, (p i (.inl j):ℝ))≤(q:ℝ)
      rw [← Nat.cast_sum]
      exact_mod_cast mass_limit i pos
    have deficits : (∑ i,w i*((q:ℝ)-taggedSlopeMass (X i)))=0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul, mass_sum, sub_self]
    have deficit_nonneg (i : I) : 0≤w i*((q:ℝ)-taggedSlopeMass (X i)) := by
      rcases (nonneg i).eq_or_lt with zero | positive
      · simp [← zero]
      · exact mul_nonneg (nonneg i) (sub_nonneg.mpr (limit_real i positive))
    have exact_mass (i : I) (pos : 0<w i) : (∑ j, p i (.inl j))=q := by
      have term := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => deficit_nonneg j)).mp
        deficits i (Finset.mem_univ i)
      have eq := (sub_eq_zero.mp ((mul_eq_zero.mp term).resolve_left pos.ne')).symm
      rw [taggedSlopeMass_apply] at eq
      change (∑ j, (p i (.inl j):ℝ))=(q:ℝ) at eq
      exact_mod_cast eq
    have is_mask (i : I) (pos : 0<w i) :
        taggedInputSlope (X i) ∈ satPoints (perfectCNF B) := by
      obtain ⟨_,b,valid,slopes⟩ := rank_affine_cover_of_mass_eq fit banks degree room _
        (tagged_nonnegative_bias (p i) (no_minus i pos)) margin
        (fun u _ => tagged_monomial_affine_le C shape (legal i) u) (exact_mass i pos)
      exact ⟨b,valid,slopes.symm⟩
    obtain ⟨seed,seedFit⟩ := possible
    let masks (i : I) := if 0<w i then taggedInputSlope (X i) else point seed
    have eachMem (i : I) : masks i ∈ satPoints (perfectCNF B) := by
      by_cases positive : 0<w i
      · simpa only [masks, ite_eq_left positive] using is_mask i positive
      · simp only [masks, ite_eq_right positive]
        exact ⟨seed,seedFit,rfl⟩
    have image_center : (∑ i,w i • masks i) = taggedInputSlope x := calc
      _ = ∑ i,w i • taggedInputSlope (X i) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases (nonneg i).eq_or_lt with zero | positive
        · simp [← zero]
        · simp only [masks, ite_eq_left positive]
      _ = taggedInputSlope x := by rw [← center,map_sum]; simp only [map_smul,X]
    exact mem_convexHull_of_exists_fintype w masks nonneg total eachMem image_center
  · change convexHull ℝ (satPoints (perfectCNF B)) ⊆ zeroMinusSlopeFace C q
    apply convexHull_min _ F.convex
    rintro _ ⟨b,bFit,rfl⟩
    let w := rankProbe (selectedCoordinates b)
    obtain ⟨z,valid,attains,load⟩ := witnesses b bFit
    obtain ⟨p,legal,zero,hits⟩ := exists_monomial_of_attaining_flow C shape w z valid attains load
    have minusZero : p minusCoordinate=0 := by
      exact_mod_cast le_antisymm zero (Nat.cast_nonneg (p minusCoordinate))
    obtain ⟨rank,score⟩ := rank_cover_probe_value banks b bFit
    have peak := (approx w rank).1 b bFit
    have high : 2*(q:ℝ)-ε≤eval C w C.output := by
      change weightedScore w (point b) ≤ eval C w C.output + ε at peak
      change weightedScore w (point b) = 2*(q:ℝ) at score
      linarith only [peak,score]
    have mask := rank_affine_eq_cover_of_attains fit banks degree room (fun i => p (.inl i))
      (tagged_nonnegative_bias p minusZero) margin
      (fun u _ => tagged_monomial_affine_le C shape legal u) b bFit accurate high hits
    refine ⟨NewtonFlow.Circuit.exponent p,⟨⟨taggedExponent_mem legal,?_⟩,?_⟩,mask⟩
    · change (p minusCoordinate:ℝ)=0
      simp [minusZero]
    · change taggedSlopeMass (NewtonFlow.Circuit.exponent p)=(q:ℝ)
      rw [taggedSlopeMass_apply]
      have size := Polytope.matching_total B (point b) (subset_convexHull ℝ _ ⟨b,bFit,rfl⟩)
      rw [banks 0] at size
      change (∑ i, (fun i : ↥B => (p (.inl i):ℝ)) i)=(q:ℝ)
      rw [mask]
      simpa only [weightedScore,one_mul] using size

end PEqualNP.ResolutionCover.ScaledMaxPlus
