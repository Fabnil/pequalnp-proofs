import CalibratedApproxSlopes
import MinusReuseRelaxation

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (rankProbe rankInput_rankProbe)
open Polytope (l1Distance l1Expansion matchingPolytope point)
open scoped BigOperators

variable {B : Finset Triple} {s : ℕ}

/-- The two section inequalities control the average mass deficit and negative
intercept of the monomials, even when individual monomials violate the cuts. -/
theorem approxCalibratedSlopes_near_matching (C : Circuit ↥B s) (shape : SharedMinusUnit C)
    {q E : ℕ} {ε : ℝ} (half : B.card=2*q) (qLarge : 3≤q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (error : ε≤(E:ℝ))
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) ε)
    (calibration : eval C (fun _ => 3) C.output ≤ 3*(q:ℝ)+(E:ℝ)) :
    approxCalibratedSlopes C q E ⊆ l1Expansion (matchingPolytope B) (333*(E:ℝ)) := by
  classical
  rintro _ ⟨x,⟨⟨member,massX⟩,valueX⟩,rfl⟩
  obtain ⟨I,inst,w,p,nonneg,total,legal,center⟩ := minusTaggedPolytope_combination member
  let X (i : I) := NewtonFlow.Circuit.exponent (p i)
  let slope (i : I) := taggedInputSlope (X i)
  let m (i : I) := ∑ t : ↥B, p i (.inl t)
  let beta (i : I) := (p i (.inr true):ℝ) - (p i minusCoordinate:ℝ)
  let deficit (i : I) := q-m i
  let excess (i : I) := m i-q
  let negative (i : I) := p i minusCoordinate - p i (.inr true)
  let gap (i : I) := 3*(q:ℝ)+(E:ℝ)-taggedUniformValue 3 (X i)
  have xMass (i : I) : taggedSlopeMass (X i) = (m i:ℝ) := taggedSlopeMass_exponent (p i)
  have uniform (i : I) : taggedUniformValue 3 (X i) = beta i+3*(m i:ℝ) := by
    rw [taggedUniformValue_apply, xMass]
    rfl
  have gapNonneg (i : I) : 0≤gap i := sub_nonneg.mpr
    ((taggedUniformValue_le C shape 3 (taggedExponent_mem (legal i))).trans calibration)
  have deficitGap (i : I) : (deficit i:ℝ)≤gap i := by
    by_cases light : m i ≤ q
    · obtain ⟨S, size, double⟩ := rank_can_double_slope (fun t => p i (.inl t)) light (by omega)
      have affine := tagged_monomial_affine_le C shape (legal i) (rankProbe S)
      rw [double] at affine
      have bound := affine.trans (certificate_cap cert banks _ (rankInput_rankProbe S size))
      change beta i+2*(m i:ℝ) ≤ 2*(q:ℝ)+ε at bound
      dsimp only [deficit, gap]
      rw [Nat.cast_sub light, uniform]
      linarith only [bound,error]
    · have zero : deficit i = 0 := Nat.sub_eq_zero_of_le (by omega : q ≤ m i)
      simpa only [zero, Nat.cast_zero] using gapNonneg i
  have massBalance (i : I) : (excess i:ℝ) = (m i:ℝ)-(q:ℝ)+(deficit i:ℝ) := by
    have count : m i+deficit i=q+excess i := by dsimp only [deficit,excess]; omega
    have cast : (m i:ℝ)+(deficit i:ℝ)=(q:ℝ)+(excess i:ℝ) := by exact_mod_cast count
    linarith only [cast]
  have negativeEq (i : I) : (negative i:ℝ) = max 0 (-beta i) := by
    dsimp only [negative,beta]
    by_cases h : p i (.inr true) ≤ p i minusCoordinate
    · have cast : (p i (.inr true):ℝ)≤(p i minusCoordinate:ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub h, max_eq_right (by linarith only [cast])]
      ring
    · have le : p i minusCoordinate ≤ p i (.inr true) := by omega
      have cast : (p i minusCoordinate:ℝ)≤(p i (.inr true):ℝ) := by exact_mod_cast le
      rw [Nat.sub_eq_zero_of_le le, Nat.cast_zero, max_eq_left (by linarith only [cast])]
  have negativeBound (i : I) : (negative i:ℝ)≤gap i+3*(excess i:ℝ) := by
    rw [negativeEq]
    apply max_le
    · exact add_nonneg (gapNonneg i) (by positivity)
    · dsimp only [gap]
      rw [uniform]
      linarith only [massBalance i, Nat.cast_nonneg (α:=ℝ) E,
        Nat.cast_nonneg (α:=ℝ) (deficit i)]
  have valueCenter : (∑ i,w i*taggedUniformValue 3 (X i)) = taggedUniformValue 3 x := by
    rw [← center,map_sum]
    simp only [map_smul,smul_eq_mul,X]
  have massCenter : (∑ i,w i*(m i:ℝ)) = taggedSlopeMass x := by
    rw [← center,map_sum]
    simp only [map_smul,smul_eq_mul,← xMass,X]
  have avgGap : (∑ i,w i*gap i)≤4*(E:ℝ) := by
    dsimp only [gap]
    rw [Finset.sum_congr rfl (fun _ _ => mul_sub _ _ _), Finset.sum_sub_distrib,
      ← Finset.sum_mul,total,one_mul,valueCenter]
    change 3*(q:ℝ)-3*(E:ℝ) ≤ taggedUniformValue 3 x at valueX
    linarith only [valueX]
  have avgDeficit : (∑ i,w i*(deficit i:ℝ))≤4*(E:ℝ) :=
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (deficitGap i) (nonneg i)).trans avgGap
  have avgExcess : (∑ i,w i*(excess i:ℝ))≤6*(E:ℝ) := calc
    _ = ∑ i,(w i*(m i:ℝ)-w i*(q:ℝ)+w i*(deficit i:ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [massBalance]
      ring
    _ = taggedSlopeMass x-(q:ℝ)+∑ i,w i*(deficit i:ℝ) := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
        massCenter,total,one_mul]
    _ ≤ _ := by
      change taggedSlopeMass x ≤ (q:ℝ)+2*(E:ℝ) at massX
      linarith only [massX,avgDeficit]
  have avgNegative : (∑ i,w i*(negative i:ℝ))≤22*(E:ℝ) := calc
    _ ≤ ∑ i,w i*(gap i+3*(excess i:ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (negativeBound i) (nonneg i)
    _ = ∑ i,(w i*gap i+3*(w i*(excess i:ℝ))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i,w i*gap i)+3*(∑ i,w i*(excess i:ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith only [avgGap,avgExcess]
  have each (i : I) : ∃ b, Satisfies b (perfectCNF B) ∧
      l1Distance (slope i) (point b) ≤ 11*((negative i:ℝ)+(E:ℝ))+20*(deficit i:ℝ) := by
    have bias : -(negative i:ℝ) ≤ beta i := by
      rw [negativeEq]
      linarith only [le_max_right (0:ℝ) (-beta i)]
    obtain ⟨_,b,fit,near⟩ := rank_affine_proximity_of_upper half qLarge banks degree cert.1
      error (fun t => p i (.inl t)) bias (fun u _ => tagged_monomial_affine_le C shape (legal i) u)
    push_cast at near
    exact ⟨b,fit,near⟩
  choose b valid near using each
  have slopeCenter : (∑ i,w i • slope i)=taggedInputSlope x := by
    rw [← center,map_sum]
    simp only [map_smul,slope,X]
  have avgDistance : (∑ i,w i*l1Distance (slope i) (point (b i))) ≤ 333*(E:ℝ) := calc
    _ ≤ ∑ i,w i*(11*((negative i:ℝ)+(E:ℝ))+20*(deficit i:ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (near i) (nonneg i)
    _ = ∑ i,(11*(w i*(negative i:ℝ))+11*(w i*(E:ℝ))+20*(w i*(deficit i:ℝ))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 11*(∑ i,w i*(negative i:ℝ))+11*(E:ℝ)+20*(∑ i,w i*(deficit i:ℝ)) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        ← Finset.mul_sum,← Finset.sum_mul,total,one_mul]
    _ ≤ _ := by linarith only [avgNegative,avgDeficit]
  refine ⟨∑ i,w i • point (b i),?_,?_⟩
  · exact mem_convexHull_of_exists_fintype w (fun i => point (b i)) nonneg total
      (fun i => ⟨b i,valid i,rfl⟩) rfl
  · rw [← slopeCenter]
    exact (l1Distance_combination_le w nonneg slope (fun i => point (b i))).trans avgDistance

end PEqualNP.ResolutionCover.ScaledMaxPlus
