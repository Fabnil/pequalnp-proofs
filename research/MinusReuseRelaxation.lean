import MinusProbeWitnesses
import RankOwnCoverProximity

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (RankInput rankProbe rank_own_cover_proximity_of_peak)
open Polytope (LinearFormulation l1Distance l1Expansion matchingPolytope
  satPoints point selectedCoordinates weightedScore)
open scoped BigOperators

variable {s : ℕ} {B : Finset Triple}

/-- Project the full tagged flow image after clipping negative use and input mass. -/
noncomputable def boundedMinusSlopes {V : Type} [Fintype V] (C : Circuit V s) (K lower : ℕ) :
    Set (V → ℝ) :=
  taggedInputSlope '' ((minusTaggedPolytope C ∩ {x | x minusCoordinate≤(K:ℝ)}) ∩
    {x | (lower:ℝ)≤taggedSlopeMass x})

theorem boundedMinusSlopes_formulation {V : Type} [Fintype V] (C : Circuit V s) (K lower : ℕ) :
    Nonempty (LinearFormulation (boundedMinusSlopes C K lower) (2*C.maximumGates.card+2)) := by
  obtain ⟨F⟩ := minusTaggedPolytope_formulation C
  let N : (V ⊕ Bool → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj minusCoordinate
  let neg := N.toAffineMap - AffineMap.const ℝ (V ⊕ Bool → ℝ) (K:ℝ)
  let mass := AffineMap.const ℝ (V ⊕ Bool → ℝ) (lower:ℝ) - taggedSlopeMass.toAffineMap
  let F' := (F.restrictLE neg).restrictLE mass
  refine ⟨F'.project taggedInputSlope.toAffineMap ?_⟩
  unfold boundedMinusSlopes
  congr 1
  ext x
  change ((x∈minusTaggedPolytope C ∧ x minusCoordinate-(K:ℝ)≤0) ∧
      (lower:ℝ)-taggedSlopeMass x≤0) ↔
    (x∈minusTaggedPolytope C ∧ x minusCoordinate≤(K:ℝ)) ∧ (lower:ℝ)≤taggedSlopeMass x
  simp only [sub_nonpos]

private theorem l1Distance_combination_le {I V : Type} [Fintype I] [Fintype V]
    (w : I → ℝ) (weight : ∀ i, 0≤w i) (p b : I → V → ℝ) :
    l1Distance (∑ i,w i • p i) (∑ i,w i • b i) ≤ ∑ i,w i*l1Distance (p i) (b i) := by
  unfold l1Distance
  calc
    _ = ∑ j : V, |∑ i,w i*(p i j-b i j)| := by
      simp only [finite_combination_evaluation, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ j : V, ∑ i, |w i*(p i j-b i j)| :=
      Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [abs_mul, abs_of_nonneg (weight i), Finset.mul_sum]

/-- Average negative multiplicity and the input mass constraint control all
projected slopes, including slopes of fractional feasible flows. -/
theorem boundedMinusSlopes_near_matching_of_upper (C : Circuit ↥B s) (shape : SharedMinusUnit C)
    {q K E : ℕ} {ε : ℝ} (half : B.card=2*q) (qLarge : 3≤q)
    (room : 2*E≤q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3)
    (error : ε≤(E:ℝ))
    (upper : ∀ w, RankInput B q w →
      ∃ b, Satisfies b (perfectCNF B) ∧ eval C w C.output ≤ weightedScore w (point b)+ε) :
    boundedMinusSlopes C K (q-2*E) ⊆ l1Expansion (matchingPolytope B) (31*(K:ℝ)+71*(E:ℝ)) := by
  classical
  rintro _ ⟨x,⟨⟨member,load⟩,mass⟩,rfl⟩
  have loadX : x minusCoordinate≤(K:ℝ) := load
  have massX : (q:ℝ)-2*(E:ℝ)≤taggedSlopeMass x := by
    change ((q-2*E:ℕ):ℝ)≤taggedSlopeMass x at mass
    push_cast [Nat.cast_sub room] at mass
    exact mass
  obtain ⟨I,inst,w,p,nonneg,total,legal,center⟩ := minusTaggedPolytope_combination member
  let X (i : I) := NewtonFlow.Circuit.exponent (p i)
  let slope (i : I) := taggedInputSlope (X i)
  let k (i : I) := p i minusCoordinate
  let m (i : I) := ∑ j : ↥B, p i (.inl j)
  have massX_i (i : I) : taggedSlopeMass (X i)=(m i:ℝ) := by
    rw [taggedSlopeMass_apply]
    change (∑ j, (p i (.inl j):ℝ))=((∑ j, p i (.inl j):ℕ):ℝ)
    rw [Nat.cast_sum]
  have each (i : I) : m i≤q+k i+E ∧ ∃ b, Satisfies b (perfectCNF B) ∧
      l1Distance (slope i) (point b)≤((11*(k i+E)+20*(q-m i):ℕ):ℝ) := by
    have bias : -(k i:ℝ)≤(p i (.inr true):ℝ)-(k i:ℝ) := by
      linarith only [Nat.cast_nonneg (α:=ℝ) (p i (.inr true))]
    exact rank_affine_proximity_of_upper half qLarge banks degree upper error (fun j => p i (.inl j))
      bias (fun u _ => tagged_monomial_affine_le C shape (legal i) u)
  choose b valid near using fun i => (each i).2
  have local_distance (i : I) : l1Distance (slope i) (point (b i))≤
      31*((k i:ℝ)+(E:ℝ))+20*((q:ℝ)-(m i:ℝ)) := by
    have cap := (each i).1
    have d : (q-m i)+m i≤q+k i+E := by omega
    have dR : ((q-m i:ℕ):ℝ)+(m i:ℝ)≤(q:ℝ)+(k i:ℝ)+(E:ℝ) := by exact_mod_cast d
    have bound := near i
    push_cast at bound
    linarith only [bound,dR]
  have avg_load : (∑ i,w i*(k i:ℝ))≤(K:ℝ) := by
    change (∑ i,w i*X i minusCoordinate)≤(K:ℝ)
    rw [← finite_combination_evaluation, show (∑ i,w i • X i)=x from center]
    exact loadX
  have mass_center : taggedSlopeMass x=∑ i,w i*(m i:ℝ) := by
    rw [← center,map_sum]
    simp only [map_smul, smul_eq_mul, ← massX_i, X]
  have avg_mass : (q:ℝ)-2*(E:ℝ)≤∑ i,w i*(m i:ℝ) := by
    rwa [mass_center] at massX
  have slope_center : (∑ i,w i • slope i)=taggedInputSlope x := by
    rw [← center,map_sum]
    simp only [map_smul,slope,X]
  have avg_distance : (∑ i,w i*l1Distance (slope i) (point (b i)))≤31*(K:ℝ)+71*(E:ℝ) := by
    calc
      _ ≤ ∑ i,w i*(31*((k i:ℝ)+(E:ℝ))+20*((q:ℝ)-(m i:ℝ))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (local_distance i) (nonneg i)
      _ = ∑ i,(31*(w i*(k i:ℝ))+(31*(E:ℝ)+20*(q:ℝ))*w i-20*(w i*(m i:ℝ))) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 31*(∑ i,w i*(k i:ℝ)) + (31*(E:ℝ)+20*(q:ℝ)) - 20*(∑ i,w i*(m i:ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, total, mul_one]
      _ ≤ _ := by linarith only [avg_load,avg_mass]
  refine ⟨∑ i,w i • point (b i),?_,?_⟩
  · exact mem_convexHull_of_exists_fintype w (fun i => point (b i)) nonneg total
      (fun i => ⟨b i,valid i,rfl⟩) rfl
  · rw [← slope_center]
    exact (l1Distance_combination_le w nonneg slope (fun i => point (b i))).trans avg_distance

theorem matching_near_boundedMinusSlopes_of_certificate (C : Circuit ↥B s) (shape : SharedMinusUnit C)
    {q K E : ℕ} {ε : ℝ} (half : B.card=2*q) (room : 3*(2*E+1)≤q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3)
    (error : ε≤(E:ℝ))
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) ε)
    (witnesses : MinusProbeWitnesses C K) :
    matchingPolytope B ⊆ l1Expansion (boundedMinusSlopes C K (q-2*E)) ((K:ℝ)+7*(E:ℝ)) := by
  let S := boundedMinusSlopes C K (q-2*E)
  obtain ⟨F⟩ := boundedMinusSlopes_formulation C K (q-2*E)
  have S_form : LinearFormulation S (2*C.maximumGates.card+2) := F
  change convexHull ℝ (satPoints (perfectCNF B)) ⊆ l1Expansion S ((K:ℝ)+7*(E:ℝ))
  apply convexHull_min _ (S_form.l1Expansion _).convex
  rintro _ ⟨b,valid,rfl⟩
  let w := rankProbe (selectedCoordinates b)
  obtain ⟨z,ok,hits,load⟩ := witnesses b valid
  obtain ⟨p,legal,loadP,hitsP⟩ := exists_monomial_of_attaining_flow C shape w z ok hits load
  let X := NewtonFlow.Circuit.exponent p
  have bias : -(p minusCoordinate:ℝ)≤(p (.inr true):ℝ)-(p minusCoordinate:ℝ) := by
    linarith only [Nat.cast_nonneg (α:=ℝ) (p (.inr true))]
  obtain ⟨mass,near⟩ := rank_own_cover_proximity_of_peak half banks degree room error cert.1 b valid (cert.2 b valid)
    (fun j => p (.inl j)) bias (fun u _ => tagged_monomial_affine_le C shape legal u) hitsP
  refine ⟨taggedInputSlope X,⟨X,⟨⟨taggedExponent_mem legal,loadP⟩,?_⟩,rfl⟩,?_⟩
  · change ((q-2*E:ℕ):ℝ)≤taggedSlopeMass X
    rw [taggedSlopeMass_apply]
    change ((q-2*E:ℕ):ℝ)≤∑ j : ↥B, (p (.inl j):ℝ)
    exact_mod_cast mass
  · rw [Polytope.l1Distance_comm]
    have close : l1Distance (taggedInputSlope X) (point b)≤((p minusCoordinate+7*E:ℕ):ℝ) := near
    push_cast at close
    linarith only [close,loadP]

theorem boundedMinusSlopes_near_matching (C : Circuit ↥B s) (shape : SharedMinusUnit C)
    {q K E : ℕ} {ε : ℝ} (half : B.card=2*q) (qLarge : 3≤q)
    (room : 2*E≤q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3)
    (error : ε≤(E:ℝ)) (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε) :
    boundedMinusSlopes C K (q-2*E) ⊆ l1Expansion (matchingPolytope B) (31*(K:ℝ)+71*(E:ℝ))  :=
  boundedMinusSlopes_near_matching_of_upper C shape half qLarge room banks degree error
    (fun w allowed => (approx w allowed).2)

theorem matching_near_boundedMinusSlopes (C : Circuit ↥B s) (shape : SharedMinusUnit C)
    {q K E : ℕ} {ε : ℝ} (half : B.card=2*q) (room : 3*(2*E+1)≤q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3)
    (error : ε≤(E:ℝ)) (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (witnesses : MinusProbeWitnesses C K) :
    matchingPolytope B ⊆ l1Expansion (boundedMinusSlopes C K (q-2*E)) ((K:ℝ)+7*(E:ℝ))  :=
  matching_near_boundedMinusSlopes_of_certificate C shape half room banks degree error
    (approx.coverPeakCertificate banks) witnesses

end PEqualNP.ResolutionCover.ScaledMaxPlus
