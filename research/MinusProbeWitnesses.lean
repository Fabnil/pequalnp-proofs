import TaggedMinusFlows
import InterceptCoverFace

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (rankProbe)
open Polytope (LinearFormulation readCoordinates selectedCoordinates weightedScore)
open scoped BigOperators

variable {V : Type} {s : ℕ}

abbrev minusCoordinate : V ⊕ Bool := .inr false

noncomputable def minusTaggedPolytope (C : Circuit V s) : Set (V ⊕ Bool → ℝ) :=
  (taggedMinusCircuit C).newton C.output

def taggedInputSlope : (V ⊕ Bool → ℝ) →ₗ[ℝ] (V → ℝ) :=
  readCoordinates Sum.inl

noncomputable def taggedSlopeMass [Fintype V] : (V ⊕ Bool → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : V, LinearMap.proj (Sum.inl i)

theorem taggedSlopeMass_apply [Fintype V] (x : V ⊕ Bool → ℝ) :
    taggedSlopeMass x = ∑ i : V, x (.inl i) := by
  simp only [taggedSlopeMass, LinearMap.sum_apply, LinearMap.proj_apply]

private noncomputable def taggedObjective [Fintype V] (w : V → ℝ) : (V ⊕ Bool → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (Sum.inr true) : (V ⊕ Bool → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj minusCoordinate +
    ∑ i : V, w i • LinearMap.proj (Sum.inl i)

private theorem taggedObjective_apply [Fintype V] (w : V → ℝ) (x : V ⊕ Bool → ℝ) :
    taggedObjective w x = x (.inr true)-x minusCoordinate+weightedScore w (taggedInputSlope x) := by
  simp only [taggedObjective, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]
  rfl

theorem minusTaggedPolytope_formulation (C : Circuit V s) :
    Nonempty (LinearFormulation (minusTaggedPolytope C) (2*C.maximumGates.card)) := by
  have form := NewtonFlow.newton_formulation (taggedMinusCircuit C) C.output
  rw [tagged_additions C] at form
  exact form

theorem minusTaggedPolytope_affine_le [Fintype V] (C : Circuit V s) (shape : SharedMinusUnit C)
    {x : V ⊕ Bool → ℝ} (member : x ∈ minusTaggedPolytope C) (w : V → ℝ) :
    x (.inr true)-x minusCoordinate+weightedScore w (taggedInputSlope x) ≤ eval C w C.output := by
  change x ∈ (taggedMinusCircuit C).newton C.output at member
  rw [← NewtonFlow.flowImage_eq_newton] at member
  obtain ⟨z, valid, rfl⟩ := member
  have slope : (fun i => flowPoint C z (some i)) =
      taggedInputSlope (NewtonFlow.flowPoint (taggedMinusCircuit C) z) :=
    funext (tagged_slope C z)
  have bound := flow_sound C C.output z ((tagged_feasible_iff C shape C.output z).mp valid) w
  rw [affineEval, tagged_bias C shape z, slope] at bound
  exact bound

theorem taggedExponent_mem {C : Circuit V s} {p : (V ⊕ Bool) →₀ ℕ}
    (member : p ∈ (taggedMinusCircuit C).monomials C.output) :
    NewtonFlow.Circuit.exponent p ∈ minusTaggedPolytope C :=
  subset_convexHull ℝ _ ⟨p,member,rfl⟩

theorem tagged_monomial_affine_le [Fintype V] (C : Circuit V s) (shape : SharedMinusUnit C)
    {p : (V ⊕ Bool) →₀ ℕ} (member : p ∈ (taggedMinusCircuit C).monomials C.output) (w : V → ℝ) :
    (p (.inr true):ℝ)-(p minusCoordinate:ℝ)+weightedScore w (fun i => (p (.inl i):ℝ)) ≤
      eval C w C.output :=
  minusTaggedPolytope_affine_le C shape (taggedExponent_mem member) w

/-- Each cover probe has an attaining feasible flow using the shared
negative constant at most `K` times. Tied maxima can split their flow. -/
def MinusProbeWitnesses {B : Finset Triple} (C : Circuit ↥B s) (K : ℕ) : Prop :=
  ∀ b : ↥B → Bool, Satisfies b (perfectCNF B) →
    ∃ z : Flow s, Feasible C C.output z ∧
      affineEval (rankProbe (selectedCoordinates b)) (flowPoint C z) =
        eval C (rankProbe (selectedCoordinates b)) C.output ∧
      NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate ≤ (K:ℝ)

theorem finite_combination_evaluation {I : Type} [Fintype I] {X : Type}
    (w : I → ℝ) (x : I → X → ℝ) (i : X) :
    (∑ j, w j • x j) i = ∑ j, w j*x j i := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem minusTaggedPolytope_combination {C : Circuit V s} {x : V ⊕ Bool → ℝ}
    (member : x ∈ minusTaggedPolytope C) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (p : I → (V ⊕ Bool) →₀ ℕ),
      (∀ i, 0≤w i) ∧ (∑ i, w i)=1 ∧
      (∀ i, p i ∈ (taggedMinusCircuit C).monomials C.output) ∧
      (∑ i, w i • NewtonFlow.Circuit.exponent (p i)) = x := by
  obtain ⟨I,inst,w,v,nonneg,total,within,center⟩ := mem_convexHull_iff_exists_fintype.mp member
  choose p legal value using within
  refine ⟨I,inst,w,p,nonneg,total,legal,?_⟩
  simpa only [value] using center

/-- An attaining flow of low negative-use budget has an attaining integer
monomial within that same budget. -/
theorem exists_monomial_of_attaining_flow [Fintype V] (C : Circuit V s)
    (shape : SharedMinusUnit C) (w : V → ℝ) (z : Flow s) {K : ℝ}
    (valid : Feasible C C.output z)
    (attains : affineEval w (flowPoint C z) = eval C w C.output)
    (load : NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate ≤ K) :
    ∃ p : (V ⊕ Bool) →₀ ℕ, p ∈ (taggedMinusCircuit C).monomials C.output ∧
      (p minusCoordinate:ℝ)≤K ∧
      (p (.inr true):ℝ)-(p minusCoordinate:ℝ)+weightedScore w (fun i => (p (.inl i):ℝ)) =
        eval C w C.output := by
  classical
  let x := NewtonFlow.flowPoint (taggedMinusCircuit C) z
  have member : x ∈ minusTaggedPolytope C := by
    change x ∈ (taggedMinusCircuit C).newton C.output
    rw [← NewtonFlow.flowImage_eq_newton]
    exact ⟨z,(tagged_feasible_iff C shape C.output z).mpr valid,rfl⟩
  have score : taggedObjective w x = eval C w C.output := by
    rw [taggedObjective_apply, ← tagged_bias C shape z]
    change flowPoint C z none + weightedScore w (fun i => x (.inl i)) = _
    simpa only [affineEval, tagged_slope C z] using attains
  obtain ⟨I,inst,weight,p,nonneg,total,legal,center⟩ := minusTaggedPolytope_combination member
  let v (i : I) := NewtonFlow.Circuit.exponent (p i)
  have cap (i : I) : taggedObjective w (v i) ≤ eval C w C.output := by
    rw [taggedObjective_apply]
    exact tagged_monomial_affine_le C shape (legal i) w
  have scores : (∑ i, weight i*taggedObjective w (v i)) = eval C w C.output := by
    rw [← score, ← center, map_sum]
    simp only [map_smul, smul_eq_mul, v]
  have zeroGap : (∑ i, weight i*(eval C w C.output-taggedObjective w (v i))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul, scores, sub_self]
  have precise (i : I) (positive : 0<weight i) : taggedObjective w (v i) = eval C w C.output := by
    have zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (nonneg i) (sub_nonneg.mpr (cap i)))).mp zeroGap i (Finset.mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left positive.ne')).symm
  have counts : (∑ i, weight i*v i minusCoordinate) ≤ K := by
    rw [← finite_combination_evaluation, show (∑ i, weight i • v i)=x from center]
    exact load
  have candidate : ∃ i, 0<weight i ∧ v i minusCoordinate≤K := by
    by_contra! no
    obtain ⟨j,_,pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => nonneg i)).mp
      (show (0:ℝ)<∑ i, weight i by rw [total]; norm_num)
    have larger : (∑ i, weight i*K) < ∑ i, weight i*v i minusCoordinate := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j,Finset.mem_univ j,?_⟩
      · rcases (nonneg i).eq_or_lt with h | h
        · simp [← h]
        · exact mul_le_mul_of_nonneg_left (no i h).le (nonneg i)
      · exact mul_lt_mul_of_pos_left (no j pos) pos
    rw [← Finset.sum_mul,total,one_mul] at larger
    exact (not_lt_of_ge counts) larger
  obtain ⟨i,positive,small⟩ := candidate
  refine ⟨p i,legal i,small,?_⟩
  change v i (.inr true)-v i minusCoordinate+weightedScore w (taggedInputSlope (v i)) = _
  rw [← taggedObjective_apply w (v i)]
  exact precise i positive

/-- Round down the negative use of an attaining flow at an integer threshold. -/
theorem exists_bounded_minus_attaining_flow_of_lt_succ {V : Type} [Fintype V] {s : ℕ}
    (C : Circuit V s) (shape : SharedMinusUnit C) (w : V → ℝ) (z : Flow s) {K : ℕ}
    (valid : Feasible C C.output z)
    (attains : affineEval w (flowPoint C z) = eval C w C.output)
    (small : NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate < (K:ℝ)+1) :
    ∃ z' : Flow s, Feasible C C.output z' ∧
      affineEval w (flowPoint C z') = eval C w C.output ∧
      NewtonFlow.flowPoint (taggedMinusCircuit C) z' minusCoordinate ≤ (K:ℝ) := by
  obtain ⟨p,legal,load,hits⟩ := exists_monomial_of_attaining_flow C shape w z
    (K:=NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate) valid attains le_rfl
  have count : p minusCoordinate ≤ K := by
    have smaller : (p minusCoordinate : ℝ) < (K:ℝ)+1 := load.trans_lt small
    have integral : p minusCoordinate < K+1 := by exact_mod_cast smaller
    omega
  obtain ⟨z',valid',value⟩ := NewtonFlow.flow_complete_at (taggedMinusCircuit C) C.output legal
  have coeff (v : V) : flowPoint C z' (some v) = (p (.inl v):ℝ) := by
    rw [tagged_slope C z' v,value]
    rfl
  refine ⟨z',(tagged_feasible_iff C shape C.output z').mp valid',?_,?_⟩
  · simpa only [affineEval,tagged_bias C shape z',value,coeff,NewtonFlow.Circuit.exponent] using hits
  · rw [value]
    change (p minusCoordinate : ℝ) ≤ (K:ℝ)
    exact_mod_cast count

/-- Failure of the budget requires one cover probe on which all attaining
flows use the unique negative gate at least `K+1` times. -/
theorem some_cover_probe_forces_minus_gate_of_no_witnesses {B : Finset Triple} {s K : ℕ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (noWitness : ¬ MinusProbeWitnesses C K) :
    ∃ (b : ↥B → Bool), Satisfies b (perfectCNF B) ∧
      ∃ (g : Fin s), C.gates g = .constant (-1) ∧
        ∀ z : Flow s, Feasible C C.output z →
          affineEval (rankProbe (selectedCoordinates b)) (flowPoint C z) =
            eval C (rankProbe (selectedCoordinates b)) C.output → (K:ℝ)+1≤use z g := by
  classical
  have probe : ∃ b : ↥B → Bool, Satisfies b (perfectCNF B) ∧
      ∀ z : Flow s, Feasible C C.output z →
        affineEval (rankProbe (selectedCoordinates b)) (flowPoint C z) =
          eval C (rankProbe (selectedCoordinates b)) C.output →
        (K:ℝ)+1≤NewtonFlow.flowPoint (taggedMinusCircuit C) z minusCoordinate := by
    by_contra noProbe
    apply noWitness
    intro b fit
    by_contra noLow
    apply noProbe
    refine ⟨b,fit,?_⟩
    intro z valid attains
    by_contra notLarge
    exact noLow (exists_bounded_minus_attaining_flow_of_lt_succ C shape _ z valid attains
      (lt_of_not_ge notLarge))
  obtain ⟨b,fit,forces⟩ := probe
  obtain ⟨seed,seedValid,seedAttains⟩ := flow_attains C C.output (rankProbe (selectedCoordinates b))
  have minimum := forces seed seedValid seedAttains
  have actual : ∃ g : Fin s, C.gates g = .constant (-1) := by
    by_contra missing
    have absent (g : Fin s) : C.gates g ≠ .constant (-1) := fun gate => missing ⟨g,gate⟩
    rw [tagged_minus_zero_of_absent C seed absent] at minimum
    linarith only [minimum,Nat.cast_nonneg (α:=ℝ) K]
  obtain ⟨g,gate⟩ := actual
  refine ⟨b,fit,g,gate,?_⟩
  intro z valid attains
  rw [← tagged_minus_use C shape z g gate]
  exact forces z valid attains


end PEqualNP.ResolutionCover.ScaledMaxPlus
