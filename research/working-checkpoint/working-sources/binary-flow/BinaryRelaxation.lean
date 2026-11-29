import BinaryMatchingWitness
import BinaryRailWeights
import PairedCorrelation

namespace PEqualNP.ResolutionCover.Polytope

/-- Enforce a finite family of affine equations at no inequality cost. -/
private noncomputable def cutFamily {U I : Type} [Fintype I] {P : Set (U → ℝ)} {r : ℕ}
    (E : LinearFormulation P r) (f : I → (U → ℝ) →ᵃ[ℝ] ℝ) (k : ℝ) :
    LinearFormulation (P ∩ {x | ∀ i, f i x = k}) r := by
  classical
  let level (S : Finset I) : Set (U → ℝ) := P ∩ {x | ∀ i ∈ S, f i x = k}
  have cuts (S : Finset I) : Nonempty (LinearFormulation (level S) r) := by
    induction S using Finset.induction_on with
    | empty =>
      have same : level ∅ = P := by ext x; simp [level]
      rw [same]
      exact ⟨E⟩
    | @insert i S fresh ih =>
      obtain ⟨D⟩ := ih
      have same : level S ∩ {x | f i x = k} = level (insert i S) := by
        ext x
        simp only [level, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_insert]
        tauto
      exact ⟨same ▸ D.cut (f i) k⟩
  let D := Classical.choice (cuts Finset.univ)
  have same : level Finset.univ = P ∩ {x | ∀ i, f i x = k} := by ext x; simp [level]
  exact same ▸ D

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open Polytope (LinearFormulation l1Expansion l1Distance readCoordinates correlationPolytope
  matchingPolytope weightedScore binaryBoardWeight binaryRailWeight offDiagonalCount slack point satPoints)

variable {V : Type} {n s : ℕ}

private noncomputable def boundedAffineForms [Fintype V] (C : Circuit V s) (γ : ℝ) :
    Set (Option V → ℝ) := flowPolytope C C.output ∩ {p | -γ ≤ p none}

private theorem boundedAffineForms_formulation [Fintype V] (C : Circuit V s) (γ : ℝ) :
    Nonempty (LinearFormulation (boundedAffineForms C γ) (2*C.maximumGates.card+1)) := by
  obtain ⟨E⟩ := affine_flow_formulation C C.output
  let e : (Option V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj none
  let f : (Option V → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (-γ) - e.toAffineMap
  have same : {p | f p ≤ 0} = {p | -γ ≤ p none} := by
    ext p
    change -γ - p none ≤ 0 ↔ -γ ≤ p none
    exact sub_nonpos
  have cut := E.restrictLE f
  rw [same] at cut
  exact ⟨cut⟩

private theorem pairedMatchingPoint (B : Finset Triple) (tap : Pair n × Bool ↪ ↥B)
    (complement : ∀ b, Satisfies b (perfectCNF B) → ∀ j,
      b (tap (j, false)) = !(b (tap (j, true))))
    (b : ↥B → Bool) (valid : Satisfies b (perfectCNF B)) (j : Pair n) :
    readCoordinates tap (point b) (j, false) + readCoordinates tap (point b) (j, true) = 1 := by
  change point b (tap (j, false)) + point b (tap (j, true)) = 1
  unfold point
  rw [complement b valid j]
  cases bit : b (tap (j, true)) <;> norm_num

private theorem binaryMatchingScore_cap (B : Finset Triple) (tap : Pair n × Bool ↪ ↥B)
    (complement : ∀ b, Satisfies b (perfectCNF B) → ∀ j,
      b (tap (j, false)) = !(b (tap (j, true))))
    (reads : readCoordinates (fun j => tap (j, true)) '' matchingPolytope B = correlationPolytope n)
    (a : Fin n → Bool) (b : ↥B → Bool) (valid : Satisfies b (perfectCNF B)) :
    weightedScore (binaryBoardWeight tap a) (point b) ≤ (offDiagonalCount a : ℝ)+1 := by
  have corr : (fun j => readCoordinates tap (point b) (j, true)) ∈ correlationPolytope n := by
    rw [← reads]
    exact ⟨point b, subset_convexHull ℝ _ ⟨b, valid, rfl⟩, rfl⟩
  have nonneg := Polytope.slack_nonnegative a _ corr
  rw [Polytope.binaryBoardWeight_score, Polytope.binaryRailWeight_score a _
    (pairedMatchingPoint B tap complement b valid)]
  linarith

/-- Recover a shifted correlation relaxation using only binary test weights.
The two rows per coordinate let us replace a negative coefficient by a
positive coefficient on the complementary row. Their equations cost no inequalities. -/
theorem binary_approximate_correlation_formulation (B : Finset Triple) (k : ℕ)
    (tap : Pair n × Bool ↪ ↥B) (bank : (B.image (fun t => t 0)).card = k)
    (complement : ∀ b, Satisfies b (perfectCNF B) → ∀ j,
      b (tap (j, false)) = !(b (tap (j, true))))
    (reads : readCoordinates (fun j => tap (j, true)) '' matchingPolytope B = correlationPolytope n)
    (C : Circuit ↥B s) (ε γ : ℝ) (errorNonneg : 0 ≤ ε) (interceptNonneg : 0 ≤ γ)
    (approx : ApproximatesBinaryOptimization B C ε) (witnesses : BoundedInterceptWitnesses B C γ) :
    ∃ K : Set (Pair n → ℝ),
      Nonempty (LinearFormulation K (2*C.maximumGates.card+4*(n*n)+2)) ∧
      correlationPolytope n ⊆ K ∧ ∀ a x, x ∈ K → -(9*ε+3*γ) ≤ slack a x := by
  let proj := readCoordinates (fun i => some (tap i))
  let R := proj '' boundedAffineForms C γ
  let nearR := l1Expansion R (8*ε+2*γ)
  let fit : Set (Pair n × Bool → ℝ) := {x | ∀ j, x (j, false)+x (j, true)=1}
  let positive := readCoordinates (fun j : Pair n => (j, true))
  let K := positive '' (nearR ∩ fit)
  obtain ⟨G⟩ := boundedAffineForms_formulation C γ
  let F : LinearFormulation R (2*C.maximumGates.card+1) := G.project proj.toAffineMap rfl
  have Fexp := F.l1Expansion (8*ε+2*γ)
  have count : (2*C.maximumGates.card+1)+2*Fintype.card (Pair n × Bool)+1 =
      2*C.maximumGates.card+4*(n*n)+2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have expanded : LinearFormulation nearR (2*C.maximumGates.card+4*(n*n)+2) := count ▸ Fexp
  let f (j : Pair n) : (Pair n × Bool → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (j, false) : (Pair n × Bool → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj (j, true)
  let fitted : LinearFormulation (nearR ∩ fit) (2*C.maximumGates.card+4*(n*n)+2) :=
    Polytope.cutFamily expanded (fun j => (f j).toAffineMap) 1
  refine ⟨K, ⟨fitted.project positive.toAffineMap rfl⟩, ?_, ?_⟩
  · have generators : satPoints (perfectCNF B) ⊆ (readCoordinates tap) ⁻¹' (nearR ∩ fit) := by
      rintro _ ⟨b, valid, rfl⟩
      obtain ⟨z, feasible, bias, near⟩ := binary_flow_near_matching B k bank C ε γ
        errorNonneg interceptNonneg approx witnesses b valid
      have inR : proj (flowPoint C z) ∈ R :=
        ⟨_, ⟨⟨z, feasible, rfl⟩, bias⟩, rfl⟩
      refine ⟨⟨proj (flowPoint C z), inR, ?_⟩, pairedMatchingPoint B tap complement b valid⟩
      change l1Distance (readCoordinates tap (point b))
        (readCoordinates tap (fun i => flowPoint C z (some i))) ≤ 8*ε+2*γ
      rw [Polytope.l1Distance_comm]
      exact (Polytope.l1Distance_readCoordinates_le tap _ _).trans near
    have covered : matchingPolytope B ⊆ (readCoordinates tap) ⁻¹' (nearR ∩ fit) :=
      convexHull_min generators (fitted.convex.linear_preimage (readCoordinates tap))
    rw [← reads]
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨readCoordinates tap p, covered hp, rfl⟩
  · rintro a _ ⟨x, ⟨⟨y, hy, near⟩, paired⟩, rfl⟩
    have lipschitz := Polytope.weightedScore_binary_lipschitz (binaryRailWeight a) x y (by
      intro i
      unfold binaryRailWeight
      split
      · exact Or.inr rfl
      · exact Or.inl rfl)
    obtain ⟨p, ⟨⟨z, feasible, rfl⟩, bias⟩, rfl⟩ := hy
    have cap : eval C (binaryBoardWeight tap a) C.output ≤ (offDiagonalCount a : ℝ)+1+ε :=
      approx.upper _ (Polytope.binaryBoardWeight_values tap a) _
        (binaryMatchingScore_cap B tap complement reads a)
    have bound := (flow_sound C C.output z feasible (binaryBoardWeight tap a)).trans cap
    rw [affineEval, Polytope.binaryBoardWeight_score] at bound
    change flowPoint C z none + weightedScore (binaryRailWeight a) (proj (flowPoint C z)) ≤ _ at bound
    change -γ ≤ flowPoint C z none at bias
    change slack a (fun j => x (j, true)) ≥ _
    rw [Polytope.binaryRailWeight_score a x paired] at lipschitz
    linarith

/-- Transfer the shifted correlation lower bound to binary costs, with a
lower intercept bound on some optimal flow at every matching mask. -/
theorem binary_approximate_matching_maximum_lower_bound (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h)
    (ε γ L : ℝ) (errorNonneg : 0 ≤ ε) (interceptNonneg : 0 ≤ γ)
    (hard : CorrelationRelaxationBound n (9*ε+3*γ) L) :
    ∃ (B : Finset Triple) (k : ℕ),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), ApproximatesBinaryOptimization B C ε → BoundedInterceptWitnesses B C γ →
        L ≤ ((2*C.maximumGates.card+4*(n*n)+2 : ℕ) : ℝ) := by
  obtain ⟨B, k, tap, lower, upper, girth, kpos, parts, degree, sat, complement, reads⟩ :=
    Polytope.correlation_paired_polytope_projection n h nPos hTwo
  refine ⟨B, k, lower, upper, girth, kpos, parts, degree, sat, ?_⟩
  intro s C approx witnesses
  obtain ⟨K, ⟨E⟩, contains, shifted⟩ := binary_approximate_correlation_formulation B k tap (parts 0)
    complement reads C ε γ errorNonneg interceptNonneg approx witnesses
  exact hard _ K E contains shifted

/-- Take n = 2^(q*h) for any fixed positive q. This gives logarithmic incidence
girth while allowing the exponent q/(2q+1) in the number of triples. -/
theorem binary_approximate_matching_growing_girth (h q : ℕ) (hTwo : 2 ≤ h)
    (ε L : ℝ) (errorNonneg : 0 ≤ ε) (hard : CorrelationRelaxationBound (2^(q*h)) (9*ε) L) :
    let n := 2^(q*h)
    ∃ (B : Finset Triple) (k : ℕ),
      n^2 ≤ B.card ∧ B.card ≤ 3234*2^h*n^2 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), ApproximatesBinaryOptimization B C ε →
        (∀ (g : Fin s) (c : ℝ), C.gates g = .constant c → 0 ≤ c) →
        L ≤ ((2*C.maximumGates.card+4*(n*n)+2 : ℕ) : ℝ) := by
  intro n
  have npos : 0 < n := by dsimp [n]; positivity
  have hardness : CorrelationRelaxationBound n (9*ε+3*0) L := by simpa [n] using hard
  obtain ⟨B, k, lower, upper, girth, kpos, parts, degree, sat, lowerBound⟩ :=
    binary_approximate_matching_maximum_lower_bound n h npos hTwo ε 0 L errorNonneg le_rfl hardness
  have bound : 294*2^h*(n+10*n*n) ≤ 3234*2^h*n^2 := by
    have le : n ≤ n*n := by nlinarith [Nat.succ_le_of_lt npos]
    calc
      _ ≤ (294*2^h)*(n*n+10*n*n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
      _ = _ := by ring
  refine ⟨B, k, (show n^2 ≤ n+n*n by simp [pow_two]).trans lower,
    upper.trans bound, girth, kpos, parts, degree, sat, ?_⟩
  intro s C approx nonneg
  exact lowerBound s C approx (boundedInterceptWitnesses_of_nonneg_constants B C nonneg)

end PEqualNP.ResolutionCover.ScaledMaxPlus
