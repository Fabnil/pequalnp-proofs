import MinusReuseRelaxation
import HalfCircuitLowerBound

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open BalancedSlice (ApproximatesBalanced rankProbe)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation correlationPolytope matchingPolytope readCoordinates
  l1Distance l1Expansion l1Distance_readCoordinates_le selectedCoordinates slack slack_nonnegative
  slack_l1_lipschitz)

/-- Project the slope relaxation before expanding it. An ℓ₁ Lipschitz factor
shrinks the shift while the count depends only on the target dimension. -/
theorem minus_reuse_correlation_formulation_of_certificate {B : Finset Triple} {n q s K E : ℕ}
    {ε α : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (half : B.card=2*q) (qLarge : 3≤q)
    (room : 3*(2*E+1)≤q) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (error : ε≤(E:ℝ))
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) ε)
    (witnesses : MinusProbeWitnesses C K) (projection : (↥B → ℝ) →ₗ[ℝ] (Pair n → ℝ))
    (projects : projection '' matchingPolytope B = correlationPolytope n) (nonneg : 0≤α)
    (lipschitz : ∀ x y, l1Distance (projection x) (projection y) ≤ α*l1Distance x y) :
    ∃ P : Set (Pair n → ℝ),
      Nonempty (LinearFormulation P (2*C.maximumGates.card+2*(n*n)+3)) ∧
      correlationPolytope n ⊆ P ∧
      ∀ a x, x ∈ P → -(α*(32*(K:ℝ)+78*(E:ℝ))) ≤ slack a x := by
  let raw := boundedMinusSlopes C K (q-2*E)
  let projected := projection '' raw
  let radius : ℝ := (K:ℝ)+7*(E:ℝ)
  let P := l1Expansion projected (α*radius)
  obtain ⟨base⟩ := boundedMinusSlopes_formulation C K (q-2*E)
  let form : LinearFormulation projected (2*C.maximumGates.card+2) :=
    base.project projection.toAffineMap rfl
  have count : (2*C.maximumGates.card+2)+2*Fintype.card (Pair n)+1 =
      2*C.maximumGates.card+2*(n*n)+3 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have expanded : LinearFormulation P (2*C.maximumGates.card+2*(n*n)+3) :=
    count ▸ form.l1Expansion (α*radius)
  have nearSlopes : matchingPolytope B ⊆ l1Expansion raw radius :=
    matching_near_boundedMinusSlopes_of_certificate C shape half room banks degree error cert witnesses
  have nearMatching : raw ⊆ l1Expansion (matchingPolytope B) (31*(K:ℝ)+71*(E:ℝ)) :=
    boundedMinusSlopes_near_matching_of_upper (K := K) C shape half qLarge (by omega)
      banks degree error cert.1
  refine ⟨P,⟨expanded⟩,?_,?_⟩
  · rw [← projects]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, near⟩ := nearSlopes hx
    exact ⟨projection z, ⟨z,hz,rfl⟩, (lipschitz x z).trans (mul_le_mul_of_nonneg_left near nonneg)⟩
  · intro a x hx
    obtain ⟨y, ⟨z,hz,rfl⟩, close⟩ := hx
    obtain ⟨u, hu, distance⟩ := nearMatching hz
    have corPoint : projection u ∈ correlationPolytope n := by
      rw [← projects]
      exact ⟨u,hu,rfl⟩
    have first := (abs_le.mp ((slack_l1_lipschitz a x (projection z)).trans close)).1
    have next := (abs_le.mp ((slack_l1_lipschitz a (projection z) (projection u)).trans
      ((lipschitz z u).trans (mul_le_mul_of_nonneg_left distance nonneg)))).1
    dsimp only [radius] at first
    have scale : α*(32*(K:ℝ)+78*(E:ℝ)) =
        α*((K:ℝ)+7*(E:ℝ))+α*(31*(K:ℝ)+71*(E:ℝ)) := by ring
    linarith only [first,next,scale,slack_nonnegative a (projection u) corPoint]

theorem minus_reuse_correlation_formulation_of_lipschitz {B : Finset Triple} {n q s K E : ℕ}
    {ε α : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (half : B.card=2*q) (qLarge : 3≤q)
    (room : 3*(2*E+1)≤q) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (error : ε≤(E:ℝ))
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (witnesses : MinusProbeWitnesses C K) (projection : (↥B → ℝ) →ₗ[ℝ] (Pair n → ℝ))
    (projects : projection '' matchingPolytope B = correlationPolytope n) (nonneg : 0≤α)
    (lipschitz : ∀ x y, l1Distance (projection x) (projection y) ≤ α*l1Distance x y) :
    ∃ P : Set (Pair n → ℝ),
      Nonempty (LinearFormulation P (2*C.maximumGates.card+2*(n*n)+3)) ∧
      correlationPolytope n ⊆ P ∧
      ∀ a x, x ∈ P → -(α*(32*(K:ℝ)+78*(E:ℝ))) ≤ slack a x  :=
  minus_reuse_correlation_formulation_of_certificate C shape half qLarge room banks degree error
    (approx.coverPeakCertificate banks) witnesses projection projects nonneg lipschitz

/-- Ordinary coordinate projections have Lipschitz factor one. -/
theorem minus_reuse_correlation_formulation {B : Finset Triple} {n q s K E : ℕ} {ε : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (half : B.card=2*q) (qLarge : 3≤q)
    (room : 3*(2*E+1)≤q) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (error : ε≤(E:ℝ))
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (witnesses : MinusProbeWitnesses C K) (tap : Pair n ↪ ↥B)
    (projects : readCoordinates tap '' matchingPolytope B = correlationPolytope n) :
    ∃ P : Set (Pair n → ℝ),
      Nonempty (LinearFormulation P (2*C.maximumGates.card+2*(n*n)+3)) ∧
      correlationPolytope n ⊆ P ∧
      ∀ a x, x ∈ P → -(32*(K:ℝ)+78*(E:ℝ)) ≤ slack a x := by
  have distance (x y : ↥B → ℝ) :
      l1Distance (readCoordinates tap x) (readCoordinates tap y) ≤ (1:ℝ)*l1Distance x y := by
    simpa only [one_mul] using l1Distance_readCoordinates_le tap x y
  simpa only [one_mul] using minus_reuse_correlation_formulation_of_lipschitz C shape half qLarge
    room banks degree error approx witnesses (readCoordinates tap) projects (by norm_num) distance

theorem minus_reuse_maximum_bound_of_projection {B : Finset Triple} {n q s K E : ℕ} {ε L : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (half : B.card=2*q) (qLarge : 3≤q)
    (room : 3*(2*E+1)≤q) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (error : ε≤(E:ℝ))
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (witnesses : MinusProbeWitnesses C K) (tap : Pair n ↪ ↥B)
    (projects : readCoordinates tap '' matchingPolytope B = correlationPolytope n)
    (hard : CorrelationRelaxationBound n (32*(K:ℝ)+78*(E:ℝ)) L) :
    L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  obtain ⟨P,⟨form⟩,contains,shifted⟩ := minus_reuse_correlation_formulation C shape half qLarge room
    banks degree error approx witnesses tap projects
  exact hard _ P form contains shifted

/-- A violation of the gate bound forces an actual cover probe with negative
use at least `K+1` in every attaining feasible flow. -/
theorem minus_reuse_forced_of_projection {B : Finset Triple} {n q s K E : ℕ} {ε L : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (half : B.card=2*q) (qLarge : 3≤q)
    (room : 3*(2*E+1)≤q) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (error : ε≤(E:ℝ))
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (tap : Pair n ↪ ↥B) (projects : readCoordinates tap '' matchingPolytope B = correlationPolytope n)
    (hard : CorrelationRelaxationBound n (32*(K:ℝ)+78*(E:ℝ)) L)
    (small : ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ)<L) :
    ∃ (b : ↥B → Bool), Satisfies b (perfectCNF B) ∧
      ∃ (g : Fin s), C.gates g = .constant (-1) ∧
        ∀ z : Flow s, Feasible C C.output z →
          affineEval (rankProbe (selectedCoordinates b)) (flowPoint C z) =
            eval C (rankProbe (selectedCoordinates b)) C.output → (K:ℝ)+1≤use z g :=
  some_cover_probe_forces_minus_gate_of_no_witnesses C shape fun witnesses =>
    (not_le_of_gt small) (minus_reuse_maximum_bound_of_projection C shape half qLarge room banks
      degree error approx witnesses tap projects hard)

/-- The shifted correlation bound transfers to connected degree-three boards
with logarithmic incidence girth and balanced binary weights. -/
theorem matching_minus_reuse_half_log_girth (n : ℕ) (nPos : 0<n) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 2543452160*n^4 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3≤q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ readCoordinates tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s) (K E : ℕ) (ε L : ℝ), SharedMinusUnit C → 3*(2*E+1)≤q → ε≤(E:ℝ) →
        ApproximatesBalanced B (fun w => eval C w C.output) ε → MinusProbeWitnesses C K →
        CorrelationRelaxationBound n (32*(K:ℝ)+78*(E:ℝ)) L →
          L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  obtain ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,possible,injective,projects,_⟩ :=
    matching_half_maximum_log_girth n nPos
  refine ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,possible,injective,projects,?_⟩
  intro s C K E ε L shape room error approx witnesses hard
  have rankApprox : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε :=
    fun w legal => approx w ((rankInput_iff_balancedInput half w).mp legal)
  exact minus_reuse_maximum_bound_of_projection C shape half qThree room banks degree error rankApprox
    witnesses ⟨tap,injective⟩ projects hard

end PEqualNP.ResolutionCover.ScaledMaxPlus
