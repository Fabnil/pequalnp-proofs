import MinusReuseFace

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open BalancedSlice (ApproximatesBalanced rankProbe)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation matchingPolytope readCoordinates correlationPolytope
  correlation_inequality_bound_real selectedCoordinates)

private theorem integer_constants_of_shared_minus {V : Type} {s : ℕ} {C : Circuit V s}
    (shape : SharedMinusUnit C) (g : Fin s) (c : ℝ) (gate : C.gates g=.constant c) :
    ∃ k : ℤ, c=(k:ℝ) := by
  have allowed := shape.basis g
  rw [gate] at allowed
  change c=0 ∨ c=1 ∨ c= -1 at allowed
  rcases allowed with rfl|rfl|rfl
  · exact ⟨0,by norm_num⟩
  · exact ⟨1,by norm_num⟩
  · exact ⟨-1,by norm_num⟩

/-- Zero use of the negative constant on every cover probe suffices for
the correlation lower bound, after rounding the integer optimizer. -/
theorem zero_minus_bound_of_projection {B : Finset Triple} {q n s : ℕ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) {ε : ℝ} (small : ε<1)
    (room : q+3≤B.card) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (possible : Satisfiable (perfectCNF B))
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (witnesses : MinusProbeWitnesses C 0) (tap : Pair n → ↥B)
    (projects : readCoordinates tap '' matchingPolytope B = correlationPolytope n) :
    (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  have precise := exactRankOptimizer_of_integer_constants C shape.naturalScales
    (integer_constants_of_shared_minus shape) small approx
  have zeroError : ApproximatesRankOptimizer B q (fun w => eval C w C.output) 0 := by
    intro w rank
    obtain ⟨below,b,fit,value⟩ := precise w rank
    refine ⟨fun d hd => ?_,b,fit,?_⟩
    · simpa only [add_zero] using below d hd
    · simpa only [add_zero] using value.le
  have identity := zeroMinusSlopeFace_eq_matchingPolytope C shape (by norm_num) room
    banks degree possible zeroError witnesses
  obtain ⟨E⟩ := zeroMinusSlopeFace_formulation C q
  let F : LinearFormulation (matchingPolytope B) (2*C.maximumGates.card) := identity ▸ E
  have correlation : LinearFormulation (correlationPolytope n) (2*C.maximumGates.card) :=
    F.project (readCoordinates tap).toAffineMap projects
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using correlation_inequality_bound_real correlation

/-- The same connected high-girth half-slice boards give both the gate-count
bound under zero witnesses and the forced-use alternative below that count. -/
theorem matching_half_minus_reuse_exact_bound (n : ℕ) (nPos : 0<n) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n → ↥B),
      n+n*n≤B.card ∧ B.card≤2543452160*n^4 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3≤q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ readCoordinates tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s) (ε : ℝ), SharedMinusUnit C → ε<1 →
        ApproximatesBalanced B (fun w => eval C w C.output) ε →
          (MinusProbeWitnesses C 0 → (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1) ∧
          (2*(C.maximumGates.card : ℝ)+1 < (3/2 : ℝ)^n →
            ∃ (b : ↥B → Bool), Satisfies b (perfectCNF B) ∧
              ∃ (g : Fin s), C.gates g = .constant (-1) ∧
                ∀ z : Flow s, Feasible C C.output z →
                  affineEval (rankProbe (selectedCoordinates b)) (flowPoint C z) =
                    eval C (rankProbe (selectedCoordinates b)) C.output → 1≤use z g) := by
  obtain ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,sat,injective,projects,_⟩ :=
    matching_half_maximum_log_girth n nPos
  refine ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,sat,injective,projects,?_⟩
  intro s C ε shape small approx
  have rankApprox : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε :=
    fun w rank => approx w ((rankInput_iff_balancedInput half w).mp rank)
  have bound (witnesses : MinusProbeWitnesses C 0) :
      (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card:ℝ)+1 :=
    zero_minus_bound_of_projection C shape small (by omega) banks degree sat rankApprox witnesses tap projects
  refine ⟨bound,fun short => ?_⟩
  have forced := some_cover_probe_forces_minus_gate_of_no_witnesses (K:=0) C shape
    (fun witnesses => (not_le_of_gt short) (bound witnesses))
  simpa only [Nat.cast_zero,zero_add] using forced

end PEqualNP.ResolutionCover.ScaledMaxPlus
