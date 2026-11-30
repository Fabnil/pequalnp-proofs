import IntegerizedRealCircuit
import CliqueGap

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.MonotoneMatching (Edge IsClique)
open PerfectCover (Triple perfectCNF)
open ExplicitReal

def oneTwoIntProbe {V U : Type} (wires : V → Bool ⊕ U) (x : U → Bool) : V → ℤ :=
  fun v => if enabled wires x v then 2 else 1

theorem cast_oneTwoIntProbe {V U : Type} (wires : V → Bool ⊕ U) (x : U → Bool) :
    (fun v => (oneTwoIntProbe wires x v:ℝ)) = oneTwoProbe wires x := by
  funext v
  cases hv : enabled wires x v <;> norm_num [oneTwoIntProbe, oneTwoProbe, Polytope.point, hv]

/-- The fixed board reduction can query a rational sparse optimizer
entirely by an integer circuit and a single integer comparison. -/
theorem clique_one_two_integer_threshold_board {n : ℕ} (k : Fin (n+1)) (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (wires : ↥B → Bool ⊕ Edge n) (q : ℕ),
      Fintype.card (Edge n) ≤ B.card ∧ B.card ≤ 5880*2^h*(n+1)^2 ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧ 0 < q ∧
      ∀ (s : ℕ) (C : Circuit ↥B s) (ε : ℝ), ε < 1/2 →
        ApproximatesOneTwo B (fun w => eval C w C.output) ε →
        ∀ x : Edge n → Bool,
          (4*(q:ℤ)-1)*(C.commonDenom:ℤ)^(C.output.val+1) ≤
            2*intEval (C.integerize C.commonDenom) (oneTwoIntProbe wires x) C.output ↔
              ∃ S, IsClique k x S := by
  obtain ⟨B, wires, q, lower, upper, girth, degree, possible, nonzero, _, reads⟩ :=
    clique_one_two_threshold_board k h hTwo
  refine ⟨B, wires, q, lower, upper, girth, degree, possible, nonzero, ?_⟩
  intro s C ε small approx x
  have comparison := fraction_threshold_iff_integerize C (oneTwoIntProbe wires x) C.output
    (4*(q:ℤ)-1) 2 (by decide)
  have threshold : (((4*(q:ℤ)-1):ℤ):ℝ)/(2:ℝ) = 2*(q:ℝ)-1/2 := by
    push_cast
    ring
  have comparison' : 2*(q:ℝ)-1/2 ≤ eval C (oneTwoProbe wires x) C.output ↔
      (4*(q:ℤ)-1)*(C.commonDenom:ℤ)^(C.output.val+1) ≤
        2*intEval (C.integerize C.commonDenom) (oneTwoIntProbe wires x) C.output := by
    simpa only [threshold, cast_oneTwoIntProbe, Nat.cast_ofNat] using comparison
  exact comparison'.symm.trans (reads (fun w => eval C w C.output) ε small approx x)

end PEqualNP.ResolutionCover.BinaryWeights
