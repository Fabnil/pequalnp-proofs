import DegreeResult
import TraceFormula
import TraceOutput

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

private theorem trace_slot_bound (n : Nat) (C : Circuit) :
    slots (n+C.size) (TraceFormula.lengths n C) ≤ n+8*C.size := by
  have bound := TraceFormula.occurrences_le n C
  unfold slots
  omega

/-- Earlier-wire circuit traces have unique degree-three matching witnesses under each raw input. -/
theorem trace_degree_three {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C) :
    let U := TraceFormula.pins n C
    let F := TraceFormula.formula n C
    (degreeBoard U F).card ≤ 42*(n+8*C.size) ∧
    (∀ i j, ((degreeBoard U F).filter (fun t => t i = j)).card ≤ 3) ∧
    (∀ X, ∃! W, DegreeCover U F X W) ∧
    (∀ X W, DegreeCover U F X W → W.card ≤ 20 * (n+8*C.size)) ∧
    DegreeListCircuit U F (traceSelector n C) (42*n+337*C.size) := by
  let U := TraceFormula.pins n C
  let F := TraceFormula.formula n C
  have size := trace_slot_bound n C
  have sel (X : Fin (n+C.size) → Bool) : Satisfies U F X (traceSelector n C X) :=
    TraceFormula.satisfies_trace fan back X
  refine ⟨(degree_board_bound U F).2.1.trans (Nat.mul_le_mul_left 42 size),?_,?_,?_,?_⟩
  · intro i j
    apply ((degree_board_bound U F).2.2.2 i j).trans
    show (if j < width (n+C.size) (TraceFormula.lengths n C) then 1 else 3) ≤ 3
    split <;> decide
  · intro X
    apply unique_degree_cover (sel X)
    intro Y sat
    exact TraceFormula.satisfying_trace fan back X Y sat
  · intro X W h
    exact (degree_cover_bound h).trans (Nat.mul_le_mul_left 20 size)
  · have enough : C.size+42*slots (n+C.size) (TraceFormula.lengths n C) ≤ 42*n+337*C.size := by
      omega
    exact degree_circuit_mono enough (bits_to_degree sel (trace_selector_circuit fan back))

theorem trace_degree_output {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (out : C.output < n+C.size) :
    ∃ D : Circuit, Admissible (n+C.size) (42*n+337*C.size) D ∧
      ∃ tap : Fin (n+C.size+2+D.size), ∀ X : Fin (n+C.size) → Bool,
        (D.wires (input X)).getD tap.val false =
          C.eval (List.ofFn fun i : Fin n => X (Fin.castAdd C.size i)) :=
  degree_trace_output (trace_degree_three fan back).2.2.2.2 out

end PEqualNP.SparseDegree
