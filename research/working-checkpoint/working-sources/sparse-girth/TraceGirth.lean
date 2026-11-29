import PinnedTransfer
import TraceFormula
import TraceRebase

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.SparseDegree
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_meta_61145 (Switch NoShort)

private theorem trace_slots_le (n : Nat) (C : Circuit) :
    slots (n+C.size) (TraceFormula.lengths n C) ≤ n+8*C.size := by
  have cap := TraceFormula.occurrences_le n C
  unfold slots
  omega

theorem trace_girth_for_switch {h s n : Nat} {C : Circuit} (hs : 0 < s) (K : Switch h s)
    (fan : FanInTwo C) (back : ReadsBack n C) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let U := TraceFormula.pins n C
    let F := TraceFormula.formula n C
    let B := girthBoard hs K U F
    B.card ≤ 6*(6*s+1)*(n+8*C.size) ∧ NoShort h B ∧
    (∀ i j, (B.filter (fun t => t i=j)).card ≤ 3) ∧
    (∀ X, ∃! W, GirthCover hs K U F X W) ∧
    GirthListCircuit hs K U F (traceSelector n C) (42*n+337*C.size) := by
  classical
  let U := TraceFormula.pins n C
  let F := TraceFormula.formula n C
  have slots_le := trace_slots_le n C
  have selector (X : Fin (n+C.size) → Bool) : Satisfies U F X (traceSelector n C X) :=
    TraceFormula.satisfies_trace fan back X
  obtain ⟨size,long,_,degree⟩ := sparse_girth_geometry hs K U F
  refine ⟨size.trans (Nat.mul_le_mul_left _ slots_le),long,degree,?_,?_⟩
  · intro X
    exact unique_girth_cover hs K (selector X) (fun Y sat =>
      TraceFormula.satisfying_trace fan back X Y sat)
  · have enough : C.size+42*slots (n+C.size) (TraceFormula.lengths n C) ≤
        42*n+337*C.size := by omega
    exact girth_circuit_mono enough (bits_to_girth hs K selector (trace_selector_circuit fan back))

/-- Earlier-wire circuit traces retain linear gate budgets at logarithmic incidence girth. -/
theorem trace_logarithmic_girth {n : Nat} {C : Circuit} (fan : FanInTwo C)
    (back : ReadsBack n C) (enough : 4 ≤ n+8*C.size) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let N := n+8*C.size
    let U := TraceFormula.pins n C
    let F := TraceFormula.formula n C
    ∃ (s : Nat) (hs : 0 < s) (K : Switch (Nat.log2 N) s),
      let B := girthBoard hs K U F
      B.card ≤ 294*N*N ∧ NoShort (Nat.log2 N) B ∧
      (∀ i j, (B.filter (fun t => t i=j)).card ≤ 3) ∧
      (∀ X, ∃! W, GirthCover hs K U F X W) ∧
      GirthListCircuit hs K U F (traceSelector n C) (42*n+337*C.size) := by
  classical
  let N := n + 8*C.size
  have positive : N ≠ 0 := by change n+8*C.size ≠ 0; omega
  have atLeast : 2 ≤ Nat.log2 N := (Nat.le_log2 positive).mpr enough
  obtain ⟨s,hs,cap,⟨K⟩⟩ := PEqualNP.Outside.L_meta_61145.switch_exists (Nat.log2 N) atLeast
  obtain ⟨size,girth,degree,unique,flags⟩ := trace_girth_for_switch hs K fan back
  have cap' : s ≤ 8*N := cap.trans (Nat.mul_le_mul_left _ (Nat.log2_self_le positive))
  have coeff : 6*(6*s+1) ≤ 294*N := by
    have enough' : 4 ≤ N := enough
    omega
  exact ⟨s,hs,K,size.trans (Nat.mul_le_mul_right N coeff),girth,degree,unique,flags⟩

theorem trace_girth_output {n h s m k : Nat} {C : Circuit} {len : Fin m → Nat}
    {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin (n+C.size))} {F : Formula (n+C.size) m len}
    (fit : GirthListCircuit hs K U F (traceSelector n C) k) (out : C.output < n+C.size) :
    ∃ D : Circuit, Admissible (n+C.size) k D ∧
      ∃ tap : Fin (n+C.size+2+D.size), ∀ X : Fin (n+C.size) → Bool,
        (D.wires (input X)).getD tap.val false =
          C.eval (List.ofFn fun i : Fin n => X (Fin.castAdd C.size i)) := by
  obtain ⟨D,ok,taps,eval⟩ := girth_to_bits fit
  let j : Fin (n+C.size) := ⟨C.output,out⟩
  exact ⟨D,ok,taps j,fun X => eval X j⟩

end PEqualNP.SparseGirth
