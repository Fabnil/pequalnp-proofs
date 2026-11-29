import Compose
import TraceRebase

namespace PEqualNP.SparseDegree

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.SparseTriples (Formula)

theorem degree_trace_output {n m g : Nat} {C : Circuit} {len : Fin m → Nat}
    {U : Finset (Fin (n+C.size))} {F : Formula (n+C.size) m len}
    (fit : DegreeListCircuit U F (traceSelector n C) g) (out : C.output < n+C.size) :
    ∃ D : Circuit, Admissible (n+C.size) g D ∧
      ∃ tap : Fin (n+C.size+2+D.size), ∀ X : Fin (n+C.size) → Bool,
        (D.wires (input X)).getD tap.val false =
          C.eval (List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i))) := by
  obtain ⟨D, admissible, taps, evaluates⟩ := degree_to_bits fit
  let j : Fin (n+C.size) := ⟨C.output,out⟩
  exact ⟨D,admissible,taps j,fun X => evaluates X j⟩

end PEqualNP.SparseDegree
