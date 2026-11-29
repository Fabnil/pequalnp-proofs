import TraceGirth
import PadCircuit

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.SparseDegree
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_meta_61145 (Switch NoShort)

variable {n extra h s m k : Nat} {len : Fin m → Nat}
variable {hs : 0 < s} {K : Switch h s}

/-- The same covering flags, with only the original input wires exposed. -/
def RawGirthCircuit (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin (n+extra))) (F : Formula (n+extra) m len)
    (f : (Fin (n+extra) → Bool) → Fin (n+extra) → Bool) (k : Nat) : Prop :=
  ∃ D : Circuit, Admissible n k D ∧ ∃ tap : GirthRow hs K U F → Fin (n+2+D.size),
    ∀ X : Fin n → Bool, ∃ W,
      GirthSolves hs K U F (padZeros n extra X) (f (padZeros n extra X)) W ∧
        ∀ t, (D.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W

theorem specialize_girth {U : Finset (Fin (n+extra))} {F : Formula (n+extra) m len}
    {f : (Fin (n+extra) → Bool) → Fin (n+extra) → Bool}
    (fit : GirthListCircuit hs K U F f k) :
    RawGirthCircuit (n := n) (extra := extra) hs K U F f k := by
  obtain ⟨C,ok,tap,ev⟩ := fit
  obtain ⟨D,admitted,move,agree⟩ := specialize_pad_zeros (n := n) (extra := extra) ok
  refine ⟨D,admitted,move ∘ tap,fun X => ?_⟩
  obtain ⟨W,valid,flags⟩ := ev (padZeros n extra X)
  exact ⟨W,valid,fun t => by rw [Function.comp_apply,agree,flags]⟩

theorem trace_logarithmic_raw {n : Nat} {C : Circuit} (fan : FanInTwo C)
    (back : ReadsBack n C) (enough : 4 ≤ n+8*C.size) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let N := n+8*C.size
    let U := TraceFormula.pins n C
    let F := TraceFormula.formula n C
    ∃ (s : Nat) (hs : 0 < s) (K : Switch (Nat.log2 N) s),
      let B := girthBoard hs K U F
      B.card ≤ 294*N*N ∧ NoShort (Nat.log2 N) B ∧
      (∀ i j, (B.filter (fun t => t i=j)).card ≤ 3) ∧
      (∀ X : Fin n → Bool, ∃! W, GirthCover hs K U F (padZeros n C.size X) W) ∧
      RawGirthCircuit (n := n) (extra := C.size) hs K U F (traceSelector n C)
        (42*n+337*C.size) := by
  classical
  obtain ⟨s,hs,K,size,girth,degree,one,fit⟩ := trace_logarithmic_girth fan back enough
  exact ⟨s,hs,K,size,girth,degree,fun X => one (padZeros n C.size X),specialize_girth fit⟩

theorem trace_raw_output {C : Circuit}
    {U : Finset (Fin (n+C.size))} {F : Formula (n+C.size) m len}
    (fit : RawGirthCircuit (n := n) (extra := C.size) hs K U F (traceSelector n C) k)
    (out : C.output < n+C.size) :
    ∃ D : Circuit, Admissible n k D ∧
      ∃ tap : Fin (n+2+D.size), ∀ X : Fin n → Bool,
        (D.wires (input X)).getD tap.val false = C.eval (List.ofFn X) := by
  obtain ⟨D,ok,taps,ev⟩ := fit
  let j : Fin (n+C.size) := ⟨C.output,out⟩
  let t : GirthRow hs K U F := ⟨bitTriple U F j,bitTriple_mem hs K U F j⟩
  refine ⟨D,ok,taps t,fun X => ?_⟩
  obtain ⟨W,valid,flags⟩ := ev X
  have wire : (D.wires (input X)).getD (taps t).val false =
      traceSelector n C (padZeros n C.size X) j :=
    Bool.eq_iff_iff.mpr ((flags t).trans (valid.2 j).symm)
  rw [wire]
  simp only [traceSelector,padZeros_raw]
  rfl

end PEqualNP.SparseGirth
