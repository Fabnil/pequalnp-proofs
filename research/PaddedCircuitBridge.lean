import OrdinaryCircuitBridge
import HammingBandMonotoneCompiler
import NegationBudget

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (HasCircuitSize)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {n g r : ℕ}

/-- Pass the original inputs and the two constant wires to the padded circuit. -/
theorem cb_of_admissible {C : Circuit} (fit : Admissible n g C) :
    Cb (Fin n) (2*g+3) (fun X => C.eval (input X)) := by
  have ordinary : HasCircuitSize (n+2) (fun X => C.eval (List.ofFn X)) g :=
    ⟨C,fit.1,fit.2.2.2,fun _ => rfl⟩
  let suffix : Fin 2 → Bool := ![false,true]
  have constants : Cmp (Fin n) (Fin 2) 2 (fun _ => suffix) := by
    have built := Cmp.ofBits (ι := Fin n) (κ := Fin 2) (s := 1) (F := fun _ => suffix)
      (fun j => Cb.const (suffix j))
    simpa only [Fintype.card_fin,Nat.mul_one] using built
  let source : Fin (n+2) → Fin n ⊕ Fin 2 := Fin.addCases Sum.inl Sum.inr
  have wires := Cmp.comp constants.keep (Cmp.wire source)
  have out := Cb.comp wires (cb_of_hasCircuitSize ordinary)
  refine (out.mono (by omega)).congr ?_
  intro X
  change C.eval (List.ofFn (fun j => Sum.elim X suffix (source j))) = C.eval (input X)
  have reads : (fun j => Sum.elim X suffix (source j)) = Fin.addCases X suffix := by
    funext j
    refine Fin.addCases (motive := fun j => Sum.elim X suffix (source j) =
      Fin.addCases X suffix j) ?_ ?_ j
    · intro i
      simp [source]
    · intro i
      simp [source]
  rw [reads,ofFn_addCases,input]
  rfl

theorem MonotoneComputes.toCb {f : (Fin n → Bool) → Bool} (compiled : MonotoneComputes g f) :
    Cb (Fin n) (2*g+3) f := by
  obtain ⟨C,fit,_,correct⟩ := compiled
  exact (cb_of_admissible fit).congr (fun X => Bool.eq_iff_iff.mpr (correct X))

theorem cb_of_negationComputes {f : (Fin n → Bool) → Bool} (compiled : NegationComputes g r f) :
    Cb (Fin n) (2*g+3) f := by
  obtain ⟨C,fit,_,correct⟩ := compiled
  exact (cb_of_admissible fit).congr correct

end PEqualNP.ResolutionCover.SliceComparator
