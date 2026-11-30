import MinPlusSliceWordLift
import PEqualNP.MetaComplexity.Helpers.LowMergeWires

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (HasCircuitSize Monotone2)
open PEqualNP.MetaComplexity
open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.Outside.L_meta_9022_aux.DualB (dualRail getD_ofFn)

variable {n g : ℕ}

theorem hasCircuitSize_of_cb {f : (Fin n → Bool) → Bool} (compiled : Cb (Fin n) g f) :
    HasCircuitSize n f (g+1) := by
  obtain ⟨gs,outs,fan,_,size,_,run⟩ := Cmp.extract compiled n Fin.val
    (fun j => j.isLt.trans (Nat.lt_succ_self n))
  refine ⟨⟨gs,outs ()⟩,fan,size,?_⟩
  intro X
  have value := run (outs ()) (List.ofFn X) (by simp) ()
  have read (i : Fin n) : (List.ofFn X ++ [false]).getD i.val false = X i := by
    rw [List.getD_append _ _ _ _ (by simp)]
    exact getD_ofFn X i
  have init : (fun i : Fin n => (List.ofFn X ++ [false]).getD i.val false) = X := funext read
  rw [init] at value
  exact value

private theorem ofFn_order {m : ℕ} (a b : Fin m → Bool)
    (ordered : ∀ i, a i = true → b i = true) : LowMergeProof.LeL (List.ofFn a) (List.ofFn b) := by
  intro i accepted
  by_cases live : i < m
  · have ha : (List.ofFn a).getD i false = a ⟨i,live⟩ := getD_ofFn a ⟨i,live⟩
    have hb : (List.ofFn b).getD i false = b ⟨i,live⟩ := getD_ofFn b ⟨i,live⟩
    rw [hb]
    exact ordered _ (ha.symm.trans accepted)
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt live)] at accepted
    cases accepted

/-- Positive and negative input literals in the order expected by the
existing De Morgan circuit compiler. -/
def literalWord (X H : Fin n → Bool) : List Bool :=
  List.ofFn (Fin.addCases X H : Fin (n+n) → Bool)

theorem ofFn_addCases {m : ℕ} {α : Type} (X : Fin n → α) (H : Fin m → α) :
    List.ofFn (Fin.addCases X H : Fin (n+m) → α) = List.ofFn X ++ List.ofFn H := by
  simp only [List.ofFn_add,Fin.addCases_right]
  congr 1
  apply congrArg List.ofFn
  funext i
  change Fin.addCases X H (i.castAdd m) = X i
  simp only [Fin.addCases_left]

theorem literalWord_eq_append (X H : Fin n → Bool) :
    literalWord X H = List.ofFn X ++ List.ofFn H := ofFn_addCases X H

private theorem literalWord_order (X a b : Fin n → Bool)
    (ordered : ∀ i, a i = true → b i = true) :
    LowMergeProof.LeL (literalWord X a) (literalWord X b) := by
  apply ofFn_order
  intro i
  refine Fin.addCases (motive := fun j => Fin.addCases X a j = true → Fin.addCases X b j = true)
    ?_ ?_ i
  · intro j
    simp only [Fin.addCases_left, imp_self]
  · intro j
    simpa only [Fin.addCases_right] using ordered j

/-- The replacement rails can be below the true negative literals at a
negative input and above them at a positive input. Positive source gates
then preserve the output on the promised domain. -/
theorem exists_literal_circuit_with_relaxed_rails {f : (Fin n → Bool) → Bool}
    (compiled : Cb (Fin n) g f) (rails : (Fin n → Bool) → Fin n → Bool)
    (promise : (Fin n → Bool) → Prop)
    (onPositive : ∀ X, promise X → f X = true → ∀ i, X i = false → rails X i = true)
    (onNegative : ∀ X, promise X → f X = false → ∀ i, X i = true → rails X i = false) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 2*(g+1) ∧
      ∀ X, promise X → C.eval (literalWord X (rails X)) = f X := by
  obtain ⟨C, mono, size, sound⟩ := dualRail n (g+1) f (hasCircuitSize_of_cb compiled)
  refine ⟨C,mono,size,?_⟩
  intro X legal
  let exactRails (i : Fin n) : Bool := !X i
  have exactValue : C.eval (literalWord X exactRails) = f X := by
    rw [literalWord_eq_append]
    exact sound X
  have gateShape g (mem : g ∈ C.gates) : g.op = .and ∨ g.op = .or := by
    simpa using (mono g mem).1
  cases value : f X
  · apply Bool.eq_false_iff.mpr
    intro accepted
    have order : LowMergeProof.LeL (literalWord X (rails X)) (literalWord X exactRails) := by
      apply literalWord_order
      intro i high
      cases bit : X i
      · simp [exactRails,bit]
      · have low := onNegative X legal value i bit
        rw [low] at high
        cases high
    have wrong := LowMergeProof.wires_mono C gateShape _ _
      (by simp [literalWord]) order C.output accepted
    change C.eval (literalWord X exactRails) = true at wrong
    rw [exactValue,value] at wrong
    cases wrong
  · have order : LowMergeProof.LeL (literalWord X exactRails) (literalWord X (rails X)) := by
      apply literalWord_order
      intro i high
      cases bit : X i
      · exact onPositive X legal value i bit
      · simp [exactRails,bit] at high
    exact LowMergeProof.wires_mono C gateShape _ _
      (by simp [literalWord]) order C.output (exactValue.trans value)

end PEqualNP.ResolutionCover.SliceComparator
