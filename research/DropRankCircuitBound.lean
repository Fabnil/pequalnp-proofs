import DropRankSemantics
import NegationBudget

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_1196.AltChain1196 (below circuit_multioutput_markov)

variable {n t r s : ℕ}

private theorem raw_input_below {X Y : Fin n → Bool} (ordered : X ≤ Y) :
    below (input X) (input Y) := by
  intro j
  change (List.ofFn X ++ [false,true]).getD j false ≤ (List.ofFn Y ++ [false,true]).getD j false
  by_cases live : j < n
  · have a : j < (List.ofFn X).length := by simpa using live
    have b : j < (List.ofFn Y).length := by simpa using live
    rw [List.getD_append _ _ _ _ a,List.getD_append _ _ _ _ b,
      List.getD_eq_getElem _ _ a,List.getD_eq_getElem _ _ b,List.getElem_ofFn,List.getElem_ofFn]
    exact ordered ⟨j,live⟩
  · have tail := Nat.le_of_not_gt live
    rw [List.getD_append_right _ _ _ _ (by simpa using tail),
      List.getD_append_right _ _ _ _ (by simpa using tail),List.length_ofFn,List.length_ofFn]

/-- The compressed certificate transfers the Markov chain bound directly
to the ordinary circuit for a single-output function. -/
theorem DropCertificate.lt_notCount_pow {f : (Fin n → Bool) → Bool} {X : Fin n → Bool}
    {W : Fin (2*t) → Fin n → Bool} (certificate : DropCertificate f X W)
    (C : Circuit) (legal : FanInTwo C) (reads : ∀ Y, C.eval (input Y) = f Y) :
    t < 2^PEqualNP.NotBracket.notCount C := by
  let chain (j : Fin (2*t+1)) : Fin n → Bool :=
    if first : j.val = 0 then (fun _ => false) else W ⟨j.val-1,by have := j.isLt; omega⟩
  have sorted : Monotone chain := by
    intro a b le
    by_cases first : a.val = 0
    · intro i
      simp only [chain,dite_eq_left first]
      exact Bool.false_le _
    · have later : b.val ≠ 0 := by have ord := Fin.le_iff_val_le_val.mp le; omega
      simp only [chain,dite_eq_right first,dite_eq_right later]
      apply certificate.1
      change a.val-1 ≤ b.val-1
      exact Nat.sub_le_sub_right (Fin.le_iff_val_le_val.mp le) 1
  apply circuit_multioutput_markov t (n+2) C (fun j => input (chain j)) legal
    (fun j => by simp [input]) (fun _ _ le => raw_input_below (sorted le))
  intro j
  have before : chain ⟨2*j.val+1,by omega⟩ = W (dropBefore j) := by
    dsimp only [chain]
    rw [dite_eq_right (by omega)]
    congr 1
  have after : chain ⟨2*j.val+2,by omega⟩ = W (dropAfter j) := by
    dsimp only [chain]
    rw [dite_eq_right (by omega)]
    congr 1
  refine ⟨C.output,?_,?_⟩
  · change C.eval (input (chain ⟨2*j.val+1,by omega⟩)) = true
    rw [before,reads]
    exact (certificate.2.2 j).1
  · change C.eval (input (chain ⟨2*j.val+2,by omega⟩)) = false
    rw [after,reads]
    exact (certificate.2.2 j).2

/-- Finite feasibility at NOT budget r bounds the canonical drop rank even
when the witnessing circuit has an unrestricted gate count. -/
theorem dropCount_lt_of_negationComputes {f : (Fin n → Bool) → Bool}
    (compiled : NegationComputes s r f) (X : Fin n → Bool) :
    dropCount f X < 2^r := by
  obtain ⟨C,valid,limit,correct⟩ := compiled
  obtain ⟨W,h⟩ := dropCount_certificate f X
  exact (h.lt_notCount_pow C valid.1 correct).trans_le
    (Nat.pow_le_pow_right (by decide) limit)

end PEqualNP.ResolutionCover.SliceComparator
