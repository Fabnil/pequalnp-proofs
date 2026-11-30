import SparsePromiseTransfer
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.SparseTriples

open PEqualNP.CircuitLowerBounds (Circuit Gate)
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cmp Good val)

variable {v k : ℕ}

/-- Start the extension at the two already provided constant wires. -/
theorem exists_admissible_taps_of_cmp {κ : Type} {f : (Fin v → Bool) → κ → Bool}
    (compiled : Cmp (Fin v) κ k f) :
    ∃ C : Circuit, Admissible v k C ∧ ∃ tap : κ → Fin (v+2+C.size),
      ∀ X j, (C.wires (input X)).getD (tap j).val false = f X j := by
  have room (i : Fin v) : i.val < v+2+([] : List Gate).length := by
    have := i.isLt
    simp
    omega
  obtain ⟨gs,outs,good,size,live,sound⟩ := compiled (v+2) [] (by simp [Good]) (by simp) Fin.val room
  simp only [List.nil_append,List.length_nil,Nat.add_zero] at good live sound
  let C : Circuit := ⟨gs,0⟩
  have fitted : Admissible v k C := ⟨good.1,good.2,by change 0 < v+2+gs.length; omega,size⟩
  refine ⟨C,fitted,fun j => ⟨outs j,live j⟩,fun X j => ?_⟩
  have source : (fun i : Fin v => val [] (input X) i.val) = X := by
    funext i
    change (List.ofFn X ++ [false,true]).getD i.val false = X i
    rw [List.getD_append _ _ _ _ (by simp)]
    simp
  have value := sound (input X) (by simp [input]) j
  rw [source] at value
  exact value

theorem bitCircuit_of_cmp {f : (Fin v → Bool) → Fin v → Bool}
    (compiled : Cmp (Fin v) (Fin v) k f) : BitCircuit f k :=
  exists_admissible_taps_of_cmp compiled

theorem selectorOn_univ_of_cmp {f : (Fin v → Bool) → Fin v → Bool}
    (compiled : Cmp (Fin v) (Fin v) k f) : SelectorOn Set.univ f k := by
  obtain ⟨C,ad,tap,correct⟩ := bitCircuit_of_cmp compiled
  exact ⟨C,ad,tap,fun X _ => correct X⟩

end PEqualNP.SparseTriples
