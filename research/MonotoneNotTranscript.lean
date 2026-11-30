import FreezeNotCode
import SignatureRankCode

namespace PEqualNP.ResolutionCover.SliceComparator.NotTranscript

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196 (Build)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196.Build (Read Ext)
open MinPlus (shared_read_constant)

variable {n g : ℕ}

private theorem input_length (X : Fin n → Bool) : (input X).length = n+2 := by simp [input]

private theorem append_compare {s : Build (n+2)} {initial : ℕ} {tie : (Fin n → Bool) → Bool}
    (starts : Read input s initial tie) (ports : List ℕ) (pattern : List Bool)
    (live : ∀ p ∈ ports, p < s.size) :
    ∃ t out, Ext s t ∧ t.cost ≤ s.cost+ports.length ∧ t.nots = s.nots ∧
      Read input t out (fun X =>
        compareTranscript (ports.map fun p => (s.circ.wires (input X)).getD p false) pattern (tie X)) := by
  induction ports generalizing pattern with
  | nil => exact ⟨s,initial,List.prefix_rfl,by simp,rfl,starts⟩
  | cons p ps ih =>
    cases pattern with
    | nil => exact ⟨s,initial,List.prefix_rfl,Nat.le_add_right _ _,rfl,starts⟩
    | cons b bs =>
      obtain ⟨t,tail,extension,size,noNot,tailRead⟩ :=
        ih bs (fun q mem => live q (List.mem_cons_of_mem _ mem))
      have probe : Read input t p (fun X => (s.circ.wires (input X)).getD p false) :=
        Build.read_persist input_length extension ⟨live p List.mem_cons_self,fun _ => rfl⟩
      cases b
      · obtain ⟨u,out,ext,outRead,cost,nots⟩ := Build.emitOr input_length probe tailRead
        exact ⟨u,out,extension.trans ext,by simp only [List.length_cons]; omega,nots.trans noNot,outRead⟩
      · obtain ⟨u,out,ext,outRead,cost,nots⟩ := Build.emitAnd input_length probe tailRead
        exact ⟨u,out,extension.trans ext,by simp only [List.length_cons]; omega,nots.trans noNot,outRead⟩

private theorem monotone_of_read {s : Build (n+2)} {out a : ℕ} {f : (Fin n → Bool) → Bool}
    (read : Read input s out f) (bound : s.cost ≤ a) (zero : s.nots = 0) :
    MonotoneComputes a f := by
  refine ⟨⟨s.gates,out⟩,⟨s.fan,s.back,read.1,bound⟩,?_,fun X => ?_⟩
  · intro gate present
    obtain ⟨op,arity⟩ := s.fan gate present
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
    refine ⟨?_,arity⟩
    rcases op with hit | hit | neg
    · exact Or.inl hit
    · exact Or.inr hit
    · have empty := List.length_eq_zero_iff.mp zero
      have excludes := List.filter_eq_nil_iff.mp empty gate present
      simp [neg] at excludes
  · change (s.circ.wires (input X)).getD out false = true ↔ f X = true
    rw [read.2 X]

theorem monotone_const (b : Bool) : MonotoneComputes 0 (fun _ : Fin n → Bool => b) :=
  monotone_of_read (shared_read_constant (Build.empty (n+2)) b) le_rfl rfl

/-- Threshold comparison with a frozen circuit and one comparison gate per
NOT. The original output can be selected as the tie bit. -/
theorem monotone_compare_not_transcript (C : Circuit) (fit : Admissible n g C)
    (pattern : List Bool) (length : pattern.length = gateCount C.gates) (keepOutput : Bool) :
    MonotoneComputes (g+notCount C) (fun X : Fin n → Bool => compareTranscript
      (actualTranscript C.gates (input X)) pattern (if keepOutput then C.eval (input X) else false)) := by
  let s := frozenStock C fit.1 fit.2.1 pattern
  let ports := notInputPorts C.gates n
  let initial := if keepOutput then C.output else n
  have live : ∀ p ∈ ports, p < s.size := by
    intro p used
    change p < n+2+(freezeNotCode C.gates pattern).length
    rw [freezeNotCode_length]
    exact notInputPorts_valid fit.2.1 (by omega : n<n+2) p used
  have initialLive : initial < s.size := by
    change initial < n+2+(freezeNotCode C.gates pattern).length
    rw [freezeNotCode_length]
    cases keepOutput
    · change n < n+2+C.gates.length
      omega
    · exact fit.2.2.1
  let frozenTail (X : Fin n → Bool) := (s.circ.wires (input X)).getD initial false
  have starts : Read input s initial frozenTail := ⟨initialLive,fun _ => rfl⟩
  obtain ⟨t,out,_,cost,zero,read⟩ := append_compare starts ports pattern live
  have bound : t.cost ≤ g+notCount C := by
    rw [show s.cost = C.size from frozenStock_cost C fit.1 fit.2.1 pattern,
      show ports.length = notCount C from notInputPorts_length C.gates n] at cost
    exact cost.trans (Nat.add_le_add_right fit.2.2.2 _)
  apply MonotoneComputes.congr (monotone_of_read read bound (zero.trans (frozenStock_nots _ _ _ _)))
  intro X
  have wires : s.circ.wires (input X) = (frozenTranscript C.gates (input X) pattern).2 :=
    freezeNotCode_wires C.gates (input X) pattern
  have low : (input X).getD n false = false :=
    ((Build.read_input input_length s n (by omega)).2 X).symm.trans
      ((shared_read_constant s false).2 X)
  have back : PEqualNP.MetaComplexity.NestedCover.ReadsBack (input X).length ⟨C.gates,0⟩ := by
    rw [input_length]
    exact fit.2.1
  rw [show ports.map (fun p => (s.circ.wires (input X)).getD p false) =
      (frozenTranscript C.gates (input X) pattern).1 by
    rw [wires]
    exact frozenTranscript_probes back (by simp [input_length]) low pattern]
  cases keepOutput
  · change compareTranscript (frozenTranscript C.gates (input X) pattern).1 pattern
      ((s.circ.wires (input X)).getD n false) = _
    have outLow : (s.circ.wires (input X)).getD n false = false := (shared_read_constant s false).2 X
    rw [outLow]
    exact compare_frozen C.gates (input X) pattern length false
  · change compareTranscript (frozenTranscript C.gates (input X) pattern).1 pattern
      ((s.circ.wires (input X)).getD C.output false) = _
    rw [wires]
    exact compare_frozen_eval C (input X) pattern length

end PEqualNP.ResolutionCover.SliceComparator.NotTranscript
