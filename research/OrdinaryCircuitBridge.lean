import HammingBandLiteralRails

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit Gate GateOp)
open PEqualNP.MetaComplexity (FanInTwo HasCircuitSize)
open PEqualNP.Outside.L_lib_823 (Cb Cmp run val fa_gate)

private theorem cb_raw_gate (n : ℕ) (g : Gate)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (arity : g.inputs.length ≤ 2) :
    Cb (Fin n) 2 (fun X =>
      g.op.eval (g.inputs.map fun i => (List.ofFn X).getD i false)) := by
  let source (i : ℕ) : Fin n ⊕ Unit :=
    if live : i < n then .inl ⟨i,live⟩ else .inr ()
  let inputs := g.inputs.map source
  have spec := fa_gate g.op legal inputs (by simpa [inputs] using arity)
  have built := Cb.comp (Cmp.keep (Cb.const false)) spec
  apply Cb.congr built
  intro X
  simp only [inputs,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases live : i < n
  · simp [source,live,List.getD_eq_getElem?_getD]
  · simp [source,live,List.getD_eq_getElem?_getD]

private theorem cb_raw_code (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) (n out : ℕ) :
    Cb (Fin n) (2*gs.length+1) (fun X => val gs (List.ofFn X) out) := by
  induction gs generalizing n with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add]
    by_cases live : out < n
    · apply Cb.congr ((Cb.var ⟨out,live⟩).mono (by decide))
      intro X
      simp [val,run,List.getD_eq_getElem?_getD,live]
    · apply Cb.congr (Cb.const false)
      intro X
      simp [val,run,List.getD_eq_getElem?_getD,live]
  | cons g rest ih =>
    let next (X : Fin n → Bool) := g.op.eval (g.inputs.map fun i => (List.ofFn X).getD i false)
    have shape := legal g List.mem_cons_self
    let source : Fin (n+1) → Fin n ⊕ Unit := Fin.lastCases (.inr ()) Sum.inl
    have step := Cmp.comp (Cmp.keep (cb_raw_gate n g shape.1 shape.2)) (Cmp.wire source)
    have tail := ih (fun h present => legal h (List.mem_cons_of_mem _ present)) (n+1)
    have built := Cb.comp step tail
    apply Cb.congr (Cb.mono built (by simp only [Nat.add_zero,List.length_cons]; omega))
    intro X
    change val rest (List.ofFn fun j => Sum.elim X (fun _ => next X) (source j)) out =
      val (g::rest) (List.ofFn X) out
    have ports : (List.ofFn fun j => Sum.elim X (fun _ => next X) (source j)) =
        List.ofFn X ++ [next X] := by
      rw [List.ofFn_succ_last]
      simp [source]
    rw [ports]
    rfl

/-- The project's raw Boolean circuit model composes with Cb with at most
two gates per original gate and one constant. Forward and out-of-range
reads keep their default-false semantics. -/
theorem cb_of_hasCircuitSize {n g : ℕ} {f : (Fin n → Bool) → Bool}
    (compiled : HasCircuitSize n f g) : Cb (Fin n) (2*g+1) f := by
  obtain ⟨C,legal,size,correct⟩ := compiled
  have term := cb_raw_code C.gates legal n C.output
  have stored : C.gates.length ≤ g := size
  exact Cb.congr (Cb.mono term (by omega)) correct

end PEqualNP.ResolutionCover.SliceComparator
