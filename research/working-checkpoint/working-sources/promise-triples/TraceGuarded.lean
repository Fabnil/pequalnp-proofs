import GirthOn
import PadCircuit
import TraceAccept

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.SparseDegree
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_meta_61145 (Switch NoShort)

variable {h s n : Nat} {C : Circuit}

@[simp] theorem trace_output_pad (out : C.output < n+C.size) (X : Fin n → Bool) :
    traceSelector n C (padZeros n C.size X) ⟨C.output,out⟩ = C.eval (List.ofFn X) := by
  simp [TraceAccept.output_eq_eval]

theorem trace_cover_count (hs : 0 < s) (K : Switch h s)
    (fan : FanInTwo C) (back : ReadsBack n C) (out : C.output < n+C.size) (X : Fin n → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let U := TraceFormula.pins n C
    let F := TraceAccept.acceptFormula n C out
    ((girthBoard hs K U F).powerset.filter (GirthCover hs K U F (padZeros n C.size X))).card =
      if C.eval (List.ofFn X) then 1 else 0 := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let U := TraceFormula.pins n C
  let F := TraceAccept.acceptFormula n C out
  let X' := padZeros n C.size X
  let B := girthBoard hs K U F
  let cover := GirthCover hs K U F X'
  change (B.powerset.filter cover).card = if C.eval (List.ofFn X) then 1 else 0
  by_cases enabled : C.eval (List.ofFn X) = true
  · have pass : traceSelector n C X' ⟨C.output,out⟩ = true := by simpa [X'] using enabled
    have sat : Satisfies U F X' (traceSelector n C X') :=
      (TraceAccept.satisfies_iff fan back out X' _).mpr ⟨pass,rfl⟩
    have trace_unique (Y : Fin (n+C.size) → Bool) (satY : Satisfies U F X' Y) :
        Y = traceSelector n C X' := ((TraceAccept.satisfies_iff fan back out X' Y).mp satY).2
    obtain ⟨W,ok,one⟩ := unique_girth_cover hs K sat trace_unique
    have only : B.powerset.filter cover = {W} := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun z => one Z z.2,fun e => e.symm ▸ ⟨ok.1,ok⟩⟩
    simp [only,enabled]
  · have empty : B.powerset.filter cover = ∅ := by
      ext W
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro ok
      let Y (i : Fin (n+C.size)) : Bool :=
        @decide (bitTriple U F i ∈ W) (Classical.propDecidable _)
      have solv : GirthSolves hs K U F X' Y W :=
        ⟨ok.2,fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)⟩
      have pass := ((TraceAccept.satisfies_iff fan back out X' Y).mp (girth_assignment solv)).1
      exact enabled (by simpa [X'] using pass)
    simp [empty,enabled]

noncomputable def traceOutputRow (hs : 0 < s) (K : Switch h s)
    (n : Nat) (C : Circuit) (out : C.output < n+C.size) :
    GirthRow hs K (TraceFormula.pins n C) (TraceAccept.acceptFormula n C out) :=
  ⟨bitTriple (TraceFormula.pins n C) (TraceAccept.acceptFormula n C out) ⟨C.output,out⟩,
    bitTriple_mem hs K _ _ _⟩

/-- Fixed membership taps on raw inputs. The trace's output row is also a guard tap. -/
def RawTraceFlags (hs : 0 < s) (K : Switch h s) (n : Nat) (C : Circuit)
    (out : C.output < n+C.size) (k : Nat) : Prop :=
  let U := TraceFormula.pins n C
  let F := TraceAccept.acceptFormula n C out
  ∃ D : Circuit, Admissible n k D ∧ ∃ tap : GirthRow hs K U F → Fin (n+2+D.size),
    ∀ X : Fin n → Bool,
      (D.wires (input X)).getD (tap (traceOutputRow hs K n C out)).val false =
        C.eval (List.ofFn X) ∧
      ∃ W, (if C.eval (List.ofFn X) then GirthCover hs K U F (padZeros n C.size X) W else W = ∅) ∧
        ∀ t, (D.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W

private theorem accept_slots_le (n : Nat) (C : Circuit) :
    slots (n+C.size) (TraceAccept.lengths n C) ≤ n+8*C.size+1 := by
  have cap := TraceAccept.occurrences_le n C
  unfold slots
  omega

theorem trace_guarded_flags (hs : 0 < s) (K : Switch h s)
    (fan : FanInTwo C) (back : ReadsBack n C) (out : C.output < n+C.size) :
    RawTraceFlags hs K n C out (66*n+529*C.size+66) := by
  let U := TraceFormula.pins n C
  let F := TraceAccept.acceptFormula n C out
  let A (X : Fin (n+C.size) → Bool) := traceSelector n C X ⟨C.output,out⟩
  obtain ⟨S,ok,bits,eval⟩ := trace_selector_circuit fan back
  have fit : SelectorWithGuard A (traceSelector n C) C.size :=
    ⟨S,ok,bits,bits ⟨C.output,out⟩,fun X => eval X _,fun X _ => eval X⟩
  have sat (X : Fin (n+C.size) → Bool) (on : A X = true) :
      Satisfies U F X (traceSelector n C X) :=
    (TraceAccept.satisfies_iff fan back out X _).mpr ⟨on,rfl⟩
  obtain ⟨D,okD,taps,_,_,flags⟩ := guarded_bits_to_girth hs K sat fit
  obtain ⟨D₀,⟨f₀,b₀,o₀,s₀⟩,map,wire⟩ := specialize_pad_zeros (n := n) (extra := C.size) okD
  have cap := accept_slots_le n C
  refine ⟨D₀,⟨f₀,b₀,o₀,by omega⟩,map ∘ taps,fun X => ?_⟩
  let X' := padZeros n C.size X
  obtain ⟨W,valid,mem⟩ := flags X'
  have exactFlags (t : GirthRow hs K U F) :
      (D₀.wires (input X)).getD (map (taps t)).val false = true ↔ t.val ∈ W := by
    rw [wire X (taps t)]
    exact mem t
  have valid' : if C.eval (List.ofFn X) then GirthSolves hs K U F X' (traceSelector n C X') W
      else W = ∅ := by simpa only [A,X',trace_output_pad] using valid
  cases enabled : C.eval (List.ofFn X) with
  | false =>
    have empty : W = ∅ := by simpa [enabled] using valid'
    refine ⟨?_,W,by simp [empty],exactFlags⟩
    apply Bool.eq_iff_iff.mpr
    change (D₀.wires (input X)).getD (map (taps _)).val false = true ↔ false = true
    rw [exactFlags (traceOutputRow hs K n C out),empty]
    simp
  | true =>
    have sol : GirthSolves hs K U F X' (traceSelector n C X') W := by
      simpa [enabled] using valid'
    refine ⟨?_,W,sol.1,exactFlags⟩
    have pass : traceSelector n C X' ⟨C.output,out⟩ = true := by simpa [X'] using enabled
    exact (exactFlags (traceOutputRow hs K n C out)).mpr ((sol.2 _).mp pass)

/-- Accepting raw inputs have one cover, and rejecting inputs have no cover and zero flags. -/
theorem trace_guarded_logarithmic_girth (fan : FanInTwo C) (back : ReadsBack n C)
    (out : C.output < n+C.size) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let N := max 4 (n+8*C.size+1)
    let U := TraceFormula.pins n C
    let F := TraceAccept.acceptFormula n C out
    ∃ (s : Nat) (hs : 0 < s) (K : Switch (Nat.log2 N) s),
      let B := girthBoard hs K U F
      B.card ≤ 294*N*N ∧ NoShort (Nat.log2 N) B ∧
      (∀ i j, (B.filter (fun t => t i = j)).card ≤ 3) ∧
      (∀ X : Fin n → Bool,
        (B.powerset.filter (GirthCover hs K U F (padZeros n C.size X))).card =
          if C.eval (List.ofFn X) then 1 else 0) ∧
      RawTraceFlags hs K n C out (66*n+529*C.size+66) := by
  classical
  let N := max 4 (n+8*C.size+1)
  have enough : 4 ≤ N := le_max_left _ _
  have positive : N ≠ 0 := by omega
  have log : 2 ≤ Nat.log2 N := (Nat.le_log2 positive).mpr enough
  obtain ⟨s,hs,cap,⟨K⟩⟩ := PEqualNP.Outside.L_meta_61145.switch_exists (Nat.log2 N) log
  obtain ⟨size,long,_,degree⟩ := sparse_girth_geometry hs K
    (TraceFormula.pins n C) (TraceAccept.acceptFormula n C out)
  have slotsN : slots (n+C.size) (TraceAccept.lengths n C) ≤ N :=
    (accept_slots_le n C).trans (le_max_right _ _)
  have cap' : s ≤ 8*N := cap.trans (Nat.mul_le_mul_left _ (Nat.log2_self_le positive))
  have coeff : 6*(6*s+1) ≤ 294*N := by omega
  have card := size.trans ((Nat.mul_le_mul_left _ slotsN).trans (Nat.mul_le_mul_right N coeff))
  exact ⟨s,hs,K,card,long,degree,trace_cover_count hs K fan back out,
    trace_guarded_flags hs K fan back out⟩

end PEqualNP.SparseGirth
