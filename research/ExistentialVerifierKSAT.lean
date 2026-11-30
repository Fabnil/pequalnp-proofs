import CriticalPairPaths
import CircuitAcceptCNF
import FixedPinsKSAT
import OrdinaryCircuitBridge
import PolynomialCliqueTransfer
import PEqualNP.MetaComplexity.L019

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (Circuit SIZE)
open PEqualNP.MetaComplexity (L019)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.Outside.L_meta_9022_aux.DualB (getD_ofFn)
open PEqualNP.ResolutionCover.CircuitTrace
open PEqualNP.ResolutionCover.RationalSimulation
open PEqualNP.Search (KSAT)

variable {m g : ℕ} {V : PairVerifier m}

private theorem occurrences_le_of_width {F : Search.CNF} (width : Search.IsKCNF 3 F) :
    FixedPinsKSAT.occurrences F ≤ 3*F.length := by
  induction F with
  | nil => simp [FixedPinsKSAT.occurrences]
  | cons row rest ih =>
    have head := width row List.mem_cons_self
    have tail := ih (fun c hc => width c (List.mem_cons_of_mem _ hc))
    simp only [FixedPinsKSAT.occurrences, List.flatten_cons, List.length_append,
      List.length_cons] at tail ⊢
    omega

/-- Bound the length of the trace CNF and the unit clauses on the data ports. -/
def existentialVerifierWordBudget {R : Type*} [Semiring R] (m g : R) : R :=
  let gates := g+1
  let vars := m+m+gates
  let clauses := 3*gates+1
  2*clauses+(4+2*vars)*(3*clauses)+m*(6+2*m)

/-- The verifier's circuit trace is fixed. Each data bit is supplied as
the polarity of one unit clause, leaving the witness bits free. -/
theorem exists_verifier_ksat_query (check : VerifierCircuit g V) :
    ∃ F : Search.CNF, Search.IsKCNF 3 F ∧
      (FixedPinsKSAT.layout F m).length ≤ existentialVerifierWordBudget m g ∧
      ∀ z : Fin m → Bool, FixedPinsKSAT.word F z ∈ KSAT 3 ↔ ∃ w, V z w = true := by
  let N := m+m
  let ports : Fin m ⊕ Fin m ≃ Fin N := finSumFinEquiv
  have finCheck : Cb (Fin N) g
      (fun raw => V (fun i => raw (ports (.inl i))) (fun i => raw (ports (.inr i)))) :=
    Cmp.sel ports check
  obtain ⟨gs, outs, fan, back, size, out, run⟩ := Cmp.extract finCheck N Fin.val
    (fun i => i.isLt.trans (Nat.lt_succ_self N))
  let C : Circuit := ⟨gs, outs ()⟩
  have output : C.output < N+C.size := out ()
  have eval (raw : Fin N → Bool) : C.eval (List.ofFn raw) =
      V (fun i => raw (ports (.inl i))) (fun i => raw (ports (.inr i))) := by
    have value := run (outs ()) (List.ofFn raw) (by simp) ()
    have read (i : Fin N) : (List.ofFn raw ++ [false]).getD i.val false = raw i := by
      rw [List.getD_append _ _ _ _ (by simp)]
      exact getD_ofFn raw i
    rw [funext read] at value
    exact value
  let F := circuitAcceptCNF N C output
  have width : Search.IsKCNF 3 F := circuitAcceptCNF_width N C output
  refine ⟨F, width, ?_, ?_⟩
  · let vars := N+(g+1)
    let clauses := 3*(g+1)+1
    have varsBound : N+C.size ≤ vars := Nat.add_le_add_left size N
    have clausesBound : F.length ≤ clauses := by
      change (circuitAcceptCNF N C output).length ≤ _
      rw [circuitAcceptCNF_length]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 size) 1
    have occurs := (occurrences_le_of_width width).trans (Nat.mul_le_mul_left 3 clausesBound)
    have address := circuitAcceptCNF_variables N C output
    refine (FixedPinsKSAT.layout_length_le F m vars (fun c hc l hl =>
      (address c hc l hl).le.trans varsBound)).trans ?_
    change _ ≤ 2*clauses+(4+2*vars)*(3*clauses)+m*(6+2*m)
    gcongr
  · intro z
    have pinsEqual : FixedPinsKSAT.pinned F z = F ++ rawPrefixCNF z := by
      simp [FixedPinsKSAT.pinned, FixedPinsKSAT.pins, rawPrefixCNF, List.finRange, List.map_ofFn,
        Function.comp_def]
    have wordSat : FixedPinsKSAT.word F z ∈ KSAT 3 ↔ Search.Satisfiable (F ++ rawPrefixCNF z) := by
      rw [← pinsEqual, FixedPinsKSAT.ksat_iff F z width]
      exact exists_congr fun a => (FixedPinsKSAT.eval_pinned_iff F a z).symm
    have room : m ≤ N := Nat.le_add_right m m
    have firstPort (i : Fin m) : ports (.inl i) = i.castLE room := Fin.ext rfl
    rw [wordSat, circuitAcceptCNF_with_prefix_sat_iff (C := C) fan (back _) output room z]
    constructor
    · rintro ⟨raw, pins, accepted⟩
      have data : (fun i => raw (ports (.inl i))) = z := by
        funext i
        rw [firstPort]
        exact pins i
      rw [eval, data] at accepted
      exact ⟨fun i => raw (ports (.inr i)), accepted⟩
    · rintro ⟨w, accepted⟩
      let raw : Fin N → Bool := Sum.elim z w ∘ ports.symm
      refine ⟨raw, ?_, ?_⟩
      · intro i
        rw [← firstPort]
        simp [raw]
      · simpa [eval, raw, Function.comp_def] using accepted

private theorem cb_fixed_pins_layout {F : Search.CNF} {q : Polynomial ℕ}
    (small : KSAT 3 ∈ SIZE q.eval) {cap : ℕ}
    (lengthCap : (FixedPinsKSAT.layout F m).length ≤ cap) :
    ∃ decision : (Fin m → Bool) → Bool, Cb (Fin m) (2*q.eval cap+3) decision ∧
      ∀ z, decision z = true ↔ FixedPinsKSAT.word F z ∈ KSAT 3 := by
  let layout := FixedPinsKSAT.layout F m
  obtain ⟨decideQuery, sound, gates⟩ := (L019 q.eval (KSAT 3)).mp small layout.length
  let port (i : Fin layout.length) : Bool ⊕ Fin m := layout[i.val]
  let inputBits (z : Fin m → Bool) (i : Fin layout.length) := Sum.elim id z (port i)
  have constants : Cmp (Fin m) Bool 2 (fun _ b => b) := by
    simpa only [Fintype.card_bool, Nat.mul_one] using
      Cmp.ofBits (ι := Fin m) (fun b : Bool => Cb.const b)
  have wired : Cmp (Fin m) (Fin layout.length) 2 inputBits := by
    apply Cmp.congr (Cmp.comp (Cmp.keep constants) (Cmp.wire (fun i => (port i).swap)))
    intro z i
    cases h : port i <;> simp [inputBits, h]
  have compiled := Cb.comp wired (cb_of_hasCircuitSize gates)
  have budget : q.eval layout.length ≤ q.eval cap := polynomial_eval_mono q lengthCap
  refine ⟨fun z => decideQuery (inputBits z), compiled.mono (by omega), ?_⟩
  intro z
  rw [sound]
  change List.ofFn (Sum.elim id z ∘ port) ∈ KSAT 3 ↔ (layout.map (Sum.elim id z)) ∈ KSAT 3
  rw [← List.map_ofFn, show List.ofFn port = layout from List.ofFn_getElem]

theorem cb_exists_witness_of_ksat {q : Polynomial ℕ}
    (small : KSAT 3 ∈ SIZE q.eval) (check : VerifierCircuit g V) :
    Cb (Fin m) (2*q.eval (existentialVerifierWordBudget m g)+3)
      (fun z => decide (∃ w, V z w = true)) := by
  obtain ⟨F, _, cap, query⟩ := exists_verifier_ksat_query check
  obtain ⟨decision, compiled, correct⟩ := cb_fixed_pins_layout small cap
  apply Cb.congr compiled
  intro z
  have yes : decide (∃ w, V z w = true) = true ↔ ∃ w, V z w = true := by simp
  exact Bool.eq_iff_iff.mpr ((correct z).trans ((query z).trans yes.symm))

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
