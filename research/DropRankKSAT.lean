import DropCertificateCheck
import FixedPinsKSAT
import CircuitAcceptCNF
import OrdinaryCircuitBridge
import PolynomialCliqueTransfer
import PEqualNP.MetaComplexity.L019

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit SIZE)
open PEqualNP.MetaComplexity (L019)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.Outside.L_meta_9022_aux.DualB (getD_ofFn)
open PEqualNP.ResolutionCover.CircuitTrace
open PEqualNP.ResolutionCover.RationalSimulation
open PEqualNP.Search (KSAT)

variable {n t g : ℕ}

private theorem checkIndex_prefix (i : Fin n) :
    dropCheckIndex n t (.inl i) = i.castLE (Nat.le_add_right n (2*t*n)) := by
  apply Fin.ext
  rfl

private theorem exists_accepting_extension_iff (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) :
    (∃ w : Fin (n+2*t*n) → Bool,
      (∀ i : Fin n, w (i.castLE (Nat.le_add_right n (2*t*n))) = X i) ∧
      dropCertificateCheckFin f w = true) ↔ t ≤ dropCount f X := by
  rw [← exists_dropCertificate_iff_le_dropCount]
  constructor
  · rintro ⟨w,pinned,accept⟩
    let u (i : DropCheckInput n t) := w (dropCheckIndex n t i)
    have target : dropCheckTarget u = X := by
      funext i
      exact (congrArg w (checkIndex_prefix i)).trans (pinned i)
    have certificate := (dropCertificateCheck_decides f u).mp accept
    rw [target] at certificate
    exact ⟨dropCheckWitness u,certificate⟩
  · rintro ⟨W,certificate⟩
    let w (i : Fin (n+2*t*n)) := dropCheckBits X W ((dropCheckIndex n t).symm i)
    refine ⟨w,fun i => ?_,(dropCertificateCheckFin_correct f X W).mpr certificate⟩
    simp only [w,← checkIndex_prefix,Equiv.symm_apply_apply]
    rfl

private theorem occurrences_le_of_width {F : Search.CNF} (width : Search.IsKCNF 3 F) :
    FixedPinsKSAT.occurrences F ≤ 3*F.length := by
  induction F with
  | nil => simp [FixedPinsKSAT.occurrences]
  | cons row rest ih =>
    have head := width row List.mem_cons_self
    have tail := ih (fun c hc => width c (List.mem_cons_of_mem _ hc))
    simp only [FixedPinsKSAT.occurrences,List.flatten_cons,List.length_append,List.length_cons]
    unfold FixedPinsKSAT.occurrences at tail
    omega

/-- Uniform word-length bound for the descent tests at input length n,
including the circuit trace and the unit pins. -/
def dropKSATWordBudget (n g : ℕ) : ℕ :=
  let gates := n*(6*n+2*g+3)+4
  let vars := n+2*n*n+gates
  let clauses := 3*gates+1
  2*clauses+(4+2*vars)*(3*clauses)+n*(6+2*n)

/-- The input bit X_i enters the 3-CNF query as the polarity of its
corresponding unit clause. -/
theorem exists_drop_ksat_query {f : (Fin n → Bool) → Bool} (compiled : Cb (Fin n) g f)
    (tRoom : t ≤ n) : ∃ F : Search.CNF, Search.IsKCNF 3 F ∧
      (FixedPinsKSAT.layout F n).length ≤ dropKSATWordBudget n g ∧
      ∀ X : Fin n → Bool, FixedPinsKSAT.word F X ∈ KSAT 3 ↔ t ≤ dropCount f X := by
  let N := n+2*t*n
  have check := dropCertificateCheck_cb_fin (t := t) compiled
  obtain ⟨gs,outs,fan,back,size,out,run⟩ := Cmp.extract check N Fin.val
    (fun j => j.isLt.trans (Nat.lt_succ_self N))
  let C : Circuit := ⟨gs,outs ()⟩
  have output : C.output < N+C.size := out ()
  have csize : C.size ≤ t*(6*n+2*g+3)+4 := by
    change gs.length ≤ _
    omega
  have eval (w : Fin N → Bool) : C.eval (List.ofFn w) = dropCertificateCheckFin f w := by
    have value := run (outs ()) (List.ofFn w) (by simp) ()
    have read (i : Fin N) : (List.ofFn w ++ [false]).getD i.val false = w i := by
      rw [List.getD_append _ _ _ _ (by simp)]
      exact getD_ofFn w i
    rw [funext read] at value
    exact value
  let F := circuitAcceptCNF N C output
  have width : Search.IsKCNF 3 F := circuitAcceptCNF_width N C output
  refine ⟨F,width,?_,?_⟩
  · let gates := n*(6*n+2*g+3)+4
    let vars := n+2*n*n+gates
    let clauses := 3*gates+1
    have gatesBound : C.size ≤ gates := csize.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ tRoom) 4)
    have ports : N ≤ n+2*n*n := by
      dsimp [N]
      gcongr
    have varsBound : N+C.size ≤ vars := Nat.add_le_add ports gatesBound
    have clausesBound : F.length ≤ clauses := by
      change (circuitAcceptCNF N C output).length ≤ _
      rw [circuitAcceptCNF_length]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 gatesBound) 1
    have occur := (occurrences_le_of_width width).trans (Nat.mul_le_mul_left 3 clausesBound)
    have address := circuitAcceptCNF_variables N C output
    refine (FixedPinsKSAT.layout_length_le F n vars (fun c hc l hl =>
      (address c hc l hl).le.trans varsBound)).trans ?_
    change _ ≤ 2*clauses+(4+2*vars)*(3*clauses)+n*(6+2*n)
    gcongr
  · intro X
    rw [FixedPinsKSAT.ksat_iff F X width]
    have extend : (∃ a : Search.Assignment, Search.CNF.eval a F = true ∧
          ∀ i : Fin n, a i.val = X i) ↔
        ∃ w : Fin N → Bool, (∀ i : Fin n, w (i.castLE (Nat.le_add_right n (2*t*n))) = X i) ∧
          dropCertificateCheckFin f w = true := by
      constructor
      · rintro ⟨a,valid,pins⟩
        refine ⟨fun i => a i.val,pins,?_⟩
        rw [← eval]
        exact ((circuitAcceptCNF_eval_iff (C := C) fan (back _) output a).mp valid).1
      · rintro ⟨w,pins,valid⟩
        refine ⟨circuitTraceAssignment C w,circuitAcceptCNF_eval_trace (C := C) fan (back _) output w ?_,?_⟩
        · exact (eval w).trans valid
        · intro i
          exact (circuitTraceAssignment_raw C w (i.castLE _)).trans (pins i)
    exact extend.trans (exists_accepting_extension_iff f X)

/-- A fixed-layout KSAT query uses two constant wires. -/
private theorem cb_ksat_layout {F : Search.CNF} {q : Polynomial ℕ}
    (small : KSAT 3 ∈ SIZE q.eval) {cap : ℕ} (lengthCap : (FixedPinsKSAT.layout F n).length ≤ cap) :
    ∃ decision : (Fin n → Bool) → Bool, Cb (Fin n) (2*q.eval cap+3) decision ∧
      ∀ X, decision X = true ↔ FixedPinsKSAT.word F X ∈ KSAT 3 := by
  let layout := FixedPinsKSAT.layout F n
  obtain ⟨decideQuery,sound,gate⟩ := (L019 q.eval (KSAT 3)).mp small layout.length
  let port (i : Fin layout.length) : Bool ⊕ Fin n := layout[i.val]
  let inputBits (X : Fin n → Bool) (i : Fin layout.length) := Sum.elim id X (port i)
  have constants : Cmp (Fin n) Bool 2 (fun _ b => b) := by
    simpa only [Fintype.card_bool,Nat.mul_one] using
      Cmp.ofBits (ι := Fin n) (fun b : Bool => Cb.const b)
  have wired : Cmp (Fin n) (Fin layout.length) 2 inputBits := by
    apply Cmp.congr (Cmp.comp (Cmp.keep constants) (Cmp.wire (fun i => (port i).swap)))
    intro X i
    cases h : port i <;> simp [inputBits,h]
  have combined := Cb.comp wired (cb_of_hasCircuitSize gate)
  have budget : q.eval layout.length ≤ q.eval cap := polynomial_eval_mono q lengthCap
  refine ⟨fun X => decideQuery (inputBits X),Cb.mono combined (by omega),?_⟩
  intro X
  rw [sound]
  change List.ofFn (Sum.elim id X ∘ port) ∈ KSAT 3 ↔ (layout.map (Sum.elim id X)) ∈ KSAT 3
  rw [← List.map_ofFn,show List.ofFn port = layout from List.ofFn_getElem]

theorem cb_drop_count_threshold_of_ksat {f : (Fin n → Bool) → Bool} {q : Polynomial ℕ}
    (small : KSAT 3 ∈ SIZE q.eval) (compiled : Cb (Fin n) g f) (tRoom : t ≤ n) :
    Cb (Fin n) (2*q.eval (dropKSATWordBudget n g)+3) (fun X => decide (t ≤ dropCount f X)) := by
  obtain ⟨F,_,cap,sound⟩ := exists_drop_ksat_query compiled tRoom
  obtain ⟨decision,circuit,correct⟩ := cb_ksat_layout small cap
  apply Cb.congr circuit
  intro X
  have yes : decide (t ≤ dropCount f X) = true ↔ t ≤ dropCount f X := by simp
  exact Bool.eq_iff_iff.mpr ((correct X).trans ((sound X).trans yes.symm))

end PEqualNP.ResolutionCover.SliceComparator
