import MinPlusBinaryValue
import MinPlusMonotoneThreshold
import PEqualNP.Outside.L_meta_9022
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.MinPlus

open MonotoneReal (bitValue)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cw Good val fa_run_getD)
open PEqualNP.Outside.L_meta_9022_aux

abbrev BooleanCircuit := PEqualNP.CircuitLowerBounds.Circuit

private def inputWires (n : ℕ) : BitWires (Fin n) (n+2) where
  circuit := ⟨Fin.addCases (motive := fun i => Gate (Fin n) i.val)
    (fun i => .input i) (fun i => .constant i.val), Fin.natAdd n (0 : Fin 2)⟩
  zero := Fin.natAdd n (0 : Fin 2)
  one := Fin.natAdd n (1 : Fin 2)
  wires := List.ofFn (fun i : Fin n => i.castAdd 2) ++
    [Fin.natAdd n (0 : Fin 2),Fin.natAdd n (1 : Fin 2)]

private theorem inputWires_bounded (n : ℕ) : (inputWires n).circuit.BoundedConstants 1 := by
  intro i c
  refine Fin.addCases (motive := fun j => (inputWires n).circuit.gates j = .constant c → c ≤ 1)
    ?_ ?_ i
  · intro j h
    simp [inputWires] at h
  · intro j h
    have equal : j.val = c := by simpa [inputWires] using h
    have bound := j.isLt
    omega

private theorem inputWires_eval_input {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    (inputWires n).circuit.eval w (i.castAdd 2) = w i := by
  rw [Circuit.eval]
  simp [inputWires]

private theorem inputWires_eval_const (n : ℕ) (w : Fin n → ℝ) (i : Fin 2) :
    (inputWires n).circuit.eval w (Fin.natAdd n i) = (i.val:ℝ) := by
  rw [Circuit.eval]
  simp [inputWires]

private theorem inputWires_values {n : ℕ} (x : Fin n → Bool) :
    (inputWires n).values (fun i => bitValue (x i)) = (input x).map bitValue := by
  unfold BitWires.values
  simp only [inputWires, input, List.map_append, List.map_ofFn, Function.comp_def,
    List.map_cons, List.map_nil]
  change List.ofFn (fun i => (inputWires n).circuit.eval (fun j => bitValue (x j)) (i.castAdd 2)) ++
    [(inputWires n).circuit.eval (fun j => bitValue (x j)) (Fin.natAdd n 0),
     (inputWires n).circuit.eval (fun j => bitValue (x j)) (Fin.natAdd n 1)] = _
  simp [inputWires_eval_input,inputWires_eval_const,bitValue]

private def reread {V : Type} {s : ℕ} (P : BitWires V s) (addresses : List ℕ) : BitWires V s :=
  {P with wires := addresses.map (fun i => P.wires.getD i P.zero)}

private theorem reread_values {V : Type} {s : ℕ} (P : BitWires V s) (addresses : List ℕ)
    (w : V → ℝ) (h0 : P.circuit.eval w P.zero = 0) :
    (reread P addresses).values w = addresses.map (fun i => (P.values w).getD i 0) := by
  simp only [reread,BitWires.values,List.map_map,Function.comp_def]
  exact List.map_congr_left (fun i _ => P.eval_read w h0 i)

private theorem input_len {n : ℕ} (X : Fin n → Bool) : (input X).length = n+2 := by
  simp [input]

private theorem getD_input {n : ℕ} (X : Fin n → Bool) (i : Fin n) :
    (input X).getD i.val false = X i := by
  have before : i.val < (List.ofFn X).length := by simp
  rw [input,List.getD_append _ _ _ _ before]
  simp

private def negativeAddresses {n : ℕ} (taps : Fin n → ℕ) : Fin (n+2) → ℕ :=
  Fin.addCases taps (fun i => if i.val = 0 then n+1 else n)

private theorem inverse_reads {n : ℕ} (I : BooleanCircuit) (taps : Fin n → ℕ)
    (X : Fin n → Bool)
    (invert : ∀ j, (I.wires (input X)).getD (taps j) false = !X j)
    (i : Fin (n+2)) : (I.wires (input X)).getD (negativeAddresses taps i) false =
      !((input X).getD i.val false) := by
  refine Fin.addCases (motive := fun j =>
    (I.wires (input X)).getD (negativeAddresses taps j) false = !((input X).getD j.val false)) ?_ ?_ i
  · intro j
    rw [negativeAddresses, Fin.addCases_left, invert j]
    exact congrArg (fun b => !b) (getD_input X j).symm
  · intro j
    have old (k : ℕ) (hk : k < n+2) : (I.wires (input X)).getD k false = (input X).getD k false :=
      fa_run_getD I.gates _ k ((input_len X).symm ▸ hk)
    have atZero : (input X).getD n false = false := by
      rw [input,List.getD_append_right _ _ _ _ (by simp)]
      simp
    have atOne : (input X).getD (n+1) false = true := by
      rw [input,List.getD_append_right _ _ _ _ (by simp)]
      simp
    fin_cases j <;>
      simp only [negativeAddresses,Fin.addCases_right,Fin.val_natAdd,
        Nat.add_zero,ite_true,ite_false,one_ne_zero]
    · simp only [old (n+1) (by omega),atOne,atZero,Bool.not_false]
    · simp only [old n (by omega),atZero,atOne,Bool.not_true]

private theorem ofFn_getD {α : Type} (xs : List α) (default : α) {n : ℕ} (size : xs.length = n) :
    List.ofFn (fun i : Fin n => xs.getD i.val default) = xs := by
  subst n
  have values : (fun i : Fin xs.length => xs.getD i.val default) = fun i => xs[i.val] := by
    funext i
    exact List.getD_eq_getElem _ _ i.isLt
  rw [values, List.ofFn_getElem]

private theorem dual_input_rel (xs : List Bool) :
    DualB.Rel xs.length xs (xs ++ xs.map (fun b => !b)) := by
  intro i before
  rw [DualB.pw,DualB.nw,ite_eq_left before,ite_eq_left before]
  constructor
  · exact List.getD_append _ _ _ _ before
  · rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa using before),List.getD_eq_getElem _ _ before,
      List.getElem_map]

private def dualCircuit (d : ℕ) (D : BooleanCircuit) : BooleanCircuit :=
  ⟨DualB.dual d d D.gates,0⟩

private theorem dualCircuit_mono (d : ℕ) (D : BooleanCircuit) (fan : FanInTwo D) :
    Monotone2 (dualCircuit d D) := by
  intro g mem
  have shape := DualB.dual_ok d D.gates d (fun gate inD => (fan gate inD).2) g mem
  exact ⟨by simpa using shape.1,shape.2⟩

private theorem read_map_bit (xs : List Bool) (i : ℕ) :
    (xs.map bitValue).getD i 0 = bitValue (xs.getD i false) := by
  change (xs.map bitValue).getD i (bitValue false) = _
  exact List.getD_map (l := xs) (d := false) (n := i) bitValue

private theorem inverter_reread {n : ℕ} (I : BooleanCircuit) (taps : Fin n → ℕ)
    (X : Fin n → Bool)
    (invert : ∀ j, (I.wires (input X)).getD (taps j) false = !X j) :
    (List.ofFn (fun i : Fin (n+2) => i.val) ++ List.ofFn (negativeAddresses taps)).map
        (fun i => ((I.wires (input X)).map bitValue).getD i 0) =
      ((input X) ++ (input X).map (fun b => !b)).map bitValue := by
  let xs := input X
  rw [List.map_append,List.map_append]
  congr 1
  · simp only [List.map_ofFn,Function.comp_def,read_map_bit]
    calc
      _ = List.ofFn (fun i : Fin (n+2) => bitValue (xs.getD i.val false)) := by
        apply congrArg List.ofFn
        funext i
        exact congrArg bitValue (fa_run_getD I.gates xs i.val (by rw [show xs.length = n+2 from input_len X]; exact i.isLt))
      _ = _ := by
        simpa only [List.map_ofFn,Function.comp_def] using
          congrArg (List.map bitValue) (ofFn_getD xs false (input_len X))
  · simp only [List.map_ofFn,Function.comp_def,read_map_bit,inverse_reads I taps X invert]
    have digits : List.ofFn (fun i : Fin (n+2) => (input X).getD i.val false) = input X :=
      ofFn_getD _ _ (input_len X)
    calc
      _ = ((List.ofFn (fun i : Fin (n+2) => (input X).getD i.val false)).map (fun b => !b)).map bitValue := by
        simp only [List.map_ofFn,Function.comp_def]
      _ = _ := by rw [digits]

/-- Translate one shared Boolean word circuit using a monotone inverter
valid on the promised inputs. The cost is linear in the gate list and
in the number of designated bit outputs. -/
theorem exists_min_plus_of_word_on_promise {n b g : ℕ}
    (F : (Fin n → Bool) → BitVec b) (compiled : Cw (Fin n) b g F)
    (I : BooleanCircuit) (mono : Monotone2 I) (taps : Fin n → ℕ)
    (promise : (Fin n → Bool) → Prop)
    (invert : ∀ X, promise X → ∀ j, (I.wires (input X)).getD (taps j) false = !X j) :
    ∃ (s : ℕ) (C : Circuit (Fin n) s),
      s ≤ n+3+2*I.size+4*g+2*b ∧ C.BoundedConstants 1 ∧
      ∀ X, promise X → C.eval (fun i => bitValue (X i)) C.output = ((F X).toNat:ℝ) := by
  let d := n+2
  let P := inputWires n
  obtain ⟨s0,Q,qsize,qUnit,qConsts,qRun⟩ :=
    exists_min_plus_literal_wires P I mono (inputWires_bounded n)
  let railAddresses : List ℕ := List.ofFn (fun i : Fin d => i.val) ++
    List.ofFn (negativeAddresses taps)
  let R := reread Q railAddresses
  have pzero (w : Fin n → ℝ) : P.circuit.eval w P.zero = 0 := by
    simpa [P,inputWires] using inputWires_eval_const n w 0
  have pone (w : Fin n → ℝ) : P.circuit.eval w P.one = 1 := by
    simpa [P,inputWires] using inputWires_eval_const n w 1
  have qconst (w : Fin n → ℝ) : Q.circuit.eval w Q.zero = 0 ∧ Q.circuit.eval w Q.one = 1 :=
    ⟨(qConsts w).1.trans (pzero w),(qConsts w).2.trans (pone w)⟩
  have rails (X : Fin n → Bool) (ok : promise X) :
      R.values (fun i => bitValue (X i)) = ((input X) ++ (input X).map (fun b => !b)).map bitValue := by
    let w (i : Fin n) := bitValue (X i)
    change (reread Q railAddresses).values w = _
    rw [reread_values Q _ w (qconst w).1, qRun w (input X) (pzero w) (pone w) (inputWires_values X)]
    exact inverter_reread I taps X (invert X ok)
  have header : Good d [] := by simp [Good]
  obtain ⟨gates,outs,shape,gateCount,inRange,evalWord⟩ := compiled d [] header (by dsimp [d]; omega)
    (fun i => i.val) (fun i => by have := i.isLt; dsimp [d]; simp; omega)
  let D : BooleanCircuit := ⟨gates,0⟩
  have fan : FanInTwo D := by simpa [D,FanInTwo] using shape.1
  obtain ⟨s1,S,ssize,sUnit,sConsts,sRun⟩ := exists_min_plus_literal_wires R
    (dualCircuit d D) (dualCircuit_mono d D fan) qUnit
  let digit (i : Fin b) := S.wires.getD (DualB.pw d (outs i)) S.zero
  obtain ⟨s,C,_,size,cUnit,_,finish⟩ :=
    exists_min_plus_binary_value S.circuit (List.ofFn digit) sUnit
  refine ⟨s,C,?_,cUnit,?_⟩
  · simp only [List.length_ofFn] at size
    have count : (dualCircuit d D).size = 2*gates.length := by
      simp only [dualCircuit, PEqualNP.CircuitLowerBounds.Circuit.size, DualB.dual_len, D]
    rw [count] at ssize
    change s0 = n+2+2*I.size at qsize
    omega
  · intro X ok
    let w (i : Fin n) := bitValue (X i)
    let xs := input X
    let pairs := xs ++ xs.map (fun bit => !bit)
    change C.eval w C.output = _
    have consts0 : R.circuit.eval w R.zero = 0 := (qconst w).1
    have consts1 : R.circuit.eval w R.one = 1 := (qconst w).2
    have value := sRun w pairs consts0 consts1 (rails X ok)
    have relation : DualB.Rel d (D.wires xs) ((dualCircuit d D).wires pairs) := by
      apply DualB.dual_sim d D.gates d xs pairs (input_len X) le_rfl
      · simp only [pairs,List.length_append,List.length_map,show xs.length = d from input_len X,
          Nat.sub_self,Nat.mul_zero,Nat.add_zero]
        omega
      · simpa only [xs,input_len] using dual_input_rel xs
      · intro h mem
        simpa using (fan h mem).1
    have read (i : Fin b) : S.circuit.eval w (digit i) = bitValue ((F X).getLsbD i.val) := by
      have whereOut : outs i < (D.wires xs).length := by
        change outs i < (DualB.wf D.gates xs).length
        rw [DualB.wf_len, show xs.length = n+2 from input_len X]
        simpa [d,D] using inRange i
      have wiresX : (fun j : Fin n => val [] xs j.val) = X := funext (getD_input X)
      change S.circuit.eval w (S.wires.getD (DualB.pw d (outs i)) S.zero) = _
      rw [S.eval_read w ((sConsts w).1.trans consts0),value,read_map_bit,(relation _ whereOut).1]
      have result := evalWord xs (input_len X) i
      rw [wiresX] at result
      exact congrArg bitValue result
    rw [finish,List.map_ofFn]
    have bits : (fun i : Fin b => S.circuit.eval w (digit i)) =
        (fun i : Fin b => bitValue ((F X).getLsbD i.val)) := funext read
    exact (congrArg (littleEndian ∘ List.ofFn) bits).trans (littleEndian_bitVec (F X))

end PEqualNP.ResolutionCover.MinPlus
