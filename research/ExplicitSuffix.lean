import DualRailSemantics

namespace PEqualNP.ResolutionCover.ExplicitReal.DualRail

open MonotoneReal (bitValue)
open scoped BigOperators

variable {V : Type} {s l : ℕ}

abbrev prefixLoc (m : ℕ) (g : Fin s) : Fin (s+1+m) :=
  (g.castAdd 1).castAdd m

private abbrev zeroLoc (s m : ℕ) : Fin (s+1+m) :=
  (Fin.natAdd s (0 : Fin 1)).castAdd m

private abbrev codeLoc (s : ℕ) {m : ℕ} (i : Fin m) : Fin (s+1+m) :=
  Fin.natAdd (s+1) i

/-- A symbolic address is resolved using only the prefix and the first `i` suffix gates. -/
private def resolve (taps : Fin l → Fin s) (i k : ℕ) : Fin (s+1+i) :=
  if input : k < l then prefixLoc i (taps ⟨k,input⟩)
  else if earlier : k-l < i then codeLoc s ⟨k-l,earlier⟩
  else zeroLoc s i

abbrev graftTap (taps : Fin l → Fin s) (code : List Instr) (k : ℕ) : Fin (s+1+code.length) :=
  resolve taps code.length k

private def emitGate {j : ℕ} (instr : Instr) (addr : ℕ → Fin j) : Gate V j :=
  match instr with
  | .constant b => .affine (if b then 1 else 0) []
  | .copy i => .affine 0 [(addr i, unitWeight)]
  | .minimum i k => .minimum (addr i) (addr k)
  | .maximum i k => .maximum (addr i) (addr k)

private theorem emitGate_isNot {j : ℕ} (instr : Instr) (addr : ℕ → Fin j) :
    (emitGate (V := V) instr addr).isNot = false := by
  cases instr <;> rfl

/-- Add one shared zero followed by one sparse gate per instruction. -/
def graft (P : Circuit V s) (taps : Fin l → Fin s) (code : List Instr) (out : ℕ) :
    Circuit V (s+1+code.length) where
  gates := Fin.addCases (motive := fun g => Gate V g.val)
    (Fin.addCases (motive := fun g : Fin (s+1) => Gate V g.val) P.gates (fun _ => .affine 0 []))
    (fun i => emitGate (code.get i) (resolve taps i.val))
  output := graftTap taps code out

private theorem graft_gate_prefix (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) (g : Fin s) :
    (graft P taps code out).gates (prefixLoc code.length g) = P.gates g := by
  simp only [graft, prefixLoc, Fin.addCases_left]

private theorem graft_gate_zero (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) :
    (graft P taps code out).gates (zeroLoc s code.length) = .affine 0 [] := by
  simp only [graft, zeroLoc, Fin.addCases_left, Fin.addCases_right]

private theorem graft_gate_code (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) (i : Fin code.length) :
    (graft P taps code out).gates (codeLoc s i) = emitGate (code.get i) (resolve taps i.val) := by
  simp only [graft, codeLoc, Fin.addCases_right]

theorem eval_graft_prefix (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (g : Fin s) :
    eval (graft P taps code out) w (prefixLoc code.length g) = eval P w g := by
  have atChild (a : Fin g.val) :
      eval (graft P taps code out) w (child (prefixLoc code.length g) a) = eval P w (child g a) := by
    change eval (graft P taps code out) w (prefixLoc code.length (child g a)) = _
    exact eval_graft_prefix P taps code out w (child g a)
  conv_lhs => rw [eval, graft_gate_prefix]
  conv_rhs => rw [eval]
  cases P.gates g
  all_goals simp only [atChild]
  rfl
termination_by g.val
decreasing_by exact child_lt _ _

private theorem eval_graft_zero (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) :
    eval (graft P taps code out) w (zeroLoc s code.length) = 0 := by
  rw [eval, graft_gate_zero]
  simp

noncomputable def initialValues (P : Circuit V s) (taps : Fin l → Fin s) (w : V → ℝ) : List ℝ :=
  List.ofFn (fun i => eval P w (taps i))

private noncomputable def valuesAt (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (i : ℕ) (hi : i ≤ code.length) : List ℝ :=
  initialValues P taps w ++ List.ofFn (fun j : Fin i =>
    eval (graft P taps code out) w (codeLoc s (Fin.castLE hi j)))

private theorem read_ofFn {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem (List.ofFn f) 0 (by simp)]
  simp

private theorem eval_graft_resolve (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (i : ℕ) (hi : i ≤ code.length) (k : ℕ) :
    eval (graft P taps code out) w (Fin.castLE (Nat.add_le_add_left hi (s+1)) (resolve taps i k)) =
      (valuesAt P taps code out w i hi).getD k 0 := by
  have initialLen : (initialValues P taps w).length = l := by simp [initialValues]
  by_cases input : k < l
  · rw [resolve, dite_eq_left input]
    change eval (graft P taps code out) w (prefixLoc code.length (taps ⟨k,input⟩)) = _
    rw [eval_graft_prefix, valuesAt, List.getD_append (initialValues P taps w) _ 0 k (by omega)]
    exact (read_ofFn (fun a => eval P w (taps a)) ⟨k,input⟩).symm
  · by_cases earlier : k-l < i
    · let j : Fin i := ⟨k-l,earlier⟩
      rw [resolve, dite_eq_right input, dite_eq_left earlier]
      change eval (graft P taps code out) w (codeLoc s (Fin.castLE hi j)) = _
      rw [valuesAt, List.getD_append_right (initialValues P taps w) _ 0 k (by omega), initialLen]
      exact (read_ofFn (fun a => eval (graft P taps code out) w (codeLoc s (Fin.castLE hi a))) j).symm
    · rw [resolve, dite_eq_right input, dite_eq_right earlier]
      change eval (graft P taps code out) w (zeroLoc s code.length) = _
      rw [eval_graft_zero]
      symm
      apply List.getD_eq_default
      simp only [valuesAt, List.length_append, List.length_ofFn, initialLen]
      omega

private theorem eval_graft_code (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (i : Fin code.length) :
    eval (graft P taps code out) w (codeLoc s i) =
      (code.get i).eval (valuesAt P taps code out w i.val i.isLt.le) := by
  have read (k : ℕ) : eval (graft P taps code out) w (child (codeLoc s i) (resolve taps i.val k)) =
      (valuesAt P taps code out w i.val i.isLt.le).getD k 0 :=
    eval_graft_resolve P taps code out w i.val i.isLt.le k
  rw [eval, graft_gate_code]
  cases code.get i with
  | constant b => cases b <;> simp [emitGate, Instr.eval, bitValue]
  | copy k => simp [emitGate, Instr.eval, read, unitWeight]
  | minimum a b => simp only [emitGate, Instr.eval, read]
  | maximum a b => simp only [emitGate, Instr.eval, read]

private theorem run_take_eq_valuesAt (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (i : ℕ) (hi : i ≤ code.length) :
    run (code.take i) (initialValues P taps w) = valuesAt P taps code out w i hi := by
  induction i with
  | zero => simp [run, valuesAt]
  | succ i ih =>
    have before : i < code.length := by omega
    let j : Fin code.length := ⟨i,before⟩
    rw [List.take_succ_eq_append_getElem before]
    change run (code.take i ++ [code.get j]) (initialValues P taps w) = _
    have stepRun : run (code.take i ++ [code.get j]) (initialValues P taps w) =
        run (code.take i) (initialValues P taps w) ++
          [(code.get j).eval (run (code.take i) (initialValues P taps w))] := by
      simp [run]
    rw [stepRun, ih before.le, ← eval_graft_code P taps code out w j]
    unfold valuesAt
    rw [List.ofFn_succ_last, List.append_assoc]
    rfl

theorem eval_graft_tap (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (k : ℕ) :
    eval (graft P taps code out) w (graftTap taps code k) =
      (run code (initialValues P taps w)).getD k 0 := by
  have step := eval_graft_resolve P taps code out w code.length le_rfl k
  rw [← run_take_eq_valuesAt P taps code out w code.length le_rfl, List.take_length] at step
  exact step

theorem eval_graft_output (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) :
    eval (graft P taps code out) w (graft P taps code out).output =
      (run code (initialValues P taps w)).getD out 0 :=
  eval_graft_tap P taps code out w out

def prefixEmb (s m : ℕ) : Fin s ↪ Fin (s+1+m) :=
  ⟨prefixLoc m, fun _ _ same => Fin.ext (congrArg (fun i : Fin (s+1+m) => i.val) same)⟩

theorem notGates_graft (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) :
    (graft P taps code out).notGates = P.notGates.map (prefixEmb s code.length) := by
  have outside (g : Fin (s+1+code.length)) (later : s ≤ g.val) :
      g ∉ P.notGates.map (prefixEmb s code.length) := by
    intro member
    obtain ⟨old, _, same⟩ := Finset.mem_map.mp member
    have sameNat : old.val = g.val := congrArg Fin.val same
    exact (not_lt_of_ge later) (sameNat ▸ old.isLt)
  ext g
  refine Fin.addCases (motive := fun h =>
    h ∈ (graft P taps code out).notGates ↔ h ∈ P.notGates.map (prefixEmb s code.length)) ?_ ?_ g
  · refine Fin.addCases (motive := fun h : Fin (s+1) =>
      h.castAdd code.length ∈ (graft P taps code out).notGates ↔
        h.castAdd code.length ∈ P.notGates.map (prefixEmb s code.length)) ?_ ?_
    · intro old
      change prefixLoc code.length old ∈ (graft P taps code out).notGates ↔
        prefixEmb s code.length old ∈ P.notGates.map (prefixEmb s code.length)
      simp only [Finset.mem_map', Circuit.mem_notGates, graft_gate_prefix]
    · intro zero
      have same : zero = 0 := Subsingleton.elim _ _
      subst zero
      change zeroLoc s code.length ∈ (graft P taps code out).notGates ↔
        zeroLoc s code.length ∈ P.notGates.map (prefixEmb s code.length)
      exact iff_of_false (by simp [graft_gate_zero, Gate.isNot]) (outside _ (by exact le_rfl))
  · intro i
    change codeLoc s i ∈ (graft P taps code out).notGates ↔
      codeLoc s i ∈ P.notGates.map (prefixEmb s code.length)
    exact iff_of_false (by simp [graft_gate_code, emitGate_isNot]) (outside _ (by
      change s ≤ s+1+i.val
      omega))

theorem card_notGates_graft (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) : (graft P taps code out).notGates.card = P.notGates.card := by
  rw [notGates_graft, Finset.card_map]

theorem readCount_graft_le (P : Circuit V s) (taps : Fin l → Fin s)
    (code : List Instr) (out : ℕ) : (graft P taps code out).readCount ≤ P.readCount+2*code.length := by
  unfold Circuit.readCount
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have old : (∑ g : Fin s, ((graft P taps code out).gates (prefixLoc code.length g)).readCount) =
      ∑ g : Fin s, (P.gates g).readCount := by
    simp only [graft_gate_prefix]
  have zero : (∑ j : Fin 1,
      ((graft P taps code out).gates ((Fin.natAdd s j).castAdd code.length)).readCount) = 0 := by
    rw [Fin.sum_univ_one]
    change ((graft P taps code out).gates (zeroLoc s code.length)).readCount = 0
    simp [graft_gate_zero, Gate.readCount]
  have codeBound : (∑ i : Fin code.length,
      ((graft P taps code out).gates (codeLoc s i)).readCount) ≤ 2*code.length := by
    calc
      _ ≤ ∑ _ : Fin code.length, (2 : ℕ) := Finset.sum_le_sum fun i _ => by
        rw [graft_gate_code]
        cases code.get i <;> simp [emitGate, Gate.readCount]
      _ = _ := by simp [Nat.mul_comm]
  rw [old, zero, add_zero]
  exact Nat.add_le_add_left codeBound _

end PEqualNP.ResolutionCover.ExplicitReal.DualRail
