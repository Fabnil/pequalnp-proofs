import IntervalSeparator

namespace PEqualNP.ResolutionCover.SliceComparator.IntervalSeparator

open PEqualNP.CircuitLowerBounds (Gate GateOp)
open PEqualNP.Outside.L_lib_823 (Cb Cmp Good run val fa_gate)

private def gateValue {n : ℕ} (g : Gate) (z : Word (Fin n)) : Bool :=
  g.op.eval (g.inputs.map fun i => (List.ofFn z).getD i false)

private theorem cb_gateValue {n : ℕ} (g : Gate)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (arity : g.inputs.length ≤ 2) (live : ∀ i ∈ g.inputs, i < n) :
    Cb (Fin n) 1 (gateValue g) := by
  let ports : List (Fin n) := g.inputs.attach.map fun i => ⟨i.val, live i.val i.property⟩
  have fits := fa_gate g.op legal ports (by simpa [ports] using arity)
  apply Cb.congr fits
  intro z
  unfold gateValue
  congr 1
  simp only [ports, List.map_map, Function.comp_def]
  calc
    _ = g.inputs.attach.map (fun j => (List.ofFn z).getD j.val false) := by
      apply List.map_congr_left
      intro i _
      simp [List.getD_eq_getElem?_getD, live i.val i.property]
    _ = _ := List.attach_map_val (f := fun i => (List.ofFn z).getD i false)

private def flipped : GateOp → Bool
  | .not => true
  | _ => false

private def localValue (g : Gate) (t : Bool) {n : ℕ} (p : Ports (Fin n)) : Bool :=
  gateValue g (if xor t (flipped g.op) then high p else low p)

private def appendValue {n : ℕ} (g : Gate) (z : Word (Fin n)) : Word (Fin (n+1)) :=
  Fin.lastCases (gateValue g z) z

private def appendPorts {n : ℕ} (g : Gate) (p : Ports (Fin n)) : Ports (Fin (n+1)) :=
  join (Fin.lastCases (localValue g false p) (low p)) (Fin.lastCases (localValue g true p) (high p))

private theorem cmp_appendPorts {n : ℕ} (g : Gate)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (arity : g.inputs.length ≤ 2) (live : ∀ i ∈ g.inputs, i < n) :
    Cmp (Fin n ⊕ Fin n) (Fin (n+1) ⊕ Fin (n+1)) 2 (appendPorts g) := by
  have cb_test (t : Bool) : Cb (Fin n ⊕ Fin n) 1 (localValue g t) := by
    by_cases up : xor t (flipped g.op) = true
    · exact Cb.congr (Cmp.sel (Sum.inr : Fin n → Fin n ⊕ Fin n) (cb_gateValue g legal arity live))
        (fun p => by
          simp [localValue, up]
          rfl)
    · exact Cb.congr (Cmp.sel (Sum.inl : Fin n → Fin n ⊕ Fin n) (cb_gateValue g legal arity live))
        (fun p => by
          simp [localValue, up]
          rfl)
  have pair : Cmp (Fin n ⊕ Fin n) Bool 2 (fun p b => localValue g b p) := by
    simpa using Cmp.ofBits cb_test
  let ports : Fin (n+1) ⊕ Fin (n+1) → (Fin n ⊕ Fin n) ⊕ Bool :=
    Sum.elim (Fin.lastCases (.inr false) (fun i => .inl (.inl i)))
      (Fin.lastCases (.inr true) (fun i => .inl (.inr i)))
  have built := Cmp.comp (Cmp.keep pair) (Cmp.wire ports)
  apply Cmp.congr built
  intro p step
  cases step with
  | inl i =>
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ports, appendPorts, join, low]
  | inr i =>
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ports, appendPorts, join, high]

private theorem getD_order {n : ℕ} {x y : Word (Fin n)} (h : x ≤ y) (j : ℕ) :
    (List.ofFn x).getD j false ≤ (List.ofFn y).getD j false := by
  by_cases live : j < n
  · simpa [List.getD_eq_getElem?_getD, live] using h (⟨j,live⟩ : Fin n)
  · simp [List.getD_eq_getElem?_getD, live]

private theorem all_map_order (l : List ℕ) {x y : ℕ → Bool} (h : x ≤ y) :
    (l.map x).all id ≤ (l.map y).all id := by
  apply Bool.le_iff_imp.mpr
  intro left
  simp only [List.all_eq_true, List.mem_map, id_eq] at left ⊢
  rintro _ ⟨i,mem,rfl⟩
  exact Bool.le_iff_imp.mp (h i) (left _ ⟨i,mem,rfl⟩)

private theorem any_map_order (l : List ℕ) {x y : ℕ → Bool} (h : x ≤ y) :
    (l.map x).any id ≤ (l.map y).any id := by
  apply Bool.le_iff_imp.mpr
  intro left
  simp only [List.any_eq_true, List.mem_map, id_eq] at left ⊢
  obtain ⟨_,⟨i,mem,rfl⟩,yes⟩ := left
  exact ⟨_,⟨i,mem,rfl⟩,Bool.le_iff_imp.mp (h i) yes⟩

private theorem head_map_order (l : List ℕ) {x y : ℕ → Bool} (h : x ≤ y) :
    (l.map x).headD false ≤ (l.map y).headD false := by
  cases l with
  | nil => rfl
  | cons i rest => exact h i

private theorem gate_encloses {n : ℕ} (g : Gate)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    {p : Ports (Fin n)} {z : Word (Fin n)} (lower : low p ≤ z) (upper : z ≤ high p) :
    localValue g false p ≤ gateValue g z ∧ gateValue g z ≤ localValue g true p := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at legal
  rcases legal with hAnd | hOr | hNot
  · have ordered := And.intro (all_map_order g.inputs (getD_order lower))
      (all_map_order g.inputs (getD_order upper))
    simpa [localValue, gateValue, hAnd, flipped, GateOp.eval] using ordered
  · have ordered := And.intro (any_map_order g.inputs (getD_order lower))
      (any_map_order g.inputs (getD_order upper))
    simpa [localValue, gateValue, hOr, flipped, GateOp.eval] using ordered
  · have antitoneNot {a b : Bool} (h : a ≤ b) : (!b) ≤ (!a) := by
      cases a <;> cases b <;> simp_all
    have hleft := head_map_order g.inputs (getD_order upper)
    have hright := head_map_order g.inputs (getD_order lower)
    simpa [localValue, gateValue, hNot, flipped, GateOp.eval] using
      (And.intro (antitoneNot hleft) (antitoneNot hright))

private theorem appendPorts_encloses {n : ℕ} (g : Gate)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    {p : Ports (Fin n)} {z : Word (Fin n)} (lower : low p ≤ z) (upper : z ≤ high p) :
    low (appendPorts g p) ≤ appendValue g z ∧ appendValue g z ≤ high (appendPorts g p) := by
  have gate := gate_encloses g legal lower upper
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [low, appendPorts, appendValue, join] using gate.1
    · simpa [low, appendPorts, appendValue, join] using lower j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [high, appendPorts, appendValue, join] using gate.2
    · simpa [high, appendPorts, appendValue, join] using upper j

private theorem appendPorts_reverse_encloses {n : ℕ} (g : Gate)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    {p : Ports (Fin n)} {z : Word (Fin n)} (lower : high p ≤ z) (upper : z ≤ low p) :
    high (appendPorts g p) ≤ appendValue g z ∧ appendValue g z ≤ low (appendPorts g p) := by
  let rev := join (high p) (low p)
  have flipLocal (t : Bool) : localValue g t rev = localValue g (!t) p := by
    cases t <;> cases f : flipped g.op <;> simp [localValue, f] <;> rfl
  have gate := gate_encloses g legal (p := rev) lower upper
  rw [flipLocal, flipLocal] at gate
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [high, appendPorts, appendValue, join] using gate.1
    · simpa [high, appendPorts, appendValue, join] using lower j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [low, appendPorts, appendValue, join] using gate.2
    · simpa [low, appendPorts, appendValue, join] using upper j

private theorem cb_upperTape (n : ℕ) (gs : List Gate) (legal : Good n gs)
    (out : ℕ) (outLive : out < n+gs.length) :
    ∃ U : Ports (Fin n) → Bool, Cb (Fin n ⊕ Fin n) (2*gs.length) U ∧
      (∀ p z, low p ≤ z → z ≤ high p → val gs (List.ofFn z) out ≤ U p) ∧
      (∀ p z, high p ≤ z → z ≤ low p → U p ≤ val gs (List.ofFn z) out) := by
  induction gs generalizing n with
  | nil =>
    have live : out < n := by simpa using outLive
    let i : Fin n := ⟨out,live⟩
    refine ⟨fun p => high p i, by simpa [high] using (Cb.var (.inr i : Fin n ⊕ Fin n)), ?_, ?_⟩
    · intro p z _ upper
      simpa [val, run, i, List.getD_eq_getElem?_getD, live] using upper i
    · intro p z lower _
      simpa [val, run, i, List.getD_eq_getElem?_getD, live] using lower i
  | cons g rest ih =>
    have shape := legal.1 g List.mem_cons_self
    have reads (i : ℕ) (mem : i ∈ g.inputs) : i < n := by
      simpa using legal.2 0 (by simp) i (by simpa using mem)
    have legalTail : Good (n+1) rest := by
      constructor
      · intro h mem
        exact legal.1 h (List.mem_cons_of_mem _ mem)
      · intro j bound i port
        have back := legal.2 (j+1) (by simp; omega) i (by simpa using port)
        omega
    obtain ⟨U,cbU,greater,smaller⟩ := ih (n+1) legalTail (by simp at outLive ⊢; omega)
    let H (p : Ports (Fin n)) := U (appendPorts g p)
    have compile := Cb.comp (cmp_appendPorts g shape.1 shape.2 reads) cbU
    have expand (z : Word (Fin n)) :
        val (g::rest) (List.ofFn z) out = val rest (List.ofFn (appendValue g z)) out := by
      have words : List.ofFn (appendValue g z) = List.ofFn z ++ [gateValue g z] := by
        rw [List.ofFn_succ_last]
        congr 1
        · apply congrArg List.ofFn
          funext j
          simp [appendValue]
        · simp [appendValue]
      rw [words]
      rfl
    refine ⟨H, compile.mono (by simp; omega), ?_, ?_⟩
    · intro p z lower upper
      rw [expand]
      exact greater _ _ (appendPorts_encloses g shape.1 lower upper).1
        (appendPorts_encloses g shape.1 lower upper).2
    · intro p z lower upper
      rw [expand]
      exact smaller _ _ (appendPorts_reverse_encloses g shape.1 lower upper).1
        (appendPorts_reverse_encloses g shape.1 lower upper).2

/-- Evaluate the source tape on upper and lower ports in tandem. AND and OR
use their respective rails. NOT reads the opposite rail. -/
theorem cb_interval_upper {n s : ℕ} (positive : 0 < n) {D : Word (Fin n) → Bool}
    (compiled : Cb (Fin n) s D) :
    ∃ U : Ports (Fin n) → Bool, Cb (Fin n ⊕ Fin n) (2*s) U ∧
      (∀ p z, low p ≤ z → z ≤ high p → D z ≤ U p) ∧
      (∀ p z, high p ≤ z → z ≤ low p → U p ≤ D z) := by
  obtain ⟨gs,out,legal,size,alive,evaluate⟩ := compiled n [] (by simp [Good])
    (by simp [positive]) Fin.val (fun i => by simp)
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at legal alive evaluate
  obtain ⟨U,circuit,greater,smaller⟩ := cb_upperTape n gs legal (out ()) (alive ())
  have value (z : Word (Fin n)) : val gs (List.ofFn z) (out ()) = D z := by
    have eq : (fun j : Fin n => val [] (List.ofFn z) j.val) = z := by
      funext j
      simp [val, run, List.getD_eq_getElem?_getD, j.isLt]
    simpa only [eq] using evaluate (List.ofFn z) (by simp) ()
  exact ⟨U, circuit.mono (by omega), fun p z lo hi => (value z) ▸ greater p z lo hi,
    fun p z lo hi => (value z) ▸ smaller p z lo hi⟩

theorem lift_compiled_separator {n s : ℕ} (positive : 0 < n)
    {P Q : Word (Fin n) → Prop} {D : Word (Fin n) → Bool}
    (valid : Separates P Q D) (compiled : Cb (Fin n) s D) :
    ∃ U, Separates (Positive P) (Negative Q) U ∧ Cb (Fin n ⊕ Fin n) (2*s) U := by
  obtain ⟨U,cap,upper,lower⟩ := cb_interval_upper positive compiled
  refine ⟨U,⟨?_,?_⟩,cap⟩
  · rintro p ⟨z,l,h,pos⟩
    exact Bool.le_iff_imp.mp (upper p z l h) (valid.1 z pos)
  · rintro p ⟨z,l,h,neg⟩
    have ordered := lower p z l h
    rw [valid.2 z neg] at ordered
    exact Bool.eq_false_iff.mpr (fun yes => Bool.noConfusion (Bool.le_iff_imp.mp ordered yes))

/-- At zero arity the constant separator also fits every positive budget. -/
theorem lift_compiled_separator_budget {n s : ℕ} (budget : 1 ≤ s)
    {P Q : Word (Fin n) → Prop} {D : Word (Fin n) → Bool}
    (valid : Separates P Q D) (compiled : Cb (Fin n) s D) :
    ∃ U, Separates (Positive P) (Negative Q) U ∧ Cb (Fin n ⊕ Fin n) (2*s) U := by
  by_cases positive : 0 < n
  · exact lift_compiled_separator positive valid compiled
  · have zero : n = 0 := by omega
    subst n
    let empty : Word (Fin 0) := Fin.elim0
    have same (z : Word (Fin 0)) : z = empty := funext (fun i => Fin.elim0 i)
    refine ⟨fun _ => D empty, ?_, (Cb.const (D empty)).mono (by omega)⟩
    constructor
    · rintro p ⟨z, _, _, hz⟩
      simpa only [same z] using valid.1 z hz
    · rintro p ⟨z, _, _, hz⟩
      simpa only [same z] using valid.2 z hz

end PEqualNP.ResolutionCover.SliceComparator.IntervalSeparator
