import PEqualNP.Defs
import Mathlib.Data.List.OfFn

namespace PEqualNP.Outside.L_meta_3253
namespace Refute2003

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm
open PEqualNP.MetaComplexity.NestedCover

inductive AOOp where
  | and
  | or

def AOOp.compile : AOOp → GateOp
  | .and => .and
  | .or => .or

def AOOp.eval : AOOp → Bool → Bool → Bool
  | .and => (· && ·)
  | .or => (· || ·)

theorem AOOp.eval_compile (op : AOOp) (a b : Bool) :
    op.compile.eval [a, b] = op.eval a b := by
  cases op <;> cases a <;> cases b <;> rfl

def mkGate (op : AOOp) (a b : Fin m) : Gate :=
  ⟨op.compile, [a.val, b.val]⟩

inductive Program (n : Nat) : Nat → Type
  | nil : Program n 0
  | push : Program n s → AOOp → Fin (n+s) → Fin (n+s) → Program n (s+1)

def Program.gates : Program n s → List Gate
  | .nil => []
  | .push P op a b => P.gates ++ [mkGate op a b]

@[simp] theorem Program.gates_length (P : Program n s) : P.gates.length = s := by
  induction P <;> simp_all [gates]

def Program.toCircuit (P : Program n s) (o : Fin (n+s)) : Circuit :=
  ⟨P.gates, o.val⟩

@[simp] theorem Program.size_toCircuit (P : Program n s) (o : Fin (n+s)) :
    (P.toCircuit o).size = s := P.gates_length

theorem Program.valid_output (P : Program n s) (o : Fin (n+s)) :
    (P.toCircuit o).output < n+(P.toCircuit o).size := by
  simpa [toCircuit, Circuit.size] using o.isLt

theorem Program.gate_ops (P : Program n s) :
    ∀ g ∈ P.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 := by
  induction P with
  | nil => simp [gates]
  | @push s P op a b ih =>
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact ih g h
    · have he : g = mkGate op a b := by simpa using h
      subst g
      cases op <;> simp [mkGate, AOOp.compile]

theorem Program.gate_back (P : Program n s) :
    ∀ j < s, ∀ i ∈ (P.gates.getD j ⟨.or, []⟩).inputs, i < n+j := by
  induction P with
  | nil => simp
  | @push s P op a b ih =>
    intro j hj i hi
    by_cases h : j < s
    · rw [gates, List.getD_append _ _ _ _ (by simpa using h)] at hi
      exact ih j h i hi
    · have hej : j = s := by omega
      subst j
      rw [gates, List.getD_append_right _ _ _ _ (by simp), gates_length,
        Nat.sub_self] at hi
      have hh : i = a.val ∨ i = b.val := by simpa [mkGate] using hi
      rcases hh with rfl | rfl
      · exact a.isLt
      · exact b.isLt

theorem Program.toCircuit_IsAO2 (P : Program n s) (o : Fin (n+s)) :
    IsAO2 n (P.toCircuit o) := by
  refine ⟨fun g hg => (P.gate_ops g hg).1, ?_, fun g hg => (P.gate_ops g hg).2⟩
  intro j hj i hi
  exact P.gate_back j (by simpa [toCircuit] using hj) i hi

def Program.wires (P : Program n s) (x : Fin n → Bool) : List Bool :=
  match P with
  | .nil => List.ofFn x
  | .push Q op a b =>
    let r := Q.wires x
    r ++ [op.eval (r.getD a.val false) (r.getD b.val false)]

@[simp] theorem Program.wires_length (P : Program n s) (x : Fin n → Bool) :
    (P.wires x).length = n+s := by
  induction P <;> simp_all [wires, Nat.add_assoc]

def Program.read (P : Program n s) (x : Fin n → Bool) (a : Fin (n+s)) : Bool :=
  (P.wires x).getD a.val false

theorem Program.read_input (P : Program n s) (x : Fin n → Bool) (a : Fin n) :
    P.read x (Fin.castLE (Nat.le_add_right n s) a) = x a := by
  induction P with
  | nil => simp [read, wires, List.getD_eq_getElem?_getD]
  | @push s P op l r ih =>
    unfold read at *
    simp only [wires, Fin.val_castLE]
    rw [List.getD_append _ _ _ _ (by rw [wires_length]; omega)]
    exact ih

theorem Program.read_old (P : Program n s) (x : Fin n → Bool) (op : AOOp)
    (l r a : Fin (n+s)) :
    (P.push op l r).read x (Fin.castSucc a) = P.read x a := by
  simp only [read, wires, Fin.val_castSucc]
  rw [List.getD_append _ _ _ _ (by simpa using a.isLt)]

theorem Program.read_new (P : Program n s) (x : Fin n → Bool) (op : AOOp)
    (l r : Fin (n+s)) :
    (P.push op l r).read x (Fin.last (n+s)) = op.eval (P.read x l) (P.read x r) := by
  simp only [read, wires, Fin.val_last]
  rw [List.getD_append_right _ _ _ _ (by simp), wires_length, Nat.sub_self]
  rfl

theorem Program.toCircuit_wires (P : Program n s) (x : Fin n → Bool)
    (o : Fin (n+s)) : (P.toCircuit o).wires (List.ofFn x) = P.wires x := by
  induction P with
  | nil => rfl
  | @push s P op l r ih =>
    have h : (P.toCircuit l).wires (List.ofFn x) = P.wires x := ih l
    change P.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (List.ofFn x) = P.wires x at h
    simp only [toCircuit, Circuit.wires, gates, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h]
    simp only [mkGate, List.map_cons, List.map_nil, AOOp.eval_compile, wires]

theorem Program.toCircuit_eval (P : Program n s) (x : Fin n → Bool)
    (o : Fin (n+s)) : (P.toCircuit o).eval (List.ofFn x) = P.read x o := by
  simp only [Circuit.eval, toCircuit_wires]
  rfl

def Program.replay7 {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool)))
    (i : ℕ) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  if input : i < n+n then
    {z | P.read (Fin.append z.1 z.2) ⟨i, input.trans_le (Nat.le_add_right _ _)⟩ = true}
  else if grafted : i < n+n+7 then
    V ⟨i-(n+n), by omega⟩
  else if original : i-7 < n+n+s then
    {z | P.read (Fin.append z.1 z.2) ⟨i-7, original⟩ = true}
  else ∅

theorem Program.replay7_point {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool))) (p : Fin n) :
    P.replay7 V p.val = {z | z.1 p = true} := by
  have before : p.val < n+n := p.isLt.trans_le (Nat.le_add_right n n)
  rw [Program.replay7, dite_eq_left before]
  have index : (⟨p.val, before.trans_le (Nat.le_add_right _ s)⟩ : Fin (n+n+s)) =
      Fin.castLE (Nat.le_add_right _ s) (Fin.castAdd n p) := Fin.ext rfl
  simp only [index, Program.read_input, Fin.append_left]

theorem Program.replay7_line {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool))) (l : Fin n) :
    P.replay7 V (n+l.val) = {z | z.2 l = true} := by
  have before : n+l.val < n+n := Nat.add_lt_add_left l.isLt n
  rw [Program.replay7, dite_eq_left before]
  have index : (⟨n+l.val, before.trans_le (Nat.le_add_right _ s)⟩ : Fin (n+n+s)) =
      Fin.castLE (Nat.le_add_right _ s) (Fin.natAdd n l) := Fin.ext rfl
  simp only [index, Program.read_input, Fin.append_right]

theorem Program.replay7_prefix {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool))) (j : Fin 7) :
    P.replay7 V (n+n+j.val) = V j := by
  have hpast : ¬ n+n+j.val < n+n := by omega
  have hprefix : n+n+j.val < n+n+7 := by omega
  rw [Program.replay7, dite_eq_right hpast, dite_eq_left hprefix]
  apply congrArg V
  apply Fin.ext
  change n+n+j.val-(n+n) = j.val
  omega

theorem Program.replay7_old {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool))) (i : Fin (n+n+s)) :
    P.replay7 V (if i.val < n+n then i.val else i.val+7) =
      {z | P.read (Fin.append z.1 z.2) i = true} := by
  by_cases input : i.val < n+n
  · rw [ite_eq_left input, Program.replay7, dite_eq_left input]
  · rw [ite_eq_right input]
    have hpast : ¬ i.val+7 < n+n := by omega
    have hprefix : ¬ i.val+7 < n+n+7 := by omega
    have hsub : i.val+7-7 = i.val := Nat.add_sub_cancel _ _
    have hwire : i.val+7-7 < n+n+s := by rw [hsub]; exact i.isLt
    rw [Program.replay7, dite_eq_right hpast, dite_eq_right hprefix, dite_eq_left hwire]
    have index : (⟨i.val+7-7, hwire⟩ : Fin (n+n+s)) = i := Fin.ext hsub
    rw [index]

private theorem Program.replay7_gate_parents {m s : ℕ} (P : Program m s) (j : Fin s) :
    ∃ (op : AOOp) (a b : Fin (m+s)), max a.val b.val < m+j.val ∧
      ∀ x, P.read x ⟨m+j.val, by omega⟩ = op.eval (P.read x a) (P.read x b) := by
  induction P with
  | nil => exact j.elim0
  | @push s Q op l r ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · refine ⟨op, l.castSucc, r.castSucc, max_lt l.isLt r.isLt, ?_⟩
      intro x
      change (Q.push op l r).read x (Fin.last (m+s)) =
        op.eval ((Q.push op l r).read x l.castSucc) ((Q.push op l r).read x r.castSucc)
      rw [Program.read_new, Program.read_old, Program.read_old]
    · obtain ⟨code, a, b, before, values⟩ := ih k
      refine ⟨code, a.castSucc, b.castSucc, before, ?_⟩
      intro x
      change (Q.push op l r).read x ((⟨m+k.val, by omega⟩ : Fin (m+s)).castSucc) =
        code.eval ((Q.push op l r).read x a.castSucc) ((Q.push op l r).read x b.castSucc)
      rw [Program.read_old, Program.read_old, Program.read_old, values]

theorem Program.replay7_gate {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool))) (j : ℕ) (hj : j < s) :
    let W := P.replay7 V
    ∃ a b : ℕ, max a b < n+n+7+j ∧ W (n+n+7+j) ∈ [W a ∪ W b, W a, ∅, W a ∩ W b] := by
  let W := P.replay7 V
  obtain ⟨op, a, b, before, values⟩ := P.replay7_gate_parents ⟨j, hj⟩
  let a' := if a.val < n+n then a.val else a.val+7
  let b' := if b.val < n+n then b.val else b.val+7
  change max a.val b.val < n+n+j at before
  have bounds := max_lt_iff.mp before
  have limA : a' ≤ a.val+7 := by dsimp [a']; split <;> omega
  have limB : b' ≤ b.val+7 := by dsimp [b']; split <;> omega
  have reindex : (if n+n+j < n+n then n+n+j else n+n+j+7) = n+n+7+j := by
    rw [ite_eq_right (by omega)]
    omega
  have out : W (n+n+7+j) = {z | P.read (Fin.append z.1 z.2) ⟨n+n+j, by omega⟩ = true} := by
    rw [← reindex]
    exact P.replay7_old V ⟨n+n+j, by omega⟩
  have left : W a' = {z | P.read (Fin.append z.1 z.2) a = true} := P.replay7_old V a
  have right : W b' = {z | P.read (Fin.append z.1 z.2) b = true} := P.replay7_old V b
  refine ⟨a', b', max_lt (by omega) (by omega), ?_⟩
  change W (n+n+7+j) ∈ [W a' ∪ W b', W a', ∅, W a' ∩ W b']
  cases op with
  | and =>
    have eq : W (n+n+7+j) = W a' ∩ W b' := by
      rw [out, left, right]
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, values, AOOp.eval, Bool.and_eq_true]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons.mpr (Or.inl eq))))
  | or =>
    have eq : W (n+n+7+j) = W a' ∪ W b' := by
      rw [out, left, right]
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union, values, AOOp.eval, Bool.or_eq_true]
    exact List.mem_cons.mpr (Or.inl eq)

open PEqualNP.GenericRejection

def input {n : Nat} (X Y : Finset (Fin n)) : Fin (n+n) → Bool :=
  Fin.append (fun p : Fin n => decide (p ∈ X)) (fun l : Fin n => decide (l ∈ Y))

theorem input_eq {n : Nat} (X Y : Finset (Fin n)) :
    List.ofFn (input X Y) = incidenceInput X Y := by
  rw [input, List.ofFn_fin_append]
  rfl

theorem incidenceFun_false {n : Nat} {S : Fin n → Finset (Fin n)} {X Y : Finset (Fin n)}
    (hn : IsFalseInput S X Y) : incidenceFun S X Y = false := by
  apply decide_eq_false
  rintro ⟨p,hp,l,hl,h⟩
  exact Finset.disjoint_left.mp (hn l hl) h hp

theorem incidenceFun_pair_true {n : Nat} {S : Fin n → Finset (Fin n)} {p l : Fin n}
    (hp : p ∈ S l) : incidenceFun S {p} {l} = true := by
  apply decide_eq_true
  exact ⟨p, Finset.mem_singleton_self _, l, Finset.mem_singleton_self _, hp⟩

end Refute2003

private def gadgetPointWire {n : Nat} (p : Fin n) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  {xy | xy.1 p = true}

def supportGadget {n : Nat} (h : 5 ≤ n) (j : Fin 7) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  let A := gadgetPointWire (Fin.castLE h (0 : Fin 5))
  let B := gadgetPointWire (Fin.castLE h (1 : Fin 5))
  let C := gadgetPointWire (Fin.castLE h (2 : Fin 5))
  let D := gadgetPointWire (Fin.castLE h (3 : Fin 5))
  let E := gadgetPointWire (Fin.castLE h (4 : Fin 5))
  match j.val with
  | 0 => D ∪ A
  | 1 => (D ∪ A) ∪ B
  | 2 => ((D ∪ A) ∪ B) ∪ C
  | 3 => E ∪ A
  | 4 => (E ∪ A) ∪ B
  | 5 => ((E ∪ A) ∪ B) ∪ C
  | _ => (((D ∪ A) ∪ B) ∪ C) ∩ (((E ∪ A) ∪ B) ∪ C)

def gadgetPointSupport {n : Nat} (U : Set ((Fin n → Bool) × (Fin n → Bool))) : Set (Fin n) :=
  {p | ((fun i => decide (i = p)), fun _ => false) ∈ U}

def gadgetPointTriple {n : Nat} (h : 5 ≤ n) : Set (Fin n) :=
  {Fin.castLE h (0 : Fin 5), Fin.castLE h (1 : Fin 5), Fin.castLE h (2 : Fin 5)}

theorem supportGadget_recurrence {n : Nat} (h : 5 ≤ n)
    {W : Nat → Set ((Fin n → Bool) × (Fin n → Bool))}
    (hinput : ∀ p : Fin n, W p.val = {xy | xy.1 p = true} ∧ W (n + p.val) = {xy | xy.2 p = true})
    (hprefix : ∀ j : Fin 7, W (n + n + j.val) = supportGadget h j) (j : Fin 7) :
    ∃ a b : Nat, max a b < n + n + j.val ∧ W (n + n + j.val) ∈ [W a ∪ W b, W a, ∅, W a ∩ W b] := by
  have atInput (p : Fin 5) : W p.val = gadgetPointWire (Fin.castLE h p) :=
    (hinput (Fin.castLE h p)).1
  have at0 : W 0 = gadgetPointWire (Fin.castLE h (0 : Fin 5)) := atInput 0
  have at1 : W 1 = gadgetPointWire (Fin.castLE h (1 : Fin 5)) := atInput 1
  have at2 : W 2 = gadgetPointWire (Fin.castLE h (2 : Fin 5)) := atInput 2
  have at3 : W 3 = gadgetPointWire (Fin.castLE h (3 : Fin 5)) := atInput 3
  have at4 : W 4 = gadgetPointWire (Fin.castLE h (4 : Fin 5)) := atInput 4
  have out (i : Nat) (hi : i < 7) : W (n + n + i) = supportGadget h ⟨i, hi⟩ := hprefix ⟨i, hi⟩
  fin_cases j <;> dsimp only
  · refine ⟨3, 0, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 0 (by decide), at3, at0]
    rfl
  · refine ⟨n + n, 1, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 1 (by decide), show W (n + n) = supportGadget h 0 from hprefix 0, at1]
    rfl
  · refine ⟨n + n + 1, 2, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 2 (by decide), out 1 (by decide), at2]
    rfl
  · refine ⟨4, 0, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 3 (by decide), at4, at0]
    rfl
  · refine ⟨n + n + 3, 1, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 4 (by decide), out 3 (by decide), at1]
    rfl
  · refine ⟨n + n + 4, 2, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 5 (by decide), out 4 (by decide), at2]
    rfl
  · refine ⟨n + n + 2, n + n + 5, by omega, ?_⟩
    apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr ?_)))
    rw [out 6 (by decide), out 2 (by decide), out 5 (by decide)]
    rfl

theorem supportGadget_last_points {n : Nat} (h : 5 ≤ n) :
    gadgetPointSupport (supportGadget h 6) = gadgetPointTriple h := by
  have de : Fin.castLE h (3 : Fin 5) ≠ Fin.castLE h (4 : Fin 5) :=
    fun eq => (by decide : (3 : Fin 5) ≠ 4) (Fin.castLE_injective h eq)
  ext p
  simp only [supportGadget, gadgetPointSupport, gadgetPointWire, gadgetPointTriple, Set.mem_ofPred_eq,
    Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨((hd | ha) | hb) | hc, ((he | ha') | hb') | hc'⟩ <;> try tauto
    exact (de (hd.trans he.symm)).elim
  · tauto

private theorem supportGadget_internal_not_subset {n : Nat} (h : 5 ≤ n) (j : Fin 7)
    (early : j.val < 6) : ¬ gadgetPointSupport (supportGadget h j) ⊆ gadgetPointTriple h := by
  have hd : Fin.castLE h (3 : Fin 5) ∉ gadgetPointTriple h := by
    simp only [gadgetPointTriple, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.castLE_inj]
    decide
  have he : Fin.castLE h (4 : Fin 5) ∉ gadgetPointTriple h := by
    simp only [gadgetPointTriple, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.castLE_inj]
    decide
  fin_cases j
  · exact fun sub => hd (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · exact fun sub => hd (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · exact fun sub => hd (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · exact fun sub => he (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · exact fun sub => he (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · exact fun sub => he (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · change 6 < 6 at early
    exact (Nat.lt_irrefl _ early).elim

theorem supportGadget_prior_subsingleton {n : Nat} (h : 5 ≤ n)
    {W : Nat → Set ((Fin n → Bool) × (Fin n → Bool))}
    (hinput : ∀ p : Fin n, W p.val = {xy | xy.1 p = true} ∧ W (n + p.val) = {xy | xy.2 p = true})
    (hprefix : ∀ j : Fin 7, W (n + n + j.val) = supportGadget h j) {i : Nat} (hi : i < n + n + 6)
    (sub : gadgetPointSupport (W i) ⊆ gadgetPointTriple h) : (gadgetPointSupport (W i)).Subsingleton := by
  by_cases p : i < n
  · let a : Fin n := ⟨i, p⟩
    have e : gadgetPointSupport (W i) = {a} := by
      rw [show W i = {xy : (Fin n → Bool) × (Fin n → Bool) | xy.1 a = true} from (hinput a).1]
      ext x
      change (decide (a = x) = true) ↔ x = a
      rw [decide_eq_true_eq, eq_comm]
    rw [e]
    exact Set.subsingleton_singleton
  · by_cases l : i < n + n
    · let a : Fin n := ⟨i - n, by omega⟩
      have eq : i = n + a.val := by dsimp [a]; omega
      have e : gadgetPointSupport (W i) = ∅ := by
        rw [eq, (hinput a).2]
        ext x
        simp [gadgetPointSupport]
      rw [e]
      exact Set.subsingleton_empty
    · let j : Fin 7 := ⟨i - (n + n), by omega⟩
      have eq : i = n + n + j.val := by dsimp [j]; omega
      have early : j.val < 6 := by dsimp [j]; omega
      rw [eq, hprefix] at sub
      exact (supportGadget_internal_not_subset h j early sub).elim

theorem supportGadget_no_union {n : Nat} (h : 5 ≤ n)
    {W : Nat → Set ((Fin n → Bool) × (Fin n → Bool))}
    (hinput : ∀ p : Fin n, W p.val = {xy | xy.1 p = true} ∧ W (n + p.val) = {xy | xy.2 p = true})
    (hprefix : ∀ j : Fin 7, W (n + n + j.val) = supportGadget h j) :
    ¬ ∃ a < n + n + 6, ∃ b < n + n + 6,
      gadgetPointSupport (W (n + n + 6)) = gadgetPointSupport (W a) ∪ gadgetPointSupport (W b) := by
  rintro ⟨a, ha, b, hb, eq⟩
  have last : gadgetPointSupport (W (n + n + 6)) = gadgetPointTriple h := by
    rw [show W (n + n + 6) = supportGadget h 6 from hprefix 6, supportGadget_last_points]
  rw [last] at eq
  let A := gadgetPointSupport (W a)
  let B := gadgetPointSupport (W b)
  change gadgetPointTriple h = A ∪ B at eq
  have aSmall := supportGadget_prior_subsingleton h hinput hprefix ha (show A ⊆ _ by rw [eq]; exact Set.subset_union_left)
  have bSmall := supportGadget_prior_subsingleton h hinput hprefix hb (show B ⊆ _ by rw [eq]; exact Set.subset_union_right)
  let p := Fin.castLE h (0 : Fin 5)
  let q := Fin.castLE h (1 : Fin 5)
  let r := Fin.castLE h (2 : Fin 5)
  have hp : p ∈ A ∪ B := eq ▸ (by simp [gadgetPointTriple, p] : p ∈ gadgetPointTriple h)
  have hq : q ∈ A ∪ B := eq ▸ (by simp [gadgetPointTriple, q] : q ∈ gadgetPointTriple h)
  have hr : r ∈ A ∪ B := eq ▸ (by simp [gadgetPointTriple, r] : r ∈ gadgetPointTriple h)
  have pq : p ≠ q := fun e => (by decide : (0 : Fin 5) ≠ 1) (Fin.castLE_injective h e)
  have pr : p ≠ r := fun e => (by decide : (0 : Fin 5) ≠ 2) (Fin.castLE_injective h e)
  have qr : q ≠ r := fun e => (by decide : (1 : Fin 5) ≠ 2) (Fin.castLE_injective h e)
  have noPair {S : Set (Fin n)} (small : S.Subsingleton) {x y : Fin n} (ne : x ≠ y) :
      ¬ (x ∈ S ∧ y ∈ S) := fun both => ne (small both.1 both.2)
  have apq := noPair aSmall pq
  have apr := noPair aSmall pr
  have aqr := noPair aSmall qr
  have bpq := noPair bSmall pq
  have bpr := noPair bSmall pr
  have bqr := noPair bSmall qr
  change p ∈ A ∨ p ∈ B at hp
  change q ∈ A ∨ q ∈ B at hq
  change r ∈ A ∨ r ∈ B at hr
  tauto

theorem supportGadget_first_two {n : Nat} (h : 5 ≤ n)
    {W : Nat → Set ((Fin n → Bool) × (Fin n → Bool))}
    (hprefix : ∀ j : Fin 7, W (n + n + j.val) = supportGadget h j) :
    Fin.castLE h (0 : Fin 5) ≠ Fin.castLE h (1 : Fin 5) ∧
      Fin.castLE h (0 : Fin 5) ∈ gadgetPointSupport (W (n + n + 6)) ∧
      Fin.castLE h (1 : Fin 5) ∈ gadgetPointSupport (W (n + n + 6)) := by
  rw [show W (n + n + 6) = supportGadget h 6 from hprefix 6, supportGadget_last_points]
  refine ⟨fun e => (by decide : (0 : Fin 5) ≠ 1) (Fin.castLE_injective h e), ?_, ?_⟩ <;>
    simp [gadgetPointTriple]


def Claim : Prop :=
  ¬ (∀ (x1 x2 : ℕ) (x3 : Fin x2 → Fin x2 → Prop) [x4 : DecidableRel x3],   (100 : ℕ) < x1 →     x2 = x1 ^ (2 : ℕ) + x1 + (1 : ℕ) →       (∀ (x7 : Fin x2), Fintype.card { x8 : Fin x2 // x3 x8 x7 } = x1 + (1 : ℕ)) →         (∀ (x8 x9 : Fin x2), x8 ≠ x9 → ∃! x11 : Fin x2, x3 x8 x11 ∧ x3 x9 x11) →           ∀ (x9 x10 : ℕ) (x11 : ℕ → Set ((Fin x2 → Bool) × (Fin x2 → Bool))),             have x12 : ℕ := x2 + x2;             have x13 : Fin x2 → Fin x2 → Bool := fun (x13 x14 : Fin x2) => Decidable.decide (x14 = x13);             x10 < x12 + x9 →               (∀ (x15 : Fin x2), x11 ↑x15 = {x16 : (Fin x2 → Bool) × (Fin x2 → Bool) | x16.1 x15 = Bool.true} ∧ x11 (x2 + ↑x15) = {x16 : (Fin x2 → Bool) × (Fin x2 → Bool) | x16.2 x15 = Bool.true}) →                 (∀ x16 < x9, ∃ (x18 : ℕ) (x19 : ℕ), Max.max x18 x19 < x12 + x16 ∧ x11 (x12 + x16) ∈ [x11 x18 ∪ x11 x19, x11 x18, ∅, x11 x18 ∩ x11 x19]) →                   (∀ (x17 x18 : Fin x2), x3 x17 x18 → (x13 x17, x13 x18) ∈ x11 x10) →                     (∀ (x18 : Fin x2 → Bool), Fintype.card { x19 : Fin x2 // x18 x19 = Bool.true } ≤ x1 → (fun (x20 : Fin x2) => Decidable.decide ¬∃ (x21 : Fin x2), x3 x20 x21 ∧ x18 x21 = Bool.true, x18) ∉ x11 x10) →                       (have x19 : Bool → ℕ → Set (Fin x2) := fun (x19 : Bool) (x20 : ℕ) => {x21 : Fin x2 | (if x19 = Bool.true then (x13 x21, fun (x22 : Fin x2) => Bool.false) else (fun (x22 : Fin x2) => Bool.false, x13 x21)) ∈ x11 x20};                         ∃ x20 < x9, ∃ (x21 : Bool) (x22 : Fin x2) (x23 : Fin x2), x22 ≠ x23 ∧ x22 ∈ x19 x21 (x12 + x20) ∧ x23 ∈ x19 x21 (x12 + x20) ∧ ¬∃ x24 < x12 + x20, ∃ x25 < x12 + x20, x19 x21 (x12 + x20) = x19 x21 x24 ∪ x19 x21 x25) →                         x2 * x1 ≤ (100 : ℕ) * x9)

open Refute2003 PEqualNP.GenericRejection

theorem solveWireClaim (promise : ∃ q n s : Nat, ∃ S : Fin n → Finset (Fin n),
      ∃ P : Program (n+n) s, ∃ w : Fin (n+n+s),
        1000 ≤ q ∧ n = q^2+q+1 ∧
        (∀ l, (S l).card = q+1) ∧
        (∀ p r : Fin n, p ≠ r → ∃! l : Fin n, p ∈ S l ∧ r ∈ S l) ∧
        (∀ X Y : Finset (Fin n), Y.card ≤ q →
          P.read (input X Y) w = incidenceFun S X Y) ∧
        400*(s+1) < n*q) : Claim := by
  classical
  intro wouldBound
  obtain ⟨q, n, s, S, P, w, hq, hn, degree, joins, promised, small⟩ :=
    promise
  have h5 : 5 ≤ n := by omega
  let I : Fin n → Fin n → Prop := fun p l => p ∈ S l
  let di : DecidableRel I := fun p l => inferInstanceAs (Decidable (p ∈ S l))
  have degreeI (l : Fin n) : Fintype.card {p // I p l} = q + 1 := by
    rw [Fintype.card_subtype]
    have same : Finset.univ.filter (fun p => I p l) = S l := by
      ext p
      simp [I]
    rw [same, degree l]
  let V := supportGadget h5
  let W := P.replay7 V
  let out := if w.val < n + n then w.val else w.val + 7
  have hw := w.isLt
  have outBound : out < n + n + (7 + s) := by
    dsimp [out]
    split <;> omega
  have outputSupport : W out = {z | P.read (Fin.append z.1 z.2) w = true} := P.replay7_old V w
  have hinput (p : Fin n) :
      W p.val = {z | z.1 p = true} ∧ W (n + p.val) = {z | z.2 p = true} :=
    ⟨P.replay7_point V p, P.replay7_line V p⟩
  have hprefix (j : Fin 7) : W (n + n + j.val) = supportGadget h5 j := P.replay7_prefix V j
  have gates : ∀ j < 7 + s, ∃ a b : Nat, max a b < n + n + j ∧
      W (n + n + j) ∈ [W a ∪ W b, W a, ∅, W a ∩ W b] := by
    intro j hj
    by_cases first : j < 7
    · exact supportGadget_recurrence h5 hinput hprefix ⟨j, first⟩
    · have past : j - 7 < s := by omega
      have same : n + n + 7 + (j - 7) = n + n + j := by omega
      simpa only [same] using P.replay7_gate V (j - 7) past
  have accepts (p l : Fin n) (hit : I p l) :
      ((fun i : Fin n => decide (i = p)), fun i : Fin n => decide (i = l)) ∈ W out := by
    rw [outputSupport]
    change P.read (Fin.append (fun i => decide (i = p)) (fun i => decide (i = l))) w = true
    have same : Fin.append (fun i => decide (i = p)) (fun i => decide (i = l)) = input {p} {l} := by
      simp only [input, Finset.mem_singleton]
    have few : ({l} : Finset (Fin n)).card ≤ q := by
      simpa using (show 1 ≤ q by omega)
    rw [same, promised {p} {l} few, incidenceFun_pair_true hit]
  have rejects (L : Fin n → Bool) (few : Fintype.card {l : Fin n // L l = true} ≤ q) :
      ((fun p : Fin n => decide (¬ ∃ l : Fin n, I p l ∧ L l = true)), L) ∉ W out := by
    let Z : Fin n → Bool := fun p => decide (¬ ∃ l : Fin n, I p l ∧ L l = true)
    let X := Finset.univ.filter (fun p : Fin n => Z p = true)
    let Y := Finset.univ.filter (fun l : Fin n => L l = true)
    have same : Fin.append Z L = input X Y := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro p
        rw [input, Fin.append_left, Fin.append_left]
        apply Bool.eq_iff_iff.mpr
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      · intro l
        rw [input, Fin.append_right, Fin.append_right]
        apply Bool.eq_iff_iff.mpr
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    have count : Y.card ≤ q := by
      rw [Fintype.card_subtype] at few
      exact few
    have miss : IsFalseInput S X Y := by
      intro l hl
      apply Finset.disjoint_left.mpr
      intro p hp xp
      have zTrue : Z p = true := (Finset.mem_filter.mp xp).2
      have no : ¬ ∃ r : Fin n, I p r ∧ L r = true := of_decide_eq_true zTrue
      exact no ⟨l, hp, (Finset.mem_filter.mp hl).2⟩
    rw [outputSupport]
    change P.read (Fin.append Z L) w ≠ true
    rw [same, promised X Y count, incidenceFun_false miss]
    exact Bool.false_ne_true
  have firstTwo := supportGadget_first_two h5 hprefix
  have notUnion := supportGadget_no_union h5 hinput hprefix
  have wrong : n * q ≤ 100 * (7 + s) := by
    apply @wouldBound q n I di (by omega) hn degreeI joins (7 + s) out W
      outBound hinput gates accepts rejects
    exact ⟨6, by omega, true, Fin.castLE h5 (0 : Fin 5), Fin.castLE h5 (1 : Fin 5),
      firstTwo.1, firstTwo.2.1, firstTwo.2.2, notUnion⟩
  have scale : q ≤ n * q := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right q (show 1 ≤ n by omega)
  omega

#print axioms solveWireClaim
end PEqualNP.Outside.L_meta_3253
