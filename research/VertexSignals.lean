import TokenWindows
import BoundedCursor

namespace PEqualNP.PaddedClique.VertexSignals

open PEqualNP.Search
open PEqualNP.Outside.L_lib_823
open CanonicalSlots FiniteScan BoundedCursor TokenWindows RawCliqueGraph

abbrev Vertex (n : ℕ) := Fin ((n+2)*3)
abbrev Prefix (n : ℕ) := Fin (n+1) × State n
abbrev Stock (n : ℕ) := Fin n ⊕ Prefix n

/-- The three kinds of literal field are presence, polarity, and one digit. -/
abbrev Field (n : ℕ) := Option (Option (Fin n))

def stock {n : ℕ} (x : Fin n → Bool) : Stock n → Bool := Sum.elim x
  (fun p => oneHot (before (step n) (initial n) x p.1.val) p.2)

private def first {n : ℕ} (i : Fin (n/2)) : Fin n := ⟨2*i.val, by have := i.isLt; omega⟩
private def second {n : ℕ} (i : Fin (n/2)) : Fin n := ⟨2*i.val+1, by have := i.isLt; omega⟩
private def prefixAt {n : ℕ} (i : Fin (n/2)) : Fin (n+1) := ⟨2*i.val, by have := i.isLt; omega⟩

private def key {n : ℕ} (v : Vertex n) (i : Fin (n/2)) : State n :=
  (block v, ⟨(slotNumber v).val, by have := i.isLt; have := (slotNumber v).isLt; omega⟩, true, none)

def startSignal {n : ℕ} (v : Vertex n) (i : Fin (n/2)) (s : Stock n → Bool) : Bool :=
  s (.inr (prefixAt i, key v i)) && s (.inl (first i))

def fieldOf {n : ℕ} (f : Field n) (l : BitLiteral) : Bool :=
  match f with
  | none => true
  | some none => l.1
  | some (some a) => l.2.getD a.val false

def ofOption {n : ℕ} (f : Field n) (l : Option BitLiteral) : Bool := l.elim false (fieldOf f)

def afterHead {n : ℕ} (i : Fin (n/2)) (f : Field n) (s : Stock n → Bool) : Bool :=
  match f with
  | none => true
  | some none => s (.inl (second i))
  | some (some a) => digitAt (fun j => s (.inl j)) (i.val+1) a.val

def candidate {n : ℕ} (v : Vertex n) (i : Fin (n/2)) (f : Field n) (s : Stock n → Bool) : Bool :=
  startSignal v i s && afterHead i f s

def slotSignal {n : ℕ} (v : Vertex n) (f : Field n) (s : Stock n → Bool) : Bool :=
  decide (∃ i : Fin (n/2), candidate v i f s = true)

def maybePad {n : ℕ} (v : Vertex n) (q : State n) (s : Stock n → Bool) : Bool :=
  if q.1.val ≤ (block v).val then s (.inr (Fin.last n,q)) else false

def pad {n : ℕ} (v : Vertex n) (s : Stock n → Bool) : Bool :=
  decide (∃ q : State n, maybePad v q s = true)

def padValue {n : ℕ} (v : Vertex n) (f : Field n) : Bool :=
  ofOption f ((([(0,false),(0,true)] : Clause)[(slotNumber v).val]?).map asBits)

def signal {n : ℕ} (v : Vertex n) (f : Field n) (s : Stock n → Bool) : Bool :=
  if pad v s then padValue v f else slotSignal v f s

def slotCost (n : ℕ) : ℕ := (n/2)*(n+4)+1
def padCost (n : ℕ) : ℕ := Fintype.card (State n)*2+1
def vertexCost (n : ℕ) : ℕ := padCost n+1+slotCost n+4

theorem cb_startSignal {n : ℕ} (v : Vertex n) (i : Fin (n/2)) :
    Cb (Stock n) 1 (startSignal v i) :=
  Cb.and (Cb.var (ι := Stock n) (.inr (prefixAt i,key v i))) (Cb.var (ι := Stock n) (.inl (first i)))

private theorem cb_afterHead {n : ℕ} (i : Fin (n/2)) (f : Field n) :
    Cb (Stock n) (n+1) (afterHead i f) := by
  cases f with
  | none => exact (Cb.const true).mono (by omega)
  | some f =>
    cases f with
    | none => exact (Cb.var (ι := Stock n) (.inl (second i))).mono (by omega)
    | some a => exact (Cmp.sel (ι := Stock n) Sum.inl (cb_digitAt n (i.val+1) a.val)).mono (by omega)

theorem cb_candidate {n : ℕ} (v : Vertex n) (i : Fin (n/2)) (f : Field n) :
    Cb (Stock n) (n+3) (candidate v i f) :=
  (Cb.and (cb_startSignal v i) (cb_afterHead i f)).mono (by omega)

theorem cb_slotSignal {n : ℕ} (v : Vertex n) (f : Field n) :
    Cb (Stock n) (slotCost n) (slotSignal v f) := by
  refine Cb.congr ((Cb.bigOr (fun i : Fin (n/2) => cb_candidate v i f)).mono ?_) ?_
  · simp [slotCost, Nat.add_assoc]
  · intro s
    rw [Bool.eq_iff_iff]
    simp only [slotSignal, decide_eq_true_eq]

theorem cb_pad {n : ℕ} (v : Vertex n) : Cb (Stock n) (padCost n) (pad v) := by
  have one (q : State n) : Cb (Stock n) 1 (maybePad v q) := by
    by_cases h : q.1.val ≤ (block v).val
    · refine Cb.congr ((Cb.var (.inr (Fin.last n,q))).mono (Nat.zero_le 1)) ?_
      intro s
      simp [maybePad, h]
    · refine Cb.congr (Cb.const false) ?_
      intro s
      simp [maybePad, h]
  exact Cb.bigOr one

theorem cb_signal {n : ℕ} (v : Vertex n) (f : Field n) : Cb (Stock n) (vertexCost n) (signal v f) :=
  Cb.mux (cb_pad v) (Cb.const (padValue v f)) (cb_slotSignal v f)

theorem cmp_signals {n : ℕ} : Cmp (Stock n) (Vertex n × Field n)
    (Fintype.card (Vertex n × Field n)*vertexCost n) (fun s p => signal p.1 p.2 s) :=
  Cmp.ofBits (fun p => cb_signal p.1 p.2)

def atToken {n : ℕ} (x : Fin n → Bool) (i : Fin (n/2)) : Cursor :=
  ((tokens (List.ofFn x)).take i.val).foldl advance start.1

theorem startSignal_true {n : ℕ} (x : Fin n → Bool) (v : Vertex n) (i : Fin (n/2)) :
    startSignal v i (stock x) = true ↔
      (atToken x i).row = (block v).val ∧ (atToken x i).slot = (slotNumber v).val ∧
        (atToken x i).boundary = true ∧ (readPair x i).1 = true := by
  have limit : 2*i.val ≤ n := by have := i.isLt; omega
  simp only [startSignal, stock, Sum.elim_inr, Sum.elim_inl, oneHot, Bool.and_eq_true,
    decide_eq_true_eq, prefixAt]
  rw [← (unpack_injective n).eq_iff, before_at_token x i.val limit]
  change (unpack (key v i) = (atToken x i, none) ∧ (readPair x i).1 = true) ↔ _
  cases atToken x i
  simp only [unpack, key, Prod.mk.injEq, Cursor.mk.injEq, and_true]
  exact ⟨fun ⟨⟨r,j,b⟩,t⟩ => ⟨r.symm,j.symm,b.symm,t⟩,
    fun ⟨r,j,b,t⟩ => ⟨⟨r.symm,j.symm,b.symm⟩,t⟩⟩

theorem afterHead_correct {n : ℕ} (x : Fin n → Bool) (i : Fin (n/2)) (f : Field n) :
    afterHead i f (stock x) =
      fieldOf f ((readPair x i).2, varDigits ((tokens (List.ofFn x)).drop (i.val+1))) := by
  cases f with
  | none => rfl
  | some f =>
    cases f with
    | none => rfl
    | some a => exact digitAt_eq x (i.val+1) a.val

theorem candidate_correct {n : ℕ} (x : Fin n → Bool) (v : Vertex n) (i : Fin (n/2)) (f : Field n) :
    candidate v i f (stock x) =
      (((scan start.1 (tokens (List.ofFn x)))[i.val]?).getD none).elim false
        (fun e => matchesSlot (block v).val (slotNumber v).val e && fieldOf f (e.polarity,e.code)) := by
  have tok : (tokens (List.ofFn x))[i.val]? = some (readPair x i) := by
    rw [tokens_ofFn]
    simp [i.isLt]
  have head := scan_lookup start.1 (tokens (List.ofFn x)) i.val
  rw [tok] at head
  change (scan start.1 (tokens (List.ofFn x)))[i.val]? =
    some (if (atToken x i).boundary && (readPair x i).1 then
      some ⟨(atToken x i).row, (atToken x i).slot, (readPair x i).2,
        varDigits ((tokens (List.ofFn x)).drop (i.val+1))⟩ else none) at head
  rw [head, Bool.eq_iff_iff]
  rw [candidate, Bool.and_eq_true, startSignal_true, afterHead_correct]
  simp only [Option.getD_some]
  cases hb : (atToken x i).boundary <;> cases ht : (readPair x i).1 <;>
    simp [*, matchesSlot, and_assoc]

private theorem scan_length (q : Cursor) (ts : List Token) : (scan q ts).length = ts.length := by
  induction ts generalizing q <;> simp [scan, *]

theorem slotSignal_true {n : ℕ} (x : Fin n → Bool) (v : Vertex n) (f : Field n) :
    slotSignal v f (stock x) = true ↔
      ∃ e : Entry, some e ∈ scan start.1 (tokens (List.ofFn x)) ∧
        e.row = (block v).val ∧ e.slot = (slotNumber v).val ∧ fieldOf f (e.polarity,e.code) = true := by
  let rows := scan start.1 (tokens (List.ofFn x))
  have size : rows.length = n/2 := by simp [rows, scan_length, tokens_ofFn]
  simp only [slotSignal, decide_eq_true_eq, candidate_correct, start]
  constructor
  · rintro ⟨i, yes⟩
    change ((rows[i.val]?).getD none).elim false _ = true at yes
    cases found : rows[i.val]? with
    | none => simp [found] at yes
    | some item =>
      cases item with
      | none => simp [found] at yes
      | some e =>
        have member : some e ∈ rows := List.mem_of_getElem? found
        simp [found, matchesSlot] at yes
        exact ⟨e, member, yes.1.1, yes.1.2, yes.2⟩
  · rintro ⟨e, member, r, j, bit⟩
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
    have hi := (List.getElem?_eq_some_iff.mp found).choose
    let p : Fin (n/2) := ⟨i, by rw [← size]; exact hi⟩
    refine ⟨p, ?_⟩
    change ((rows[i]?).getD none).elim false _ = true
    have inRows : rows[i]? = some (some e) := found
    simp [inRows, matchesSlot, r, j, bit]

theorem slotSignal_canonical {n : ℕ} (x : Fin n → Bool) (v : Vertex n) (f : Field n)
    (φ : CNF) (enc : encodeCNF φ = List.ofFn x) :
    slotSignal v f (stock x) = ofOption f (readSlot (List.ofFn x) (block v).val (slotNumber v).val) := by
  rw [Bool.eq_iff_iff, slotSignal_true, ← enc, readSlot_encoded]
  change (∃ e : Entry, some e ∈ scan ⟨0,0,true⟩ (tokens (encodeCNF φ)) ∧ _ ) ↔ _
  simp only [mem_scan_encodeCNF]
  constructor
  · rintro ⟨e, ⟨C, l, hc, hl, hp, hv⟩, r, j, hit⟩
    rw [r] at hc
    rw [j] at hl
    simpa [ofOption, hc, hl, asBits, hp, hv] using hit
  · intro hit
    cases seen : ((φ[(block v).val]?).bind (fun C : Clause => C[(slotNumber v).val]?)) with
    | none => simp [seen, ofOption] at hit
    | some l =>
      obtain ⟨C, hc, hl⟩ := Option.bind_eq_some_iff.mp seen
      refine ⟨entry (block v).val (slotNumber v).val l, ⟨C,l,hc,hl,rfl,rfl⟩, rfl, rfl, ?_⟩
      simpa [seen, ofOption, asBits, entry] using hit

theorem pad_correct {n : ℕ} (x : Fin n → Bool) (v : Vertex n) :
    pad v (stock x) = decide (clauseEnds (tokens (List.ofFn x)) ≤ (block v).val) := by
  have passes : (∃ q : State n, maybePad v q (stock x) = true) ↔
      clauseEnds (tokens (List.ofFn x)) ≤ (block v).val := by
    constructor
    · rintro ⟨q, hit⟩
      by_cases bound : q.1.val ≤ (block v).val
      · have equal : q = before (step n) (initial n) x n := by
          simpa only [maybePad, ite_eq_left bound, stock, Sum.elim_inr, Fin.val_last,
            FiniteScan.oneHot, decide_eq_true_eq] using hit
        simpa only [equal, before_final_row] using bound
      · simp [maybePad, bound] at hit
    · intro bound
      refine ⟨before (step n) (initial n) x n, ?_⟩
      simp [maybePad, stock, FiniteScan.oneHot, before_final_row, bound]
  exact Bool.eq_iff_iff.mpr (by simpa only [pad, decide_eq_true_eq] using passes)

theorem signal_correct {n : ℕ} (x : Fin n → Bool) (v : Vertex n) (f : Field n)
    (φ : CNF) (enc : encodeCNF φ = List.ofFn x) :
    signal v f (stock x) = ofOption f (readVertex (List.ofFn x) v) := by
  simp only [signal, pad_correct, readVertex, decide_eq_true_eq]
  by_cases absent : clauseEnds (tokens (List.ofFn x)) ≤ (block v).val
  · simp [absent, padValue]
  · simp [absent, slotSignal_canonical x v f φ enc]

end PEqualNP.PaddedClique.VertexSignals
