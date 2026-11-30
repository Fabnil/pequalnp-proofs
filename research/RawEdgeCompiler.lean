import VertexSignals
import GuardCircuit
import KSATRawTransfer

namespace PEqualNP.PaddedClique.RawEdgeCompiler

open PEqualNP.Search
open PEqualNP.Outside.L_lib_823
open PEqualNP.MonotoneMatching (Edge)
open RawCliqueGraph VertexSignals BoundedCursor FiniteScan

abbrev Flags (n : ℕ) := (Vertex n × Field n) ⊕ Unit

def literalLink {n : ℕ} (a b : Field n → Bool) : Bool :=
  (a none && b none) &&
    (decide (a (some none) = b (some none)) ||
      decide (∃ i : Fin n, a (some (some i)) ≠ b (some (some i))))

def edgeSignal {n : ℕ} (e : Edge ((n+2)*3)) (s : Flags n → Bool) : Bool :=
  s (.inr ()) && (decide (block e.val.1 ≠ block e.val.2) &&
    literalLink (fun f => s (.inl (e.val.1,f))) (fun f => s (.inl (e.val.2,f))))

private theorem cb_pair_difference {ι : Type} (i j : ι) :
    Cb ι 4 (fun v => decide (v i ≠ v j)) := by
  refine Cb.congr (Cb.xor (Cb.var i) (Cb.var j)) ?_
  intro v
  cases v i <;> cases v j <;> rfl

private theorem cb_pair_equal {ι : Type} (i j : ι) :
    Cb ι 5 (fun v => decide (v i = v j)) := by
  refine Cb.congr (Cb.not (cb_pair_difference i j)) ?_
  intro v
  cases v i <;> cases v j <;> rfl

theorem cb_edgeSignal {n : ℕ} (e : Edge ((n+2)*3)) : Cb (Flags n) (5*n+20) (edgeSignal e) := by
  let u (f : Field n) : Flags n := .inl (e.val.1,f)
  let v (f : Field n) : Flags n := .inl (e.val.2,f)
  have each (i : Fin n) : Cb (Flags n) 4 (fun s => decide (s (u (some (some i))) ≠ s (v (some (some i))))) :=
    cb_pair_difference _ _
  have differs : Cb (Flags n) (5*n+1)
      (fun s => decide (∃ i : Fin n, s (u (some (some i))) ≠ s (v (some (some i))))) := by
    refine Cb.congr ((Cb.bigOr each).mono ?_) ?_
    · simp [Nat.mul_comm]
    · intro s
      rw [Bool.eq_iff_iff]
      simp
  have sides := Cb.and (Cb.var (u none)) (Cb.var (v none))
  have link := Cb.or (cb_pair_equal (u (some none)) (v (some none))) differs
  have distinct := Cb.const (ι := Flags n) (decide (block e.val.1 ≠ block e.val.2))
  refine Cb.congr ((Cb.and (Cb.var (Sum.inr ())) (Cb.and distinct (Cb.and sides link))).mono (by omega)) ?_
  intro s
  rfl

theorem cmp_edgeSignals (n : ℕ) : Cmp (Flags n) (Edge ((n+2)*3))
    (Fintype.card (Edge ((n+2)*3))*(5*n+20)) (fun s e => edgeSignal e s) :=
  Cmp.ofBits cb_edgeSignal

private theorem item_length_le_flatMap {α β : Type} {L : List α} {a : α} (h : a ∈ L) (f : α → List β) :
    (f a).length ≤ (L.flatMap f).length := by
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨a,h,rfl⟩)

theorem literal_bits_le_encoding {φ : CNF} {m : ℕ} {v : Fin (m*3)} {l : Literal}
    (lit : literalAt φ v = some l) : l.1.bits.length ≤ (encodeCNF φ).length := by
  unfold literalAt clauseAt at lit
  cases found : φ[(block v).val]? with
  | none =>
    have member : l ∈ ([(0,false),(0,true)] : Clause) := List.mem_of_getElem? (by simpa [found] using lit)
    simp at member
    rcases member with rfl | rfl <;> simp
  | some C =>
    have inC : l ∈ C := List.mem_of_getElem? (by simpa [found] using lit)
    have inFormula : C ∈ φ := List.mem_of_getElem? found
    calc
      l.1.bits.length ≤ (encodeLiteral l).length := by
        simp [encodeLiteral]
        omega
      _ ≤ (C.flatMap encodeLiteral).length := item_length_le_flatMap inC _
      _ ≤ (encodeClause C).length := by simp [encodeClause]
      _ ≤ (encodeCNF φ).length := item_length_le_flatMap inFormula _

theorem digit_difference_iff {n a b : ℕ} (ha : a.bits.length ≤ n) (hb : b.bits.length ≤ n) :
    (∃ i : Fin n, a.bits.getD i.val false ≠ b.bits.getD i.val false) ↔ a ≠ b := by
  constructor
  · rintro ⟨_, ne⟩ rfl
    exact ne rfl
  · intro different
    by_contra none
    apply different
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, ← List.getD_default_eq_getI, ← List.getD_default_eq_getI]
    by_cases inside : i < n
    · by_contra notEqual
      exact none ⟨⟨i, inside⟩, notEqual⟩
    · have leA : a.bits.length ≤ i := ha.trans (by omega)
      have leB : b.bits.length ≤ i := hb.trans (by omega)
      rw [List.getD_eq_default (l := a.bits) (d := (default : Bool)) leA,
        List.getD_eq_default (l := b.bits) (d := (default : Bool)) leB]

theorem literalLink_correct {n : ℕ} (a b : Option Literal)
    (ha : ∀ l, a = some l → l.1.bits.length ≤ n)
    (hb : ∀ l, b = some l → l.1.bits.length ≤ n) :
    literalLink (fun f : Field n => ofOption f (a.map asBits)) (fun f => ofOption f (b.map asBits)) =
      decide (agree (a.map asBits) (b.map asBits)) := by
  have rel : decide (agree (a.map asBits) (b.map asBits)) = decide (optionAgree a b) := by
    rw [Bool.eq_iff_iff]
    simpa only [decide_eq_true_eq] using agree_asBits a b
  rw [rel]
  cases a with
  | none => cases b <;> simp [literalLink, ofOption, optionAgree]
  | some a =>
    cases b with
    | none => simp [literalLink, ofOption, optionAgree]
    | some b =>
      have dif := digit_difference_iff (ha a rfl) (hb b rfl)
      rw [Bool.eq_iff_iff]
      simp only [literalLink, ofOption, Option.map_some, Option.elim_some, fieldOf, asBits,
        Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, optionAgree, dif]
      by_cases same : a.1 = b.1
      · simp [same]
        exact ⟨of_decide_eq_true, decide_eq_true⟩
      · simp [same]

private theorem atWidth_apply (word : List Bool) (n : ℕ) (length : word.length = n)
    (e : Edge ((n+2)*3)) : edgeMaskAtWidth word n length e =
      (CanonicalGuard.valid word && decide (block e.val.1 ≠ block e.val.2 ∧
        agree (readVertex word e.val.1) (readVertex word e.val.2))) := by
  subst n
  rfl

def encodedStock {n : ℕ} (x : Fin n → Bool) : Flags n → Bool := Sum.elim
  (fun p => signal p.1 p.2 (stock x)) (fun _ => CanonicalGuard.valid (List.ofFn x))

theorem edgeSignal_correct {n : ℕ} (x : Fin n → Bool) (e : Edge ((n+2)*3)) :
    edgeSignal e (encodedStock x) = rawEdgeSlice n x e := by
  rw [rawEdgeSlice, atWidth_apply]
  cases valid : CanonicalGuard.valid (List.ofFn x) with
  | false => simp [edgeSignal, encodedStock, valid]
  | true =>
    obtain ⟨φ, enc, _⟩ := (CanonicalGuard.valid_iff _).mp valid
    have formulas (u : Vertex n) : readVertex (List.ofFn x) u = (literalAt φ u).map asBits := by
      rw [← enc, readVertex_encoded]
    have bits (u : Vertex n) (f : Field n) : signal u f (stock x) = ofOption f ((literalAt φ u).map asBits) := by
      rw [signal_correct x u f φ enc, formulas]
    have width (u : Vertex n) (l : Literal) (hit : literalAt φ u = some l) : l.1.bits.length ≤ n := by
      have size := literal_bits_le_encoding hit
      simpa [enc] using size
    simp only [edgeSignal, encodedStock, Sum.elim_inr, Sum.elim_inl, valid, Bool.true_and, bits,
      literalLink_correct _ _ (width _) (width _), formulas, Bool.decide_and]

def guardCost (n : ℕ) : ℕ :=
  (n+1)*(stepCost CanonicalGuard.WellFormed.WS+stepCost GuardCircuit.WidthState)+6

def encoderCost (n : ℕ) : ℕ :=
  (n+1)*stepCost (State n) + Fintype.card (Vertex n × Field n)*vertexCost n + guardCost n +
    Fintype.card (Edge ((n+2)*3))*(5*n+20)

theorem cmp_rawEdgeSlice (n : ℕ) :
    Cmp (Fin n) (Edge ((n+2)*3)) (encoderCost n) (rawEdgeSlice n) := by
  have vertices := Cmp.comp (Cmp.keep (cmp_states n)) (cmp_signals (n := n))
  have all := Cmp.pair vertices (GuardCircuit.cb_valid n)
  refine Cmp.congr (Cmp.comp all (cmp_edgeSignals n)) ?_
  exact edgeSignal_correct

end PEqualNP.PaddedClique.RawEdgeCompiler
