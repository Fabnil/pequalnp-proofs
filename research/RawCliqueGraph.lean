import CanonicalSlots
import CanonicalGuard

namespace PEqualNP.PaddedClique.RawCliqueGraph

open PEqualNP.Search
open PEqualNP.MonotoneMatching (Edge IsClique Selected)
open CanonicalSlots

def clauseEnds : List Token → ℕ
  | [] => 0
  | t :: rest => (if t = (false, false) then 1 else 0) + clauseEnds rest

@[simp] theorem clauseEnds_append (a b : List Token) : clauseEnds (a ++ b) = clauseEnds a + clauseEnds b := by
  induction a <;> simp [clauseEnds, *, Nat.add_assoc]

private theorem ends_digits (ds : List Bool) : clauseEnds (digits ds) = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change clauseEnds ((true, d) :: digits ds) = 0
    simpa [clauseEnds] using ih

@[simp] theorem ends_literal (l : Literal) : clauseEnds (literalTokens l) = 0 := by
  simp [literalTokens, clauseEnds, ends_digits]

@[simp] theorem ends_clause (c : Clause) : clauseEnds (clauseTokens c) = 1 := by
  induction c with
  | nil => rfl
  | cons l c ih => simp [ih]

@[simp] theorem ends_formula (φ : CNF) : clauseEnds (formulaTokens φ) = φ.length := by
  induction φ with
  | nil => rfl
  | cons c rest ih =>
    change clauseEnds (clauseTokens c ++ formulaTokens rest) = rest.length + 1
    simp [ih, Nat.add_comm]

abbrev BitLiteral := Bool × List Bool

def asBits (l : Literal) : BitLiteral := (l.2, l.1.bits)

def matchesSlot (r j : ℕ) (e : Entry) : Bool := decide (e.row = r ∧ e.slot = j)

def readSlot (word : List Bool) (r j : ℕ) : Option BitLiteral :=
  let records := (scan ⟨0, 0, true⟩ (tokens word)).filterMap id
  (records.find? (matchesSlot r j)).map (fun e => (e.polarity, e.code))

theorem readSlot_encoded (φ : CNF) (r j : ℕ) : readSlot (encodeCNF φ) r j =
    ((φ[r]?).bind (fun C : Clause => C[j]?)).map asBits := by
  let events := scan ⟨0, 0, true⟩ (tokens (encodeCNF φ))
  let regs := events.filterMap id
  have member (e : Entry) : e ∈ regs ↔ some e ∈ events := by
    simp only [regs, List.mem_filterMap, id_eq]
    constructor
    · rintro ⟨o, h, rfl⟩
      exact h
    · exact fun h => ⟨some e, h, rfl⟩
  change (regs.find? (matchesSlot r j)).map (fun e => (e.polarity, e.code)) = _
  cases query : regs.find? (matchesSlot r j) with
  | none =>
    cases literal : ((φ[r]?).bind (fun C : Clause => C[j]?)) with
    | none => rfl
    | some l =>
      obtain ⟨C, hc, hl⟩ := Option.bind_eq_some_iff.mp literal
      let e := entry r j l
      have hit : e ∈ regs := (member e).mpr ((mem_scan_encodeCNF φ).mpr ⟨C, l, hc, hl, rfl, rfl⟩)
      have miss := List.find?_eq_none.mp query e hit
      exact (miss (by simp [matchesSlot, e, entry])).elim
  | some e =>
    have inEvents : some e ∈ events := (member e).mp (List.mem_of_find?_eq_some query)
    have atSlot : e.row = r ∧ e.slot = j := by
      simpa [matchesSlot] using List.find?_some query
    obtain ⟨C, l, hc, hl, hp, hv⟩ := (mem_scan_encodeCNF φ).mp inEvents
    rw [atSlot.1] at hc
    rw [atSlot.2] at hl
    simp [hc, hl, hp, hv, asBits]

def readVertex {m : ℕ} (word : List Bool) (v : Fin (m * 3)) : Option BitLiteral :=
  if clauseEnds (tokens word) ≤ (block v).val then
    (([(0, false), (0, true)] : Clause)[(slotNumber v).val]?).map asBits
  else readSlot word (block v).val (slotNumber v).val

theorem readVertex_encoded {m : ℕ} (φ : CNF) (v : Fin (m * 3)) :
    readVertex (encodeCNF φ) v = (literalAt φ v).map asBits := by
  unfold readVertex
  rw [tokens_encodeCNF, ends_formula]
  by_cases absent : φ.length ≤ (block v).val
  · simp [absent, literalAt, clauseAt]
  · have found := List.getElem?_eq_getElem (l := φ) (Nat.lt_of_not_ge absent)
    simp [absent, literalAt, clauseAt, readSlot_encoded, found]

def agree : Option BitLiteral → Option BitLiteral → Prop
  | some a, some b => a.2 = b.2 → a.1 = b.1
  | _, _ => False

instance agree_decidable (a b : Option BitLiteral) : Decidable (agree a b) := by
  cases a <;> cases b <;> simp only [agree] <;> infer_instance

theorem agree_asBits (a b : Option Literal) : agree (a.map asBits) (b.map asBits) ↔ optionAgree a b := by
  cases a with
  | none => cases b <;> rfl
  | some l =>
    cases b with
    | none => rfl
    | some r =>
      constructor
      · intro h same
        exact h (congrArg Nat.bits same)
      · intro h same
        exact h (PEqualNP.Library.SearchHelpers.bits_injective same)

def edgeMask (word : List Bool) : Edge ((word.length + 2) * 3) → Bool := fun e =>
  CanonicalGuard.valid word && decide (block e.val.1 ≠ block e.val.2 ∧
    agree (readVertex word e.val.1) (readVertex word e.val.2))

private theorem constantFalse_has_no_clique {m : ℕ} (many : 2 ≤ m) :
    ¬ ∃ S : Fin (m * 3) → Bool, IsClique (quota m) (fun _ => false) S := by
  rintro ⟨S, h⟩
  have enough : 1 < (Selected S).card := by
    rw [h.1]
    exact many
  obtain ⟨u, hu, v, hv, ne⟩ := Finset.one_lt_card.mp enough
  have chooseU : S u = true := (Finset.mem_filter.mp hu).2
  have chooseV : S v = true := (Finset.mem_filter.mp hv).2
  rcases lt_or_gt_of_ne ne with early | late
  · have impossible : (false : Bool) = true := h.2 ⟨(u, v), early⟩ chooseU chooseV
    cases impossible
  · have impossible : (false : Bool) = true := h.2 ⟨(v, u), late⟩ chooseV chooseU
    cases impossible

theorem edgeMask_encoded (φ : CNF) (width : IsKCNF 3 φ) : edgeMask (encodeCNF φ) =
    (graph (m := (encodeCNF φ).length + 2) φ) := by
  have valid : CanonicalGuard.valid (encodeCNF φ) = true := (CanonicalGuard.valid_iff _).mpr ⟨φ, rfl, width⟩
  funext e
  rw [Bool.eq_iff_iff]
  simp [edgeMask, valid, readVertex_encoded, graph, agree_asBits]

/-- The raw-bit scanner and the canonical validity check yield a total
reduction with the same number of vertices and target for every input length. -/
theorem ksat3_iff_edgeMask (word : List Bool) : word ∈ KSAT 3 ↔
    ∃ S : Fin ((word.length + 2) * 3) → Bool,
      IsClique (quota (word.length + 2)) (edgeMask word) S := by
  by_cases accepted : CanonicalGuard.valid word = true
  · obtain ⟨φ, enc, narrow⟩ := (CanonicalGuard.valid_iff word).mp accepted
    subst word
    rw [edgeMask_encoded φ narrow]
    exact ksat3_iff_padded rfl narrow
  · have noSat : word ∉ KSAT 3 := by
      rintro ⟨φ, width, enc, _⟩
      exact accepted ((CanonicalGuard.valid_iff word).mpr ⟨φ, enc, width⟩)
    have noClique : ¬ ∃ S : Fin ((word.length + 2) * 3) → Bool,
        IsClique (quota (word.length + 2)) (edgeMask word) S := by
      have dead : CanonicalGuard.valid word = false := Bool.eq_false_of_not_eq_true accepted
      have zeroMask : edgeMask word = (fun _ => false) := by
        funext e
        simp [edgeMask, dead]
      rw [zeroMask]
      exact constantFalse_has_no_clique (m := word.length + 2) (by omega)
    exact ⟨fun h => (noSat h).elim, fun h => (noClique h).elim⟩

end PEqualNP.PaddedClique.RawCliqueGraph
