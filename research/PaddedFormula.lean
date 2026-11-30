import BooleanCliqueProbe
import PEqualNP.Library.L026

namespace PEqualNP.PaddedClique

open PEqualNP.Search
open PEqualNP.MonotoneMatching (Edge Selected IsClique)

def slots (m : ℕ) : Fin (m * 3) ≃ Fin m × Fin 3 := finProdFinEquiv.symm

def block {m : ℕ} (v : Fin (m * 3)) : Fin m := (slots m v).1

def slotNumber {m : ℕ} (v : Fin (m * 3)) : Fin 3 := (slots m v).2

def quota (m : ℕ) : Fin (m * 3 + 1) := ⟨m, by omega⟩

/-- Blocks after the last actual clause are filled by a two-literal tautology. -/
def clauseAt {m : ℕ} (φ : CNF) (i : Fin m) : Clause :=
  (φ[i.val]?).getD [(0, false), (0, true)]

def literalAt {m : ℕ} (φ : CNF) (v : Fin (m * 3)) : Option Literal :=
  (clauseAt φ (block v))[(slotNumber v).val]?

def optionAgree : Option Literal → Option Literal → Prop
  | some a, some b => a.1 = b.1 → a.2 = b.2
  | _, _ => False

instance optionAgree_decidable (a b : Option Literal) : Decidable (optionAgree a b) := by
  cases a <;> cases b <;> simp only [optionAgree] <;> infer_instance

/-- Two genuine literal slots are joined when they are in different blocks
and do not demand opposite values of the same variable. -/
def graph {m : ℕ} (φ : CNF) : Edge (m * 3) → Bool :=
  fun e => decide (block e.val.1 ≠ block e.val.2 ∧
    optionAgree (literalAt φ e.val.1) (literalAt φ e.val.2))

private theorem optionAgree_symm {a b : Option Literal} (h : optionAgree a b) : optionAgree b a := by
  cases a <;> cases b <;> simp [optionAgree] at *
  exact fun eq => (h eq.symm).symm

private theorem optionAgree_present {a b : Option Literal} (h : optionAgree a b) :
    ∃ l, a = some l := by
  cases a with
  | none => cases b <;> simp [optionAgree] at h
  | some a => exact ⟨a, rfl⟩

private theorem clique_pair {m : ℕ} {φ : CNF} {S : Fin (m * 3) → Bool}
    (clique : IsClique (quota m) (graph φ) S) {u v : Fin (m * 3)}
    (su : S u = true) (sv : S v = true) (ne : u ≠ v) :
    block u ≠ block v ∧ optionAgree (literalAt φ u) (literalAt φ v) := by
  rcases lt_or_gt_of_ne ne with earlier | later
  · exact of_decide_eq_true (clique.2 ⟨(u, v), earlier⟩ su sv)
  · have reverse : block v ≠ block u ∧ optionAgree (literalAt φ v) (literalAt φ u) :=
      of_decide_eq_true (clique.2 ⟨(v, u), later⟩ sv su)
    exact ⟨Ne.symm reverse.1, optionAgree_symm reverse.2⟩

private theorem clauseAt_width {m : ℕ} {φ : CNF} (width : IsKCNF 3 φ) (i : Fin m) :
    (clauseAt φ i).length ≤ 3 := by
  cases found : φ[i.val]? with
  | none => simp [clauseAt, found]
  | some c => simpa [clauseAt, found] using width c (List.mem_of_getElem? found)

private theorem clauseAt_true {m : ℕ} {φ : CNF} {σ : Assignment} (sat : CNF.eval σ φ = true)
    (i : Fin m) : ∃ l ∈ clauseAt φ i, σ l.1 = l.2 := by
  cases found : φ[i.val]? with
  | none =>
    refine ⟨(0, σ 0), ?_, rfl⟩
    cases σ 0 <;> simp [clauseAt, found]
  | some c =>
    have all : ∀ c ∈ φ, Clause.eval σ c = true := by
      simpa only [CNF.eval, List.all_eq_true] using sat
    have good : Clause.eval σ c = true := all c (List.mem_of_getElem? found)
    obtain ⟨l, mem, trueLit⟩ := List.any_eq_true.mp good
    exact ⟨l, by simpa [clauseAt, found] using mem, by simpa [Literal.eval] using trueLit⟩

private theorem choose_true_slot {m : ℕ} {φ : CNF} {σ : Assignment}
    (width : IsKCNF 3 φ) (sat : CNF.eval σ φ = true) (i : Fin m) :
    ∃ j : Fin 3, ∃ l, literalAt φ ((slots m).symm (i, j)) = some l ∧ σ l.1 = l.2 := by
  obtain ⟨l, member, good⟩ := clauseAt_true sat i
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp member
  let u : Fin 3 := ⟨j, hj.trans_le (clauseAt_width width i)⟩
  have read : (clauseAt φ i)[u.val]? = some l := by
    rw [List.getElem?_eq_getElem hj, heq]
  exact ⟨u, l, by simpa [literalAt, block, slotNumber] using read, good⟩

theorem clique_of_satisfiable {m : ℕ} {φ : CNF} (width : IsKCNF 3 φ) (sat : Satisfiable φ) :
    ∃ S : Fin (m * 3) → Bool, IsClique (quota m) (graph φ) S := by
  classical
  obtain ⟨σ, valid⟩ := sat
  choose j l atSlot litTrue using fun i : Fin m => choose_true_slot width valid i
  let pick (i : Fin m) : Fin (m * 3) := (slots m).symm (i, j i)
  have pickBlock (i : Fin m) : block (pick i) = i := by simp [block, pick]
  have pickLiteral (i : Fin m) : literalAt φ (pick i) = some (l i) := atSlot i
  have injective : Function.Injective pick := by
    intro i j eq
    simpa only [pickBlock] using congrArg (@block m) eq
  let used : Finset (Fin (m * 3)) := Finset.univ.image pick
  let S (v : Fin (m * 3)) : Bool := decide (v ∈ used)
  have selected : Selected S = used := by ext v; simp [Selected, S]
  refine ⟨S, ?_, ?_⟩
  · rw [selected]
    change (Finset.univ.image pick).card = m
    rw [Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_fin]
  · intro e left right
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (show e.val.1 ∈ used from of_decide_eq_true left)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (show e.val.2 ∈ used from of_decide_eq_true right)
    have different : i ≠ j := by
      intro eq
      exact (ne_of_lt e.property) (hi.symm.trans ((congrArg pick eq).trans hj))
    simp only [graph, decide_eq_true_eq, ← hi, ← hj, pickBlock, pickLiteral, optionAgree]
    exact ⟨different, fun eq => (litTrue i).symm.trans ((congrArg σ eq).trans (litTrue j))⟩

theorem satisfiable_of_clique {m : ℕ} {φ : CNF} (many : 2 ≤ m) (room : φ.length ≤ m)
    (found : ∃ S : Fin (m * 3) → Bool, IsClique (quota m) (graph φ) S) : Satisfiable φ := by
  classical
  obtain ⟨S, clique⟩ := found
  have inj : Set.InjOn (@block m) (Selected S) := by
    intro u hu v hv same
    by_contra ne
    exact (clique_pair clique (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 ne).1 same
  have covers : (Selected S).image (@block m) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injOn inj]
    exact clique.1.ge
  have useBlock (i : Fin m) : ∃ v, v ∈ Selected S ∧ block v = i := by
    apply Finset.mem_image.mp
    simp [covers]
  choose pick picked pickBlock using useBlock
  have pickedTrue (i : Fin m) : S (pick i) = true := (Finset.mem_filter.mp (picked i)).2
  have different {i j : Fin m} (ne : i ≠ j) : pick i ≠ pick j := by
    intro eq
    apply ne
    simpa only [pickBlock] using congrArg (@block m) eq
  have other (i : Fin m) : ∃ j : Fin m, i ≠ j := by
    by_cases zero : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro same
      have value := congrArg Fin.val same
      change i.val = 1 at value
      omega
    · exact ⟨⟨0, by omega⟩, fun same => zero (congrArg Fin.val same)⟩
  have hasLiteral (i : Fin m) : ∃ l, literalAt φ (pick i) = some l := by
    obtain ⟨j, ne⟩ := other i
    exact optionAgree_present
      ((clique_pair clique (pickedTrue i) (pickedTrue j) (different ne)).2)
  choose lit known using hasLiteral
  have consistent (i j : Fin m) (eq : (lit i).1 = (lit j).1) : (lit i).2 = (lit j).2 := by
    by_cases same : i = j
    · subst j
      rfl
    · have agreeing := (clique_pair clique (pickedTrue i) (pickedTrue j) (different same)).2
      rw [known i, known j] at agreeing
      exact agreeing eq
  let σ (v : ℕ) : Bool := decide (∃ i : Fin m, (lit i).1 = v ∧ (lit i).2 = true)
  have trueLit (i : Fin m) : σ (lit i).1 = (lit i).2 := by
    cases state : (lit i).2 with
    | false =>
      apply decide_eq_false
      rintro ⟨j, eq, yes⟩
      have same := consistent j i eq
      simp [state, yes] at same
    | true => exact decide_eq_true ⟨i, rfl, state⟩
  have memLiteral (i : Fin m) : lit i ∈ clauseAt φ i := by
    have h := known i
    unfold literalAt at h
    rw [pickBlock i] at h
    exact List.mem_of_getElem? h
  refine ⟨σ, ?_⟩
  unfold CNF.eval
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨i, hi, ec⟩ := List.mem_iff_getElem.mp hc
  let j : Fin m := ⟨i, hi.trans_le room⟩
  have read : φ[j.val]? = some c := by
    rw [List.getElem?_eq_getElem hi, ec]
  have atClause : clauseAt φ j = c := by
    simp [clauseAt, read]
  exact List.any_eq_true.mpr ⟨lit j, atClause ▸ memLiteral j, by simp [Literal.eval, trueLit j]⟩

theorem clique_iff_satisfiable {m : ℕ} {φ : CNF}
    (many : 2 ≤ m) (room : φ.length ≤ m) (width : IsKCNF 3 φ) :
    (∃ S : Fin (m * 3) → Bool, IsClique (quota m) (graph φ) S) ↔ Satisfiable φ :=
  ⟨satisfiable_of_clique many room, clique_of_satisfiable width⟩

theorem clauseCount_le_encoded_length (φ : CNF) : φ.length ≤ (encodeCNF φ).length := by
  induction φ with
  | nil => simp [encodeCNF]
  | cons c rest ih =>
    have one : 1 ≤ (encodeClause c).length := by simp [encodeClause]
    change rest.length + 1 ≤ ((encodeClause c) ++ encodeCNF rest).length
    rw [List.length_append]
    omega

/-- The actual word-language predicate of project theorem L032 is tested by
the fixed size and fixed quota selected from the word's length. -/
theorem ksat3_iff_padded {word : List Bool} {φ : CNF} (encode : encodeCNF φ = word)
    (width : IsKCNF 3 φ) : word ∈ KSAT 3 ↔
      ∃ S : Fin ((word.length + 2) * 3) → Bool,
        IsClique (quota (word.length + 2)) (graph φ) S := by
  have room : φ.length ≤ word.length + 2 := by
    have base := clauseCount_le_encoded_length φ
    rw [encode] at base
    omega
  have equivalence := clique_iff_satisfiable (by omega : 2 ≤ word.length + 2) room width
  constructor
  · rintro ⟨ψ, _, he, hs⟩
    have same : ψ = φ := PEqualNP.Library.L026 (he.trans encode.symm)
    exact equivalence.mpr (same ▸ hs)
  · exact fun hc => ⟨φ, width, encode, equivalence.mp hc⟩

def graphOfDecoding (decode : List Bool → Option CNF) (word : List Bool) :
    Edge ((word.length + 2) * 3) → Bool := graph ((decode word).getD [[]])

/-- A correct decoder makes the graph map a total reduction, including malformed
words, which are sent to a graph of an unsatisfiable formula. -/
theorem ksat3_iff_graphOfDecoding (decode : List Bool → Option CNF)
    (spec : ∀ word φ, decode word = some φ ↔ encodeCNF φ = word ∧ IsKCNF 3 φ)
    (word : List Bool) : word ∈ KSAT 3 ↔
      ∃ S : Fin ((word.length + 2) * 3) → Bool,
        IsClique (quota (word.length + 2)) (graphOfDecoding decode word) S := by
  cases read : decode word with
  | some φ =>
    obtain ⟨enc, width⟩ := (spec word φ).mp read
    simpa [graphOfDecoding, read] using ksat3_iff_padded enc width
  | none =>
    have reject : word ∉ KSAT 3 := by
      rintro ⟨φ, width, enc, _⟩
      have bad := (spec word φ).mpr ⟨enc, width⟩
      rw [read] at bad
      contradiction
    have rejectClique : ¬ ∃ S : Fin ((word.length + 2) * 3) → Bool,
        IsClique (quota (word.length + 2)) (graphOfDecoding decode word) S := by
      intro claim
      have falseSat : Satisfiable ([[]] : CNF) :=
        satisfiable_of_clique (m := word.length + 2) (by omega) (by simp)
          (by simpa [graphOfDecoding, read] using claim)
      obtain ⟨σ, falseEval⟩ := falseSat
      simp [CNF.eval, Clause.eval] at falseEval
    exact ⟨fun h => (reject h).elim, fun h => (rejectClique h).elim⟩

end PEqualNP.PaddedClique
