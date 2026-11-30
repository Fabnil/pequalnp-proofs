import KSATCliqueCircuits
import DistanceCode

namespace PEqualNP.PaddedClique.CodeCliqueCNF

open PEqualNP.MonotoneMatching (Edge IsClique Selected)
open PEqualNP.MonotoneMatching.Cardinality (Holds literalCount prefixCount)
open PEqualNP.MonotoneMatching
open PEqualNP.SparseTriples (Formula Satisfies Slot Occurrence owner occurrences)

abbrev edges (n : ℕ) := Fintype.card (Edge n)

abbrev Var (n c : ℕ) :=
  Edge n ⊕ (Fin n ⊕ ((Fin (n+1) × Fin (n+2)) ⊕ (Fin c × Fin (edges n+1))))

abbrev CNF (V : Type) := List (List (V × Bool))

def edgeVar {n c} (e : Edge n) : Var n c := .inl e
def selectVar {n c} (i : Fin n) : Var n c := .inr (.inl i)
def countVar {n c} (i : Fin (n+1)) (j : Fin (n+2)) : Var n c := .inr (.inr (.inl (i,j)))
def parityVar {n c} (r : Fin c) (i : Fin (edges n+1)) : Var n c := .inr (.inr (.inr (r,i)))
def outputVar {n c} (r : Fin c) : Var n c := parityVar r 0

noncomputable def edgeAt {n} (i : Fin (edges n)) : Edge n := (Fintype.equivFin (Edge n)).symm i

private def blocks {V : Type} {d : ℕ} (f : Fin d → CNF V) : CNF V := (List.ofFn f).flatten

private theorem holds_blocks {V : Type} {d : ℕ} (Y : V → Bool) (f : Fin d → CNF V) :
    Holds Y (blocks f) ↔ ∀ i, Holds Y (f i) := by
  constructor
  · intro all i C hC
    exact all C (List.mem_flatten.mpr ⟨f i, List.mem_ofFn.mpr ⟨i,rfl⟩, hC⟩)
  · intro all C hC
    obtain ⟨part, hp, hm⟩ := List.mem_flatten.mp hC
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact all i C hm

private def oneClause {n c} (e : Edge n) : CNF (Var n c) :=
  [[(selectVar e.val.1,false),(selectVar e.val.2,false),(edgeVar e,true)]]

private theorem holds_edgeClause {n c} (Y : Var n c → Bool) (e : Edge n) :
    Holds Y (oneClause e) ↔
      (Y (selectVar e.val.1) = true → Y (selectVar e.val.2) = true → Y (edgeVar e) = true) := by
  simp only [oneClause, Cardinality.holds_cons, Cardinality.literal_exists_cons]
  cases h₁ : Y (selectVar e.val.1) <;> cases h₂ : Y (selectVar e.val.2) <;>
    cases he : Y (edgeVar e) <;> simp_all [Holds]

private noncomputable def edgeCNF (n c : ℕ) : CNF (Var n c) :=
  blocks fun j : Fin (edges n) => oneClause (edgeAt j)

private theorem holds_edges {n c} (Y : Var n c → Bool) :
    Holds Y (edgeCNF n c) ↔
      ∀ e : Edge n, Y (selectVar e.val.1) = true → Y (selectVar e.val.2) = true →
        Y (edgeVar e) = true := by
  simp only [edgeCNF, holds_blocks, holds_edgeClause]
  constructor
  · intro all e
    simpa [edgeAt] using all ((Fintype.equivFin (Edge n)) e)
  · intro all i
    exact all (edgeAt i)

-- The four clauses each guard one input pair and keep all three addresses fixed.
private def xorClauses {V : Type} (out a b : V) (coefficient : Bool) : CNF V :=
  [[(a,true),(b,true),(out,false)],
   [(a,true),(b,false),(out,true)],
   [(a,false),(b,true),(out,coefficient)],
   [(a,false),(b,false),(out,!coefficient)]]

private theorem holds_xorClauses {V : Type} (Y : V → Bool) (out a b : V) (coeff : Bool) :
    Holds Y (xorClauses out a b coeff) ↔ Y out = xor (coeff && Y a) (Y b) := by
  simp only [xorClauses, Cardinality.holds_cons, Cardinality.literal_exists_cons]
  cases coeff <;> cases ha : Y a <;> cases hb : Y b <;> cases ho : Y out <;>
    simp_all [Holds]

private noncomputable def parityRow {n c} (A : Fin c → Edge n → Bool) (row : Fin c) :
    CNF (Var n c) :=
  [[(parityVar row (Fin.last (edges n)),false)]] ++
    blocks fun j : Fin (edges n) =>
      xorClauses (parityVar row j.castSucc) (edgeVar (edgeAt j)) (parityVar row j.succ)
        (A row (edgeAt j))

private noncomputable def parityCNF {n c} (A : Fin c → Edge n → Bool) : CNF (Var n c) :=
  blocks (parityRow A)

private theorem holds_parity {n c} (A : Fin c → Edge n → Bool) (Y : Var n c → Bool) :
    Holds Y (parityCNF A) ↔ ∀ row,
      Y (parityVar row (Fin.last (edges n))) = false ∧
      ∀ j : Fin (edges n), Y (parityVar row j.castSucc) =
        xor (A row (edgeAt j) && Y (edgeVar (edgeAt j))) (Y (parityVar row j.succ)) := by
  have unit (row : Fin c) :
      Holds Y [[(parityVar row (Fin.last (edges n)),false)]] ↔
        Y (parityVar row (Fin.last (edges n))) = false := by
    constructor
    · intro ok
      obtain ⟨l, hl, value⟩ := ok [(parityVar row (Fin.last (edges n)),false)] (by simp)
      obtain rfl := List.mem_singleton.mp hl
      exact value
    · intro value C hC
      obtain rfl := List.mem_singleton.mp hC
      exact ⟨(parityVar row (Fin.last (edges n)),false), by simp, value⟩
  simp only [parityCNF, parityRow, holds_blocks, Cardinality.holds_append, unit, holds_xorClauses]

noncomputable def paritySuffix {n c} (A : Fin c → Edge n → Bool) (x : Edge n → Bool)
    (row : Fin c) (i : Fin (edges n+1)) : Bool :=
  ((List.finRange (edges n)).drop i.val).foldr
    (fun j acc => xor (A row (edgeAt j) && x (edgeAt j)) acc) false

noncomputable def code {n c} (A : Fin c → Edge n → Bool) (x : Edge n → Bool)
    (row : Fin c) : Bool :=
  (List.finRange (edges n)).foldr
    (fun j acc => xor (A row (edgeAt j) && x (edgeAt j)) acc) false

theorem code_eq_encoder {n c} (A : Fin c → Edge n → Bool) (x : Edge n → Bool) :
    code A x = DistanceCode.encodeOn A x := rfl

private theorem suffix_last {n c} (A : Fin c → Edge n → Bool) (x : Edge n → Bool)
    (row : Fin c) : paritySuffix A x row (Fin.last (edges n)) = false := by
  have empty : (List.finRange (edges n)).drop (Fin.last (edges n)).val = [] :=
    List.drop_of_length_le (by simp)
  simp only [paritySuffix, empty, List.foldr_nil]

private theorem suffix_step {n c} (A : Fin c → Edge n → Bool) (x : Edge n → Bool)
    (row : Fin c) (j : Fin (edges n)) :
    paritySuffix A x row j.castSucc =
      xor (A row (edgeAt j) && x (edgeAt j)) (paritySuffix A x row j.succ) := by
  have existsCell : j.val < (List.finRange (edges n)).length := by simp
  unfold paritySuffix
  rw [Fin.val_castSucc, List.drop_eq_getElem_cons existsCell]
  simp

private theorem parity_of_model {n c} (A : Fin c → Edge n → Bool) (Y : Var n c → Bool)
    (good : Holds Y (parityCNF A)) (row : Fin c) :
    Y (outputVar row) = code A (Y ∘ edgeVar) row := by
  obtain ⟨last, step⟩ := (holds_parity A Y).mp good row
  have states : ∀ i : Fin (edges n+1), Y (parityVar row i) = paritySuffix A (Y ∘ edgeVar) row i := by
    refine Fin.reverseInduction ?_ ?_
    · rw [last, suffix_last]
    · intro j smaller
      rw [step j, smaller, suffix_step]
      rfl
  simpa [outputVar, paritySuffix, code] using states 0

noncomputable def baseClauses {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    CNF (Var n c) :=
  Cardinality.formula selectVar countVar k ++ edgeCNF n c ++ parityCNF A

private theorem base_iff {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (Y : Var n c → Bool) :
    Holds Y (baseClauses k A) ↔
      Holds Y (Cardinality.formula selectVar countVar k) ∧
      Holds Y (edgeCNF n c) ∧ Holds Y (parityCNF A) := by
  simp only [baseClauses, Cardinality.holds_append, and_assoc]

private theorem clique_of_base {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (Y : Var n c → Bool) (good : Holds Y (baseClauses k A)) :
    IsClique k (Y ∘ edgeVar) (Y ∘ selectVar) := by
  obtain ⟨count, edgesOK, _⟩ := (base_iff k A Y).mp good
  refine ⟨?_, (holds_edges Y).mp edgesOK⟩
  exact (Cardinality.prefixCount_last_eq_card Y selectVar).symm.trans
    ((Cardinality.holds_iff Y selectVar countVar k).mp count).1

noncomputable def fill {n c} (A : Fin c → Edge n → Bool) (x : Edge n → Bool) (y : Fin n → Bool) :
    Var n c → Bool
  | .inl e => x e
  | .inr (.inl i) => y i
  | .inr (.inr (.inl (i,j))) => decide (j.val ≤ prefixCount y id i)
  | .inr (.inr (.inr (row,i))) => paritySuffix A x row i

private theorem fill_holds_base {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (x : Edge n → Bool) (y : Fin n → Bool) (clique : IsClique k x y) :
    Holds (fill A x y) (baseClauses k A) := by
  refine (base_iff k A _).mpr ⟨?_, (holds_edges _).mpr clique.2, ?_⟩
  · apply (Cardinality.holds_iff _ _ _ _).mpr
    refine ⟨?_, fun _ _ => rfl⟩
    rw [Cardinality.prefixCount_last_eq_card]
    exact clique.1
  · apply (holds_parity _ _).mpr
    intro row
    exact ⟨suffix_last A x row, fun j => suffix_step A x row j⟩

abbrev vars (n c : ℕ) := Fintype.card (Var n c)

noncomputable def encodeVar (n c : ℕ) : Var n c ≃ Fin (vars n c) := Fintype.equivFin _

noncomputable def edgePort {n c} (e : Edge n) : Fin (vars n c) :=
  encodeVar n c (edgeVar e)

noncomputable def codePort {n c} (r : Fin c) : Fin (vars n c) :=
  encodeVar n c (outputVar r)

theorem codePort_injective (n c : ℕ) : Function.Injective (codePort (n:=n) (c:=c)) := by
  intro a b same
  have eq := (encodeVar n c).injective same
  simpa [outputVar, parityVar] using eq

noncomputable def copies {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) : ℕ :=
  vars n c + literalCount (baseClauses k A) + 1

private def tautology {n c} (row : Fin c) : List (Var n c × Bool) :=
  [(outputVar row, false), (outputVar row, true)]

private def padding {n c r : ℕ} : CNF (Var n c) :=
  List.ofFn (fun i : Fin (c*r) =>
    tautology (finProdFinEquiv.symm i : Fin c × Fin r).1)

private theorem holds_padding {n c r} (Y : Var n c → Bool) :
    Holds Y (padding (r:=r)) := by
  intro C member
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
  let row := (finProdFinEquiv.symm i : Fin c × Fin r).1
  change ∃ l ∈ tautology row, Y l.1 = l.2
  refine ⟨(outputVar row, Y (outputVar row)), ?_, rfl⟩
  cases Y (outputVar row) <;> simp [tautology]

noncomputable def clauses {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) : CNF (Var n c) :=
  baseClauses k A ++ padding (r:=copies k A)

private theorem holds_clauses {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (Y : Var n c → Bool) :
    Holds Y (clauses k A) ↔ Holds Y (baseClauses k A) := by
  rw [clauses, Cardinality.holds_append, and_iff_left (holds_padding Y)]

noncomputable def lengths {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (h : Fin (clauses k A).length) : ℕ := ((clauses k A).get h).length

noncomputable def formula {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    Formula (vars n c) (clauses k A).length (lengths k A) :=
  fun h j =>
    let l := ((clauses k A).get h).get j
    (encodeVar n c l.1, l.2)

noncomputable def pins (n c : ℕ) : Finset (Fin (vars n c)) :=
  Finset.univ.image edgePort

noncomputable def raw {n c} (Y : Fin (vars n c) → Bool) : Edge n → Bool :=
  Y ∘ edgePort

noncomputable def selection {n c} (Y : Fin (vars n c) → Bool) : Fin n → Bool :=
  fun i => Y (encodeVar n c (selectVar i))

noncomputable def input {n c} (x : Edge n → Bool) : Fin (vars n c) → Bool :=
  fun i =>
    match (encodeVar n c).symm i with
    | .inl e => x e
    | .inr _ => false

@[simp] theorem input_edgePort {n c} (x : Edge n → Bool) (e : Edge n) :
    input (c:=c) x (edgePort e) = x e := by
  simp [input, edgePort, edgeVar]

theorem satisfies_iff {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (U : Finset (Fin (vars n c))) (X Y : Fin (vars n c) → Bool) :
    Satisfies U (formula k A) X Y ↔
      (∀ i ∈ U, Y i = X i) ∧ Holds (Y ∘ encodeVar n c) (clauses k A) := by
  constructor
  · rintro ⟨fixed, sat⟩
    refine ⟨fixed, ?_⟩
    intro C member
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
    obtain ⟨j, truth⟩ := sat ⟨i,hi⟩
    exact ⟨_, List.getElem_mem j.isLt, truth⟩
  · rintro ⟨fixed, sat⟩
    refine ⟨fixed, ?_⟩
    intro h
    obtain ⟨l, mem, truth⟩ := sat ((clauses k A).get h) (List.getElem_mem h.isLt)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
    exact ⟨⟨j,hj⟩, truth⟩

theorem model_clique {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    {U : Finset (Fin (vars n c))} {X Y : Fin (vars n c) → Bool}
    (model : Satisfies U (formula k A) X Y) : IsClique k (raw Y) (selection Y) := by
  have all := ((satisfies_iff k A U X Y).mp model).2
  exact clique_of_base k A _ ((holds_clauses k A _).mp all)

theorem model_code {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    {U : Finset (Fin (vars n c))} {X Y : Fin (vars n c) → Bool}
    (model : Satisfies U (formula k A) X Y) (r : Fin c) :
    Y (codePort r) = code A (raw Y) r := by
  have all := ((satisfies_iff k A U X Y).mp model).2
  have base := (holds_clauses k A _).mp all
  exact parity_of_model A _ ((base_iff k A _).mp base).2.2 r

theorem raw_eq_of_pinned {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    {x : Edge n → Bool} {Y : Fin (vars n c) → Bool}
    (model : Satisfies (pins n c) (formula k A) (input x) Y) : raw Y = x := by
  have pinned := ((satisfies_iff k A _ _ _).mp model).1
  funext e
  exact (pinned (edgePort e) (Finset.mem_image_of_mem _ (Finset.mem_univ e))).trans
    (input_edgePort x e)

theorem accepts_iff_clique {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (x : Edge n → Bool) :
    (∃ Y : Fin (vars n c) → Bool, Satisfies (pins n c) (formula k A) (input x) Y) ↔
      ∃ S : Fin n → Bool, IsClique k x S := by
  constructor
  · rintro ⟨Y, model⟩
    exact ⟨selection Y, (raw_eq_of_pinned k A model) ▸ model_clique k A model⟩
  · rintro ⟨S, clique⟩
    let Y : Fin (vars n c) → Bool := fill A x S ∘ (encodeVar n c).symm
    refine ⟨Y, (satisfies_iff k A _ _ _).mpr ⟨?_, ?_⟩⟩
    · intro i member
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp member
      simp [Y, edgePort, input, edgeVar, fill]
    · have decode : Y ∘ encodeVar n c = fill A x S := by
        funext v
        simp [Y]
      rw [decode]
      exact (holds_clauses k A _).mpr (fill_holds_base k A x S clique)

theorem satisfiable {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    ∃ Y : Fin (vars n c) → Bool, Satisfies ∅ (formula k A) (fun _ => false) Y := by
  classical
  have room : k.val ≤ (Finset.univ : Finset (Fin n)).card := by
    simpa using Nat.le_of_lt_succ k.isLt
  obtain ⟨chosen, _, size⟩ := Finset.exists_subset_card_eq room
  let S : Fin n → Bool := fun i => decide (i ∈ chosen)
  have selected : Selected S = chosen := by
    ext i
    simp [Selected,S]
  have clique : IsClique k (fun _ => true) S := ⟨by rw [selected,size], fun _ _ _ => rfl⟩
  obtain ⟨Y, model⟩ := (accepts_iff_clique k A (fun _ => true)).mpr ⟨S,clique⟩
  exact ⟨Y, by simp, model.2⟩

theorem source_satisfiable {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    ProofComplexity.Satisfiable (ResolutionCover.sourceCNF (formula k A)) := by
  obtain ⟨Y, model⟩ := satisfiable k A
  exact ⟨Y, (ResolutionCover.source_satisfies _ Y).mpr model.2⟩

abbrev Marked {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :=
  Fin c × Fin (copies k A) × Bool

private noncomputable def padIndex {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (p : Fin c × Fin (copies k A)) : Fin (clauses k A).length :=
  let i : Fin (c*copies k A) := finProdFinEquiv p
  ⟨(baseClauses k A).length + i.val, by
    simp [clauses, padding]⟩

private theorem padIndex_injective {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    Function.Injective (padIndex k A) := by
  intro p q same
  apply finProdFinEquiv.injective
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val same)

private theorem get_pad {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (p : Fin c × Fin (copies k A)) :
    (clauses k A).get (padIndex k A p) = tautology p.1 := by
  let i : Fin (c*copies k A) := finProdFinEquiv p
  have cell : i.val < (padding (n:=n) (c:=c) (r:=copies k A)).length := by
    simpa only [padding, List.length_ofFn] using i.isLt
  have moved := List.getElem_append_right' (baseClauses k A) cell
  calc
    (clauses k A).get (padIndex k A p) =
        (padding (n:=n) (c:=c) (r:=copies k A))[i.val]'cell := by
      simpa only [clauses, padIndex, List.get_eq_getElem, Nat.add_comm, i] using moved.symm
    _ = tautology p.1 := by
      simp only [padding, List.getElem_ofFn, i]
      exact congrArg (fun q : Fin c × Fin (copies k A) => tautology (n:=n) q.1)
        (finProdFinEquiv.symm_apply_apply p)

private theorem len_pad {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (p : Fin c × Fin (copies k A)) : lengths k A (padIndex k A p) = 2 :=
  congrArg List.length (get_pad k A p)

private def signSlot (b : Bool) : Fin 2 := if b then 1 else 0

noncomputable def markedOccurrence {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (p : Marked k A) : Occurrence (lengths k A) :=
  ⟨padIndex k A (p.1,p.2.1), Fin.cast (len_pad k A (p.1,p.2.1)).symm (signSlot p.2.2)⟩

private theorem markedOccurrence_injective {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    Function.Injective (markedOccurrence k A) := by
  rintro ⟨a,r,b⟩ ⟨d,s,e⟩ same
  have pair : (a,r) = (d,s) := padIndex_injective k A (congrArg Sigma.fst same)
  have sign : b = e := by
    have index := congrArg (fun o : Occurrence (lengths k A) => o.2.val) same
    change (signSlot b).val = (signSlot e).val at index
    cases b <;> cases e <;> simp [signSlot] at index ⊢
  obtain ⟨head, tail⟩ := Prod.mk.inj pair
  subst d
  subst s
  subst e
  rfl

noncomputable def mark {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    Marked k A ↪ Slot (vars n c) (lengths k A) :=
  ⟨fun p => .inr (markedOccurrence k A p),
    fun _ _ same => markedOccurrence_injective k A (Sum.inr.inj same)⟩

private theorem get_transport {V : Type} {xs ys : List V} (same : xs = ys)
    (i : Fin ys.length) :
    xs.get (Fin.cast (congrArg List.length same).symm i) = ys.get i := by
  cases same
  rfl

theorem marked_literal {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (p : Marked k A) :
    (formula k A) (markedOccurrence k A p).1 (markedOccurrence k A p).2 =
      (codePort p.1,p.2.2) := by
  let o := markedOccurrence k A p
  have read : ((clauses k A).get o.1).get o.2 =
      (tautology p.1).get (signSlot p.2.2) :=
    get_transport (get_pad k A (p.1,p.2.1)) (signSlot p.2.2)
  change (encodeVar n c (((clauses k A).get o.1).get o.2).1,
    (((clauses k A).get o.1).get o.2).2) = _
  rw [read]
  cases h : p.2.2 <;> simp [tautology, signSlot, codePort]

theorem owner_mark {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (p : Marked k A) :
    owner (formula k A) (mark k A p) = codePort p.1 := by
  exact congrArg Prod.fst (marked_literal k A p)

private theorem padding_literals (n c r : ℕ) :
    literalCount (padding (n:=n) (c:=c) (r:=r)) = c*r*2 := by
  unfold literalCount padding
  rw [List.map_ofFn]
  change (List.ofFn fun _ : Fin (c*r) => (2 : ℕ)).sum = _
  rw [List.ofFn_const, List.sum_replicate_nat]

theorem occurrences_eq {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    occurrences (lengths k A) = literalCount (baseClauses k A) + c*copies k A*2 := by
  have sum_length : occurrences (lengths k A) = literalCount (clauses k A) := by
    unfold occurrences literalCount
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map (clauses k A) List.length
  rw [sum_length, clauses, Cardinality.literalCount_append, padding_literals]

theorem slots_le_twice_marked {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (positive : 0<c) :
    SparseTriples.slots (vars n c) (lengths k A) ≤ 2*Fintype.card (Marked k A) := by
  have cMul : copies k A ≤ c*copies k A := by
    simpa only [one_mul] using Nat.mul_le_mul_right (copies k A) (show 1≤c by omega)
  have raw : vars n c + literalCount (baseClauses k A) ≤ copies k A := by simp [copies]
  simp only [SparseTriples.slots, occurrences_eq, Marked, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  rw [show 2*(c*(copies k A*2)) = c*copies k A*4 by ring]
  omega

theorem vars_pos (n c : ℕ) : 0 < vars n c := by
  let : Nonempty (Var n c) := ⟨countVar 0 0⟩
  exact Fintype.card_pos

theorem copies_pos {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) : 0 < copies k A := by
  simp [copies]

theorem edges_le (n : ℕ) : edges n ≤ n*n := by
  simpa using Fintype.card_le_of_injective (fun e : Edge n => e.val) Subtype.val_injective

theorem vars_le (n c : ℕ) : vars n c ≤ 4*(c+1)*(n+1)^2 := by
  have edgeCap : edges n ≤ (n+1)^2 := (edges_le n).trans (by nlinarith)
  have gridCap : n+(n+1)*(n+2) ≤ 3*(n+1)^2 := by nlinarith
  have rowCap : edges n+1 ≤ (n+1)^2 := (Nat.add_le_add_right (edges_le n) 1).trans (by nlinarith)
  calc
    vars n c = edges n+(n+((n+1)*(n+2)+c*(edges n+1))) := by
      simp only [vars, Var, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    _ = edges n+(n+(n+1)*(n+2))+c*(edges n+1) := by ring
    _ ≤ (n+1)^2+3*(n+1)^2+c*(n+1)^2 :=
      Nat.add_le_add (Nat.add_le_add edgeCap gridCap) (Nat.mul_le_mul_left _ rowCap)
    _ = (4+c)*(n+1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private theorem literalCount_flatten {V : Type} (F : List (CNF V)) :
    literalCount F.flatten = (F.map literalCount).sum := by
  induction F with
  | nil => rfl
  | cons h tail ih =>
    change literalCount (h ++ tail.flatten) = literalCount h + (tail.map literalCount).sum
    rw [Cardinality.literalCount_append, ih]

private theorem literalCount_blocks {V : Type} {d q : ℕ} (F : Fin d → CNF V)
    (same : ∀ i, literalCount (F i) = q) :
    literalCount (blocks F) = d*q := by
  rw [blocks, literalCount_flatten, List.map_ofFn,
    show literalCount ∘ F = fun _ => q from funext same, List.ofFn_const, List.sum_replicate_nat]

private theorem edge_literals (n c : ℕ) : literalCount (edgeCNF n c) = edges n*3 := by
  unfold edgeCNF
  exact literalCount_blocks _ (fun _ => rfl)

private theorem parity_literals {n c} (A : Fin c → Edge n → Bool) :
    literalCount (parityCNF A) = c*(1+edges n*12) := by
  unfold parityCNF
  apply literalCount_blocks
  intro row
  rw [parityRow, Cardinality.literalCount_append]
  have tail : literalCount (blocks fun j : Fin (edges n) =>
      xorClauses (parityVar row j.castSucc) (edgeVar (edgeAt j)) (parityVar row j.succ)
        (A row (edgeAt j))) = edges n*12 :=
    literalCount_blocks _ (fun _ => rfl)
  rw [tail]
  rfl

theorem base_literals_le {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    literalCount (baseClauses k A) ≤ 23*(c+1)*(n+1)^2 := by
  have cardCap := Cardinality.literal_count_le (selectVar (c:=c)) countVar k
  have edgeCap : edges n*3 ≤ 3*(n+1)^2 := by
    have e := edges_le n
    nlinarith
  have codeCap : 1+edges n*12 ≤ 13*(n+1)^2 := by
    have e := edges_le n
    nlinarith
  rw [baseClauses, Cardinality.literalCount_append, Cardinality.literalCount_append,
    edge_literals, parity_literals]
  calc
    _ ≤ 20*(n+1)^2 + 3*(n+1)^2 + c*(13*(n+1)^2) :=
      Nat.add_le_add (Nat.add_le_add cardCap edgeCap) (Nat.mul_le_mul_left c codeCap)
    _ = (23+13*c)*(n+1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem copies_le {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    copies k A ≤ 30*(c+1)*(n+1)^2 := by
  let s := (c+1)*(n+1)^2
  have nonzero : 1 ≤ s := by
    change 0 < s
    unfold s
    positivity
  have varBound : vars n c ≤ 4*s := by simpa only [s, Nat.mul_assoc] using vars_le n c
  have baseBound : literalCount (baseClauses k A) ≤ 23*s := by
    simpa only [s, Nat.mul_assoc] using base_literals_le k A
  have cap : copies k A ≤ 30*s := by unfold copies; omega
  simpa only [s, Nat.mul_assoc] using cap

theorem slots_polynomial {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    SparseTriples.slots (vars n c) (lengths k A) ≤ 90*(c+1)^2*(n+1)^2 := by
  have base : vars n c+literalCount (baseClauses k A) ≤ copies k A := by simp [copies]
  calc
    SparseTriples.slots (vars n c) (lengths k A) =
        vars n c+(literalCount (baseClauses k A)+c*copies k A*2) := by
      rw [SparseTriples.slots, occurrences_eq]
    _ ≤ copies k A+c*copies k A*2 := by omega
    _ = (2*c+1)*copies k A := by ring
    _ ≤ (3*(c+1))*(30*(c+1)*(n+1)^2) :=
      Nat.mul_le_mul (show 2*c+1 ≤ 3*(c+1) by omega) (copies_le k A)
    _ = _ := by ring

end PEqualNP.PaddedClique.CodeCliqueCNF

#print axioms PEqualNP.PaddedClique.CodeCliqueCNF.accepts_iff_clique
#print axioms PEqualNP.PaddedClique.CodeCliqueCNF.owner_mark
#print axioms PEqualNP.PaddedClique.CodeCliqueCNF.slots_polynomial
