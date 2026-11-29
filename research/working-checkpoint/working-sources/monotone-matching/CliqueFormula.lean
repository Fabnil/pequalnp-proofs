import SparseBase
import CardinalityCNF

namespace PEqualNP.MonotoneMatching

abbrev Edge (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

def Selected {n : Nat} (S : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => S i = true)

def IsClique {n : Nat} (k : Fin (n+1)) (Z : Edge n → Bool) (S : Fin n → Bool) : Prop :=
  (Selected S).card = k.val ∧ ∀ e : Edge n, S e.val.1 = true → S e.val.2 = true → Z e = true

namespace CliqueFormula

open PEqualNP.SparseTriples (Formula Satisfies occurrences slots)
open Cardinality (Holds prefixCount)

abbrev Var (n : Nat) := Fin n ⊕ ((Fin (n+1) × Fin (n+2)) ⊕ Edge n)

def selected {n : Nat} (i : Fin n) : Var n := .inl i
def state {n : Nat} (i : Fin (n+1)) (j : Fin (n+2)) : Var n := .inr (.inl (i,j))
def used {n : Nat} (e : Edge n) : Var n := .inr (.inr e)

private def edgeClauses {n : Nat} (e : Edge n) : List (List (Var n × Bool)) :=
  [[(used e,false),(selected e.val.1,true)],
   [(used e,false),(selected e.val.2,true)],
   [(used e,true),(selected e.val.1,false),(selected e.val.2,false)]]

private theorem checks_edge {n : Nat} (Y : Var n → Bool) (e : Edge n) :
    Holds Y (edgeClauses e) ↔ Y (used e) = (Y (selected e.val.1) && Y (selected e.val.2)) := by
  simp only [edgeClauses,Cardinality.holds_cons,Cardinality.literal_exists_cons]
  cases l : Y (selected e.val.1) <;> cases r : Y (selected e.val.2) <;>
    cases b : Y (used e) <;> simp_all [Holds]

private noncomputable def edgeList (n : Nat) : List (Edge n) :=
  (Finset.univ : Finset (Edge n)).toList

private theorem edge_mem {n : Nat} (e : Edge n) : e ∈ edgeList n := by
  simp [edgeList]

private noncomputable def edgeCNF (n : Nat) : List (List (Var n × Bool)) :=
  (edgeList n).flatMap edgeClauses

private theorem holds_edges {n : Nat} (Y : Var n → Bool) :
    Holds Y (edgeCNF n) ↔ ∀ e, Y (used e) = (Y (selected e.val.1) && Y (selected e.val.2)) := by
  constructor
  · intro all e
    apply (checks_edge Y e).mp
    intro C hC
    exact all C (List.mem_flatMap.mpr ⟨e,edge_mem e,hC⟩)
  · intro all C hC
    obtain ⟨e,_,inClause⟩ := List.mem_flatMap.mp hC
    exact (checks_edge Y e).mpr (all e) C inClause

noncomputable def clauses (n : Nat) (k : Fin (n+1)) : List (List (Var n × Bool)) :=
  Cardinality.formula selected state k ++ edgeCNF n

theorem holds_clauses {n : Nat} (k : Fin (n+1)) (Y : Var n → Bool) :
    Holds Y (clauses n k) ↔
      prefixCount Y selected (Fin.last n) = k.val ∧
      (∀ i j, Y (state i j) = decide (j.val ≤ prefixCount Y selected i)) ∧
      ∀ e, Y (used e) = (Y (selected e.val.1) && Y (selected e.val.2)) := by
  have split : Holds Y (clauses n k) ↔
      Holds Y (Cardinality.formula selected state k) ∧ Holds Y (edgeCNF n) := by
    exact Cardinality.holds_append Y _ _
  rw [split,Cardinality.holds_iff,holds_edges,and_assoc]

def fill {n : Nat} (S : Fin n → Bool) : Var n → Bool
  | .inl i => S i
  | .inr (.inl (i,j)) => decide (j.val ≤ prefixCount S id i)
  | .inr (.inr e) => S e.val.1 && S e.val.2

private theorem counts_as_selected {n : Nat} (S : Fin n → Bool) :
    prefixCount S id (Fin.last n) = (Selected S).card := by
  exact Cardinality.prefixCount_last_eq_card S id

theorem fill_holds {n : Nat} {k : Fin (n+1)} (S : Fin n → Bool)
    (size : (Selected S).card = k.val) : Holds (fill S) (clauses n k) := by
  apply (holds_clauses k _).mpr
  refine ⟨?_,fun i j => ?_,fun e => rfl⟩
  · change prefixCount S id (Fin.last n) = k.val
    rwa [counts_as_selected]
  · rfl

theorem holds_size {n : Nat} {k : Fin (n+1)} {Y : Var n → Bool}
    (valid : Holds Y (clauses n k)) : (Selected (Y ∘ selected)).card = k.val := by
  rw [←counts_as_selected]
  exact ((holds_clauses k Y).mp valid).1

theorem holds_unique {n : Nat} {k : Fin (n+1)} {Y : Var n → Bool}
    (valid : Holds Y (clauses n k)) : fill (Y ∘ selected) = Y := by
  have forms := (holds_clauses k Y).mp valid
  funext a
  rcases a with i | pair
  · rfl
  · rcases pair with ⟨i,j⟩ | e
    · exact (forms.2.1 i j).symm
    · exact (forms.2.2 e).symm

noncomputable def lengths (n : Nat) (k : Fin (n+1)) (h : Fin (clauses n k).length) : Nat :=
  ((clauses n k).get h).length

noncomputable def encode (n : Nat) : Var n ≃ Fin (Fintype.card (Var n)) :=
  Fintype.equivFin _

noncomputable def formula (n : Nat) (k : Fin (n+1)) :
    Formula (Fintype.card (Var n)) (clauses n k).length (lengths n k) :=
  fun h j =>
    let x := ((clauses n k).get h).get j
    (encode n x.1,x.2)

theorem sat_iff {n : Nat} (k : Fin (n+1)) (X Y : Fin (Fintype.card (Var n)) → Bool) :
    Satisfies ∅ (formula n k) X Y ↔ Holds (Y ∘ encode n) (clauses n k) := by
  unfold Satisfies
  simp only [Finset.notMem_empty, false_implies, implies_true, true_and]
  constructor
  · intro sol C mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨j, hj⟩ := sol ⟨i,hi⟩
    exact ⟨_,List.getElem_mem j.isLt,hj⟩
  · intro sol h
    obtain ⟨x,mem,good⟩ := sol ((clauses n k).get h) (List.getElem_mem h.isLt)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    exact ⟨⟨j,hj⟩,good⟩

theorem vars_le (n : Nat) : Fintype.card (Var n) ≤ 2*(n+1)^2 := by
  have b : Fintype.card (Edge n) ≤ n*n := by
    simpa using Fintype.card_le_of_injective (fun e : Edge n => e.val) Subtype.val_injective
  simp only [Var,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  nlinarith

private theorem edge_literals {n : Nat} (es : List (Edge n)) :
    ((es.flatMap edgeClauses).map List.length).sum = 7*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    simp [edgeClauses,Nat.mul_add,Nat.add_comm]

theorem ell_le (n : Nat) (k : Fin (n+1)) : occurrences (lengths n k) ≤ 18*(n+1)^2 := by
  have c : ((Cardinality.formula (@selected n) (@state n) k).map List.length).sum ≤
      11*(n+1)^2 := by
    change Cardinality.literalCount (Cardinality.formula (@selected n) (@state n) k) ≤ _
    rw [Cardinality.literal_count_eq]
    nlinarith
  have e : Fintype.card (Edge n) ≤ n*n := by
    simpa using Fintype.card_le_of_injective (fun e : Edge n => e.val) Subtype.val_injective
  have sum_length : occurrences (lengths n k) = ((clauses n k).map List.length).sum := by
    unfold occurrences
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map (clauses n k) List.length
  rw [sum_length,clauses,List.map_append,List.sum_append,edgeCNF,edge_literals]
  have eql : (edgeList n).length = Fintype.card (Edge n) := by simp [edgeList]
  rw [eql]
  nlinarith

theorem slots_le (n : Nat) (k : Fin (n+1)) :
    slots (Fintype.card (Var n)) (lengths n k) ≤ 20*(n+1)^2 := by
  unfold slots
  have v := vars_le n
  have ell := ell_le n k
  omega

end CliqueFormula
end PEqualNP.MonotoneMatching
