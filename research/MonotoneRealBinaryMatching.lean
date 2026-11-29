import BinaryApproximateScaledMaxPlusMatching

/-!
# Binary weights and additive error for monotone real matching circuits

The earlier sparse clique CNF and the balanced cover construction give a
fixed board. With each edge-read triple assigned the corresponding input
edge bit and every other triple assigned one, the top weight is attained
exactly on graphs with a clique. Taking r disjoint copies amplifies the
integer gap to r and keeps the degree and girth bounds.

A circuit with absolute error below r/2 yields an exact clique decision after
the input projection and one threshold. The reduction works for fan-in-two
nondecreasing real gates with arbitrary real constants, including scaled
max-plus. The Lean transfer assumes a real monotone CLIQUE lower bound.
-/
namespace PEqualNP.MonotoneMatching.Cardinality

variable {α : Type*} {n : Nat}

def Holds (Y : α → Bool) (F : List (List (α × Bool))) : Prop :=
  ∀ C ∈ F, ∃ x ∈ C, Y x.1 = x.2

def prefixCount (Y : α → Bool) (bit : Fin n → α) (i : Fin (n+1)) : Nat :=
  ∑ r : Fin i.val, if Y (bit ⟨r.val, by have := r.isLt; have := i.isLt; omega⟩) then 1 else 0

@[simp] theorem prefixCount_zero (Y : α → Bool) (bit : Fin n → α) :
    prefixCount Y bit 0 = 0 := by
  simp [prefixCount]

theorem prefixCount_succ (Y : α → Bool) (bit : Fin n → α) (i : Fin n) :
    prefixCount Y bit i.succ = prefixCount Y bit i.castSucc + (if Y (bit i) then 1 else 0) := by
  simp only [prefixCount, Fin.val_succ, Fin.val_castSucc, Fin.sum_univ_castSucc, Fin.val_last]

theorem prefixCount_last_eq_card (Y : α → Bool) (bit : Fin n → α) :
    prefixCount Y bit (Fin.last n) = ((Finset.univ : Finset (Fin n)).filter
      (fun i => Y (bit i) = true)).card := by
  unfold prefixCount
  exact Finset.sum_boole (fun i : Fin n => Y (bit i) = true) Finset.univ

private def recurrence (w a x b : α) : List (List (α × Bool)) :=
  [[(w,false),(a,true),(x,true)],
    [(w,false),(a,true),(b,true)],
    [(a,false),(w,true)],
    [(x,false),(b,false),(w,true)]]

theorem holds_cons (Y : α → Bool) (C : List (α × Bool)) (F : List (List (α × Bool))) :
    Holds Y (C :: F) ↔ (∃ x ∈ C, Y x.1 = x.2) ∧ Holds Y F := by
  exact ⟨fun h => ⟨h C (by simp),fun D hd => h D (by simp [hd])⟩,
    fun ⟨hc,hf⟩ D hd => (List.mem_cons.mp hd).elim (fun eq => eq.symm ▸ hc) (hf D)⟩

theorem literal_exists_cons (Y : α → Bool) (x : α × Bool) (C : List (α × Bool)) :
    (∃ y ∈ x :: C, Y y.1 = y.2) ↔ Y x.1 = x.2 ∨ ∃ y ∈ C, Y y.1 = y.2 := by
  constructor
  · rintro ⟨y,hy,ok⟩
    rcases List.mem_cons.mp hy with rfl | mem
    · exact Or.inl ok
    · exact Or.inr ⟨y,mem,ok⟩
  · rintro (ok | ⟨y,mem,ok⟩)
    · exact ⟨x,by simp,ok⟩
    · exact ⟨y,by simp [mem],ok⟩

private theorem holds_recurrence (Y : α → Bool) (w a x b : α) :
    Holds Y (recurrence w a x b) ↔ Y w = (Y a || (Y x && Y b)) := by
  simp only [recurrence, holds_cons, literal_exists_cons]
  cases hw : Y w <;> cases ha : Y a <;> cases hx : Y x <;> cases hb : Y b <;>
    simp_all [Holds]

private def cell (bit : Fin n → α) (state : Fin (n+1) → Fin (n+2) → α)
    (i : Fin n) (j : Fin (n+1)) : List (List (α × Bool)) :=
  recurrence (state i.succ j.succ) (state i.castSucc j.succ) (bit i)
    (state i.castSucc j.castSucc)

/-- The auxiliary states give all prefix thresholds. The last two units force exactly `k`. -/
def formula (bit : Fin n → α) (state : Fin (n+1) → Fin (n+2) → α) (k : Fin (n+1)) :
    List (List (α × Bool)) :=
  (List.ofFn fun i : Fin (n+1) => [(state i 0,true)]) ++
  (List.ofFn fun j : Fin (n+1) => [(state 0 j.succ,false)]) ++
  (List.ofFn fun i : Fin n => (List.ofFn fun j : Fin (n+1) => cell bit state i j).flatten).flatten ++
  [[(state (Fin.last n) k.castSucc,true)],[(state (Fin.last n) k.succ,false)]]

theorem holds_append (Y : α → Bool) (F G : List (List (α × Bool))) :
    Holds Y (F ++ G) ↔ Holds Y F ∧ Holds Y G := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨f,g⟩ c hc
    exact (List.mem_append.mp hc).elim (f c) (g c)

private theorem holds_unit_vec (Y : α → Bool) {d : Nat} (xs : Fin d → α) (b : Bool) :
    Holds Y (List.ofFn fun i => [(xs i,b)]) ↔ ∀ i, Y (xs i) = b := by
  constructor
  · intro hs i
    have h := hs _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simpa using h
  · intro hs c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨(xs i,b),by simp,hs i⟩

private theorem holds_flatten_vec (Y : α → Bool) {d : Nat} (Fs : Fin d → List (List (α × Bool))) :
    Holds Y (List.ofFn Fs).flatten ↔ ∀ i, Holds Y (Fs i) := by
  constructor
  · intro h i c hc
    exact h c (List.mem_flatten.mpr ⟨Fs i,List.mem_ofFn.mpr ⟨i,rfl⟩,hc⟩)
  · intro h c hc
    obtain ⟨F,hF,mem⟩ := List.mem_flatten.mp hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF
    exact h i c mem

theorem holds_constraints (Y : α → Bool) (bit : Fin n → α)
    (state : Fin (n+1) → Fin (n+2) → α) (k : Fin (n+1)) :
    Holds Y (formula bit state k) ↔
      (∀ i, Y (state i 0) = true) ∧
      (∀ j : Fin (n+1), Y (state 0 j.succ) = false) ∧
      (∀ (i : Fin n) (j : Fin (n+1)),
        Y (state i.succ j.succ) =
          (Y (state i.castSucc j.succ) || (Y (bit i) && Y (state i.castSucc j.castSucc)))) ∧
      Y (state (Fin.last n) k.castSucc) = true ∧ Y (state (Fin.last n) k.succ) = false := by
  have last : Holds Y [[(state (Fin.last n) k.castSucc,true)],[(state (Fin.last n) k.succ,false)]] ↔
      Y (state (Fin.last n) k.castSucc) = true ∧ Y (state (Fin.last n) k.succ) = false := by
    simp [Holds]
  simp only [formula, holds_append, holds_unit_vec, holds_flatten_vec, cell, holds_recurrence,
    last, and_assoc]

private theorem threshold_succ (c j : Nat) (b : Bool) :
    decide (j+1 ≤ c+(if b then 1 else 0)) =
      (decide (j+1 ≤ c) || (b && decide (j ≤ c))) := by
  cases b with
  | false => simp
  | true =>
    apply Bool.eq_iff_iff.mpr
    simp only [ite_true, Bool.true_and, Bool.or_eq_true_iff, decide_eq_true_eq]
    omega

theorem holds_iff (Y : α → Bool) (bit : Fin n → α)
    (state : Fin (n+1) → Fin (n+2) → α) (k : Fin (n+1)) :
    Holds Y (formula bit state k) ↔ prefixCount Y bit (Fin.last n) = k.val ∧
      ∀ i j, Y (state i j) = decide (j.val ≤ prefixCount Y bit i) := by
  rw [holds_constraints]
  constructor
  · rintro ⟨zero,initial,step,hit,next⟩
    have states : ∀ i j, Y (state i j) = decide (j.val ≤ prefixCount Y bit i) := by
      intro i
      induction i using Fin.induction with
      | zero =>
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using zero 0
        · simpa using initial j
      | succ i ih =>
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using zero i.succ
        · rw [step i j, ih j.succ, ih j.castSucc, prefixCount_succ]
          exact (threshold_succ (prefixCount Y bit i.castSucc) j.val (Y (bit i))).symm
    rw [states] at hit next
    have lower : k.val ≤ prefixCount Y bit (Fin.last n) := of_decide_eq_true hit
    have upper : ¬ k.val+1 ≤ prefixCount Y bit (Fin.last n) := of_decide_eq_false next
    exact ⟨by omega,states⟩
  · rintro ⟨exactCount,states⟩
    simp_rw [states]
    refine ⟨fun i => by simp,fun j => by simp,fun i j => ?_,by simp [exactCount]⟩
    rw [prefixCount_succ]
    exact threshold_succ (prefixCount Y bit i.castSucc) j.val (Y (bit i))

def literalCount (F : List (List (α × Bool))) : Nat := (F.map List.length).sum

@[simp] theorem literalCount_append (F G : List (List (α × Bool))) :
    literalCount (F ++ G) = literalCount F + literalCount G := by
  simp [literalCount]

private theorem literalCount_flatten (Fs : List (List (List (α × Bool)))) :
    literalCount Fs.flatten = (Fs.map literalCount).sum := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
    change literalCount (F ++ Fs.flatten) = literalCount F + (Fs.map literalCount).sum
    rw [literalCount_append,ih]

private theorem literalCount_flatten_vec {d c : Nat} (Fs : Fin d → List (List (α × Bool)))
    (h : ∀ i, literalCount (Fs i) = c) : literalCount (List.ofFn Fs).flatten = d*c := by
  rw [literalCount_flatten, List.map_ofFn, show literalCount ∘ Fs = (fun _ => c)
    from funext h, List.ofFn_const, List.sum_replicate_nat]

private theorem literalCount_unit_vec {d : Nat} (xs : Fin d → α) (b : Bool) :
    literalCount (List.ofFn fun i => [(xs i,b)]) = d := by
  unfold literalCount
  rw [List.map_ofFn]
  change (List.ofFn fun _ : Fin d => 1).sum = d
  simp only [List.ofFn_const, List.sum_replicate_nat, Nat.mul_one]

theorem literal_count_eq (bit : Fin n → α) (state : Fin (n+1) → Fin (n+2) → α)
    (k : Fin (n+1)) : literalCount (formula bit state k) = (n+1)+(n+1)+11*n*(n+1)+2 := by
  have all : literalCount
      (List.ofFn fun i : Fin n => (List.ofFn fun j : Fin (n+1) => cell bit state i j).flatten).flatten =
      n*((n+1)*11) :=
    literalCount_flatten_vec _ (fun i => literalCount_flatten_vec _ (fun _ => rfl))
  simp only [formula, literalCount_append, literalCount_unit_vec, all]
  change (n+1)+(n+1)+n*((n+1)*11)+2 = (n+1)+(n+1)+11*n*(n+1)+2
  rw [show n*((n+1)*11) = 11*n*(n+1) by ac_rfl]

theorem literal_count_le (bit : Fin n → α) (state : Fin (n+1) → Fin (n+2) → α)
    (k : Fin (n+1)) : literalCount (formula bit state k) ≤ 20*(n+1)^2 := by
  rw [literal_count_eq]
  have linear : n+1 ≤ (n+1)^2 := by
    have one : 1 ≤ n+1 := Nat.succ_pos n
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right (n+1) one
  have quad : 11*n*(n+1) ≤ 11*(n+1)^2 := by
    rw [Nat.mul_assoc, pow_two]
    exact Nat.mul_le_mul_left 11 (Nat.mul_le_mul_right (n+1) (Nat.le_succ n))
  omega

end PEqualNP.MonotoneMatching.Cardinality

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

namespace PEqualNP.MonotoneMatching

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover (sourceCNF source_satisfies degreeFiber)
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_long
  coverBoard_degree)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF trimBoard trim_subset noShort_trim
  degree_trim incident requiredLabels mem_requiredLabels card_requiredLabels tap tap_injective
  trim_full_of_source_sat perfect_reads_source_of_sat source_lifts_perfect)
open PEqualNP.SparseTriples (slots budget)
open PEqualNP.SparseDegree (count)
open CliqueFormula (Var encode used selected clauses lengths formula fill)

variable {n : Nat}

private theorem source_holds_iff (k : Fin (n+1)) (α : Fin (Fintype.card (Var n)) → Bool) :
    Satisfies α (sourceCNF (formula n k)) ↔ Cardinality.Holds (α ∘ encode n) (clauses n k) := by
  constructor
  · intro sat
    exact (CliqueFormula.sat_iff k (fun _ => false) α).mp
      ⟨by simp, (source_satisfies _ _).mp sat⟩
  · intro hold
    exact (source_satisfies _ _).mpr ((CliqueFormula.sat_iff k (fun _ => false) α).mpr hold).2

private theorem fill_source (k : Fin (n+1)) (S : Fin n → Bool) (card : (Selected S).card = k.val) :
    Satisfies (fill S ∘ (encode n).symm) (sourceCNF (formula n k)) := by
  apply (source_holds_iff k _).mpr
  have compose : (fill S ∘ (encode n).symm) ∘ encode n = fill S := by
    funext x
    simp
  rw [compose]
  exact CliqueFormula.fill_holds S card

private theorem source_sat (k : Fin (n+1)) : Satisfiable (sourceCNF (formula n k)) := by
  have room : k.val ≤ (Finset.univ : Finset (Fin n)).card := by
    simpa using Nat.le_of_lt_succ k.isLt
  obtain ⟨A, _, card⟩ := Finset.exists_subset_card_eq room
  let S : Fin n → Bool := fun i => decide (i ∈ A)
  have same : Selected S = A := by
    ext i
    simp [Selected, S]
  exact ⟨_, fill_source k S (by rwa [same])⟩

private noncomputable def weights {V : Type} (mark : Edge n ↪ V) (t : V) : Bool ⊕ Edge n := by
  classical
  exact if h : ∃ e, mark e = t then .inr (Classical.choose h) else .inl true

private theorem weights_mark {V : Type} (mark : Edge n ↪ V) (e : Edge n) :
    weights mark (mark e) = .inr e := by
  unfold weights
  have present : ∃ d, mark d = mark e := ⟨e, rfl⟩
  rw [dite_eq_left present]
  exact congrArg Sum.inr (mark.injective (Classical.choose_spec present))

private theorem permits_iff {V : Type} (mark : Edge n ↪ V) (flags : V → Bool) (Z : Edge n → Bool) :
    (∀ t, flags t = true → (weights mark t).elim id Z = true) ↔
      ∀ e, flags (mark e) = true → Z e = true := by
  constructor
  · intro all e chosen
    simpa only [weights_mark, Sum.elim_inr] using all (mark e) chosen
  · intro edge t chosen
    by_cases present : ∃ e, mark e = t
    · obtain ⟨e, rfl⟩ := present
      simpa only [weights_mark, Sum.elim_inr] using edge e chosen
    · simp [weights, present]

/-- Enabling the marked row of each present edge realizes the clique predicate on a
balanced perfect cover board of degree three and prescribed incidence girth. -/
theorem clique_weight_board (k : Fin (n+1)) (h : Nat) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (w : ↥B → Bool ⊕ Edge n) (q : Nat),
      Fintype.card (Edge n) ≤ B.card ∧ B.card ≤ 5880*2^h*(n+1)^2 ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ Z : Edge n → Bool,
        (∃ flags, Satisfies flags (perfectCNF B) ∧
          ∀ t, flags t = true → (w t).elim id Z = true) ↔ ∃ S, IsClique k Z S := by
  let v := Fintype.card (Var n)
  let F := formula n k
  obtain ⟨α, satα⟩ := source_sat k
  have sat : Satisfiable (sourceCNF F) := ⟨α, satα⟩
  have positive (j : Fin (clauses n k).length) : 0 < lengths n k j := by
    obtain ⟨a, _⟩ := (source_satisfies F α).mp satα j
    exact Nat.zero_lt_of_lt a.isLt
  obtain ⟨s, hs, switchSize, ⟨K⟩⟩ := switch_exists h hTwo
  let B := trimBoard (coverBoard hs K F) (coverDemand s F)
  let q := budget v (lengths n k) + 3*s*count ∅ F
  have vpos : 0 < v := by
    dsimp only [v]
    simp only [Var, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    positivity
  have qpos : 0 < q := by
    unfold q budget slots
    omega
  have full : ∀ p, incident B p ↔ coverDemand s F p := trim_full_of_source_sat hs K F sat
  have balanced (i : Fin 3) : (B.image (fun t => t i)).card = q := by
    have same : B.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have size : B.card ≤ 5880*2^h*(n+1)^2 := by
    have switchBound : 6*s+1 ≤ 49*2^h := by
      have powPos : 0 < (2 : Nat)^h := by positivity
      omega
    have raw : count ∅ F ≤ 6 * slots v (lengths n k) := PEqualNP.SparseTriples.board_card ∅ F
    have rowBound : count ∅ F ≤ 6*(20*(n+1)^2) :=
      raw.trans (Nat.mul_le_mul_left 6 (CliqueFormula.slots_le n k))
    calc
      B.card ≤ (coverBoard hs K F).card := Finset.card_le_card (trim_subset _ _)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs K F
      _ ≤ (49*2^h)*(6*(20*(n+1)^2)) := Nat.mul_le_mul switchBound rowBound
      _ = _ := by ring
  let mark : Edge n ↪ ↥B :=
    ⟨fun e => tap hs K F (encode n (used e)), fun e d eq => by
      have same := (encode n).injective (tap_injective hs K F eq)
      simpa [used] using same⟩
  have lower : Fintype.card (Edge n) ≤ B.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective mark mark.injective
  obtain ⟨someFlags, isCover, _⟩ := source_lifts_perfect hs K F α satα
  refine ⟨B, weights mark, q, lower, size, noShort_trim (coverBoard_long hs K F) (coverDemand s F),
    degree_trim _ _ (coverBoard_degree hs K F), ⟨someFlags, isCover⟩, qpos, balanced, fun Z => ?_⟩
  constructor
  · rintro ⟨flags, valid, permitted⟩
    let Y : Fin v → Bool := fun i => flags (tap hs K F i)
    have source : Satisfies Y (sourceCNF F) := perfect_reads_source_of_sat hs K F sat flags valid
    have hold := (source_holds_iff k Y).mp source
    refine ⟨(Y ∘ encode n) ∘ selected, CliqueFormula.holds_size hold, fun e le re => ?_⟩
    have useEdge := ((CliqueFormula.holds_clauses k _).mp hold).2.2 e
    have chosen : flags (mark e) = true :=
      useEdge.trans (Bool.and_eq_true_iff.mpr ⟨le, re⟩)
    exact (permits_iff mark flags Z).mp permitted e chosen
  · rintro ⟨S, clique⟩
    let Y := fill S ∘ (encode n).symm
    obtain ⟨flags, valid, reads⟩ := source_lifts_perfect hs K F Y (fill_source k S clique.1)
    refine ⟨flags, valid, (permits_iff mark flags Z).mpr fun e chosen => ?_⟩
    have markedTrue : Y (encode n (used e)) = true :=
      (reads (encode n (used e))).symm.trans chosen
    have both : (S e.val.1 && S e.val.2) = true := by
      simpa only [Y, Function.comp_apply, Equiv.symm_apply_apply, fill, used] using markedTrue
    obtain ⟨le, re⟩ := Bool.and_eq_true_iff.mp both
    exact clique.2 e le re

end PEqualNP.MonotoneMatching

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.Outside.L_meta_61145 (NoShort)

private def copyTriple (r : ℕ) : (Fin r × Triple) ↪ Triple where
  toFun p i := Nat.pair p.1.val (p.2 i)
  inj' := by
    intro p q same
    have labels (i : Fin 3) : p.1.val = q.1.val ∧ p.2 i = q.2 i :=
      Nat.pair_eq_pair.mp (congrFun same i)
    exact Prod.ext (Fin.ext (labels 0).1) (funext fun i => (labels i).2)

/-- Each label records the copy number and its original value. -/
def matchingCopies (r : ℕ) (B : Finset Triple) : Finset Triple :=
  (Finset.univ ×ˢ B).map (copyTriple r)

private theorem mem_matchingCopies {r : ℕ} {B : Finset Triple} {t : Triple} :
    t ∈ matchingCopies r B ↔ ∃ l : Fin r, ∃ u ∈ B, copyTriple r (l, u) = t := by
  simp only [matchingCopies, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨l, u⟩, hu, h⟩
    exact ⟨l, u, hu, h⟩
  · rintro ⟨l, u, hu, h⟩
    exact ⟨(l, u), hu, h⟩

/-- The rows of the copied board are exactly the pairs of a copy number and an original row. -/
noncomputable def copyRows (r : ℕ) (B : Finset Triple) : (Fin r × ↥B) ≃ ↥(matchingCopies r B) :=
  Equiv.ofBijective (fun p => ⟨copyTriple r (p.1, p.2.val),
    mem_matchingCopies.mpr ⟨p.1, p.2.val, p.2.property, rfl⟩⟩) (by
    constructor
    · intro p q h
      have same := (copyTriple r).injective (congrArg Subtype.val h)
      have layers := congrArg (fun x : Fin r × Triple => x.1) same
      exact Prod.ext layers
        (Subtype.ext (congrArg (fun x : Fin r × Triple => x.2) same))
    · intro u
      obtain ⟨l, t, ht, eq⟩ := mem_matchingCopies.mp u.property
      exact ⟨(l, ⟨t, ht⟩), Subtype.ext eq⟩)

@[simp] theorem copyRows_apply (r : ℕ) (B : Finset Triple) (p : Fin r × ↥B) (i : Fin 3) :
    (copyRows r B p).val i = Nat.pair p.1.val (p.2.val i) := rfl

theorem card_matchingCopies (r : ℕ) (B : Finset Triple) : (matchingCopies r B).card = r*B.card := by
  simp [matchingCopies]

private def copyLabel (r : ℕ) : (Fin r × ℕ) ↪ ℕ where
  toFun p := Nat.pair p.1.val p.2
  inj' := by
    intro p q h
    have both := Nat.pair_eq_pair.mp h
    exact Prod.ext (Fin.ext both.1) both.2

theorem card_matchingCopies_shore (r : ℕ) (B : Finset Triple) (i : Fin 3) :
    ((matchingCopies r B).image (fun t => t i)).card = r*(B.image (fun t => t i)).card := by
  have image : (matchingCopies r B).image (fun t => t i) =
      (Finset.univ ×ˢ B.image (fun t => t i)).map (copyLabel r) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨l, u, hu, he⟩ := mem_matchingCopies.mp ht
      exact ⟨(l, u i), ⟨u, hu, rfl⟩, congrFun he i⟩
    · rintro ⟨⟨l, _⟩, ⟨u, hu, rfl⟩, eq⟩
      exact ⟨copyTriple r (l, u), mem_matchingCopies.mpr ⟨l, u, hu, rfl⟩, eq⟩
  simp [image]

private def oneCopy {r : ℕ} (l : Fin r) : Triple ↪ Triple :=
  ⟨fun u => copyTriple r (l, u), fun _ _ h =>
    congrArg (fun p : Fin r × Triple => p.2) ((copyTriple r).injective h)⟩

private theorem degreeFiber_copy (r : ℕ) (B : Finset Triple) (l : Fin r) (i : Fin 3) (j : ℕ) :
    degreeFiber (matchingCopies r B) i (Nat.pair l.val j) =
      (degreeFiber B i j).map (oneCopy l) := by
  ext t
  rw [mem_degreeFiber, Finset.mem_map]
  constructor
  · rintro ⟨ht, hi⟩
    obtain ⟨l', u, hu, he⟩ := mem_matchingCopies.mp ht
    have eq : Nat.pair l'.val (u i) = Nat.pair l.val j := (congrFun he i).trans hi
    obtain ⟨layer, label⟩ := Nat.pair_eq_pair.mp eq
    have same : l' = l := Fin.ext layer
    subst l'
    exact ⟨u, mem_degreeFiber.mpr ⟨hu, label⟩, he⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨mem, label⟩ := mem_degreeFiber.mp hu
    refine ⟨mem_matchingCopies.mpr ⟨l, u, mem, rfl⟩, ?_⟩
    change Nat.pair l.val (u i) = Nat.pair l.val j
    rw [label]

theorem degree_matchingCopies (r : ℕ) (B : Finset Triple)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) :
    ∀ i j, (degreeFiber (matchingCopies r B) i j).card ≤ 3 := by
  intro i j
  by_cases nonempty : (degreeFiber (matchingCopies r B) i j).Nonempty
  · obtain ⟨t, ht⟩ := nonempty
    obtain ⟨mem, label⟩ := mem_degreeFiber.mp ht
    obtain ⟨l, u, _, he⟩ := mem_matchingCopies.mp mem
    have eq : Nat.pair l.val (u i) = j := (congrFun he i).trans label
    rw [← eq, degreeFiber_copy, Finset.card_map]
    exact degree i (u i)
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty, Finset.card_empty]
    decide

/-- Consecutive rows in a cycle share the copy number encoded in their common label. -/
theorem noShort_matchingCopies (r : ℕ) {h : ℕ} {B : Finset Triple} (short : NoShort h B) :
    NoShort h (matchingCopies r B) := by
  intro l hlen
  rintro ⟨e, a, injE, injA, hit⟩
  let row (j : Fin (l+2)) : Fin r × ↥B := (copyRows r B).symm ⟨e j, (hit j).1⟩
  have rowLabel (j : Fin (l+2)) (i : Fin 3) :
      Nat.pair (row j).1.val ((row j).2.val i) = e j i := by
    rw [← copyRows_apply r B (row j) i]
    change ((copyRows r B) ((copyRows r B).symm ⟨e j, (hit j).1⟩)).val i = _
    rw [Equiv.apply_symm_apply]
  have edges (j : Fin (l+2)) : (row j).1 = (row (j+1)).1 ∧
      (row j).2.val (a j).1 = (row (j+1)).2.val (a j).1 := by
    have equal := (((rowLabel j (a j).1).trans (hit j).2.1).trans (hit j).2.2.symm).trans
      (rowLabel (j+1) (a j).1).symm
    have both := Nat.pair_eq_pair.mp equal
    exact ⟨Fin.ext both.1, both.2⟩
  have oneLayer (j : Fin (l+2)) : (row j).1 = (row 0).1 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      simpa only [Fin.coeSucc_eq_succ] using (edges j.castSucc).1.symm.trans ih
  let label (j : Fin (l+2)) : Label := ((a j).1, (row j).2.val (a j).1)
  have code (j : Fin (l+2)) : a j = ((label j).1, Nat.pair (row 0).1.val (label j).2) := by
    refine Prod.ext ?_ ?_
    · rfl
    · change (a j).2 = Nat.pair (row 0).1.val ((row j).2.val (a j).1)
      rw [← oneLayer j, rowLabel]
      exact (hit j).2.1.symm
  refine short l hlen ⟨fun j => (row j).2.val, label, ?_, ?_, fun j => ?_⟩
  · intro j k same
    have rowEq : row j = row k :=
      Prod.ext ((oneLayer j).trans (oneLayer k).symm) (Subtype.ext same)
    apply injE
    funext i
    rw [← rowLabel j i, ← rowLabel k i, rowEq]
  · intro j k same
    apply injA
    rw [code j, code k, same]
  · exact ⟨(row j).2.property, rfl, (edges j).2.symm⟩

private def labelRows (B : Finset Triple) (p : Label) : Finset ↥B :=
  Finset.univ.filter (fun t => t.val p.1 = p.2)

private theorem incident_copy (r : ℕ) (B : Finset Triple) (l : Fin r) (i : Fin 3) (j : ℕ) :
    incident (matchingCopies r B) (i, Nat.pair l.val j) ↔ incident B (i, j) := by
  constructor
  · rintro ⟨t, ht, hl⟩
    obtain ⟨u, t', ht', h⟩ := mem_matchingCopies.mp ht
    have eq : Nat.pair u.val (t' i) = Nat.pair l.val j := (congrFun h i).trans hl
    exact ⟨t', ht', (Nat.pair_eq_pair.mp eq).2⟩
  · rintro ⟨t, ht, hj⟩
    refine ⟨copyTriple r (l, t), mem_matchingCopies.mpr ⟨l, t, ht, rfl⟩, ?_⟩
    change Nat.pair l.val (t i) = Nat.pair l.val j
    rw [show t i = j from hj]

private theorem copy_filter_card (r : ℕ) (B : Finset Triple) (flags : ↥(matchingCopies r B) → Bool)
    (l : Fin r) (i : Fin 3) (j : ℕ) :
    ((labelRows (matchingCopies r B) (i, Nat.pair l.val j)).filter (fun t => flags t = true)).card =
      ((labelRows B (i, j)).filter (fun t => flags (copyRows r B (l, t)) = true)).card := by
  let embed : ↥B ↪ ↥(matchingCopies r B) := ⟨fun t => copyRows r B (l, t), fun _ _ h =>
    congrArg (fun p : Fin r × ↥B => p.2) ((copyRows r B).injective h)⟩
  have same : (labelRows (matchingCopies r B) (i, Nat.pair l.val j)).filter
        (fun t => flags t = true) =
      ((labelRows B (i, j)).filter (fun t => flags (copyRows r B (l, t)) = true)).map embed := by
    ext t
    simp only [labelRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hl, flag⟩
      obtain ⟨⟨k, u⟩, rfl⟩ := (copyRows r B).surjective t
      have eq : Nat.pair k.val (u.val i) = Nat.pair l.val j := by
        simpa only [copyRows_apply] using hl
      obtain ⟨layer, value⟩ := Nat.pair_eq_pair.mp eq
      have sameLayer : k = l := Fin.ext layer
      subst k
      exact ⟨u, ⟨value, flag⟩, rfl⟩
    · rintro ⟨u, ⟨label, flag⟩, rfl⟩
      refine ⟨?_, flag⟩
      change (copyRows r B (l, u)).val i = Nat.pair l.val j
      rw [copyRows_apply, label]
  rw [same, Finset.card_map]

/-- A perfect selection on the union is exactly a perfect selection on every copy. -/
theorem satisfies_matchingCopies_iff (r : ℕ) (B : Finset Triple)
    (flags : ↥(matchingCopies r B) → Bool) :
    Satisfies flags (perfectCNF (matchingCopies r B)) ↔
      ∀ l : Fin r, Satisfies (fun t => flags (copyRows r B (l, t))) (perfectCNF B) := by
  classical
  have copiesIff := satisfies_cover_iff flags (labelRows (matchingCopies r B))
    (incident (matchingCopies r B))
  have originalIff (l : Fin r) := satisfies_cover_iff (fun t => flags (copyRows r B (l, t)))
    (labelRows B) (incident B)
  constructor
  · intro sat l
    apply (originalIff l).mpr
    rintro ⟨i, j⟩
    have atCopy := copiesIff.mp sat (i, Nat.pair l.val j)
    simpa only [copy_filter_card r B flags l i j, incident_copy r B l i j] using atCopy
  · intro sat
    apply copiesIff.mpr
    rintro ⟨i, j⟩
    by_cases present : incident (matchingCopies r B) (i, j)
    · obtain ⟨t, ht, hi⟩ := present
      obtain ⟨l, u, _, he⟩ := mem_matchingCopies.mp ht
      have eq : Nat.pair l.val (u i) = j := (congrFun he i).trans hi
      rw [← eq, copy_filter_card, incident_copy]
      exact (originalIff l).mp (sat l) (i, u i)
    · rw [ite_eq_right present]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact present ⟨t.val, t.property, (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2⟩

end PEqualNP.ResolutionCover.PerfectCover

namespace PEqualNP.ResolutionCover.MonotoneReal

variable {U V : Type} {s j : Nat}

/-- An arbitrary nondecreasing real operation on at most two earlier values. -/
inductive Gate (V : Type) (j : Nat) where
  | input (i : V)
  | constant (value : ℝ)
  | unary (f : ℝ → ℝ) (mono : Monotone f) (p : Fin j)
  | binary (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin j)

/-- The budget counts every vertex of the DAG, including input and constant leaves. -/
structure Circuit (V : Type) (s : Nat) where
  gates : (g : Fin s) → Gate V g.val
  output : Fin s

abbrev child (g : Fin s) (p : Fin g.val) : Fin s := ScaledMaxPlus.child g p

noncomputable def Circuit.eval (C : Circuit V s) (w : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input i => w i
  | .constant value => value
  | .unary f _ p => f (C.eval w (child g p))
  | .binary f _ l r => f (C.eval w (child g l), C.eval w (child g r))
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

theorem Circuit.eval_step (C : Circuit V s) (w : V → ℝ) (g : Fin s) :
    C.eval w g = match C.gates g with
      | .input i => w i
      | .constant value => value
      | .unary f _ p => f (C.eval w (child g p))
      | .binary f _ l r => f (C.eval w (child g l), C.eval w (child g r)) := by
  rw [Circuit.eval]

theorem Circuit.eval_mono (C : Circuit V s) {w w' : V → ℝ}
    (mono : ∀ i, w i ≤ w' i) (g : Fin s) : C.eval w g ≤ C.eval w' g := by
  rw [C.eval_step w g, C.eval_step w' g]
  cases C.gates g with
  | input i => exact mono i
  | constant _ => exact le_rfl
  | unary _ h p => exact h (eval_mono C mono (child g p))
  | binary _ h l r =>
    exact h ⟨eval_mono C mono (child g l), eval_mono C mono (child g r)⟩
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

noncomputable def bitValue (b : Bool) : ℝ := if b then 1 else 0

noncomputable def binary (x : V → Bool) : V → ℝ := fun i => bitValue (x i)

/-- The projection may duplicate coordinates or replace them with binary constants. -/
noncomputable def projectInput (wires : V → Bool ⊕ U) (x : U → ℝ) : V → ℝ :=
  fun i => (wires i).elim bitValue x

noncomputable def inputWeights (wires : V → Bool ⊕ U) (x : U → Bool) : V → ℝ :=
  projectInput wires (binary x)

private noncomputable def Gate.project (g : Gate V j) (wires : V → Bool ⊕ U) : Gate U j :=
  match g with
  | .input i => (wires i).elim (fun b => .constant (bitValue b)) Gate.input
  | .constant value => .constant value
  | .unary f h p => .unary f h p
  | .binary f h l r => .binary f h l r

noncomputable def Circuit.project (C : Circuit V s) (wires : V → Bool ⊕ U) : Circuit U s where
  gates g := (C.gates g).project wires
  output := C.output

theorem eval_project (C : Circuit V s) (wires : V → Bool ⊕ U) (x : U → ℝ) (g : Fin s) :
    (C.project wires).eval x g = C.eval (projectInput wires x) g := by
  have gate : (C.project wires).gates g = (C.gates g).project wires := rfl
  rw [(C.project wires).eval_step x g, C.eval_step (projectInput wires x) g, gate]
  cases C.gates g with
  | input i => cases image : wires i <;> simp [Gate.project, projectInput, image]
  | constant _ => rfl
  | unary f h p =>
    change f ((C.project wires).eval x (child g p)) = f (C.eval (projectInput wires x) (child g p))
    rw [eval_project C wires x (child g p)]
  | binary f h l r =>
    change f ((C.project wires).eval x (child g l), (C.project wires).eval x (child g r)) = _
    rw [eval_project C wires x (child g l), eval_project C wires x (child g r)]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

noncomputable def threshold (θ value : ℝ) : ℝ := if θ ≤ value then 1 else 0

theorem threshold_mono (θ : ℝ) : Monotone (threshold θ) := by
  intro a b hab
  by_cases ha : θ ≤ a
  · simp [threshold, ha, ha.trans hab]
  · by_cases hb : θ ≤ b <;> simp [threshold, ha, hb]

noncomputable def Circuit.withThreshold (C : Circuit V s) (θ : ℝ) : Circuit V (s + 1) where
  gates := Fin.lastCases (motive := fun g => Gate V g.val)
    (.unary (threshold θ) (threshold_mono θ) C.output) C.gates
  output := Fin.last s

private theorem eval_previous (C : Circuit V s) (θ : ℝ) (w : V → ℝ) (g : Fin s) :
    (C.withThreshold θ).eval w g.castSucc = C.eval w g := by
  have gate : (C.withThreshold θ).gates g.castSucc = C.gates g := by simp [Circuit.withThreshold]
  rw [(C.withThreshold θ).eval_step w g.castSucc, C.eval_step w g, gate]
  cases C.gates g with
  | input _ => rfl
  | constant _ => rfl
  | unary f h p =>
    change f ((C.withThreshold θ).eval w (child g p).castSucc) = f (C.eval w (child g p))
    rw [eval_previous C θ w (child g p)]
  | binary f h l r =>
    change f ((C.withThreshold θ).eval w (child g l).castSucc,
      (C.withThreshold θ).eval w (child g r).castSucc) = _
    rw [eval_previous C θ w (child g l), eval_previous C θ w (child g r)]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

theorem eval_withThreshold (C : Circuit V s) (θ : ℝ) (w : V → ℝ) :
    (C.withThreshold θ).eval w (C.withThreshold θ).output = threshold θ (C.eval w C.output) := by
  have gate : (C.withThreshold θ).gates (Fin.last s) =
      .unary (threshold θ) (threshold_mono θ) C.output := by simp [Circuit.withThreshold]
  change (C.withThreshold θ).eval w (Fin.last s) = _
  rw [(C.withThreshold θ).eval_step w (Fin.last s), gate]
  change threshold θ ((C.withThreshold θ).eval w C.output.castSucc) = _
  rw [eval_previous C θ w C.output]

private noncomputable def scaledGate : ScaledMaxPlus.Gate V j → Gate V j
  | .input i => .input i
  | .constant c => .constant c
  | .maximum l r => .binary (fun p => max p.1 p.2) (fun _ _ h => max_le_max h.1 h.2) l r
  | .add l r => .binary (fun p => p.1 + p.2) (fun _ _ h => add_le_add h.1 h.2) l r
  | .scale c positive p =>
    .unary (fun z => c * z) (fun _ _ h => mul_le_mul_of_nonneg_left h positive.le) p

noncomputable def Circuit.ofScaledMaxPlus (C : ScaledMaxPlus.Circuit V s) : Circuit V s where
  gates g := scaledGate (C.gates g)
  output := C.output

theorem eval_ofScaledMaxPlus (C : ScaledMaxPlus.Circuit V s) (w : V → ℝ) (g : Fin s) :
    (Circuit.ofScaledMaxPlus C).eval w g = ScaledMaxPlus.eval C w g := by
  have gate : (Circuit.ofScaledMaxPlus C).gates g = scaledGate (C.gates g) := rfl
  rw [(Circuit.ofScaledMaxPlus C).eval_step w g, ScaledMaxPlus.eval, gate]
  cases C.gates g with
  | input _ => rfl
  | constant _ => rfl
  | maximum l r =>
    change max ((Circuit.ofScaledMaxPlus C).eval w (child g l))
      ((Circuit.ofScaledMaxPlus C).eval w (child g r)) = _
    rw [eval_ofScaledMaxPlus C w (child g l), eval_ofScaledMaxPlus C w (child g r)]
  | add l r =>
    change (Circuit.ofScaledMaxPlus C).eval w (child g l) +
      (Circuit.ofScaledMaxPlus C).eval w (child g r) = _
    rw [eval_ofScaledMaxPlus C w (child g l), eval_ofScaledMaxPlus C w (child g r)]
  | scale c positive p =>
    change c * (Circuit.ofScaledMaxPlus C).eval w (child g p) = _
    rw [eval_ofScaledMaxPlus C w (child g p)]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

end PEqualNP.ResolutionCover.MonotoneReal

namespace PEqualNP.ResolutionCover

def MonotoneRealDecides (U : Type) (budget : ℕ) (f : (U → Bool) → Bool) : Prop :=
  ∃ (t : ℕ) (D : MonotoneReal.Circuit U t), t ≤ budget ∧
    ∀ x : U → Bool, D.eval (MonotoneReal.binary x) D.output = MonotoneReal.bitValue (f x)

namespace MonotoneReal

theorem project_threshold_decides {U V : Type} {s : ℕ} (C : Circuit V s)
    (wires : V → Bool ⊕ U) (θ : ℝ) (f : (U → Bool) → Bool)
    (correct : ∀ x, θ ≤ C.eval (inputWeights wires x) C.output ↔ f x = true) :
    MonotoneRealDecides U (s + 1) f := by
  refine ⟨s + 1, (C.project wires).withThreshold θ, le_rfl, fun x => ?_⟩
  rw [eval_withThreshold, eval_project]
  change threshold θ (C.eval (inputWeights wires x) C.output) = bitValue (f x)
  simp [threshold, bitValue, correct x]

theorem scaled_project_threshold_decides {U V : Type} {s : ℕ} (C : ScaledMaxPlus.Circuit V s)
    (wires : V → Bool ⊕ U) (θ : ℝ) (f : (U → Bool) → Bool)
    (correct : ∀ x, θ ≤ ScaledMaxPlus.eval C (inputWeights wires x) C.output ↔ f x = true) :
    MonotoneRealDecides U (s + 1) f := by
  apply project_threshold_decides (Circuit.ofScaledMaxPlus C) wires θ f
  intro x
  rw [eval_ofScaledMaxPlus]
  exact correct x

end MonotoneReal

end PEqualNP.ResolutionCover

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF matchingCopies copyRows satisfies_matchingCopies_iff)
open Polytope (point selectedCoordinates weightedScore)
open scoped BigOperators

variable {U V : Type}

/-- One bit per row, copied from an input coordinate or a Boolean constant. -/
def enabled (wires : V → Bool ⊕ U) (x : U → Bool) : V → Bool :=
  fun t => (wires t).elim id x

def FullyEnabled (B : Finset Triple) (w : ↥B → Bool) : Prop :=
  ∃ b, Satisfies b (perfectCNF B) ∧ ∀ t, b t = true → w t = true

/-- Both additive error directions on every binary objective, with a matching
attaining the upper bound for the output. -/
def Approximates (B : Finset Triple) (F : (↥B → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ w, (∀ i, w i = 0 ∨ w i = 1) →
    (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ F w + ε) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b) + ε

private theorem binary_point (w : V → Bool) (i : V) : point w i = 0 ∨ point w i = 1 := by
  cases h : w i <;> simp [point, h]

private theorem binary_score [Fintype V] (w b : V → Bool) :
    weightedScore (point w) (point b) = (((selectedCoordinates b).filter
      (fun t => w t = true)).card : ℝ) := by
  classical
  have atRow (t : V) : point w t * point b t = if b t = true ∧ w t = true then 1 else 0 := by
    cases hw : w t <;> cases hb : b t <;> simp [point, hw, hb]
  unfold weightedScore
  simp_rw [atRow]
  rw [← Finset.sum_filter]
  simp [selectedCoordinates, Finset.filter_filter]

private theorem score_of_fully_enabled (B : Finset Triple) (q : ℕ)
    (bank : (B.image (fun t => t 0)).card = q) (w b : ↥B → Bool)
    (valid : Satisfies b (perfectCNF B)) (all : ∀ t, b t = true → w t = true) :
    weightedScore (point w) (point b) = (q : ℝ) := by
  have h : (selectedCoordinates b).filter (fun t => w t = true) = selectedCoordinates b := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    exact all t (Finset.mem_filter.mp ht).2
  have card : (selectedCoordinates b).card = q := (card_selected_eq_of_perfect B b valid).trans bank
  rw [binary_score, h, card]

private theorem score_of_not_fully_enabled (B : Finset Triple) (q : ℕ)
    (bank : (B.image (fun t => t 0)).card = q) (w b : ↥B → Bool)
    (valid : Satisfies b (perfectCNF B)) (absent : ¬ FullyEnabled B w) :
    weightedScore (point w) (point b) ≤ (q : ℝ)-1 := by
  let R := (selectedCoordinates b).filter (fun t => w t = true)
  have ne : R ≠ selectedCoordinates b := by
    intro same
    apply absent
    refine ⟨b, valid, fun t hb => ?_⟩
    have hit : t ∈ R := by rw [same]; simp [selectedCoordinates, hb]
    exact (Finset.mem_filter.mp hit).2
  have sub : R ⊆ selectedCoordinates b := Finset.filter_subset _ _
  have fewer : R.card < q := by
    rw [← bank, ← card_selected_eq_of_perfect B b valid]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
  have integerBound : R.card + 1 ≤ q := fewer
  have realBound : (R.card : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast integerBound
  rw [binary_score]
  change (R.card : ℝ) ≤ (q : ℝ)-1
  linarith only [realBound]

/-- Wiring repeated across every copy of the board. -/
noncomputable def copyWires (r : ℕ) (B : Finset Triple) (wires : ↥B → Bool ⊕ U) :
    ↥(matchingCopies r B) → Bool ⊕ U := fun t => wires ((copyRows r B).symm t).2

private theorem copy_score (r : ℕ) (B : Finset Triple) (wires : ↥B → Bool ⊕ U)
    (x : U → Bool) (b : ↥(matchingCopies r B) → Bool) :
    weightedScore (point (enabled (copyWires r B wires) x)) (point b) =
      ∑ j : Fin r, weightedScore (point (enabled wires x)) (point (fun t => b (copyRows r B (j,t)))) := by
  unfold weightedScore
  rw [← Equiv.sum_comp (copyRows r B), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  have atRow : enabled (copyWires r B wires) x (copyRows r B (j,t)) = enabled wires x t := by
    simp [enabled, copyWires]
  simp only [point, atRow]

theorem copies_satisfiable (r : ℕ) (B : Finset Triple) (sat : Satisfiable (perfectCNF B)) :
    Satisfiable (perfectCNF (matchingCopies r B)) := by
  obtain ⟨b, hb⟩ := sat
  let flags : ↥(matchingCopies r B) → Bool := fun t => b ((copyRows r B).symm t).2
  refine ⟨flags, (satisfies_matchingCopies_iff r B flags).2 (fun j => ?_)⟩
  simpa [flags] using hb

/-- A binary additive approximation on r copies decides the exact
fixed-board feasibility predicate whenever the error is below r/2. -/
theorem copied_score_threshold (r : ℕ) (B : Finset Triple) (q : ℕ)
    (bank : (B.image (fun t => t 0)).card = q) (wires : ↥B → Bool ⊕ U)
    (F : (↥(matchingCopies r B) → ℝ) → ℝ) (ε : ℝ) (gap : 2*ε < (r : ℝ))
    (approx : Approximates (matchingCopies r B) F ε) (x : U → Bool) :
    (r : ℝ)*(q : ℝ) - (r : ℝ)/2 ≤ F (point (enabled (copyWires r B wires) x)) ↔
      FullyEnabled B (enabled wires x) := by
  let w := enabled wires x
  let v := point (enabled (copyWires r B wires) x)
  have hw := approx v (binary_point _)
  constructor
  · intro above
    by_contra absent
    obtain ⟨b, hb, bound⟩ := hw.2
    have valid := (satisfies_matchingCopies_iff r B b).1 hb
    have cap : weightedScore v (point b) ≤ (r : ℝ)*((q : ℝ)-1) := by
      rw [show v = point (enabled (copyWires r B wires) x) from rfl, copy_score]
      calc
        _ ≤ ∑ _ : Fin r, ((q : ℝ)-1) :=
          Finset.sum_le_sum fun j _ => score_of_not_fully_enabled B q bank w _ (valid j) absent
        _ = _ := by simp [mul_sub]
    change (r : ℝ)*(q : ℝ) - (r : ℝ)/2 ≤ F v at above
    linarith only [above, bound, cap, gap]
  · rintro ⟨b, valid, all⟩
    let flags : ↥(matchingCopies r B) → Bool := fun t => b ((copyRows r B).symm t).2
    have layer (j : Fin r) : (fun t => flags (copyRows r B (j,t))) = b := by
      funext t
      simp [flags]
    have validFlags : Satisfies flags (perfectCNF (matchingCopies r B)) := by
      apply (satisfies_matchingCopies_iff r B flags).2
      intro j
      rw [layer j]
      exact valid
    have score : weightedScore v (point flags) = (r : ℝ)*(q : ℝ) := by
      rw [show v = point (enabled (copyWires r B wires) x) from rfl, copy_score]
      calc
        _ = ∑ _ : Fin r, (q : ℝ) := Finset.sum_congr rfl fun j _ => by
          rw [layer j]
          exact score_of_fully_enabled B q bank w b valid all
        _ = _ := by simp
    have lower := hw.1 flags validFlags
    rw [score] at lower
    change (r : ℝ)*(q : ℝ) - (r : ℝ)/2 ≤ F v
    linarith only [lower, gap]

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.MonotoneMatching (Edge IsClique clique_weight_board)
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies noShort_matchingCopies
  degree_matchingCopies card_matchingCopies_shore)
open Polytope (point)

noncomputable def cliqueDecision {n : ℕ} (k : Fin (n+1)) (x : Edge n → Bool) : Bool := by
  classical
  exact decide (∃ S, IsClique k x S)

theorem cliqueDecision_true {n : ℕ} (k : Fin (n+1)) (x : Edge n → Bool) :
    cliqueDecision k x = true ↔ ∃ S, IsClique k x S := by
  classical
  simp [cliqueDecision]

private theorem wired_input_point {U V : Type} (wires : V → Bool ⊕ U) (x : U → Bool) :
    MonotoneReal.inputWeights wires x = point (enabled wires x) := by
  funext t
  cases eq : wires t <;> simp [MonotoneReal.inputWeights, MonotoneReal.projectInput,
    MonotoneReal.binary, MonotoneReal.bitValue, point, enabled, eq]

/-- An external lower bound for real monotone CLIQUE circuits transfers to
binary additive approximation on disjoint copies of a fixed, balanced 3DM board.
The circuit budget counts all vertices, and one threshold is added by the reduction. -/
theorem monotone_real_binary_matching_lower_bound {n : ℕ} (k : Fin (n+1))
    (h r : ℕ) (hTwo : 2 ≤ h) (rPos : 0 < r) (ε : ℝ) (gap : 2*ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ g, MonotoneRealDecides (Edge n) g (cliqueDecision k) → L ≤ g) :
    ∃ (B : Finset Triple) (q : ℕ),
      r*Fintype.card (Edge n) ≤ B.card ∧ B.card ≤ r*(5880*2^h*(n+1)^2) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ s (C : MonotoneReal.Circuit ↥B s), Approximates B (fun w => C.eval w C.output) ε → L ≤ s+1) ∧
      (∀ s (C : ScaledMaxPlus.Circuit ↥B s), ScaledMaxPlus.ApproximatesBinaryOptimization B C ε →
        L ≤ s+1) := by
  obtain ⟨P, wires, q, edgeCard, size, long, degree, sat, qPos, balanced, reads⟩ :=
    clique_weight_board k h hTwo
  let B := matchingCopies r P
  have card : B.card = r*P.card := card_matchingCopies r P
  have sides (i : Fin 3) : (B.image (fun t => t i)).card = r*q := by
    change ((matchingCopies r P).image (fun t => t i)).card = r*q
    rw [card_matchingCopies_shore r P i, balanced i]
  have realBound (s : ℕ) (C : MonotoneReal.Circuit ↥B s)
      (approx : Approximates B (fun w => C.eval w C.output) ε) : L ≤ s+1 := by
    apply hard (s+1)
    apply MonotoneReal.project_threshold_decides C (copyWires r P wires)
      ((r : ℝ)*(q : ℝ)-(r : ℝ)/2) (cliqueDecision k)
    intro x
    rw [wired_input_point, cliqueDecision_true]
    exact (copied_score_threshold r P q (balanced 0) wires _ ε gap approx x).trans (reads x)
  refine ⟨B, r*q, card.symm ▸ Nat.mul_le_mul_left r edgeCard, card.symm ▸ Nat.mul_le_mul_left r size,
    noShort_matchingCopies r long, degree_matchingCopies r P degree,
    copies_satisfiable r P sat, Nat.mul_pos rPos qPos, sides, realBound, ?_⟩
  intro s C approx
  let D : MonotoneReal.Circuit ↥B s := MonotoneReal.Circuit.ofScaledMaxPlus C
  have same : (fun w => D.eval w D.output) = (fun w => ScaledMaxPlus.eval C w C.output) := by
    funext w
    exact MonotoneReal.eval_ofScaledMaxPlus C w C.output
  apply realBound s D
  rw [same]
  exact approx

end PEqualNP.ResolutionCover.BinaryWeights
