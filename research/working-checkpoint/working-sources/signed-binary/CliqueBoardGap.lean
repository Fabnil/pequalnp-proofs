import ApproximateScaledMaxPlusMatching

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
