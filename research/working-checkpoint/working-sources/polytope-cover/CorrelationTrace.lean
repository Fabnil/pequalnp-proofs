import PerfectCoverJointHardness

namespace PEqualNP.ResolutionCover.CorrelationTrace

open PEqualNP.ProofComplexity
open scoped BigOperators

abbrev Pair (n : Nat) := Fin n × Fin n
abbrev Var (n : Nat) := Fin n ⊕ Pair n

def input {n : Nat} (i : Fin n) : Var n := .inl i
def output {n : Nat} (p : Pair n) : Var n := .inr p
def matrix {n : Nat} (x : Fin n → Bool) (p : Pair n) : Bool := x p.1 && x p.2

def extend {n : Nat} (x : Fin n → Bool) : Var n → Bool := Sum.elim x (matrix x)

@[simp] theorem extend_input {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    extend x (input i) = x i := rfl

@[simp] theorem extend_output {n : Nat} (x : Fin n → Bool) (p : Pair n) :
    extend x (output p) = matrix x p := rfl

private def outRequires {n : Nat} (p : Pair n) (i : Fin n) : Clause (Var n) :=
  {(output p,false),(input i,true)}

private def bothRequire {n : Nat} (p : Pair n) : Clause (Var n) :=
  {(output p,true),(input p.1,false),(input p.2,false)}

private def pairClauses {n : Nat} (p : Pair n) : Finset (Clause (Var n)) :=
  {outRequires p p.1,outRequires p p.2,bothRequire p}

/-- Pairwise AND constraints, including diagonal and ordered off-diagonal pairs. -/
def clauses (n : Nat) : Finset (Clause (Var n)) :=
  (Finset.univ : Finset (Pair n)).biUnion pairClauses

theorem var_card (n : Nat) : Fintype.card (Var n) = n+n*n := by simp [Var,Pair]

theorem clauses_card (n : Nat) : (clauses n).card ≤ 3*n*n := by
  unfold clauses
  calc
    _ ≤ ∑ p : Pair n, (pairClauses p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Pair n, 3 := Finset.sum_le_sum fun _ _ => Finset.card_le_three
    _ = _ := by simp [Pair,Nat.mul_assoc,Nat.mul_comm]

theorem clauses_small (n : Nat) (C : Clause (Var n)) (hC : C ∈ clauses n) :
    C.Nonempty ∧ C.card ≤ 3 := by
  obtain ⟨p,_,hit⟩ := Finset.mem_biUnion.mp hC
  simp only [pairClauses,Finset.mem_insert,Finset.mem_singleton] at hit
  rcases hit with rfl | rfl | rfl
  · exact ⟨⟨_,Finset.mem_insert_self _ _⟩,Finset.card_le_two.trans (by decide)⟩
  · exact ⟨⟨_,Finset.mem_insert_self _ _⟩,Finset.card_le_two.trans (by decide)⟩
  · exact ⟨⟨_,Finset.mem_insert_self _ _⟩,Finset.card_le_three⟩

private theorem mem_clauses_of_pair {n : Nat} {p : Pair n} {C : Clause (Var n)}
    (h : C ∈ pairClauses p) : C ∈ clauses n := Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,h⟩

private theorem outRequires_iff {n : Nat} (a : Var n → Bool) (p : Pair n) (i : Fin n) :
    ClauseSat a (outRequires p i) ↔ (a (output p) = true → a (input i) = true) := by
  constructor
  · rintro ⟨l,mem,val⟩ hy
    simp only [outRequires,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact (Bool.noConfusion (hy.symm.trans val))
    · exact val
  · intro follows
    cases hy : a (output p) with
    | false => exact ⟨(output p,false),Finset.mem_insert_self _ _,hy⟩
    | true => exact ⟨(input i,true),Finset.mem_insert_of_mem (Finset.mem_singleton_self _),follows hy⟩

private theorem bothRequire_iff {n : Nat} (a : Var n → Bool) (p : Pair n) :
    ClauseSat a (bothRequire p) ↔
    (a (input p.1) = true → a (input p.2) = true → a (output p) = true) := by
  constructor
  · rintro ⟨l,mem,val⟩ hleft hright
    simp only [bothRequire,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact val
    · exact (Bool.noConfusion (hleft.symm.trans val))
    · exact (Bool.noConfusion (hright.symm.trans val))
  · intro follows
    cases hleft : a (input p.1) with
    | false => exact ⟨(input p.1,false),Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),hleft⟩
    | true =>
      cases hright : a (input p.2) with
      | false => exact ⟨(input p.2,false),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),hright⟩
      | true => exact ⟨(output p,true),Finset.mem_insert_self _ _,follows hleft hright⟩

/-- The CNF has exactly the graphs of the Boolean outer-product map as satisfying assignments. -/
theorem satisfies_iff {n : Nat} (a : Var n → Bool) :
    Satisfies a (clauses n : Set (Clause (Var n))) ↔
      ∀ p, a (output p) = matrix (fun i => a (input i)) p := by
  constructor
  · intro sat p
    have left := (outRequires_iff a p p.1).mp (sat _
      (mem_clauses_of_pair (p := p) (Finset.mem_insert_self _ _)))
    have right := (outRequires_iff a p p.2).mp (sat _
      (mem_clauses_of_pair (p := p) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have both := (bothRequire_iff a p).mp (sat _
      (mem_clauses_of_pair (p := p) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))))
    by_cases hy : a (output p) = true
    · simp [matrix,hy,left hy,right hy]
    · cases hleft : a (input p.1) <;> cases hright : a (input p.2) <;> simp_all [matrix]
  · intro matrixEq C hC
    obtain ⟨p,_,hit⟩ := Finset.mem_biUnion.mp hC
    simp only [pairClauses,Finset.mem_insert,Finset.mem_singleton] at hit
    have same := matrixEq p
    rcases hit with rfl | rfl | rfl
    · apply (outRequires_iff a p p.1).mpr
      intro h
      exact (Bool.and_eq_true_iff.mp (same.symm.trans h)).1
    · apply (outRequires_iff a p p.2).mpr
      intro h
      exact (Bool.and_eq_true_iff.mp (same.symm.trans h)).2
    · exact (bothRequire_iff a p).mpr (fun hleft hright => by simp [same,matrix,hleft,hright])

theorem extend_satisfies {n : Nat} (x : Fin n → Bool) :
    Satisfies (extend x) (clauses n : Set (Clause (Var n))) :=
  (satisfies_iff (extend x)).mpr (fun _ => rfl)

theorem extend_unique {n : Nat} {a : Var n → Bool}
    (h : Satisfies a (clauses n : Set (Clause (Var n)))) :
    a = extend (fun i => a (input i)) := by
  funext v
  rcases v with i | p
  · rfl
  · exact (satisfies_iff a).mp h p

theorem output_projection_iff {n : Nat} (y : Pair n → Bool) :
    (∃ a : Var n → Bool, Satisfies a (clauses n : Set (Clause (Var n))) ∧
      (fun p => a (output p)) = y) ↔ ∃ x : Fin n → Bool, matrix x = y := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨fun i => a (input i), (funext ((satisfies_iff a).mp ha)).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨extend x,extend_satisfies x,rfl⟩

/-- Inputs occupy the first `n` positions and the row-major matrix follows them. -/
def index (n : Nat) : Var n ≃ Fin (n+n*n) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv

def indexedInput {n : Nat} (i : Fin n) : Fin (n+n*n) := index n (input i)
def indexedOutput {n : Nat} (p : Pair n) : Fin (n+n*n) := index n (output p)

theorem indexedOutput_injective (n : Nat) : Function.Injective (@indexedOutput n) := by
  intro p q same
  exact Sum.inr.inj ((index n).injective same)

def indexed (n : Nat) : Finset (Clause (Fin (n+n*n))) := ReindexCNF.reindex (index n) (clauses n)

theorem indexed_card (n : Nat) : (indexed n).card ≤ 3*n*n := by
  simpa only [indexed, ReindexCNF.card] using clauses_card n

theorem indexed_small (n : Nat) (C : Clause (Fin (n+n*n))) (hC : C ∈ indexed n) :
    C.Nonempty ∧ C.card ≤ 3 :=
  ⟨ReindexCNF.nonempty _ _ (fun D hD => (clauses_small n D hD).1) C hC,
    ReindexCNF.width _ _ 3 (fun D hD => (clauses_small n D hD).2) C hC⟩

private theorem reindex_clause_sat {A B : Type} (e : A ≃ B) (a : B → Bool) (C : Clause A) :
    ClauseSat a (ReindexCNF.clauseEquiv e C) ↔ ClauseSat (a ∘ e) C := by
  constructor
  · rintro ⟨l,hl,value⟩
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hl
    exact ⟨r,hr,value⟩
  · rintro ⟨r,hr,value⟩
    exact ⟨ReindexCNF.literalEquiv e r,Finset.mem_map.mpr ⟨r,hr,rfl⟩,value⟩

theorem indexed_satisfies_iff {n : Nat} (a : Fin (n+n*n) → Bool) :
    Satisfies a (indexed n : Set (Clause (Fin (n+n*n)))) ↔
      ∀ p, a (indexedOutput p) = matrix (fun i => a (indexedInput i)) p := by
  have back : Satisfies a (indexed n : Set (Clause (Fin (n+n*n)))) ↔
      Satisfies (a ∘ index n) (clauses n : Set (Clause (Var n))) := by
    constructor
    · intro sat C hit
      exact (reindex_clause_sat (index n) a C).mp (sat _ (ReindexCNF.mem_reindex.mpr ⟨C,hit,rfl⟩))
    · intro sat D hit
      obtain ⟨C,mem,rfl⟩ := ReindexCNF.mem_reindex.mp hit
      exact (reindex_clause_sat (index n) a C).mpr (sat C mem)
  exact back.trans (satisfies_iff (a ∘ index n))

def indexedExtend {n : Nat} (x : Fin n → Bool) : Fin (n+n*n) → Bool :=
  extend x ∘ (index n).symm

@[simp] theorem indexedExtend_input {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    indexedExtend x (indexedInput i) = x i := by simp [indexedExtend,indexedInput]

@[simp] theorem indexedExtend_output {n : Nat} (x : Fin n → Bool) (p : Pair n) :
    indexedExtend x (indexedOutput p) = matrix x p := by simp [indexedExtend,indexedOutput]

theorem indexedExtend_satisfies {n : Nat} (x : Fin n → Bool) :
    Satisfies (indexedExtend x) (indexed n : Set (Clause (Fin (n+n*n)))) := by
  apply (indexed_satisfies_iff _).mpr
  intro p
  simp [matrix]

theorem indexed_output_projection_iff {n : Nat} (y : Pair n → Bool) :
    (∃ a : Fin (n+n*n) → Bool, Satisfies a (indexed n : Set (Clause (Fin (n+n*n)))) ∧
      (fun p => a (indexedOutput p)) = y) ↔ ∃ x : Fin n → Bool, matrix x = y := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨fun i => a (indexedInput i), (funext ((indexed_satisfies_iff a).mp ha)).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨indexedExtend x,indexedExtend_satisfies x,funext (indexedExtend_output x)⟩

end PEqualNP.ResolutionCover.CorrelationTrace
