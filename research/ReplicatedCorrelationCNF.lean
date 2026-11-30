import RawCoverSurplus

namespace PEqualNP.ResolutionCover.ReplicatedCorrelation

open PEqualNP.ProofComplexity (Clause ClauseSat Satisfies Satisfiable)
open PEqualNP.SparseTriples (Formula occurrences)
open CorrelationTrace (Pair matrix)
open Polytope (point readCoordinates satPolytope correlationVertex point_matrix
  sourceCNF_indexed correlation_lengths_ge_two)
open scoped BigOperators

private abbrev Var (n R : ℕ) := Fin n ⊕ (Pair n × Fin R)

private def index (n R : ℕ) : Var n R ≃ Fin (n+n*n*R) :=
  let outputs : (Pair n × Fin R) ≃ Fin (n*n*R) :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin R))).trans finProdFinEquiv
  (Equiv.sumCongr (Equiv.refl (Fin n)) outputs).trans finSumFinEquiv

def inputIndex {n R : ℕ} (i : Fin n) : Fin (n+n*n*R) := index n R (.inl i)

def outputIndex {n R : ℕ} (p : Pair n × Fin R) : Fin (n+n*n*R) := index n R (.inr p)

theorem outputIndex_injective (n R : ℕ) : Function.Injective (@outputIndex n R) := by
  intro p q same
  exact Sum.inr.inj ((index n R).injective same)

private def replicaVar {n R : ℕ} (r : Fin R) : CorrelationTrace.Var n ↪ Var n R where
  toFun := Sum.elim Sum.inl (fun p => Sum.inr (p,r))
  inj' := by
    intro a b same
    rcases a with i | p <;> rcases b with j | q
    · simpa using same
    · simp at same
    · simp at same
    · simpa using same

private def replica {n R : ℕ} (r : Fin R) : Fin (n+n*n) ↪ Fin (n+n*n*R) :=
  ((CorrelationTrace.index n).symm.toEmbedding.trans (replicaVar r)).trans (index n R).toEmbedding

private theorem replica_input {n R : ℕ} (r : Fin R) (i : Fin n) :
    replica r (CorrelationTrace.indexedInput i) = inputIndex (R := R) i := by
  change index n R (replicaVar r ((CorrelationTrace.index n).symm
    (CorrelationTrace.index n (CorrelationTrace.input i)))) = _
  simp only [Equiv.symm_apply_apply]
  rfl

private theorem replica_output {n R : ℕ} (r : Fin R) (p : Pair n) :
    replica r (CorrelationTrace.indexedOutput p) = outputIndex (p,r) := by
  change index n R (replicaVar r ((CorrelationTrace.index n).symm
    (CorrelationTrace.index n (CorrelationTrace.output p)))) = _
  simp only [Equiv.symm_apply_apply]
  rfl

private def clauseReplica {n R : ℕ} (r : Fin R) (C : Clause (Fin (n+n*n))) :
    Clause (Fin (n+n*n*R)) := C.map ((replica r).prodMap (Function.Embedding.refl Bool))

/-- Each copy of the AND trace uses the same input coordinates and its own outputs. -/
def clauses (n R : ℕ) : Finset (Clause (Fin (n+n*n*R))) :=
  (Finset.univ : Finset (Fin R)).biUnion
    (fun r => (CorrelationTrace.indexed n).image (clauseReplica r))

private theorem mem_clauses {n R : ℕ} {C : Clause (Fin (n+n*n*R))} :
    C ∈ clauses n R ↔ ∃ (r : Fin R) (A : Clause (Fin (n+n*n))),
      A ∈ CorrelationTrace.indexed n ∧ clauseReplica r A = C := by
  simp only [clauses, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

theorem clauses_card (n R : ℕ) : (clauses n R).card ≤ 3*n*n*R := by
  unfold clauses
  calc
    _ ≤ ∑ r : Fin R, ((CorrelationTrace.indexed n).image (clauseReplica r)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin R, (3*n*n) := Finset.sum_le_sum fun _ _ =>
      Finset.card_image_le.trans (CorrelationTrace.indexed_card n)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      ring

noncomputable def lengths (n R : ℕ) : Fin (clauses n R).card → ℕ :=
  ClauseIndex.lengths (clauses n R)

noncomputable def formula (n R : ℕ) : Formula (n+n*n*R) (clauses n R).card (lengths n R) :=
  ClauseIndex.formula (clauses n R)

private theorem formula_width (n R : ℕ) (h : Fin (clauses n R).card) :
    2 ≤ lengths n R h ∧ lengths n R h ≤ 3 := by
  obtain ⟨r,C,hC,atRow⟩ := mem_clauses.mp (ClauseIndex.row_mem (clauses n R) h)
  change 2 ≤ (ClauseIndex.row (clauses n R) h).card ∧ (ClauseIndex.row (clauses n R) h).card ≤ 3
  rw [← atRow, clauseReplica, Finset.card_map]
  obtain ⟨j,hj⟩ := (ClauseIndex.mem_family_iff (CorrelationTrace.indexed n) C).mp hC
  refine ⟨?_,(CorrelationTrace.indexed_small n C hC).2⟩
  rw [← hj]
  exact correlation_lengths_ge_two n j

theorem formula_wide (n R : ℕ) (h : Fin (clauses n R).card) : 2 ≤ lengths n R h :=
  (formula_width n R h).1

theorem formula_short (n R : ℕ) (h : Fin (clauses n R).card) : lengths n R h ≤ 3 :=
  (formula_width n R h).2

theorem formula_budget (n R : ℕ) : n+n*n*R+occurrences (lengths n R) ≤ n+10*n*n*R := by
  have limit : occurrences (lengths n R) ≤ 9*n*n*R := calc
    _ ≤ ∑ _ : Fin (clauses n R).card, (3:ℕ) := Finset.sum_le_sum fun h _ => formula_short n R h
    _ = 3*(clauses n R).card := by simp [Nat.mul_comm]
    _ ≤ 3*(3*n*n*R) := Nat.mul_le_mul_left _ (clauses_card n R)
    _ = _ := by ring
  calc
    _ ≤ n+n*n*R+9*n*n*R := by omega
    _ = _ := by ring

private theorem clause_replica_iff {n R : ℕ} (r : Fin R) (a : Fin (n+n*n*R) → Bool)
    (C : Clause (Fin (n+n*n))) :
    ClauseSat a (clauseReplica r C) ↔ ClauseSat (a ∘ replica r) C := by
  constructor
  · rintro ⟨l,member,truth⟩
    obtain ⟨u,inC,rfl⟩ := Finset.mem_map.mp member
    exact ⟨u,inC,truth⟩
  · rintro ⟨u,member,truth⟩
    exact ⟨(replica r u.1,u.2),Finset.mem_map.mpr ⟨u,member,rfl⟩,truth⟩

private theorem clauses_sat_iff {n R : ℕ} (a : Fin (n+n*n*R) → Bool) :
    Satisfies a (clauses n R : Set (Clause (Fin (n+n*n*R)))) ↔
      ∀ r : Fin R, Satisfies (a ∘ replica r) (CorrelationTrace.indexed n : Set (Clause (Fin (n+n*n)))) := by
  constructor
  · intro valid r C inC
    apply (clause_replica_iff r a C).mp
    exact valid _ (mem_clauses.mpr ⟨r,C,inC,rfl⟩)
  · intro valid C inC
    obtain ⟨r,A,mem,rfl⟩ := mem_clauses.mp inC
    exact (clause_replica_iff r a A).mpr (valid r A mem)

theorem satisfies_formula_iff {n R : ℕ} (a : Fin (n+n*n*R) → Bool) :
    Satisfies a (sourceCNF (formula n R)) ↔
      ∀ p : Pair n × Fin R, a (outputIndex p) = matrix (fun i => a (inputIndex i)) p.1 := by
  change Satisfies a (sourceCNF (ClauseIndex.formula (clauses n R))) ↔ _
  rw [sourceCNF_indexed, clauses_sat_iff]
  constructor
  · intro valid p
    have result := (CorrelationTrace.indexed_satisfies_iff (a ∘ replica p.2)).mp (valid p.2) p.1
    simpa only [Function.comp_apply, replica_input, replica_output] using result
  · intro reads r
    apply (CorrelationTrace.indexed_satisfies_iff (a ∘ replica r)).mpr
    intro p
    simpa only [Function.comp_apply, replica_input, replica_output] using reads (p,r)

private def assignment {n R : ℕ} (x : Fin n → Bool) (j : Fin (n+n*n*R)) : Bool :=
  Sum.elim x (fun p => matrix x p.1) ((index n R).symm j)

@[simp] private theorem assignment_input {n R : ℕ} (x : Fin n → Bool) (i : Fin n) :
    assignment (R:=R) x (inputIndex i) = x i := by simp [assignment,inputIndex]

@[simp] private theorem assignment_output {n R : ℕ} (x : Fin n → Bool) (p : Pair n × Fin R) :
    assignment x (outputIndex p) = matrix x p.1 := by simp [assignment,outputIndex]

private theorem assignment_satisfies {n R : ℕ} (x : Fin n → Bool) :
    Satisfies (assignment (R:=R) x) (sourceCNF (formula n R)) :=
  (satisfies_formula_iff (assignment x)).mpr (fun _ => by simp)

theorem formula_satisfiable (n R : ℕ) : Satisfiable (sourceCNF (formula n R)) :=
  ⟨assignment (fun _ => false), assignment_satisfies _⟩

/-- The replica outputs give the repeated-coordinate image of the Boolean
correlation vertices, also after taking the convex hull. -/
theorem formula_output_projection (n R : ℕ) :
    readCoordinates (@outputIndex n R) '' satPolytope (sourceCNF (formula n R)) =
      convexHull ℝ (Set.range (fun x : Fin n → Bool =>
        fun p : Pair n × Fin R => correlationVertex x p.1)) := by
  unfold satPolytope
  rw [(readCoordinates (@outputIndex n R)).image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨b,fit,rfl⟩,rfl⟩
    let x (i : Fin n) := b (inputIndex i)
    have reads := (satisfies_formula_iff b).mp fit
    refine ⟨x,?_⟩
    funext p
    change correlationVertex x p.1 = point b (outputIndex p)
    rw [← point_matrix]
    simp only [point, reads p, x]
  · rintro ⟨x,rfl⟩
    refine ⟨point (assignment x), ⟨assignment x,assignment_satisfies x,rfl⟩, ?_⟩
    funext p
    change point (assignment x) (outputIndex p) = correlationVertex x p.1
    rw [← point_matrix]
    simp only [point, assignment_output]

end PEqualNP.ResolutionCover.ReplicatedCorrelation
