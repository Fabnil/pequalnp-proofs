import PEqualNP.Defs

namespace PEqualNP.ProofComplexity.FalseRouting

variable {V : Type} [DecidableEq V]

/-- At a false resolvent, the two parents are false on exactly opposite pivot values. -/
theorem false_at_pivot (a : V → Bool) {C D R : LinClause V} {f : Finset V}
    (left : (f, false) ∈ C) (right : (f, true) ∈ D)
    (result : R = C.erase (f, false) ∪ D.erase (f, true)) (falseR : ¬ LinClauseSat a R) :
    ((¬ LinClauseSat a C) ↔ Odd (f.filter (fun v => a v = true)).card) ∧
    ((¬ LinClauseSat a D) ↔ ¬ Odd (f.filter (fun v => a v = true)).card) := by
  subst R
  constructor
  · constructor
    · intro falseC
      by_contra even
      exact falseC ⟨(f, false), left, by simp [LinEqSat, even]⟩
    · rintro odd ⟨q, mem, sat⟩
      have notPivot : q ≠ (f, false) := by
        rintro rfl
        simp [LinEqSat, odd] at sat
      exact falseR ⟨q, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨notPivot, mem⟩), sat⟩
  · constructor
    · intro falseD odd
      exact falseD ⟨(f, true), right, by simp [LinEqSat, odd]⟩
    · rintro even ⟨q, mem, sat⟩
      have notPivot : q ≠ (f, true) := by
        rintro rfl
        simp [LinEqSat, even] at sat
      exact falseR ⟨q, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨notPivot, mem⟩), sat⟩

/-- A justification for a line, with dependencies on strictly earlier indices.
The shape agrees with the index annotation in `L_pcx_118.Graph`. -/
def Rule (F : Set (LinClause V)) (C : Nat → LinClause V) (P : Nat → List Nat) (i : Nat) : Prop :=
  (P i = [] ∧ C i ∈ F) ∨
  (∃ j < i, P i = [j] ∧ (∀ a, LinClauseSat a (C j) → LinClauseSat a (C i))) ∨
  (∃ j < i, ∃ k < i, P i = [j, k] ∧ IsLinResolvent (C j) (C k) (C i))

def FalseEdge (C : Nat → LinClause V) (P : Nat → List Nat) (a : V → Bool) (i j : Nat) : Prop :=
  j ∈ P i ∧ ¬ LinClauseSat a (C j)

/-- Every false line is a false axiom or has a unique false, earlier premise. -/
theorem false_step {F : Set (LinClause V)} {C : Nat → LinClause V} {P : Nat → List Nat}
    {a : V → Bool} {i : Nat} (rule : Rule F C P i) (falseI : ¬ LinClauseSat a (C i)) :
    (P i = [] ∧ C i ∈ F) ∨
    ∃ j < i, FalseEdge C P a i j ∧ ∀ k, FalseEdge C P a i k → k = j := by
  rcases rule with inF | ⟨j, earlier, parents, imp⟩ |
    ⟨j, earlierJ, k, earlierK, parents, f, left, right, result⟩
  · exact Or.inl inF
  · refine Or.inr ⟨j, earlier, ⟨by simp [parents], fun h => falseI (imp a h)⟩, ?_⟩
    intro k edge
    simpa [parents] using edge.1
  · have sides := false_at_pivot a left right result falseI
    by_cases odd : Odd (f.filter (fun v => a v = true)).card
    · refine Or.inr ⟨j, earlierJ, ⟨by simp [parents], sides.1.mpr odd⟩, ?_⟩
      intro q edge
      have parent : q = j ∨ q = k := by simpa [parents] using edge.1
      rcases parent with rfl | rfl
      · rfl
      · exact (sides.2.mp edge.2 odd).elim
    · refine Or.inr ⟨k, earlierK, ⟨by simp [parents], sides.2.mpr odd⟩, ?_⟩
      intro q edge
      have parent : q = j ∨ q = k := by simpa [parents] using edge.1
      rcases parent with rfl | rfl
      · exact (odd (sides.1.mp edge.2)).elim
      · rfl

def FalseLeafFrom (F : Set (LinClause V)) (C : Nat → LinClause V) (P : Nat → List Nat)
    (a : V → Bool) (i j : Nat) : Prop :=
  P j = [] ∧ C j ∈ F ∧ ¬ LinClauseSat a (C j) ∧ Relation.ReflTransGen (FalseEdge C P a) i j

/-- A false line routes to exactly one false axiom occurrence through false premises. -/
theorem follow_unique {F : Set (LinClause V)} {C : Nat → LinClause V} {P : Nat → List Nat}
    {n : Nat} (rules : ∀ i < n, Rule F C P i) (a : V → Bool)
    {i : Nat} (inside : i < n) (falseI : ¬ LinClauseSat a (C i)) :
    ∃! j, FalseLeafFrom F C P a i j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases false_step (rules i inside) falseI with ⟨parents, inF⟩ | ⟨j, earlier, edge, only⟩
    · refine ⟨i, ⟨parents, inF, falseI, .refl⟩, ?_⟩
      rintro z ⟨_, _, _, walk⟩
      rcases walk.cases_head with rfl | ⟨next, nextEdge, _⟩
      · rfl
      · simp [FalseEdge, parents] at nextEdge
    · obtain ⟨z, ⟨parents, inF, no, tail⟩, one⟩ := ih j earlier (earlier.trans inside) edge.2
      refine ⟨z, ⟨parents, inF, no, .head edge tail⟩, ?_⟩
      rintro k ⟨endParents, endAxiom, falseK, walk⟩
      rcases walk.cases_head with rfl | ⟨next, nextEdge, nextWalk⟩
      · have mem := edge.1
        simp [endParents] at mem
      · have eq := only next nextEdge
        subst next
        exact one k ⟨endParents, endAxiom, falseK, nextWalk⟩

end PEqualNP.ProofComplexity.FalseRouting
