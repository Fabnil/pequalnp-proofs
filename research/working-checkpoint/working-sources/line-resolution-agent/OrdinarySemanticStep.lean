import PEqualNP.Defs

namespace PEqualNP.ProofComplexity.OrdinarySemanticStep

variable {V : Type} [DecidableEq V]

private theorem falseAfterUpdate {R : Clause V} {a : V → Bool}
    (falseR : ¬ ClauseSat a R) {x : V} {b : Bool} (missing : (x, b) ∉ R) :
    ¬ ClauseSat (Function.update a x b) R := by
  rintro ⟨⟨y, c⟩, mem, value⟩
  by_cases same : y = x
  · subst y
    have eq : b = c := by simpa using value
    exact missing (eq.symm ▸ mem)
  · exact falseR ⟨(y, c), mem, by simpa [same] using value⟩

/-- A single ordinary premise semantically implying a non-tautology subsumes it. -/
theorem subset_of_imp {A R : Clause V} (notTaut : ¬ (∀ a, ClauseSat a R))
    (imp : ∀ a, ClauseSat a A → ClauseSat a R) : A ⊆ R := by
  classical
  obtain ⟨a, falseR⟩ := not_forall.mp notTaut
  rintro ⟨x, b⟩ mem
  by_contra missing
  exact falseAfterUpdate falseR missing (imp _ ⟨(x, b), mem, by simp⟩)

private def complement (p : Literal V) : Literal V := (p.1, !p.2)

omit [DecidableEq V] in
private theorem complement_complement (p : Literal V) : complement (complement p) = p := by
  rcases p with ⟨x, b⟩
  simp [complement]

private theorem complementaryOfOutside {A B R : Clause V} {a : V → Bool}
    (falseR : ¬ ClauseSat a R) (imp : ∀ b, ClauseSat b A → ClauseSat b B → ClauseSat b R)
    {p q : Literal V} (left : p ∈ A) (leftMissing : p ∉ R)
    (right : q ∈ B) (rightMissing : q ∉ R) : q = complement p := by
  classical
  rcases p with ⟨x, s⟩
  rcases q with ⟨y, t⟩
  have same : x = y := by
    by_contra different
    let a' := Function.update (Function.update a x s) y t
    have no : ¬ ClauseSat a' R :=
      falseAfterUpdate (falseAfterUpdate falseR leftMissing) rightMissing
    exact no (imp a' ⟨(x, s), left, by simp [a', different]⟩ ⟨(y, t), right, by simp [a']⟩)
  subst y
  have different : s ≠ t := by
    rintro rfl
    let a' := Function.update a x s
    exact falseAfterUpdate falseR leftMissing
      (imp a' ⟨(x, s), left, by simp [a']⟩ ⟨(x, s), right, by simp [a']⟩)
  cases s <;> cases t <;> simp_all [complement]

private theorem eraseSubsetOfMissing {C R : Clause V} {p : Literal V}
    (only : ∀ q ∈ C, q ∉ R → q = p) : C.erase p ⊆ R := by
  classical
  intro q mem
  by_contra missing
  obtain ⟨different, inC⟩ := Finset.mem_erase.mp mem
  exact different (only q inC missing)

/-- A non-tautological semantic consequence of two ordinary premises contains a premise
or an ordinary resolvent of the two premises. -/
theorem subset_or_resolvent_of_imp {A B R : Clause V} (notTaut : ¬ (∀ a, ClauseSat a R))
    (imp : ∀ a, ClauseSat a A → ClauseSat a B → ClauseSat a R) :
    A ⊆ R ∨ B ⊆ R ∨ ∃ S, (IsResolvent A B S ∨ IsResolvent B A S) ∧ S ⊆ R := by
  classical
  obtain ⟨a, falseR⟩ := not_forall.mp notTaut
  by_cases subA : A ⊆ R
  · exact Or.inl subA
  by_cases subB : B ⊆ R
  · exact Or.inr (Or.inl subB)
  obtain ⟨p, left, leftMissing⟩ := Finset.not_subset.mp subA
  obtain ⟨q, right, rightMissing⟩ := Finset.not_subset.mp subB
  have eq := complementaryOfOutside falseR imp left leftMissing right rightMissing
  subst q
  have eraseA : A.erase p ⊆ R := by
    apply eraseSubsetOfMissing
    intro l mem missing
    have eq := complementaryOfOutside falseR (fun b hb ha => imp b ha hb)
      right rightMissing mem missing
    exact eq.trans (complement_complement p)
  have eraseB : B.erase (complement p) ⊆ R := by
    apply eraseSubsetOfMissing
    intro l mem missing
    exact complementaryOfOutside falseR imp left leftMissing mem missing
  right; right
  rcases p with ⟨x, b⟩
  cases b
  · refine ⟨B.erase (x, true) ∪ A.erase (x, false), Or.inr ⟨x, ?_, left, rfl⟩, ?_⟩
    · simpa [complement] using right
    · exact Finset.union_subset (by simpa [complement] using eraseB) eraseA
  · refine ⟨A.erase (x, true) ∪ B.erase (x, false), Or.inl ⟨x, left, ?_, rfl⟩, ?_⟩
    · simpa [complement] using right
    · exact Finset.union_subset eraseA (by simpa [complement] using eraseB)
