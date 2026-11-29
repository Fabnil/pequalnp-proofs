namespace ClauseSearchBudget

open PEqualNP.ProofComplexity PEqualNP.Expanders PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover
open ClauseSearchUpper ClauseSearchScanner ClauseSearchRealize

noncomputable def flatSize {b : ℕ} (S : Finset (Fin b → ZMod 2)) : ℕ :=
  sSup {k : ℕ | ∃ (U : Submodule (ZMod 2) (Fin b → ZMod 2)) (y : Fin b → ZMod 2),
    Module.finrank (ZMod 2) U = k ∧ ∀ u ∈ U, y + u ∈ S}

theorem flatAttained {b : ℕ} (S : Finset (Fin b → ZMod 2)) (nonempty : S.Nonempty) :
    ∃ (U : Submodule (ZMod 2) (Fin b → ZMod 2)) (y : Fin b → ZMod 2),
      Module.finrank (ZMod 2) U = flatSize S ∧ ∀ u ∈ U, y + u ∈ S := by
  let D : Set ℕ := {k | ∃ (U : Submodule (ZMod 2) (Fin b → ZMod 2)) (y : Fin b → ZMod 2),
    Module.finrank (ZMod 2) U = k ∧ ∀ u ∈ U, y + u ∈ S}
  have bounded : BddAbove D := by
    refine ⟨b, ?_⟩
    rintro k ⟨U, _, rfl, _⟩
    simpa using Submodule.finrank_le U
  have inhabited : D.Nonempty := by
    obtain ⟨y, mem⟩ := nonempty
    refine ⟨0, ⊥, y, by simp, ?_⟩
    intro u zero
    have eq : u = 0 := zero
    simpa [eq] using mem
  exact Nat.sSup_mem inhabited bounded

theorem compileFromBudget {V : Type} [Fintype V] [DecidableEq V] {e b : ℕ}
    (order : V ≃ Fin e) (F : Set (Clause V)) (work : Finset (Clause V))
    (subset : ∀ cl ∈ work, cl ∈ F) (w : ℕ) (width : ∀ cl ∈ work, cl.card ≤ w)
    (S : Finset (Fin b → ZMod 2)) (cap : (Fin b → ZMod 2) → ℕ)
    (nonempty : S.Nonempty) (positive : ∀ y ∈ S, 1 ≤ cap y) (T : ℕ)
    (budget : 3*((w+2)*work.card) ≤ min (∑ y ∈ S, cap y) (T+S.sup cap+flatSize S)) :
    Compiled order F work S cap T := by
  let price := (w+2)*work.card
  have combined := (le_min_iff.mp budget).2
  have lePrice : work.card ≤ price := by
    simpa using (Nat.mul_le_mul_right work.card (by omega : 1 ≤ w+2))
  have affineLe : w*work.card ≤ price := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  by_cases listRoom : work.card ≤ S.sup cap
  · exact compileConstant order F work subset S cap nonempty listRoom T
  by_cases wordRoom : w*work.card ≤ flatSize S
  · obtain ⟨U, origin, dimension, allowed⟩ := flatAttained S nonempty
    exact compileAffine order F work subset w width S cap positive U origin allowed (by rwa [dimension]) T
  have enoughGates : price ≤ T := by
    change 3*price ≤ T+S.sup cap+flatSize S at combined
    omega
  have enoughLists : work.card ≤ ∑ y ∈ S, cap y := by
    have sumBound : 3*price ≤ ∑ y ∈ S, cap y := (le_min_iff.mp budget).1
    omega
  exact compileNonlinear order F work subset w width S cap nonempty enoughLists T enoughGates

noncomputable def satisfyingTests {V : Type} [Fintype V] [DecidableEq V]
    (work : Finset (Clause V)) : Finset (V → Bool) := by
  classical
  exact Finset.univ.filter fun x => ∀ cl ∈ work, ClauseSat x cl

theorem memSatisfyingTests {V : Type} [Fintype V] [DecidableEq V]
    (work : Finset (Clause V)) (x : V → Bool) :
    x ∈ satisfyingTests work ↔ ∀ cl ∈ work, ClauseSat x cl := by
  classical
  simp [satisfyingTests]

def rowVariables {m n : ℕ} (G : BipGraph m n) (i : Fin m) : Finset (GEdge G) :=
  Finset.univ.filter (fun e => e.val.1 = i)

private theorem rowWidth {m n d : ℕ} (G : BipGraph m n) (left : LeftDegLe G d) (i : Fin m) :
    (rowVariables G i).card ≤ d := by
  apply le_trans _ (left i)
  apply Finset.card_le_card_of_injOn (fun e : GEdge G => e.val.2)
  · intro e mem
    have own : e.val.1 = i := (Finset.mem_filter.mp mem).2
    exact own ▸ e.property
  · intro a ha b hb same
    have p : a.val.1 = i := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have q : b.val.1 = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    exact Subtype.ext (Prod.ext (p.trans q.symm) same)

private theorem rowDisjoint {m n : ℕ} (G : BipGraph m n) {i j : Fin m} (distinct : i ≠ j) :
    Disjoint (rowVariables G i) (rowVariables G j) :=
  Finset.disjoint_left.mpr (fun _ a b => distinct
    ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2))

private theorem rowSat {m n : ℕ} (G : BipGraph m n) (i : Fin m) (x : GEdge G → Bool)
    (sat : ClauseSat x (pigeonClause G i)) : ∃ z ∈ rowVariables G i, x z = true := by
  obtain ⟨l, hit, value⟩ := sat
  obtain ⟨row, positive⟩ := (Finset.mem_filter.mp hit).2
  exact ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, row⟩, value.trans positive⟩

/-- The test set is either all clauses or a bank of disjoint pigeon rows.
Its size is linear in the requested search budget, and its failure mass
already meets the target on all smooth sources. -/
theorem graphTestSet {n d C : ℕ} (G : BipGraph (n+1) n) (positive : 1 ≤ n)
    (left : LeftDegLe G d) (right : RightDegLe G d) (scale : d ≤ C) (R h : ℕ) (ratio : 1 ≤ R) :
    ∃ work : Finset (Clause (GEdge G)),
      (∀ cl ∈ work, cl ∈ funGraphPHP G) ∧
      work.card ≤ (2+3*(d*d)) * min n ((R+1)^C*h) ∧
      ∀ μ : (GEdge G → Bool) → ℝ, SmoothClauseSearch.Smooth μ R →
        (2:ℝ)^h * (∑ x ∈ satisfyingTests work, μ x) ≤ ∑ x, μ x := by
  classical
  let q := (R+1)^C*h
  by_cases exactSearch : n ≤ q
  · refine ⟨graphClauses G, fun cl mem => (memGraphClauses _ _).mp mem, ?_, ?_⟩
    · change (graphClauses G).card ≤ (2+3*(d*d)) * min n q
      rw [min_eq_left exactSearch]
      have small : n+1 ≤ 2*n := by omega
      calc
        _ ≤ n+1+n*(d*d)+(n+1)*(d*d) := graphClauseCount G left right
        _ ≤ 2*n+n*(d*d)+(2*n)*(d*d) :=
          Nat.add_le_add (Nat.add_le_add_right small _) (Nat.mul_le_mul_right _ small)
        _ = _ := by ring
    · intro μ smooth
      have empty : satisfyingTests (graphClauses G) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x mem
        obtain ⟨cl, hf, fail⟩ := graphViolation G (by omega) x
        exact fail ((memSatisfyingTests _ _).mp mem _ ((memGraphClauses _ _).mpr hf))
      rw [empty]
      simpa using smooth.2.1.le
  · have short : q ≤ n+1 := by omega
    let rowId : Fin q → Fin (n+1) := Fin.castLE short
    let work := Finset.univ.image (fun i : Fin q => pigeonClause G (rowId i))
    let rows := List.ofFn (fun i : Fin q => rowVariables G (rowId i))
    refine ⟨work, ?_, ?_, ?_⟩
    · intro cl mem
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp mem
      exact Or.inl (Or.inl ⟨rowId i, rfl⟩)
    · change work.card ≤ (2+3*(d*d)) * min n q
      rw [min_eq_right (by omega : q ≤ n)]
      have enough : work.card ≤ q := Finset.card_image_le.trans_eq (by simp)
      exact enough.trans (by simpa using Nat.mul_le_mul_right q (by omega : 1 ≤ 2+3*(d*d)))
    · intro μ smooth
      have disjoint : rows.Pairwise Disjoint := by
        apply List.pairwise_ofFn.mpr
        intro i j lt
        exact rowDisjoint G (fun same => (ne_of_lt lt) (Fin.ext (congrArg (fun j : Fin (n+1) => j.val) same)))
      have widths (row : Finset (GEdge G)) (mem : row ∈ rows) : row.card ≤ d := by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
        exact rowWidth G left (rowId i)
      have enough : (R+1)^d*h ≤ rows.length := by
        rw [show rows.length = q from List.length_ofFn]
        exact Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by omega) scale)
      have smaller : satisfyingTests work ⊆ SmoothClauseSearch.hitsEveryRow rows := by
        intro x mem
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro row inc
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp inc
        exact rowSat G (rowId i) x ((memSatisfyingTests _ _).mp mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have mass := Finset.sum_le_sum_of_subset_of_nonneg (f := μ) smaller (fun x _ _ => smooth.1 x)
      exact (mul_le_mul_of_nonneg_left mass (by positivity)).trans
        (SmoothClauseSearch.rowTestingAccuracy μ R d h smooth rows disjoint widths enough)

end ClauseSearchBudget

#print axioms ClauseSearchBudget.compileFromBudget
#print axioms ClauseSearchBudget.graphTestSet
