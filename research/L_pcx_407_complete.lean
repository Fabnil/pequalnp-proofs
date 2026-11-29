namespace ClauseSearchComplete

open PEqualNP.ProofComplexity

set_option maxHeartbeats 1000000 in
theorem complete : ∃ C n₀ : ℕ, 2 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n →
  ∃ G : PEqualNP.Expanders.BipGraph (n+1) n,
    PEqualNP.Expanders.LeftDegLe G C ∧ PEqualNP.Expanders.RightDegLe G C ∧
    let V := PEqualNP.Expanders.GEdge G
    let X := V → Bool
    let e := Fintype.card V
    let F := PEqualNP.Expanders.funGraphPHP G
    ∀ (b T h R : ℕ) (S : Finset (Fin b → ZMod 2)) (cap : (Fin b → ZMod 2) → ℕ),
      1 ≤ R → S.Nonempty → (∀ y ∈ S, 1 ≤ cap y) →
      let Y := Fin b → ZMod 2
      let flat := sSup {k : ℕ | ∃ (U : Submodule (ZMod 2) Y) (y : Y),
        Module.finrank (ZMod 2) U = k ∧ ∀ u ∈ U, y + u ∈ S}
      let B := min (∑ y ∈ S, cap y) (T + S.sup cap + flat)
      let L := Nat.clog 2 (R+1)
      let smooth := fun μ : X → ℝ => (∀ x, 0 ≤ μ x) ∧ 0 < ∑ x, μ x ∧
        ∀ x v, μ x ≤ (R : ℝ) * μ (Function.update x v (!(x v)))
      let possible := fun (allSources : Bool) => ∃ (H : PEqualNP.CircuitLowerBounds.Circuit)
          (pick : Fin b → Fin (2+e+H.size)) (out : Y → Finset (PEqualNP.ProofComplexity.Clause V)),
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (2+e) H ∧
        (∀ g ∈ H.gates, ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2) ∨
          g.op = .mod 2 ∨ (g.op = .not ∧ g.inputs.length = 1)) ∧
        H.gates.countP (fun g => @decide (g.op = .and ∨ g.op = .or) (Classical.propDecidable _)) ≤ T ∧
        (∀ y ∈ S, (out y).card ≤ cap y ∧ ∀ cl ∈ out y, cl ∈ F) ∧
        let msg := fun (x : X) (j : Fin b) =>
          let ws := H.wires ([false,true] ++ List.ofFn (fun i : Fin e => x ((Fintype.equivFin V).symm i)))
          ((ws.getD (pick j).val false).toNat : ZMod 2)
        (∀ x : X, msg x ∈ S) ∧
        let bad := Finset.univ.filter (fun x : X =>
          @decide (∀ cl ∈ out (msg x), PEqualNP.ProofComplexity.ClauseSat x cl) (Classical.propDecidable _))
        let accurate := fun μ : X → ℝ => (2 : ℝ)^h * (∑ x ∈ bad, μ x) ≤ ∑ x, μ x
        if allSources then (∀ μ, smooth μ → accurate μ) else (∃ μ, smooth μ ∧ accurate μ)
      (possible false → min (n*L) h ≤ C*L*B) ∧
      (C * min n ((R+1)^C*h) ≤ B → possible true) := by
  classical
  obtain ⟨d, n₀, two, family⟩ := ClauseSearchExpanderLower.deskLowerHalf
  let w := max d 2
  let C := max d (3*(w+2)*(2+3*(d*d)))
  have degreeScale : d ≤ C := le_max_left _ _
  have sizeScale : 3*(w+2)*(2+3*(d*d)) ≤ C := le_max_right _ _
  refine ⟨C, max n₀ 1, two.trans degreeScale, ?_⟩
  intro n large
  have nPos : 1 ≤ n := (le_max_right _ _).trans large
  obtain ⟨G, left, right, lower⟩ := family n ((le_max_left _ _).trans large)
  refine ⟨G, fun i => (left i).trans degreeScale, fun j => (right j).trans degreeScale, ?_⟩
  intro V X e F b T h R S cap ratio nonempty positive Y flat B L smooth possible
  constructor
  · intro claimed
    have proved := lower b T h R S cap ratio nonempty positive claimed
    exact proved.trans (Nat.mul_le_mul_right B (Nat.mul_le_mul_right L degreeScale))
  · intro enough
    obtain ⟨work, subset, testSize, accuracy⟩ :=
      ClauseSearchBudget.graphTestSet G nPos left right degreeScale R h ratio
    have width (cl : Clause V) (mem : cl ∈ work) : cl.card ≤ w :=
      ClauseSearchExpanderLower.clauseWidth G left cl (subset cl mem)
    have testsFit : 3*((w+2)*work.card) ≤ B := calc
      _ = (3*(w+2))*work.card := by ring
      _ ≤ (3*(w+2))*((2+3*(d*d))*min n ((R+1)^C*h)) := Nat.mul_le_mul_left _ testSize
      _ = (3*(w+2)*(2+3*(d*d)))*min n ((R+1)^C*h) := by ring
      _ ≤ C*min n ((R+1)^C*h) := Nat.mul_le_mul_right _ sizeScale
      _ ≤ B := enough
    let order : V ≃ Fin e := Fintype.equivFin V
    obtain ⟨H, pick, out, reads, shape, cost, fits, selected⟩ :=
      ClauseSearchBudget.compileFromBudget order F work subset w width S cap nonempty positive T testsFit
    have nonlinear := (ClauseSearchExpanderLower.nonlinearCount H).symm.trans_le cost
    refine ⟨H, pick, out, reads, shape, nonlinear, fits, fun x => (selected x).1, ?_⟩
    let bad : Finset X := Finset.univ.filter (fun x : X =>
      @decide (∀ cl ∈ out (ClauseSearchRealize.code order H pick x), ClauseSat x cl) (Classical.propDecidable _))
    change ∀ μ : X → ℝ, smooth μ → (2 : ℝ)^h * (∑ x ∈ bad, μ x) ≤ ∑ x, μ x
    intro μ hm
    have reduced : bad ⊆ ClauseSearchBudget.satisfyingTests work := by
      intro x mem
      have sat : ∀ cl ∈ out (ClauseSearchRealize.code order H pick x), ClauseSat x cl :=
        @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp mem).2
      exact (ClauseSearchBudget.memSatisfyingTests _ _).mpr ((selected x).2 sat)
    have more := Finset.sum_le_sum_of_subset_of_nonneg (f := μ) reduced (fun x _ _ => hm.1 x)
    exact (mul_le_mul_of_nonneg_left more (by positivity : (0:ℝ) ≤ (2:ℝ)^h)).trans (accuracy μ hm)

end ClauseSearchComplete

#print axioms ClauseSearchComplete.complete
