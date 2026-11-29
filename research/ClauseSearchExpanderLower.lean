namespace ClauseSearchExpanderLower

open PEqualNP.Expanders PEqualNP.ProofComplexity PEqualNP.CircuitLowerBounds
open ClauseSearchCircuitCells ClauseSearchAffineMass

private theorem pigeonClauseWidth {m n : ℕ} (G : BipGraph m n) (i : Fin m) :
    ((Finset.univ : Finset (Literal (GEdge G))).filter
      (fun l => l.1.1.1 = i ∧ l.2 = true)).card = (G i).card := by
  classical
  let lit (j : G i) : Literal (GEdge G) := (⟨(i, j.val), j.property⟩, true)
  have injective : Function.Injective lit := by
    intro j k eq
    exact Subtype.ext (congrArg (fun l : Literal (GEdge G) => l.1.val.2) eq)
  have image : (Finset.univ : Finset (G i)).image lit =
      (Finset.univ : Finset (Literal (GEdge G))).filter (fun l => l.1.1.1 = i ∧ l.2 = true) := by
    ext l
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨rfl, rfl⟩
    · rcases l with ⟨⟨⟨p, j⟩, mem⟩, val⟩
      rintro ⟨(eq : p = i), (bit : val = true)⟩
      subst p
      subst val
      exact ⟨⟨j, mem⟩, rfl⟩
  rw [← image, Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_coe]

theorem clauseWidth {m n d : ℕ} (G : BipGraph m n) (degree : LeftDegLe G d)
    (cl : Clause (GEdge G)) (clause : cl ∈ funGraphPHP G) : cl.card ≤ max d 2 := by
  rcases clause with base | functional
  · rcases base with pigeon | hole
    · obtain ⟨i, rfl⟩ := pigeon
      rw [pigeonClauseWidth]
      exact (degree i).trans (le_max_left _ _)
    · obtain ⟨_, _, _, _, rfl⟩ := hole
      exact Finset.card_le_two.trans (le_max_right _ _)
  · obtain ⟨_, _, _, _, rfl⟩ := functional
    exact Finset.card_le_two.trans (le_max_right _ _)

theorem nonlinearCount (H : Circuit) : nl H.gates = H.gates.countP
    (fun g => @decide (g.op = .and ∨ g.op = .or) (Classical.propDecidable _)) := by
  unfold nl
  congr 1
  funext g
  rcases g with ⟨op, args⟩
  cases op <;> simp [isNL]

private theorem messageAtBool {V : Type} {n b : ℕ} (H : Circuit) (order : Fin n → V)
    (pick : Fin b → ℕ) (x : V → Bool) (j : Fin b) :
    message H order pick (asField x) j =
      (((H.wires ([false,true] ++ List.ofFn (fun i : Fin n => x (order i)))).getD (pick j) false).toNat : ZMod 2) := by
  have points : (fun i : Fin n => decide (asField x (order i) = 1)) = fun i => x (order i) :=
    funext (fun i => congrFun (boolEquiv.right_inv x) (order i))
  have inputs : concreteInputs order (asField x) = [false,true] ++ List.ofFn (fun i : Fin n => x (order i)) := by
    unfold concreteInputs
    rw [points]
  unfold message
  rw [inputs]

theorem noRefutationOnSmallBudget {n d s₀ C : ℕ} (G : BipGraph (n+1) n)
    (small : 0 < s₀) (large : s₀ ≤ n)
    (expands : IsBdryExpander G (n/s₀) 2) (left : LeftDegLe G d)
    (scale : s₀*d*max d 2 ≤ C) (B : ℕ) (budget : C*B < n) :
    ¬ PCRefutable (cnfSystem (funGraphPHP G)) (max d 2 * B) := by
  have positive : 1 ≤ n/s₀ := (Nat.le_div_iff_mul_le small).mpr (by simpa using large)
  have cover : d * (max d 2 * B) ≤ n/s₀ := (Nat.le_div_iff_mul_le small).mpr (calc
    _ = (s₀*d*max d 2)*B := by ring
    _ ≤ C*B := Nat.mul_le_mul_right B scale
    _ ≤ n := budget.le)
  exact L049 _ _ G (n/s₀) d (max d 2*B) expands left positive cover

theorem deskLowerHalf : ∃ C n₀ : ℕ, 2 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n →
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
      (possible false → min (n*L) h ≤ C*L*B) := by
  classical
  obtain ⟨d, s₀, n₀, positive, graphs⟩ := L043
  let w := max d 2
  let C := max w (s₀*d*w)
  have widthLe : w ≤ C := le_max_left _ _
  have dLe : d ≤ C := (le_max_left d 2).trans widthLe
  have cTwo : 2 ≤ C := (le_max_right d 2).trans widthLe
  refine ⟨C, max n₀ s₀, cTwo, ?_⟩
  intro n large
  have size := (le_max_right n₀ s₀).trans large
  obtain ⟨G, left, right, expands⟩ := graphs n ((le_max_left n₀ s₀).trans large)
  refine ⟨G, fun i => (left i).trans dLe, fun j => (right j).trans dLe, ?_⟩
  intro V X e F b T h R S cap ratio _ _ Y flat B L smooth possible
  rintro ⟨H, pick, out, _, shape, count, lists, valid, μ, props, accurate⟩
  let order : Fin e → V := (Fintype.equivFin V).symm
  let wires : Fin b → ℕ := fun j => (pick j).val
  let word (x : X) (j : Fin b) : ZMod 2 :=
    ((H.wires ([false,true] ++ List.ofFn (fun i : Fin e => x (order i)))).getD (wires j) false).toNat
  let bad : Finset X := Finset.univ.filter (fun x : X =>
    @decide (∀ cl ∈ out (word x), ClauseSat x cl) (Classical.propDecidable _))
  have sameWord (x : X) : message H order wires (asField x) = word x := by
    funext j
    exact messageAtBool H order wires x j
  have permitted (z : V → ZMod 2) : message H order wires z ∈ S := by
    have ok : word (asBools z) ∈ S := valid (asBools z)
    rw [← sameWord] at ok
    have roundTrip : asField (asBools z) = z := boolEquiv.left_inv z
    rwa [roundTrip] at ok
  have widths (y : Y) (hy : y ∈ S) :
      (out y).card ≤ cap y ∧ ∀ cl ∈ out y, cl ∈ F ∧ cl.card ≤ w := by
    refine ⟨(lists y hy).1, fun cl hit => ?_⟩
    exact ⟨(lists y hy).2 cl hit, clauseWidth G left cl ((lists y hy).2 cl hit)⟩
  have includeBad (x : X) (sat : ∀ cl ∈ out (message H order wires (asField x)), ClauseSat x cl) :
      x ∈ bad := by
    rw [sameWord] at sat
    simpa [bad] using sat
  have limited (B : ℕ) (budget : C*B < n) : ¬ PCRefutable (cnfSystem F) (w*B) :=
    noRefutationOnSmallBudget G positive size expands left (le_max_right _ _) B budget
  exact ClauseSearchLower.accuracyLeMinimumBudget F H shape order wires T w C n
    (by dsimp [w]; omega) (by omega) ((nonlinearCount H).trans_le count) S out cap permitted widths limited
    R h ratio μ props.1 props.2.1 props.2.2 bad includeBad accurate

end ClauseSearchExpanderLower

#print axioms ClauseSearchExpanderLower.deskLowerHalf
