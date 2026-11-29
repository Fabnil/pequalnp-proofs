import PEqualNP.Defs

namespace ClauseSearchUpper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Expanders PEqualNP.ProofComplexity

/-- Divide a finite set among labeled lists with the specified capacities.
Each element has a chosen list in which it is present. -/
theorem assignLists {A Y : Type} [DecidableEq A] [DecidableEq Y]
    (work : Finset A) (codes : Finset Y) (cap : Y → ℕ)
    (enough : work.card ≤ ∑ y ∈ codes, cap y) :
    ∃ (assign : work → Y) (out : Y → Finset A),
      (∀ a : work, assign a ∈ codes ∧ a.val ∈ out (assign a)) ∧
      (∀ y, out y ⊆ work) ∧ ∀ y ∈ codes, (out y).card ≤ cap y := by
  classical
  let Slots := Σ y : codes, Fin (cap y.val)
  have slotCount : Fintype.card Slots = ∑ y ∈ codes, cap y := by
    rw [Fintype.card_sigma]
    simp [Finset.sum_attach]
  obtain ⟨inject⟩ : Nonempty (work ↪ Slots) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, slotCount]
    exact enough)
  let assign (a : work) : Y := (inject a).1.val
  let selected (y : Y) := (Finset.univ : Finset work).filter (fun a => assign a = y)
  let out (y : Y) := (selected y).image Subtype.val
  refine ⟨assign, out, ?_, ?_, ?_⟩
  · intro a
    exact ⟨(inject a).1.property, Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
  · intro y a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact x.property
  · intro y hy
    let label : codes := ⟨y, hy⟩
    let Fiber := {s : Slots // s.1 = label}
    let equiv : Fiber ≃ Fin (cap y) :=
      { toFun := fun s => Fin.cast (congrArg (fun a : codes => cap a.val) s.property) s.val.2
        invFun := fun i => ⟨⟨label, i⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨z, j⟩, eq⟩
          change z = label at eq
          subst z
          rfl
        right_inv := by intro j; rfl }
    let into (a : selected y) : Fiber :=
      ⟨inject a.val, Subtype.ext (Finset.mem_filter.mp a.property).2⟩
    have one : Function.Injective into := by
      intro a b eq
      exact Subtype.ext (inject.injective (congrArg Subtype.val eq))
    have count := Fintype.card_le_of_injective into one
    rw [Fintype.card_coe, Fintype.card_congr equiv, Fintype.card_fin] at count
    exact Finset.card_image_le.trans count

/-- Encoding a constant word by selecting the two constant input wires
uses no gates. -/
theorem constantMessage {n b : ℕ} (space : 2 ≤ n) (word : Fin b → ZMod 2) :
    ∃ (H : Circuit) (pick : Fin b → Fin (n + H.size)),
      H.gates = [] ∧ ReadsBack n H ∧
      ∀ (inputs : List Bool), inputs.getD 0 true = false → inputs.getD 1 false = true →
        ∀ j, (((H.wires inputs).getD (pick j).val false).toNat : ZMod 2) = word j := by
  let H : Circuit := ⟨[], 0⟩
  let pick (j : Fin b) : Fin (n + H.size) := ⟨if word j = 1 then 1 else 0, by
    change (if word j = 1 then 1 else 0) < n
    split_ifs <;> omega⟩
  refine ⟨H, pick, rfl, ?_, ?_⟩
  · intro j hj
    simp [H] at hj
  · intro inputs zero one j
    have zeroAt : inputs.getD 0 false = false := by
      cases inputs with
      | nil => simp
      | cons x xs => simpa using zero
    have bits : word j = 0 ∨ word j = 1 := by
      generalize word j = w
      revert w
      decide
    change ((inputs.getD (if word j = 1 then 1 else 0) false).toNat : ZMod 2) = word j
    rcases bits with h | h
    · rw [h, if_neg (by decide : (0 : ZMod 2) ≠ 1), zeroAt]
      rfl
    · rw [h, if_pos rfl, one]
      rfl

def pigeonClause {m n : ℕ} (G : BipGraph m n) (i : Fin m) : Clause (GEdge G) :=
  Finset.univ.filter (fun l => l.1.1.1 = i ∧ l.2 = true)

/-- Every assignment violates a functional graph pigeonhole clause when
there are more pigeons than holes. -/
theorem graphViolation {m n : ℕ} (G : BipGraph m n) (deficit : n < m)
    (x : GEdge G → Bool) : ∃ cl ∈ funGraphPHP G, ¬ ClauseSat x cl := by
  classical
  by_contra no
  push Not at no
  have each (i : Fin m) : ∃ e : GEdge G, e.val.1 = i ∧ x e = true := by
    have sat := no (pigeonClause G i) (Or.inl (Or.inl ⟨i, rfl⟩))
    obtain ⟨l, mem, hit⟩ := sat
    obtain ⟨own, polarity⟩ := (Finset.mem_filter.mp mem).2
    exact ⟨l.1, own, hit.trans polarity⟩
  choose edge on assigned using each
  have injection : Function.Injective (fun i => (edge i).val.2) := by
    intro i j equal
    by_contra different
    have distinct : (edge i).val.1 ≠ (edge j).val.1 := by simpa [on] using different
    have sat := no ({(edge i, false), (edge j, false)} : Clause (GEdge G))
      (Or.inl (Or.inr ⟨edge i, edge j, equal, distinct, rfl⟩))
    obtain ⟨l, hit, value⟩ := sat
    rcases Finset.mem_insert.mp hit with rfl | hit
    · simp [assigned] at value
    · obtain rfl := Finset.mem_singleton.mp hit
      simp [assigned] at value
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_fin] at count
  omega

noncomputable def graphClauses {m n : ℕ} (G : BipGraph m n) : Finset (Clause (GEdge G)) := by
  classical
  exact Finset.univ.filter fun cl => cl ∈ funGraphPHP G

theorem memGraphClauses {m n : ℕ} (G : BipGraph m n) (cl : Clause (GEdge G)) :
    cl ∈ graphClauses G ↔ cl ∈ funGraphPHP G := by
  classical
  simp [graphClauses]

private def holeEdge {m n : ℕ} (G : BipGraph m n) (j : Fin n) (i : rightNbrs G j) : GEdge G :=
  ⟨(i.val, j), (Finset.mem_filter.mp i.property).2⟩

private def pigeonEdge {m n : ℕ} (G : BipGraph m n) (i : Fin m) (j : G i) : GEdge G :=
  ⟨(i, j.val), j.property⟩

theorem graphClauseCount {m n d : ℕ} (G : BipGraph m n) (left : LeftDegLe G d) (right : RightDegLe G d) :
    (graphClauses G).card ≤ m + n*(d*d) + m*(d*d) := by
  classical
  let H := Σ j : Fin n, rightNbrs G j × rightNbrs G j
  let P := Σ i : Fin m, G i × G i
  let pos := Finset.univ.image (pigeonClause G)
  let holes := (Finset.univ : Finset H).image fun a =>
    ({(holeEdge G a.1 a.2.1, false), (holeEdge G a.1 a.2.2, false)} : Clause (GEdge G))
  let functions := (Finset.univ : Finset P).image fun a =>
    ({(pigeonEdge G a.1 a.2.1, false), (pigeonEdge G a.1 a.2.2, false)} : Clause (GEdge G))
  have covered : graphClauses G ⊆ (pos ∪ holes) ∪ functions := by
    intro cl mem
    rcases (memGraphClauses G cl).mp mem with base | f
    · rcases base with p | h
      · obtain ⟨i, rfl⟩ := p
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · obtain ⟨⟨⟨p, j⟩, e⟩, ⟨⟨q, k⟩, e'⟩, (same : j = k), _, rfl⟩ := h
        subst k
        have e₁ : p ∈ rightNbrs G j := by simp [rightNbrs, e]
        have e₂ : q ∈ rightNbrs G j := by simp [rightNbrs, e']
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨j, ⟨p, e₁⟩, ⟨q, e₂⟩⟩, Finset.mem_univ _, rfl⟩))
    · obtain ⟨⟨⟨p, j⟩, e⟩, ⟨⟨q, k⟩, e'⟩, (same : p = q), _, rfl⟩ := f
      subst q
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨p, ⟨j, e⟩, ⟨k, e'⟩⟩, Finset.mem_univ _, rfl⟩)
  have posBound : pos.card ≤ m := Finset.card_image_le.trans_eq (by simp)
  have holeCount : Fintype.card H ≤ n*(d*d) := by
    dsimp [H]
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _j : Fin n, d*d := by
        apply Finset.sum_le_sum
        intro j _
        simpa using Nat.mul_le_mul (right j) (right j)
      _ = _ := by simp
  have functionCount : Fintype.card P ≤ m*(d*d) := by
    dsimp [P]
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : Fin m, d*d := by
        apply Finset.sum_le_sum
        intro i _
        simpa using Nat.mul_le_mul (left i) (left i)
      _ = _ := by simp
  have holeBound : holes.card ≤ n*(d*d) := Finset.card_image_le.trans (by simpa using holeCount)
  have functionBound : functions.card ≤ m*(d*d) := Finset.card_image_le.trans (by simpa using functionCount)
  calc
    _ ≤ ((pos ∪ holes) ∪ functions).card := Finset.card_le_card covered
    _ ≤ (pos ∪ holes).card + functions.card := Finset.card_union_le _ _
    _ ≤ (pos.card + holes.card) + functions.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add posBound holeBound) functionBound

end ClauseSearchUpper

#print axioms ClauseSearchUpper.assignLists
#print axioms ClauseSearchUpper.constantMessage
#print axioms ClauseSearchUpper.graphViolation
#print axioms ClauseSearchUpper.graphClauseCount
