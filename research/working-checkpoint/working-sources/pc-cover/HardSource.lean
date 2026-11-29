import PEqualNP.ProofComplexity.L043
import PEqualNP.ProofComplexity.L046
import PEqualNP.ProofComplexity.Helpers.ThreeCnf

namespace PEqualNP.ResolutionCover.PC

open PEqualNP.ProofComplexity
open PEqualNP.Expanders
open PEqualNP.ProofComplexity.Helpers
open PEqualNP.ProofComplexity.Helpers.ThreeCnf
open MvPolynomial

-- Graph PHP counting lemmas from PEqualNP.ProofComplexity.Helpers.PhpFinal.
/-- A graph of left degree at most `b` has at most `m * b` edges. -/
private theorem card_gedge_le {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hb : LeftDegLe G b) :
    Fintype.card (GEdge G) ≤ m * b := by
  classical
  rw [Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ((Finset.univ.filter (fun e : Fin m × Fin N => e.2 ∈ G e.1)).filter
        (fun e => e.1 = i)).card ≤ b := by
    intro i _
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_) (hb i)
    · intro e he
      have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      have h1 := (Finset.mem_filter.mp he'.1).2
      rw [he'.2] at h1
      exact Finset.mem_coe.mpr h1
    · intro e he e' he' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2
      exact Prod.ext (h1.trans h2.symm) h
  calc _ ≤ ∑ _i : Fin m, b := Finset.sum_le_sum hfib
    _ = m * b := by simp

/-- The clauses of the pigeonhole formula on a graph of left degree at most `b` have at most
`max b 2` literals. -/
private theorem graphPHP_width {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hb : LeftDegLe G b) :
    ∀ C ∈ graphPHP G, C.card ≤ max b 2 := by
  classical
  intro C hC
  rcases hC with ⟨i, rfl⟩ | ⟨e, e', -, -, rfl⟩
  · refine le_trans (le_trans
      (Finset.card_le_card_of_injOn (fun l : Literal (GEdge G) => l.1.1.2) ?_ ?_) (hb i))
      (le_max_left _ _)
    · intro l hl
      have hl' := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
      have h1 : l.1.1.2 ∈ G l.1.1.1 := l.1.2
      rw [hl'.1] at h1
      exact Finset.mem_coe.mpr h1
    · intro l hl l' hl' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hl')).2
      exact Prod.ext (Subtype.ext (Prod.ext (h1.1.trans h2.1.symm) h)) (h1.2.trans h2.2.symm)
  · exact le_trans Finset.card_le_two (le_max_right _ _)

-- Satisfiability and clause counting lemmas from
-- PEqualNP.ProofComplexity.Helpers.ThreeCnfFamily.
/-- With more pigeons than holes, the pigeonhole formula on a graph is unsatisfiable. -/
private theorem graphPHP_unsat {m N : ℕ} (G : BipGraph m N) (h : N < m) :
    ¬ Satisfiable (graphPHP G) := by
  classical
  rintro ⟨a, ha⟩
  have hp : ∀ i : Fin m, ∃ e : GEdge G, e.1.1 = i ∧ a e = true := by
    intro i
    obtain ⟨l, hl, hal⟩ := ha _ (Or.inl ⟨i, rfl⟩)
    have h2 := (Finset.mem_filter.mp hl).2
    exact ⟨l.1, h2.1, by rw [hal, h2.2]⟩
  choose g hg1 hg2 using hp
  obtain ⟨i, i', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (g i).1.2)
    (by simpa using h)
  obtain ⟨l, hl, hal⟩ := ha _ (Or.inr ⟨g i, g i', heq, by rw [hg1, hg1]; exact hne, rfl⟩)
  rcases Finset.mem_insert.mp hl with rfl | hl
  · simp [hg2] at hal
  · rw [Finset.mem_singleton] at hl
    subst hl
    simp [hg2] at hal

/-- With right degree at most `b`, there are at most `b` times the number of edges many pairs
of edges into the same hole. -/
private theorem card_pairs_le {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hR : RightDegLe G b) :
    ((Finset.univ : Finset (GEdge G × GEdge G)).filter (fun p => p.1.1.2 = p.2.1.2)).card
      ≤ Fintype.card (GEdge G) * b := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ e ∈ (Finset.univ : Finset (GEdge G)),
      (((Finset.univ : Finset (GEdge G × GEdge G)).filter
        (fun p => p.1.1.2 = p.2.1.2)).filter (fun p => p.1 = e)).card ≤ b := by
    intro e _
    refine le_trans (Finset.card_le_card_of_injOn (t := rightNbrs G e.1.2)
      (fun p : GEdge G × GEdge G => p.2.1.1) ?_ ?_) (hR e.1.2)
    · intro p hp
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have h1 := (Finset.mem_filter.mp hp'.1).2
      have h2 : p.2.1.2 ∈ G p.2.1.1 := p.2.2
      rw [← h1, hp'.2] at h2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · intro p hp p' hp' h
      have hq := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
      have h1 := (Finset.mem_filter.mp hq.1).2
      have h1' := (Finset.mem_filter.mp hq'.1).2
      have e1 : p.1 = p'.1 := hq.2.trans hq'.2.symm
      have e2 : p.2.1.2 = p'.2.1.2 := by rw [← h1, ← h1', e1]
      exact Prod.ext e1 (Subtype.ext (Prod.ext h e2))
  calc _ ≤ ∑ _e : GEdge G, b := Finset.sum_le_sum hfib
    _ = Fintype.card (GEdge G) * b := by simp

/-- With left and right degrees at most `b`, the pigeonhole formula on a graph has at most
`m + m * b * b` clauses. -/
private theorem card_graphPHP_le {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hL : LeftDegLe G b)
    (hR : RightDegLe G b) [Fintype ↥(graphPHP G)] :
    Fintype.card ↥(graphPHP G) ≤ m + m * b * b := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (GEdge G × GEdge G),
      S = Finset.univ.filter (fun p => p.1.1.2 = p.2.1.2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Clause (GEdge G)),
      T = (Finset.univ : Finset (Fin m)).image
          (fun i => Finset.univ.filter (fun l : Literal (GEdge G) => l.1.1.1 = i ∧ l.2 = true))
        ∪ S.image (fun p => {(p.1, false), (p.2, false)}) := ⟨_, rfl⟩
  have hsub : ∀ C, C ∈ graphPHP G → C ∈ T := by
    rintro C (⟨i, rfl⟩ | ⟨e, e', h, -, rfl⟩)
    · rw [hT]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · rw [hT]
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e, e'), ?_, rfl⟩)
      rw [hS]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hinj : Function.Injective
      (fun x : ↥(graphPHP G) => (⟨x.1, hsub x.1 x.2⟩ : {C // C ∈ T})) :=
    fun x y h => Subtype.ext (congrArg (fun z : {C // C ∈ T} => z.1) h)
  have hSc : S.card ≤ m * b * b := by
    rw [hS]
    exact le_trans (card_pairs_le G b hR)
      (Nat.mul_le_mul_right _ (card_gedge_le G b hL))
  have hTc : T.card ≤ m + S.card := by
    rw [hT]
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ Finset.card_image_le)
    refine le_trans Finset.card_image_le ?_
    simp
  calc Fintype.card ↥(graphPHP G) ≤ Fintype.card {C // C ∈ T} :=
        Fintype.card_le_of_injective _ hinj
    _ = T.card := Fintype.card_coe T
    _ ≤ m + S.card := hTc
    _ ≤ m + m * b * b := Nat.add_le_add_left hSc _

private theorem to3_nonempty {V : Type} (F : Set (Clause V)) (w : Nat) :
    ∀ C ∈ to3 F w, C.Nonempty := by
  classical
  rintro C ⟨D, rfl | ⟨i, l, _, rfl⟩ | rfl⟩ <;> simp

/-- A width-`w` clause contributes two end clauses and at most `w` transition clauses. -/
private theorem finite_to3 {V : Type} [Fintype V] (F : Set (Clause V))
    [Fintype ↥F] (w : Nat) (width : ∀ C ∈ F, C.card ≤ w) :
    ∃ H : Finset (Clause (V ⊕ (↥F × Fin (w + 1)))),
      (↑H : Set (Clause (V ⊕ (↥F × Fin (w + 1))))) = to3 F w ∧
      H.card ≤ Fintype.card ↥F * (w + 2) := by
  classical
  let atSlot (p : ↥F × (Fin w ⊕ Bool)) : Clause (V ⊕ (↥F × Fin (w + 1))) :=
    match p.2 with
    | Sum.inl i =>
      match p.1.1.toList[i.val]? with
      | none => ∅
      | some l =>
        {(Sum.inr (p.1, idx w i.val), false), (Sum.inl l.1, l.2),
          (Sum.inr (p.1, idx w (i.val + 1)), true)}
    | Sum.inr false => {(Sum.inr (p.1, idx w 0), true)}
    | Sum.inr true => {(Sum.inr (p.1, idx w p.1.1.card), false)}
  have finite : (to3 F w).Finite := Set.toFinite _
  refine ⟨finite.toFinset, finite.coe_toFinset, ?_⟩
  have included : finite.toFinset ⊆ Finset.univ.image atSlot := by
    intro C hC
    rcases finite.mem_toFinset.mp hC with ⟨D, rfl | ⟨i, l, hget, rfl⟩ | rfl⟩
    · exact Finset.mem_image.mpr ⟨(D, Sum.inr false), Finset.mem_univ _, rfl⟩
    · obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hget
      have iw : i < w := (by simpa only [Finset.length_toList] using hi :
        i < D.1.card).trans_le (width _ D.2)
      refine Finset.mem_image.mpr ⟨(D, Sum.inl ⟨i, iw⟩), Finset.mem_univ _, ?_⟩
      simp [atSlot, hget]
    · exact Finset.mem_image.mpr ⟨(D, Sum.inr true), Finset.mem_univ _, rfl⟩
  calc
    finite.toFinset.card ≤ (Finset.univ.image atSlot).card := Finset.card_le_card included
    _ ≤ (Finset.univ : Finset (↥F × (Fin w ⊕ Bool))).card := Finset.card_image_le
    _ = Fintype.card ↥F * (w + 2) := by simp [Fintype.card_prod, Fintype.card_sum]

-- Clause renaming follows ThreeCnfFamily; degree preservation follows
-- PEqualNP.ProofComplexity.Helpers.LiftRankSmall.
private def ren {V W : Type} [DecidableEq W] (e : V ≃ W) (C : Clause V) : Clause W :=
  C.image (fun l => (e l.1, l.2))

private theorem ren_inverse {V W : Type} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (C : Clause V) : ren e.symm (ren e C) = C := by
  unfold ren
  rw [Finset.image_image]
  change C.image (fun l : Literal V => (e.symm (e l.1), l.2)) = C
  simp

private theorem ren_unsat {V W : Type} [DecidableEq W] (e : V ≃ W)
    (F : Set (Clause V)) (h : ¬ Satisfiable F) : ¬ Satisfiable (ren e '' F) := by
  rintro ⟨a, ha⟩
  refine h ⟨fun v => a (e v), fun C hC => ?_⟩
  obtain ⟨l', hl', hal⟩ := ha _ ⟨C, hC, rfl⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
  exact ⟨l, hl, hal⟩

private theorem rename_clausePoly {V W : Type} [DecidableEq W] (e : V ≃ W) (C : Clause V) :
    MvPolynomial.rename e (clausePoly C) = clausePoly (ren e C) := by
  unfold clausePoly ren
  rw [map_prod, Finset.prod_image]
  · refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs <;> simp
  · intro l _ l' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) h.2

private theorem rename_pc {V W : Type} [DecidableEq W] (e : V ≃ W) (F : Set (Clause V))
    (d : Nat) (h : PCRefutable (cnfSystem F) d) :
    PCRefutable (cnfSystem (ren e '' F)) d := by
  have hr := pcDerivable_replay (F := cnfSystem F) (G := cnfSystem (ren e '' F))
    (T := 1) (D := d) (s := 0) (fun v => MvPolynomial.X (e v)) (fun j => by simp)
    1 (by simp) ?_ h
  · simpa [PCRefutable] using hr
  · intro a ha hdeg
    have hb : MvPolynomial.bind₁ (fun v => (MvPolynomial.X (e v) : MvPolynomial W (ZMod 2))) a
        = MvPolynomial.rename e a := by
      have := MvPolynomial.bind₁_rename (R := ZMod 2) MvPolynomial.X e a
      rw [MvPolynomial.bind₁_X_left] at this
      exact this.symm
    rw [one_mul, hb, one_mul, add_zero]
    have hdeg' := (MvPolynomial.totalDegree_rename_le e a).trans hdeg
    refine .ax ?_ hdeg'
    rcases ha with ⟨v, rfl⟩ | ⟨C, hC, rfl⟩
    · exact Or.inl ⟨e v, by simp⟩
    · exact Or.inr ⟨ren e C, ⟨C, hC, rfl⟩, rename_clausePoly e C⟩

private theorem ren_pc_lower {V W : Type} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (F : Set (Clause V)) (d : Nat)
    (h : ¬ PCRefutable (cnfSystem F) d) :
    ¬ PCRefutable (cnfSystem (ren e '' F)) d := by
  intro renamed
  apply h
  have back := rename_pc e.symm (ren e '' F) d renamed
  have eq : ren e.symm '' (ren e '' F) = F := by
    rw [Set.image_image]
    have comp : (fun C => ren e.symm (ren e C)) = id := funext (ren_inverse e)
    rw [comp, Set.image_id]
  rwa [eq] at back

/-- Unsatisfiable nonempty-clause 3-CNFs with linearly many variables and clauses and a linear
polynomial-calculus degree lower bound over `ZMod 2`. -/
theorem hard_3cnf_family :
    ∃ K A : Nat, 0 < K ∧ 0 < A ∧ ∀ N : Nat, 2 * K ≤ N →
      ∃ (n : Nat) (F : Finset (Clause (Fin n))),
        (∀ C ∈ F, C.Nonempty ∧ C.card ≤ 3) ∧
        ¬ Satisfiable (↑F : Set (Clause (Fin n))) ∧
        ¬ PCRefutable (cnfSystem (↑F : Set (Clause (Fin n)))) (N / K) ∧
        n + F.card ≤ A * N := by
  classical
  obtain ⟨b, s₀, n₀, spos, graphs⟩ := L043
  let w := max b 2
  have wtwo : 2 ≤ w := le_max_right _ _
  have bw : b ≤ w := le_max_left _ _
  let K := max (4 * s₀ * w) (max n₀ ((4 * w + 2) * s₀))
  let A₀ := w + (1 + w * w) * (2 * w + 3)
  have kbase : 4 * s₀ * w ≤ K := le_max_left _ _
  have kpos : 0 < K := by
    have positive : 0 < 4 * s₀ * w :=
      Nat.mul_pos (Nat.mul_pos (by decide) spos) (by omega)
    exact positive.trans_le kbase
  have apos : 0 < 2 * A₀ := by unfold A₀; omega
  refine ⟨K, 2 * A₀, kpos, apos, ?_⟩
  intro N large
  have npos : 1 ≤ N := by omega
  have max_le_K : max n₀ ((4 * w + 2) * s₀) ≤ K := le_max_right _ _
  have start : n₀ ≤ N := (le_max_left _ _).trans (max_le_K.trans (by omega))
  have extra : 2 * ((4 * w + 2) * s₀) ≤ N :=
    (Nat.mul_le_mul_left 2 ((le_max_right _ _).trans max_le_K)).trans large
  obtain ⟨G, left, right, expands⟩ := graphs N start
  let D := N / K
  have degree : 2 * (w * D + 2 * w + 1) ≤ N / s₀ := by
    rw [Nat.le_div_iff_mul_le spos]
    have limit : 4 * (s₀ * w * D) ≤ N := calc
      4 * (s₀ * w * D) = (4 * s₀ * w) * D := by ring
      _ ≤ K * D := Nat.mul_le_mul_right D kbase
      _ = D * K := Nat.mul_comm _ _
      _ ≤ N := Nat.div_mul_le_self N K
    have eq : 2 * (w * D + 2 * w + 1) * s₀ =
        2 * (s₀ * w * D) + (4 * w + 2) * s₀ := by ring
    rw [eq]
    omega
  let F₀ := graphPHP G
  have wide : ∀ C ∈ F₀, C.card ≤ w := graphPHP_width G b left
  have hard : ¬ PCRefutable (cnfSystem (to3 F₀ w)) D :=
    to3_pc_lower F₀ w D (by omega) wide (L046 (N + 1) N G (N / s₀) _ expands degree)
  let instF : Fintype ↥F₀ := Fintype.ofFinite _
  let V := GEdge G ⊕ (↥F₀ × Fin (w + 1))
  let e := Fintype.equivFin V
  obtain ⟨F₃, exact3, card3⟩ := finite_to3 F₀ w wide
  let F := F₃.image (ren e)
  have renamed : (↑F : Set (Clause (Fin (Fintype.card V)))) = ren e '' to3 F₀ w := by
    unfold F
    rw [Finset.coe_image, exact3]
  refine ⟨Fintype.card V, F, ?_, ?_, ?_, ?_⟩
  · intro C hc
    obtain ⟨C₃, hc₃, rfl⟩ := Finset.mem_image.mp hc
    have hmem : C₃ ∈ to3 F₀ w := exact3 ▸ (show C₃ ∈ (↑F₃ : Set _) from hc₃)
    obtain ⟨l, hl⟩ := to3_nonempty F₀ w C₃ hmem
    exact ⟨⟨(e l.1, l.2), Finset.mem_image_of_mem _ hl⟩,
      Finset.card_image_le.trans (to3_width F₀ w C₃ hmem)⟩
  · rw [renamed]
    exact ren_unsat e _ (to3_unsat F₀ w (graphPHP_unsat G (Nat.lt_succ_self N)))
  · rw [renamed]
    exact ren_pc_lower e _ D hard
  · have edges : Fintype.card (GEdge G) ≤ (N + 1) * w :=
      (card_gedge_le G b left).trans (Nat.mul_le_mul_left _ bw)
    have clauses : Fintype.card ↥F₀ ≤ (N + 1) * (1 + w * w) := calc
      Fintype.card ↥F₀ ≤ (N + 1) + (N + 1) * b * b := card_graphPHP_le G b left right
      _ ≤ (N + 1) + (N + 1) * w * w :=
        Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ bw) bw) _
      _ = (N + 1) * (1 + w * w) := by ring
    have varCount : Fintype.card V ≤
        (N + 1) * w + ((N + 1) * (1 + w * w)) * (w + 1) := by
      rw [show Fintype.card V = Fintype.card (GEdge G) + Fintype.card ↥F₀ * (w + 1)
        from to3_card F₀ w]
      exact Nat.add_le_add edges (Nat.mul_le_mul_right _ clauses)
    have finalClauses : F.card ≤ ((N + 1) * (1 + w * w)) * (w + 2) :=
      (Finset.card_image_le.trans card3).trans (Nat.mul_le_mul_right _ clauses)
    calc
      Fintype.card V + F.card ≤
          (N + 1) * w + ((N + 1) * (1 + w * w)) * (w + 1) +
          ((N + 1) * (1 + w * w)) * (w + 2) :=
        Nat.add_le_add varCount finalClauses
      _ = (N + 1) * A₀ := by unfold A₀; ring
      _ ≤ (2 * N) * A₀ := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * A₀) * N := by ring

end PEqualNP.ResolutionCover.PC
