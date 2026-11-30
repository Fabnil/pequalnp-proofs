import SharedMaxAdd

namespace PEqualNP.ResolutionCover.SharedMaxAdd

open scoped BigOperators

private def OptimalOn {A W : Type} (worlds : Set W)
    (score : W → (A → ℝ) → ℝ) (e : Expr A) : Prop :=
  ∀ w, (∀ a ∈ worlds, score a w ≤ e.eval w) ∧
    ∃ a ∈ worlds, e.eval w = score a w

private def fiber {W : Type} (worlds : Set W) (key : W → Bool) (b : Bool) : Set W :=
  {a | a ∈ worlds ∧ key a = b}

private theorem add_fixed_charge {A W : Type} {worlds : Set W}
    {score residual : W → (A → ℝ) → ℝ} (charge e : Expr A)
    (optimal : OptimalOn worlds residual e)
    (split : ∀ a ∈ worlds, ∀ w, score a w = charge.eval w + residual a w) :
    OptimalOn worlds score (.add charge e) := by
  intro w
  obtain ⟨upper, a, ha, attained⟩ := optimal w
  refine ⟨?_, a, ha, ?_⟩
  · intro b hb
    rw [Expr.eval, split b hb w]
    exact add_le_add (le_refl _) (upper b hb)
  · rw [Expr.eval, split a ha w, attained]

private theorem merge_fibers {A W : Type} (worlds : Set W) (key : W → Bool)
    (nonempty : worlds.Nonempty) (score : W → (A → ℝ) → ℝ) (slack cap : ℕ)
    (branches : ∀ b, (fiber worlds key b).Nonempty →
      ∃ e : Expr A, e.size + slack ≤ cap ∧ OptimalOn (fiber worlds key b) score e) :
    ∃ e : Expr A, e.size + 2 * slack ≤ 2 * cap + 1 ∧ OptimalOn worlds score e := by
  classical
  have single (b : Bool) (noOther : ¬ (fiber worlds key (!b)).Nonempty) :
      ∃ e : Expr A, e.size + 2 * slack ≤ 2 * cap + 1 ∧ OptimalOn worlds score e := by
    have belongs (a : W) (ha : a ∈ worlds) : a ∈ fiber worlds key b := by
      refine ⟨ha, ?_⟩
      cases b <;> cases picked : key a
      all_goals first
      | rfl
      | exact (noOther ⟨a, ha, picked⟩).elim
    obtain ⟨a, ha⟩ := nonempty
    obtain ⟨e, size, fit⟩ := branches b ⟨a, belongs a ha⟩
    refine ⟨e, by omega, ?_⟩
    intro w
    obtain ⟨upper, a, ha, hits⟩ := fit w
    exact ⟨fun x hx => upper x (belongs x hx), a, ha.1, hits⟩
  by_cases noLeft : ¬ (fiber worlds key false).Nonempty
  · exact single true noLeft
  by_cases noRight : ¬ (fiber worlds key true).Nonempty
  · exact single false noRight
  obtain ⟨left, sizeLeft, fitLeft⟩ := branches false (not_not.mp noLeft)
  obtain ⟨right, sizeRight, fitRight⟩ := branches true (not_not.mp noRight)
  refine ⟨.maximum left right, ?_, ?_⟩
  · simp only [Expr.size]
    omega
  · intro w
    refine ⟨?_, ?_⟩
    · intro a ha
      change score a w ≤ max (left.eval w) (right.eval w)
      cases picked : key a
      · exact ((fitLeft w).1 a ⟨ha, picked⟩).trans (le_max_left _ _)
      · exact ((fitRight w).1 a ⟨ha, picked⟩).trans (le_max_right _ _)
    · rcases le_total (left.eval w) (right.eval w) with better | better
      · obtain ⟨a, ha, hits⟩ := (fitRight w).2
        exact ⟨a, ha.1, (max_eq_right better).trans hits⟩
      · obtain ⟨a, ha, hits⟩ := (fitLeft w).2
        exact ⟨a, ha.1, (max_eq_left better).trans hits⟩

private theorem exists_sum_expr {I A : Type} (read : I → A) (rows : Finset I) :
    ∃ e : Expr A, e.size = 2 * rows.card + 1 ∧ ∀ w, e.eval w = ∑ i ∈ rows, w (read i) := by
  classical
  induction rows using Finset.induction_on with
  | empty => exact ⟨.zero, by simp [Expr.size], by simp [Expr.eval]⟩
  | insert i rows absent ih =>
    obtain ⟨e, size, evaluates⟩ := ih
    refine ⟨.add (.input (read i)) e, ?_, ?_⟩
    · simp only [Expr.size, size, Finset.card_insert_of_notMem absent]
      omega
    · intro w
      simp only [Expr.eval, evaluates, Finset.sum_insert absent]

private noncomputable def scoreOn {I W : Type} (mode : W → I → Bool)
    (rows : Finset I) (a : W) (w : (I × Bool) → ℝ) : ℝ :=
  ∑ i ∈ rows, w (i, mode a i)

private theorem score_partition {I W : Type} [Fintype I] [DecidableEq I]
    (mode : W → I → Bool) (seen attached : Finset I) (a : W) (w : (I × Bool) → ℝ) :
    scoreOn mode (Finset.univ \ seen) a w = scoreOn mode (attached \ seen) a w +
      scoreOn mode (Finset.univ \ (seen ∪ attached)) a w := by
  have disjoint : Disjoint (attached \ seen) (Finset.univ \ (seen ∪ attached)) := by
    apply Finset.disjoint_left.mpr
    intro i hNew hLater
    exact (Finset.mem_sdiff.mp hLater).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hNew).1)
  have union : (attached \ seen) ∪ (Finset.univ \ (seen ∪ attached)) = Finset.univ \ seen := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  unfold scoreOn
  rw [← Finset.sum_union disjoint, union]

private theorem two_other_positions : ∀ a b p q : Fin 3,
    p ≠ q → a ≠ p → b ≠ p → (a = q ↔ b = q) → a = b := by decide

private theorem at_most_two_new {I : Type} [DecidableEq I] (rows : Fin 3 → I)
    (seen : Finset I) (p : Fin 3) (seenP : rows p ∈ seen) :
    ((Finset.univ.image rows) \ seen).card ≤ 2 := by
  calc
    _ ≤ ((Finset.univ.erase p).image rows).card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp inside
      have other : q ≠ p := fun h => outside (h ▸ seenP)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨other, Finset.mem_univ _⟩, rfl⟩
    _ ≤ (Finset.univ.erase p).card := Finset.card_image_le
    _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]

/-- A connected finite family of components has a shared maximum of sums whose
expression size is singly exponential in the number of ternary constraints. -/
theorem exists_branching_score_expr {I L W : Type} [Fintype I] [Fintype L] [Nonempty I]
    [Nonempty W] (rows : L → Fin 3 → I) (pick : W → L → Fin 3) (mode : W → I → Bool)
    (boundary : ∀ seen : Finset I, seen.Nonempty → seen ≠ Finset.univ →
      ∃ l p q, rows l p ∈ seen ∧ rows l q ∉ seen)
    (agrees : ∀ a b l, pick a l = pick b l → ∀ p, mode a (rows l p) = mode b (rows l p))
    (same_cover_status : ∀ a b l p, mode a (rows l p) = mode b (rows l p) →
      (pick a l = p ↔ pick b l = p)) :
    ∃ e : Expr (I × Bool), e.size ≤ 28 * 2 ^ Fintype.card L ∧ ∀ w,
      (∀ a, (∑ i, w (i, mode a i)) ≤ e.eval w) ∧
      ∃ a, e.eval w = ∑ i, w (i, mode a i) := by
  classical
  have residual : ∀ n (pending : Finset L), pending.card = n →
      ∀ (seen : Finset I) (worlds : Set W), seen.Nonempty → worlds.Nonempty →
      (∀ a ∈ worlds, ∀ b ∈ worlds, ∀ i ∈ seen, mode a i = mode b i) →
      (∀ l ∉ pending, ∀ p, rows l p ∈ seen) →
      ∃ e : Expr (I × Bool), e.size + 13 ≤ 14 * 2 ^ n ∧
        OptimalOn worlds (scoreOn mode (Finset.univ \ seen)) e := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro pending size seen worlds seenNE worldNE fixed used
      by_cases full : seen = Finset.univ
      · subst seen
        refine ⟨.zero, ?_, ?_⟩
        · have positive : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_two_pow
          simp only [Expr.size]
          omega
        · intro w
          obtain ⟨a, ha⟩ := worldNE
          exact ⟨fun _ _ => by simp [scoreOn, Expr.eval], a, ha, by simp [scoreOn, Expr.eval]⟩
      obtain ⟨l, p, q, inside, outside⟩ := boundary seen seenNE full
      have unused : l ∈ pending := by
        by_contra absent
        exact outside (used l absent q)
      have fewer : (pending.erase l).card < n := size ▸ Finset.card_erase_lt_of_mem unused
      have successor : (pending.erase l).card + 1 = n :=
        (Finset.card_erase_add_one unused).trans size
      let attached : Finset I := Finset.univ.image (rows l)
      let next := seen ∪ attached
      let fresh := attached \ seen
      let other : Fin 3 := p + 1
      let key (a : W) : Bool := decide (pick a l = other)
      have pNeOther : p ≠ other := (by decide : ∀ p : Fin 3, p ≠ p + 1) p
      have samePick {a b : W} (ha : a ∈ worlds) (hb : b ∈ worlds) (same : key a = key b) :
          pick a l = pick b l := by
        have status := same_cover_status a b l p (fixed a ha b hb _ inside)
        by_cases atP : pick a l = p
        · exact atP.trans (status.mp atP).symm
        · exact two_other_positions _ _ p other pNeOther atP (fun hit => atP (status.mpr hit))
            (decide_eq_decide.mp same)
      have branch (b : Bool) (has : (fiber worlds key b).Nonempty) :
          ∃ e : Expr (I × Bool), e.size + 7 ≤ 14 * 2 ^ (pending.erase l).card ∧
            OptimalOn (fiber worlds key b) (scoreOn mode (Finset.univ \ seen)) e := by
        have nextFixed : ∀ a ∈ fiber worlds key b, ∀ c ∈ fiber worlds key b,
            ∀ i ∈ next, mode a i = mode c i := by
          intro a ha c hc i hi
          rcases Finset.mem_union.mp hi with old | new
          · exact fixed a ha.1 c hc.1 i old
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp new
            exact agrees a c l (samePick ha.1 hc.1 (ha.2.trans hc.2.symm)) j
        have nextUsed : ∀ k ∉ pending.erase l, ∀ j, rows k j ∈ next := by
          intro k absent j
          by_cases current : k = l
          · subst k
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          · have none : k ∉ pending := fun member => absent (Finset.mem_erase.mpr ⟨current, member⟩)
            exact Finset.mem_union_left _ (used k none j)
        have nextNE : next.Nonempty := seenNE.mono fun _ hi => Finset.mem_union_left _ hi
        obtain ⟨e, eSize, eFit⟩ := ih _ fewer (pending.erase l) rfl next (fiber worlds key b)
          nextNE has nextFixed nextUsed
        obtain ⟨representative, member⟩ := has
        obtain ⟨charge, chargeSize, chargeFit⟩ := exists_sum_expr
          (fun i => (i, mode representative i)) fresh
        have chargeCap : fresh.card ≤ 2 := at_most_two_new (rows l) seen p inside
        refine ⟨.add charge e, ?_, add_fixed_charge charge e eFit ?_⟩
        · simp only [Expr.size, chargeSize]
          omega
        · intro a ha w
          have fixedCharge : scoreOn mode fresh a w = charge.eval w := by
            rw [chargeFit]
            apply Finset.sum_congr rfl
            intro i hi
            rw [nextFixed a ha representative member i
              (Finset.mem_union_right _ (Finset.mem_sdiff.mp hi).1)]
          rw [score_partition mode seen attached a w, fixedCharge]
      obtain ⟨e, eSize, eFit⟩ := merge_fibers worlds key worldNE
        (scoreOn mode (Finset.univ \ seen)) 7 _ branch
      refine ⟨e, ?_, eFit⟩
      have power : 2 ^ n = (2 : ℕ) ^ (pending.erase l).card * 2 := by
        rw [← successor, pow_succ]
      rw [power]
      omega
  let root : I := Classical.choice inferInstance
  let key (a : W) := mode a root
  have worldNE : (Set.univ : Set W).Nonempty := ⟨Classical.choice inferInstance, Set.mem_univ _⟩
  have rootBranch (b : Bool) (has : (fiber Set.univ key b).Nonempty) :
      ∃ e : Expr (I × Bool), e.size + 11 ≤ 14 * 2 ^ Fintype.card L ∧
        OptimalOn (fiber Set.univ key b) (scoreOn mode Finset.univ) e := by
    have fixed : ∀ a ∈ fiber Set.univ key b, ∀ c ∈ fiber Set.univ key b,
        ∀ i ∈ ({root} : Finset I), mode a i = mode c i := by
      intro a ha c hc i hi
      rw [Finset.mem_singleton.mp hi]
      exact ha.2.trans hc.2.symm
    obtain ⟨e, size, fit⟩ := residual (Fintype.card L) Finset.univ Finset.card_univ {root}
      (fiber Set.univ key b) (Finset.singleton_nonempty _) has fixed
      (fun l absent => (absent (Finset.mem_univ l)).elim)
    let charge : Expr (I × Bool) := .input (root, b)
    refine ⟨.add charge e, ?_, add_fixed_charge charge e fit ?_⟩
    · simp only [Expr.size, charge]
      omega
    · intro a ha w
      have rootValue : mode a root = b := ha.2
      have pieces := score_partition mode ∅ {root} a w
      simp only [Finset.sdiff_empty, Finset.empty_union] at pieces
      rw [pieces]
      simp [scoreOn, charge, Expr.eval, rootValue]
  obtain ⟨e, size, fit⟩ := merge_fibers Set.univ key worldNE (scoreOn mode Finset.univ)
    11 _ rootBranch
  refine ⟨e, by omega, ?_⟩
  intro w
  obtain ⟨upper, a, _, hits⟩ := fit w
  exact ⟨fun a => upper a (Set.mem_univ a), a, hits⟩

end PEqualNP.ResolutionCover.SharedMaxAdd
