namespace PEqualNP.Outside.L_meta_61161.Normalize

private theorem extendLabels {k s : Nat} (hk : k ≤ s) (u : Fin k → Fin s)
    (inj : Function.Injective u) :
    ∃ e : Equiv.Perm (Fin s), ∀ j, e (Fin.castLE hk j) = u j := by
  classical
  let f (i : Fin s) := if h : i.val < k then u ⟨i.val, h⟩ else i
  have maps : Set.MapsTo f {i : Fin s | i.val < k} (Finset.univ : Finset (Fin s)) :=
    fun _ _ => Finset.mem_univ _
  have injOn : Set.InjOn f {i : Fin s | i.val < k} := by
    intro i hi j hj eq
    change i.val < k at hi
    change j.val < k at hj
    have eq' : u ⟨i.val, hi⟩ = u ⟨j.val, hj⟩ := by simpa [f, hi, hj] using eq
    exact Fin.ext (congrArg (fun x : Fin k => x.val) (inj eq'))
  obtain ⟨g, hg⟩ := maps.exists_equiv_extend_of_card_eq (by rw [Finset.card_univ]) injOn
  let univEquiv : (Finset.univ : Finset (Fin s)) ≃ Fin s :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨g.trans univEquiv, fun j => ?_⟩
  change (g (Fin.castLE hk j)).val = u j
  rw [hg (Fin.castLE hk j) (show (Fin.castLE hk j).val < k from j.isLt)]
  simp [f, j.isLt]

private noncomputable def skip {s : Nat} (p : Fin (s + 1)) :
    Fin s ≃ {i : Fin (s + 1) // i ≠ p} :=
  Equiv.ofBijective (fun i => ⟨p.succAbove i, p.succAbove_ne i⟩) (by
    constructor
    · intro i j eq
      exact Fin.succAbove_right_injective (congrArg Subtype.val eq)
    · intro i
      obtain ⟨j, eq⟩ := Fin.exists_succAbove_eq i.property
      exact ⟨j, Subtype.ext eq⟩)

private def extendAt {α : Type*} [DecidableEq α] (p q : α)
    (e : {x : α // x ≠ p} ≃ {x : α // x ≠ q}) : Equiv.Perm α where
  toFun x := if h : x ≠ p then (e ⟨x, h⟩).val else q
  invFun y := if h : y ≠ q then (e.symm ⟨y, h⟩).val else p
  left_inv x := by
    by_cases h : x ≠ p
    · simp only [dite_eq_left h, dite_eq_left (e ⟨x, h⟩).property]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, h⟩)
    · simp only [dite_eq_right h, dite_eq_right (not_not_intro (rfl : q = q))]
      exact (not_not.mp h).symm
  right_inv y := by
    by_cases h : y ≠ q
    · simp only [dite_eq_left h, dite_eq_left (e.symm ⟨y, h⟩).property]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, h⟩)
    · simp only [dite_eq_right h, dite_eq_right (not_not_intro (rfl : p = p))]
      exact (not_not.mp h).symm

private def restrictAt {α : Type*} {p q : α} (π : Equiv.Perm α) (hπ : π p = q) :
    {x : α // x ≠ p} ≃ {x : α // x ≠ q} where
  toFun x := ⟨π x, fun eq => x.property (π.injective (eq.trans hπ.symm))⟩
  invFun y := ⟨π.symm y, fun eq => y.property (by
    calc
      y.val = π (π.symm y) := (π.apply_symm_apply _).symm
      _ = π p := congrArg π eq
      _ = q := hπ)⟩
  left_inv x := Subtype.ext (π.symm_apply_apply x.val)
  right_inv y := Subtype.ext (π.apply_symm_apply y.val)

private noncomputable def forcedEquiv {s : Nat} {p q : Fin (s + 1)}
    (R : Fin s ≃ {i : Fin (s + 1) // i ≠ p})
    (C : Fin s ≃ {i : Fin (s + 1) // i ≠ q}) :
    Equiv.Perm (Fin s) ≃ {π : Equiv.Perm (Fin (s + 1)) // π p = q} :=
  Equiv.ofBijective
    (fun σ => ⟨extendAt p q (R.symm.trans (σ.trans C)), by simp [extendAt]⟩) (by
      constructor
      · intro σ τ eq
        apply Equiv.ext
        intro i
        have h := congrArg (fun π : {π : Equiv.Perm (Fin (s + 1)) // π p = q} =>
          π.val (R i).val) eq
        apply C.injective
        apply Subtype.ext
        simpa [extendAt, (R i).property] using h
      · intro π
        let E := restrictAt π.val π.property
        refine ⟨R.trans (E.trans C.symm), Subtype.ext ?_⟩
        apply Equiv.ext
        intro i
        by_cases hi : i ≠ p
        · simp [extendAt, hi, E, restrictAt]
        · have eq : i = p := not_not.mp hi
          subst i
          simp [extendAt, π.property])

private theorem forcedEquiv_apply {s : Nat} {p q : Fin (s + 1)}
    (R : Fin s ≃ {i : Fin (s + 1) // i ≠ p})
    (C : Fin s ≃ {i : Fin (s + 1) // i ≠ q}) (σ : Equiv.Perm (Fin s)) (i : Fin s) :
    (forcedEquiv R C σ).val (R i).val = (C (σ i)).val := by
  change extendAt p q (R.symm.trans (σ.trans C)) (R i).val = _
  simp [extendAt, (R i).property]

theorem raw_eq_avoid {n : Nat} (_hn : 2 ≤ n) {D : Finset (Fin n × Fin n)}
    (hD : Base.Rook D) (z : Fin n × Fin n) :
    Base.raw D z = Base.avoid (n-1) ((D.filter fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2).card) := by
  classical
  cases n with
  | zero => omega
  | succ s =>
    let T := D.filter fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2
    have memT (a : Fin (s + 1) × Fin (s + 1)) :
        a ∈ T ↔ a ∈ D ∧ a.1 ≠ z.1 ∧ a.2 ≠ z.2 := Finset.mem_filter
    let row (a : T) := (skip z.1).symm ⟨a.val.1, ((memT a.val).mp a.property).2.1⟩
    let col (a : T) := (skip z.2).symm ⟨a.val.2, ((memT a.val).mp a.property).2.2⟩
    have row_inj : Function.Injective row := by
      intro a b eq
      apply Subtype.ext
      exact hD a.val ((memT a.val).mp a.property).1 b.val ((memT b.val).mp b.property).1
        (Or.inl (congrArg Subtype.val ((skip z.1).symm.injective eq)))
    have col_inj : Function.Injective col := by
      intro a b eq
      apply Subtype.ext
      exact hD a.val ((memT a.val).mp a.property).1 b.val ((memT b.val).mp b.property).1
        (Or.inr (congrArg Subtype.val ((skip z.2).symm.injective eq)))
    have hk : T.card ≤ s := by simpa using Fintype.card_le_of_injective row row_inj
    let label := T.equivFin
    obtain ⟨er, hr⟩ := extendLabels hk (fun j => row (label.symm j))
      (row_inj.comp label.symm.injective)
    obtain ⟨ec, hc⟩ := extendLabels hk (fun j => col (label.symm j))
      (col_inj.comp label.symm.injective)
    let R := er.trans (skip z.1)
    let C := ec.trans (skip z.2)
    have hR (j : Fin T.card) : (R (Fin.castLE hk j)).val = (label.symm j).val.1 := by
      change ((skip z.1) (er (Fin.castLE hk j))).val = _
      simp [hr j, row]
    have hC (j : Fin T.card) : (C (Fin.castLE hk j)).val = (label.symm j).val.2 := by
      change ((skip z.2) (ec (Fin.castLE hk j))).val = _
      simp [hc j, col]
    let F := forcedEquiv R C
    have test (σ : Equiv.Perm (Fin s)) (j : Fin T.card) :
        (F σ).val (label.symm j).val.1 ≠ (label.symm j).val.2 ↔
          σ (Fin.castLE hk j) ≠ Fin.castLE hk j := by
      rw [← hR j, ← hC j]
      change (forcedEquiv R C σ).val (R (Fin.castLE hk j)).val ≠ _ ↔ _
      rw [forcedEquiv_apply]
      exact not_congr ((Subtype.coe_injective.comp C.injective).eq_iff)
    let P (σ : Equiv.Perm (Fin s)) := ∀ i : Fin s, i.val < T.card → σ i ≠ i
    let Q (π : {π : Equiv.Perm (Fin (s + 1)) // π z.1 = z.2}) :=
      ∀ a ∈ D, a.1 ≠ z.1 → π.val a.1 ≠ a.2
    have pred (σ : Equiv.Perm (Fin s)) : P σ ↔ Q (F σ) := by
      constructor
      · intro h a ha hrow
        by_cases hcol : a.2 = z.2
        · intro eq
          exact hrow ((F σ).val.injective (eq.trans (hcol.trans (F σ).property.symm)))
        · let a' : T := ⟨a, (memT a).mpr ⟨ha, hrow, hcol⟩⟩
          have hj := (label a').isLt
          simpa [a'] using (test σ (label a')).mpr (h _ hj)
      · intro h i hi
        let j : Fin T.card := ⟨i.val, hi⟩
        let a := label.symm j
        have ha := (memT a.val).mp a.property
        have eq : Fin.castLE hk j = i := Fin.ext rfl
        simpa only [eq] using (test σ j).mp (h a.val ha.1 ha.2.1)
    let flatten : {π : {π : Equiv.Perm (Fin (s + 1)) // π z.1 = z.2} // Q π} ≃
        {π : Equiv.Perm (Fin (s + 1)) // π z.1 = z.2 ∧
          ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2} :=
      { toFun := fun π => ⟨π.val.val, π.val.property, π.property⟩
        invFun := fun π => ⟨⟨π.val, π.property.1⟩, π.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    change Base.raw D z = Base.avoid s T.card
    unfold Base.raw Base.avoid
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact (Fintype.card_congr ((F.subtypeEquiv pred).trans flatten)).symm

end PEqualNP.Outside.L_meta_61161.Normalize
