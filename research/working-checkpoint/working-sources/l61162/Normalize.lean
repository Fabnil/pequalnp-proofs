namespace PEqualNP.Outside.L_meta_61162.Normalize

open Donor.Co61155Model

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

theorem minor_avoid {n : Nat} {D : Finset (Fin n × Fin n)} (hD : Base.Rook D)
    (U V : Finset (Fin n)) (hUV : U.card = V.card) :
    (pieces (Finset.univ \ D) U V).card = Base.avoid U.card ((D ∩ (U ×ˢ V)).card) := by
  classical
  let H := D ∩ (U ×ˢ V)
  have memH (a : Fin n × Fin n) : a ∈ H ↔ a ∈ D ∧ a.1 ∈ U ∧ a.2 ∈ V := by
    simp [H]
  let row (a : H) : U := ⟨a.val.1, ((memH a.val).mp a.property).2.1⟩
  let col (a : H) : V := ⟨a.val.2, ((memH a.val).mp a.property).2.2⟩
  have row_inj : Function.Injective row := by
    intro a b eq
    apply Subtype.ext
    exact hD a.val ((memH a.val).mp a.property).1 b.val ((memH b.val).mp b.property).1
      (Or.inl (congrArg Subtype.val eq))
  have col_inj : Function.Injective col := by
    intro a b eq
    apply Subtype.ext
    exact hD a.val ((memH a.val).mp a.property).1 b.val ((memH b.val).mp b.property).1
      (Or.inr (congrArg Subtype.val eq))
  have hk : H.card ≤ U.card := by simpa using Fintype.card_le_of_injective row row_inj
  let label := H.equivFin
  let eU := U.equivFin
  let eV := V.equivFin.trans (finCongr hUV.symm)
  obtain ⟨er, hr⟩ := extendLabels hk (fun j => eU (row (label.symm j)))
    (eU.injective.comp (row_inj.comp label.symm.injective))
  obtain ⟨ec, hc⟩ := extendLabels hk (fun j => eV (col (label.symm j)))
    (eV.injective.comp (col_inj.comp label.symm.injective))
  let R := er.trans eU.symm
  let C := ec.trans eV.symm
  have rowLabel (j : Fin H.card) : R (Fin.castLE hk j) = row (label.symm j) := by
    change eU.symm (er (Fin.castLE hk j)) = _
    simp [hr j]
  have colLabel (j : Fin H.card) : C (Fin.castLE hk j) = col (label.symm j) := by
    change eV.symm (ec (Fin.castLE hk j)) = _
    simp [hc j]
  let relabel := R.equivCongr C
  have fixedAt (σ : Equiv.Perm (Fin U.card)) (j : Fin H.card) :
      (relabel σ (row (label.symm j))).val = (label.symm j).val.2 ↔
        σ (Fin.castLE hk j) = Fin.castLE hk j := by
    change (relabel σ (row (label.symm j))).val = (col (label.symm j)).val ↔ _
    rw [← rowLabel j, ← colLabel j]
    simp only [relabel, Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply]
    exact (Subtype.coe_injective.comp C.injective).eq_iff
  let P (σ : Equiv.Perm (Fin U.card)) := ∀ i : Fin U.card, i.val < H.card → σ i ≠ i
  have valid (σ : Equiv.Perm (Fin U.card)) : P σ ↔ Fits (Finset.univ \ D) U V (relabel σ) := by
    constructor
    · intro avoid a
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro bad
      let hole : H := ⟨(a.val,(relabel σ a).val),
        (memH _).mpr ⟨bad,a.property,(relabel σ a).property⟩⟩
      let j := label hole
      apply avoid (Fin.castLE hk j) j.isLt
      apply (fixedAt σ j).mp
      have sameRow : row hole = a := Subtype.ext rfl
      simp [j, sameRow, hole]
    · intro fit i hi eq
      let j : Fin H.card := ⟨i.val,hi⟩
      have sameIndex : Fin.castLE hk j = i := Fin.ext rfl
      have sameCol := (fixedAt σ j).mpr (by simpa only [sameIndex] using eq)
      have allowed := (Finset.mem_sdiff.mp (fit (row (label.symm j)))).2
      apply allowed
      rw [sameCol]
      exact ((memH _).mp (label.symm j).property).1
  let countEquiv := (relabel.subtypeEquiv valid).trans (graphEquiv (Finset.univ \ D) U V)
  change (pieces (Finset.univ \ D) U V).card = Base.avoid U.card H.card
  unfold Base.avoid
  let : ∀ p : Prop, Decidable p := Classical.propDecidable
  rw [← Fintype.card_subtype]
  simpa only [Fintype.card_coe] using Fintype.card_congr countEquiv.symm

end PEqualNP.Outside.L_meta_61162.Normalize
