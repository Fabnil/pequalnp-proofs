import SparseIndex

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples PEqualNP.Outside.L_meta_61142_aux

variable {v m : Nat} {len : Fin m → Nat}
variable (U : Finset (Fin v)) (F : Formula v m len)

noncomputable def degreeBoard : Finset (Fin 3 → Nat) :=
  BF (width v len) (count U F) (E U F)

noncomputable def readIndex (i : Fin v) : Fin (count U F) :=
  (enum U F).symm ⟨cycleTrip F (.inl i) true, mem_board.mpr (Or.inl ⟨.inl i,true,rfl⟩)⟩

noncomputable def readTrip (i : Fin v) : Fin 3 → Nat :=
  extF (width v len) (count U F) (readIndex U F i)

def DegreeSolves (X Y : Fin v → Bool) (W : Finset (Fin 3 → Nat)) : Prop :=
  W ⊆ degreeBoard U F ∧ exactOnF (width v len) (count U F) (menu X) W ∧
    ∀ i, Y i = true ↔ readTrip U F i ∈ W

theorem enum_readIndex (i : Fin v) :
    (enum U F (readIndex U F i)).val = cycleTrip F (.inl i) true := by
  simp [readIndex]

theorem readTrip_mem (i : Fin v) : readTrip U F i ∈ degreeBoard U F := by
  classical
  unfold degreeBoard BF readTrip
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨readIndex U F i,Finset.mem_univ _,rfl⟩

theorem readTrip_mem_lift (W : Finset (Triple v len)) (i : Fin v) :
    readTrip U F i ∈ liftF (width v len) (count U F) (E U F) (toIndex U F W) ↔
      cycleTrip F (.inl i) true ∈ W := by
  rw [readTrip, (lift_subset_and_ext (width v len) (count U F) (E U F) (toIndex U F W)).2,
    mem_toIndex, enum_readIndex]

theorem lift_solves {X Y : Fin v → Bool} {W : Finset (Triple v len)}
    (ok : Solves U F X Y W) :
    DegreeSolves U F X Y (liftF (width v len) (count U F) (E U F) (toIndex U F W)) := by
  have old := (old_iff U F X (toIndex U F W)).2
    (by rw [from_to U F W ok.1]; exact ok.2.1)
  exact ⟨(lift_subset_and_ext (width v len) (count U F) (E U F) (toIndex U F W)).1,
    old_implies_exactOn (width v len) (count U F) (E U F) _ _ old,
    fun i => (ok.2.2 i).trans (readTrip_mem_lift U F W i).symm⟩

theorem recover_degree_solves {X Y : Fin v → Bool} {W : Finset (Fin 3 → Nat)}
    (ok : DegreeSolves U F X Y W) :
    ∃ W₀, Solves U F X Y W₀ ∧
      W = liftF (width v len) (count U F) (E U F) (toIndex U F W₀) := by
  obtain ⟨S, ⟨old, lift_eq⟩, _⟩ :=
    exactOn_exists_unique (width v len) (count U F) (E U F) (menu X) W ok.1 ok.2.1
  let W₀ := fromIndex U F S
  have lift_shape : W = liftF (width v len) (count U F) (E U F) (toIndex U F W₀) := by
    rw [show W₀ = fromIndex U F S from rfl, to_from]
    exact lift_eq.symm
  refine ⟨W₀, ⟨?_, (old_iff U F X S).1 old, ?_⟩, lift_shape⟩
  · intro t ht
    obtain ⟨r,_,rfl⟩ := (mem_fromIndex U F).1 ht
    exact (enum U F r).property
  · intro i
    exact (ok.2.2 i).trans (by rw [lift_shape, readTrip_mem_lift])

theorem degree_solves_card {X Y : Fin v → Bool} {W : Finset (Fin 3 → Nat)}
    (ok : DegreeSolves U F X Y W) : W.card = 3 * count U F + budget v len := by
  classical
  obtain ⟨W₀, ok₀, lift_eq⟩ := recover_degree_solves U F ok
  have size : (toIndex U F W₀).card = budget v len := calc
    (toIndex U F W₀).card = (fromIndex U F (toIndex U F W₀)).card := by
      unfold fromIndex
      rw [Finset.card_image_of_injective _ (show Function.Injective (fun r => (enum U F r).val)
        from fun _ _ eq => (enum U F).injective (Subtype.ext eq))]
    _ = W₀.card := congrArg Finset.card (from_to U F W₀ ok₀.1)
    _ = budget v len := cover_card ok₀.2.1
  rw [lift_eq, lift_card, size]

theorem degreeBoard_card : (degreeBoard U F).card = 7 * count U F :=
  BF_card (width v len) (count U F) (E U F)

theorem degreeBoard_bound {t : Fin 3 → Nat} (ht : t ∈ degreeBoard U F) (i : Fin 3) :
    t i < width v len + 3 * count U F :=
  BF_bound (width v len) (count U F) (E U F) t ht i

noncomputable def degreeSelected {X Y : Fin v → Bool} (sat : Satisfies U F X Y) :
    Finset (Fin 3 → Nat) :=
  liftF (width v len) (count U F) (E U F) (toIndex U F (selected F sat))

theorem degree_selected_solves {X Y : Fin v → Bool} (sat : Satisfies U F X Y) :
    DegreeSolves U F X Y (degreeSelected U F sat) :=
  lift_solves U F (selected_solves F sat)

theorem degree_solves_iff_selected {X Y : Fin v → Bool} (sat : Satisfies U F X Y)
    (W : Finset (Fin 3 → Nat)) :
    DegreeSolves U F X Y W ↔ W = degreeSelected U F sat := by
  constructor
  · intro ok
    obtain ⟨W₀, ok₀, lift_eq⟩ := recover_degree_solves U F ok
    rw [(solves_iff_selected sat W₀).1 ok₀] at lift_eq
    exact lift_eq
  · rintro rfl
    exact degree_selected_solves U F sat

theorem degree_solutions_count (X Y : Fin v → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((degreeBoard U F).powerset.filter (DegreeSolves U F X Y)).card =
      if Satisfies U F X Y then 1 else 0 := by
  classical
  by_cases sat : Satisfies U F X Y
  · have unique : (degreeBoard U F).powerset.filter (DegreeSolves U F X Y) =
        {degreeSelected U F sat} := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · intro h
        exact (degree_solves_iff_selected U F sat W).1 h.2
      · rintro rfl
        exact ⟨(degree_selected_solves U F sat).1,degree_selected_solves U F sat⟩
    rw [unique, Finset.card_singleton, ite_eq_left sat]
  · have empty : (degreeBoard U F).powerset.filter (DegreeSolves U F X Y) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro W hW
      obtain ⟨W₀,ok₀,_⟩ := recover_degree_solves U F (Finset.mem_filter.mp hW).2
      exact sat (recover_fills ok₀).1
    rw [empty, Finset.card_empty, ite_eq_right sat]

end PEqualNP.SparseDegree
