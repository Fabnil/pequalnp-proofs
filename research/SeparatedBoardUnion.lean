import BridgeGeometry

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple boardEmbedding incident perfectCNF perfect_iff_unique)

variable {B P : Finset Triple}

/-- The two boards have no common label in any shore. -/
def SeparatedLabels (B P : Finset Triple) : Prop :=
  ∀ b ∈ B, ∀ t ∈ P, ∀ i : Fin 3, b i ≠ t i

theorem SeparatedLabels.symm (sep : SeparatedLabels B P) : SeparatedLabels P B :=
  fun p hp b hb i => (sep b hb p hp i).symm

theorem SeparatedLabels.disjoint (sep : SeparatedLabels B P) : Disjoint B P :=
  Finset.disjoint_left.mpr (fun t hb hp => sep t hb t hp 0 rfl)

private theorem degreeFiber_union_left (sep : SeparatedLabels B P) {i : Fin 3} {j : ℕ}
    (hit : incident B (i,j)) : degreeFiber (B ∪ P) i j = degreeFiber B i j := by
  classical
  obtain ⟨b, hb, label⟩ := hit
  ext t
  simp only [mem_degreeFiber, Finset.mem_union]
  constructor
  · rintro ⟨old | pad, same⟩
    · exact ⟨old, same⟩
    · exact (sep b hb t pad i (label.trans same.symm)).elim
  · exact fun ⟨hb, same⟩ => ⟨Or.inl hb, same⟩

theorem degree_union_of_separated (sep : SeparatedLabels B P)
    (degreeB : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (degreeP : ∀ i j, (degreeFiber P i j).card ≤ 3) :
    ∀ i j, (degreeFiber (B ∪ P) i j).card ≤ 3 := by
  classical
  intro i j
  by_cases base : incident B (i,j)
  · simpa only [degreeFiber_union_left sep base] using degreeB i j
  by_cases pad : incident P (i,j)
  · rw [Finset.union_comm, degreeFiber_union_left sep.symm pad]
    exact degreeP i j
  have empty : degreeFiber (B ∪ P) i j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro t hit
    obtain ⟨mem, same⟩ := mem_degreeFiber.mp hit
    rcases Finset.mem_union.mp mem with hb | hp
    · exact base ⟨t, hb, same⟩
    · exact pad ⟨t, hp, same⟩)
  simp [empty]

theorem spare_union_of_separated (sep : SeparatedLabels B P)
    (spareB : HasSpareComponents B) (spareP : HasSpareComponents P) :
    HasSpareComponents (B ∪ P) := by
  classical
  intro t ht
  rcases Finset.mem_union.mp ht with hb | hp
  · obtain ⟨u, hu, path, i, small⟩ := spareB t hb
    refine ⟨u, Finset.mem_union_left _ hu, rowReach_mono Finset.subset_union_left path, i, ?_⟩
    rwa [degreeFiber_union_left sep ⟨u, hu, rfl⟩]
  · obtain ⟨u, hu, path, i, small⟩ := spareP t hp
    refine ⟨u, Finset.mem_union_right _ hu, rowReach_mono Finset.subset_union_right path, i, ?_⟩
    rwa [Finset.union_comm, degreeFiber_union_left sep.symm ⟨u, hu, rfl⟩]

theorem noShort_union_of_separated (sep : SeparatedLabels B P)
    {h : ℕ} (longB : NoShort h B) (longP : NoShort h P) : NoShort h (B ∪ P) := by
  classical
  intro l cap
  rintro ⟨e, labels, rows, names, hits⟩
  have side (j : Fin (l+2)) : e j ∈ B ↔ e (j+1) ∈ B := by
    have same := (hits j).2.1.trans (hits j).2.2.symm
    constructor
    · intro old
      rcases Finset.mem_union.mp (hits (j+1)).1 with hb | hp
      · exact hb
      · exact (sep _ old _ hp _ same).elim
    · intro old
      rcases Finset.mem_union.mp (hits j).1 with hb | hp
      · exact hb
      · exact (sep _ old _ hp _ same.symm).elim
  have common (j : Fin (l+2)) : e j ∈ B ↔ e 0 ∈ B := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => simpa only [Fin.coeSucc_eq_succ] using (side j.castSucc).symm.trans ih
  by_cases start : e 0 ∈ B
  · exact longB l cap ⟨e, labels, rows, names, fun j => ⟨(common j).mpr start, (hits j).2⟩⟩
  · apply longP l cap
    refine ⟨e, labels, rows, names, fun j => ⟨?_, (hits j).2⟩⟩
    exact (Finset.mem_union.mp (hits j).1).resolve_left (fun hb => start ((common j).mp hb))

theorem restrict_union_cover (sep : SeparatedLabels B P) {flags : ↥(B ∪ P) → Bool}
    (cover : Satisfies flags (perfectCNF (B ∪ P))) :
    Satisfies (flags ∘ boardEmbedding Finset.subset_union_left) (perfectCNF B) := by
  classical
  apply (perfect_iff_unique _ _).mpr
  intro i j present
  obtain ⟨b, hb, same⟩ := present
  obtain ⟨t, hit, only⟩ :=
    (perfect_iff_unique _ _).mp cover i j ⟨b, Finset.mem_union_left _ hb, same⟩
  have old : t.val ∈ B := (Finset.mem_union.mp t.property).resolve_right
    (fun pad => sep b hb t.val pad i (same.trans hit.1.symm))
  refine ⟨⟨t.val, old⟩, hit, ?_⟩
  intro u hu
  exact Subtype.ext (congrArg (fun v : ↥(B ∪ P) => v.val)
    (only (boardEmbedding Finset.subset_union_left u) hu))

/-- Covers may be chosen independently on separated boards. -/
theorem extend_union_cover (sep : SeparatedLabels B P) {left : ↥B → Bool} {right : ↥P → Bool}
    (coverB : Satisfies left (perfectCNF B)) (coverP : Satisfies right (perfectCNF P)) :
    ∃ flags : ↥(B ∪ P) → Bool, Satisfies flags (perfectCNF (B ∪ P)) ∧
      flags ∘ boardEmbedding Finset.subset_union_left = left ∧
      flags ∘ boardEmbedding Finset.subset_union_right = right := by
  classical
  let flags (t : ↥(B ∪ P)) :=
    if hb : t.val ∈ B then left ⟨t.val,hb⟩
    else right ⟨t.val,(Finset.mem_union.mp t.property).resolve_left hb⟩
  have base (t : ↥B) : flags (boardEmbedding Finset.subset_union_left t) = left t :=
    dite_eq_left t.property
  have pad (t : ↥P) : flags (boardEmbedding Finset.subset_union_right t) = right t :=
    dite_eq_right (fun hb => Finset.disjoint_left.mp sep.disjoint hb t.property)
  refine ⟨flags, (perfect_iff_unique _ _).mpr ?_, funext base, funext pad⟩
  intro i j present
  obtain ⟨t, ht, same⟩ := present
  rcases Finset.mem_union.mp ht with hb | hp
  · obtain ⟨b, legal, unique⟩ := (perfect_iff_unique _ _).mp coverB i j ⟨t,hb,same⟩
    refine ⟨boardEmbedding Finset.subset_union_left b, ⟨legal.1, (base b).trans legal.2⟩, ?_⟩
    intro u hu
    have old : u.val ∈ B := (Finset.mem_union.mp u.property).resolve_right
      (fun hit => sep t hb u.val hit i (same.trans hu.1.symm))
    have h := unique ⟨u.val,old⟩ ⟨hu.1,(base ⟨u.val,old⟩).symm.trans hu.2⟩
    exact Subtype.ext (congrArg (fun v : ↥B => v.val) h)
  · obtain ⟨p, legal, unique⟩ := (perfect_iff_unique _ _).mp coverP i j ⟨t,hp,same⟩
    refine ⟨boardEmbedding Finset.subset_union_right p, ⟨legal.1, (pad p).trans legal.2⟩, ?_⟩
    intro u hu
    have added : u.val ∈ P := (Finset.mem_union.mp u.property).resolve_left
      (fun hit => sep u.val hit t hp i (hu.1.trans same.symm))
    have h := unique ⟨u.val,added⟩ ⟨hu.1,(pad ⟨u.val,added⟩).symm.trans hu.2⟩
    exact Subtype.ext (congrArg (fun v : ↥P => v.val) h)

def offsetRow (offset : ℕ) : Triple ↪ Triple where
  toFun t i := offset + t i
  inj' := fun _ _ eq => funext (fun i => Nat.add_left_cancel (congrFun eq i))

abbrev offsetBoard (offset : ℕ) (P : Finset Triple) := P.map (offsetRow offset)

noncomputable def offsetRows (offset : ℕ) (P : Finset Triple) : ↥P ≃ ↥(offsetBoard offset P) :=
  Finset.equivMap (offsetRow offset) P

@[simp] theorem offsetRows_apply (offset : ℕ) (P : Finset Triple) (t : ↥P) (i : Fin 3) :
    (offsetRows offset P t).val i = offset + t.val i := rfl

theorem separated_offsetBoard (B P : Finset Triple) : SeparatedLabels B (offsetBoard (fresh B) P) := by
  intro b hb t ht i eq
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
  have lt := old_lt_fresh hb i
  change b i = fresh B + u i at eq
  omega

private theorem degreeFiber_offset (k : ℕ) (P : Finset Triple) (i : Fin 3) (j : ℕ) :
    degreeFiber (offsetBoard k P) i (k+j) = (degreeFiber P i j).map (offsetRow k) := by
  ext t
  constructor
  · intro hit
    obtain ⟨mem, same⟩ := mem_degreeFiber.mp hit
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp mem
    exact Finset.mem_map.mpr ⟨u, mem_degreeFiber.mpr ⟨hu, Nat.add_left_cancel same⟩, rfl⟩
  · intro hit
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hit
    obtain ⟨mem, same⟩ := mem_degreeFiber.mp hu
    exact mem_degreeFiber.mpr ⟨Finset.mem_map.mpr ⟨u, mem, rfl⟩, congrArg (k+·) same⟩

theorem degree_offsetBoard (k : ℕ) {P : Finset Triple}
    (degree : ∀ i j, (degreeFiber P i j).card ≤ 3) :
    ∀ i j, (degreeFiber (offsetBoard k P) i j).card ≤ 3 := by
  intro i j
  by_cases room : k ≤ j
  · rw [show j = k+(j-k) from (Nat.add_sub_of_le room).symm, degreeFiber_offset, Finset.card_map]
    exact degree i _
  · have empty : degreeFiber (offsetBoard k P) i j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro t ht
      obtain ⟨mem, label⟩ := mem_degreeFiber.mp ht
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp mem
      change k + u i = j at label
      omega)
    simp [empty]

theorem spare_offsetBoard (k : ℕ) {P : Finset Triple} (spare : HasSpareComponents P) :
    HasSpareComponents (offsetBoard k P) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
  obtain ⟨v, hv, path, i, small⟩ := spare u hu
  have lifted {a b : Triple} (reach : RowReach P a b) :
      RowReach (offsetBoard k P) (offsetRow k a) (offsetRow k b) := by
    induction reach with
    | refl => exact .refl
    | tail prior step ih =>
      obtain ⟨hx, hy, j, equal⟩ := step
      exact ih.tail ⟨Finset.mem_map.mpr ⟨_, hx, rfl⟩, Finset.mem_map.mpr ⟨_, hy, rfl⟩,
        j, congrArg (k+·) equal⟩
  refine ⟨offsetRow k v, Finset.mem_map.mpr ⟨_, hv, rfl⟩, lifted path, i, ?_⟩
  change (degreeFiber (offsetBoard k P) i (k+v i)).card ≤ 2
  rwa [degreeFiber_offset, Finset.card_map]

theorem noShort_offsetBoard (k : ℕ) {P : Finset Triple} {h : ℕ} (long : NoShort h P) :
    NoShort h (offsetBoard k P) := by
  intro l cap
  rintro ⟨e, a, injective, labels, cycle⟩
  let u (j) := (offsetRows k P).symm ⟨e j, (cycle j).1⟩
  have coded (j) (i : Fin 3) : k+(u j).val i = e j i := by
    rw [← offsetRows_apply k P, Equiv.apply_symm_apply]
  let v (j) : Label := ((a j).1, (u j).val (a j).1)
  have encoded (j) : a j = ((v j).1, k+(v j).2) :=
    Prod.ext rfl (((coded j _).trans (cycle j).2.1).symm)
  refine long l cap ⟨fun j => (u j).val, v, ?_, ?_, fun j => ⟨(u j).property,rfl,?_⟩⟩
  · intro j l equal
    apply injective
    funext i
    exact (coded j i).symm.trans ((congrArg (fun t : Triple => k+t i) equal).trans (coded l i))
  · intro j l equal
    apply labels
    rw [encoded j, encoded l, equal]
  · apply Nat.add_left_cancel (n := k)
    rw [coded (j+1)]
    exact (cycle j).2.2.trans ((coded j _).trans (cycle j).2.1).symm

theorem cover_offsetBoard (k : ℕ) {P : Finset Triple}
    {flags : ↥P → Bool} (cover : Satisfies flags (perfectCNF P)) :
    Satisfies (flags ∘ (offsetRows k P).symm) (perfectCNF (offsetBoard k P)) := by
  let e := offsetRows k P
  apply (perfect_iff_unique _ _).mpr
  intro i j present
  obtain ⟨t, ht, same⟩ := present
  let u := e.symm ⟨t,ht⟩
  have label : k + u.val i = j := by
    rw [← offsetRows_apply, Equiv.apply_symm_apply]
    exact same
  obtain ⟨v, chosen, unique⟩ := (perfect_iff_unique _ _).mp cover i (u.val i)
    ⟨u.val,u.property,rfl⟩
  refine ⟨e v, ⟨?_, by simpa [e] using chosen.2⟩, ?_⟩
  · change k + v.val i = j
    rw [chosen.1, label]
  · intro w hw
    have atLabel : (e.symm w).val i = u.val i := by
      apply Nat.add_left_cancel (n := k)
      rw [← offsetRows_apply, Equiv.apply_symm_apply, label]
      exact hw.1
    have same := unique (e.symm w) ⟨atLabel, hw.2⟩
    exact (e.apply_symm_apply w).symm.trans (congrArg e same)

end PEqualNP.ResolutionCover.ConnectedGap
