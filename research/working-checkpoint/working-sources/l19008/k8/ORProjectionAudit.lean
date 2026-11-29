import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19008.ORProjection

def NoQuadrangle {V : Type*} (adj : V → V → Prop) : Prop :=
  ∀ ⦃a a' b b' : V⦄, a ≠ a' → b ≠ b' → adj a b → adj a b' →
    adj a' b → adj a' b' → False

section Stars

variable {V E : Type*} [DecidableEq V] [Fintype E]

def hitEdges (ends : E → V × V) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => (ends e).1 ∈ S ∨ (ends e).2 ∈ S

def starEdges (ends : E → V × V) (center : V) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e =>
    ((ends e).1 = center ∧ (ends e).2 ∈ S) ∨
    ((ends e).2 = center ∧ (ends e).1 ∈ S)

theorem starEdges_union (ends : E → V × V) (center : V) (A B : Finset V)
    [DecidableEq E] :
    starEdges ends center (A ∪ B) = starEdges ends center A ∪ starEdges ends center B := by
  ext e
  simp only [starEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  tauto

theorem unique_center {adj : V → V → Prop} (noFour : NoQuadrangle adj)
    {S : Finset V} (big : 2 ≤ S.card) {a b : V}
    (ha : ∀ x ∈ S, adj a x) (hb : ∀ x ∈ S, adj b x) : a = b := by
  by_contra different
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact noFour different hxy (ha x hx) (ha y hy) (hb x hx) (hb y hy)

omit [DecidableEq V] in
theorem clean_singleton_side {adj : V → V → Prop} (noFour : NoQuadrangle adj)
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    (clean : ∀ a ∈ A, ∀ b ∈ B, adj a b) :
    (∃ a, A = {a}) ∨ (∃ b, B = {b}) := by
  have ca := Finset.card_pos.mpr hA
  have cb := Finset.card_pos.mpr hB
  by_cases oneA : A.card = 1
  · exact Or.inl (Finset.card_eq_one.mp oneA)
  by_cases oneB : B.card = 1
  · exact Or.inr (Finset.card_eq_one.mp oneB)
  obtain ⟨a, ha, a', ha', haa'⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  obtain ⟨b, hb, b', hb', hbb'⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  exact (noFour haa' hbb' (clean a ha b hb) (clean a ha b' hb')
    (clean a' ha' b hb) (clean a' ha' b' hb')).elim

theorem singleton_product [DecidableEq E] (ends : E → V × V) (c : V)
    (S : Finset V) (outside : c ∉ S) :
    hitEdges ends {c} ∩ hitEdges ends S = starEdges ends c S := by
  ext e
  simp only [hitEdges, starEdges, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨(h | h), (k | k)⟩
    · exact (outside (h ▸ k)).elim
    · exact Or.inl ⟨h, k⟩
    · exact Or.inr ⟨h, k⟩
    · exact (outside (h ▸ k)).elim
  · rintro (⟨h, k⟩ | ⟨h, k⟩)
    · exact ⟨Or.inl h, Or.inr k⟩
    · exact ⟨Or.inr h, Or.inl k⟩

/-- The positive edges of a clean product of two raw ORs form one star. -/
theorem clean_product_star [DecidableEq E] (ends : E → V × V)
    {adj : V → V → Prop} (noFour : NoQuadrangle adj) (loopless : ∀ v, ¬ adj v v)
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    (clean : ∀ a ∈ A, ∀ b ∈ B, adj a b) :
    (∃ a, A = {a} ∧ hitEdges ends A ∩ hitEdges ends B = starEdges ends a B) ∨
    (∃ b, B = {b} ∧ hitEdges ends A ∩ hitEdges ends B = starEdges ends b A) := by
  rcases clean_singleton_side noFour hA hB clean with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · have outside : a ∉ B := fun ha => loopless a (clean a (by simp) a ha)
    exact Or.inl ⟨a, rfl, singleton_product ends a B outside⟩
  · have outside : b ∉ A := fun hb => loopless b (clean b hb b (by simp))
    exact Or.inr ⟨b, rfl, Finset.inter_comm _ _ |>.trans (singleton_product ends b A outside)⟩

end Stars

section Components

variable {E L : Type*} [DecidableEq L]

def labelCount (labels : E → L) (required : Finset E) : Nat :=
  (required.image labels).card

def mergeLabels (labels : E → L) (parts : Finset L) (rep : L) (e : E) : L :=
  if labels e ∈ parts then rep else labels e

theorem mergeLabels_eq_of_eq (labels : E → L) (parts : Finset L) (rep : L)
    {e f : E} (same : labels e = labels f) :
    mergeLabels labels parts rep e = mergeLabels labels parts rep f := by
  simp only [mergeLabels, same]

theorem mergeLabels_group (labels : E → L) (group : Finset E) (rep : L) :
    labelCount (mergeLabels labels (group.image labels) rep) group ≤ 1 := by
  unfold labelCount
  have sub : group.image (mergeLabels labels (group.image labels) rep) ⊆ {rep} := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    simp [mergeLabels, Finset.mem_image_of_mem _ he]
  simpa using Finset.card_le_card sub

/-- Merging `parts` of a partition loses at most `parts.card - 1` classes touched by any set. -/
theorem merge_loss_le (labels : E → L) (parts : Finset L) (rep : L)
    (chosen : rep ∈ parts) (required : Finset E) :
    labelCount labels required ≤
      labelCount (mergeLabels labels parts rep) required + (parts.card - 1) := by
  let old := required.image labels
  let next := required.image (mergeLabels labels parts rep)
  have untouched : old \ parts ⊆ next := by
    intro v hv
    obtain ⟨oldv, outside⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp oldv
    exact Finset.mem_image.mpr ⟨e, he, by simp [mergeLabels, outside]⟩
  change old.card ≤ next.card + (parts.card - 1)
  have count := Finset.card_sdiff_add_card_inter old parts
  by_cases met : (old ∩ parts).Nonempty
  · obtain ⟨u, hu⟩ := met
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).1
    have found : rep ∈ next := Finset.mem_image.mpr ⟨e, he,
      by simp [mergeLabels, (Finset.mem_inter.mp hu).2]⟩
    have hsub : insert rep (old \ parts) ⊆ next := Finset.insert_subset found untouched
    have hn : rep ∉ old \ parts := fun h => (Finset.mem_sdiff.mp h).2 chosen
    have after := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hn] at after
    have before : (old ∩ parts).card ≤ parts.card := Finset.card_le_card Finset.inter_subset_right
    omega
  · have none : (old ∩ parts).card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.mp met
    have h := Finset.card_le_card untouched
    omega

/-- If each child already occupies at most one class, joining their union loses at most one. -/
theorem union_merge_loss_le_one [DecidableEq E] (labels : E → L) (A B required : Finset E)
    (left : labelCount labels A ≤ 1) (right : labelCount labels B ≤ 1)
    (rep : L) (chosen : rep ∈ (A ∪ B).image labels) :
    labelCount labels required ≤
      labelCount (mergeLabels labels ((A ∪ B).image labels) rep) required + 1 := by
  have h := merge_loss_le labels ((A ∪ B).image labels) rep chosen required
  have bound : ((A ∪ B).image labels).card ≤ 2 := by
    rw [Finset.image_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add left right)
  omega

theorem star_union_merge_loss_le_one {V : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype E] (ends : E → V × V) (center : V) (labels : E → L)
    (A B : Finset V) (required : Finset E)
    (left : labelCount labels (starEdges ends center A) ≤ 1)
    (right : labelCount labels (starEdges ends center B) ≤ 1)
    (rep : L) (chosen : rep ∈ (starEdges ends center (A ∪ B)).image labels) :
    labelCount labels required ≤
      labelCount (mergeLabels labels ((starEdges ends center (A ∪ B)).image labels) rep)
        required + 1 := by
  rw [starEdges_union] at chosen ⊢
  exact union_merge_loss_le_one labels _ _ required left right rep chosen

theorem delete_edges_loss_le [DecidableEq E] (labels : E → L) (required lost : Finset E) :
    labelCount labels required ≤ labelCount labels (required \ lost) + lost.card := by
  have sub : required ⊆ (required \ lost) ∪ lost := by
    intro e he
    by_cases hl : e ∈ lost
    · exact Finset.mem_union_right _ hl
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hl⟩)
  unfold labelCount
  have h := Finset.card_le_card (Finset.image_subset_image sub (f := labels))
  rw [Finset.image_union] at h
  exact h.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

end Components

end PEqualNP.Outside.L_meta_19008.ORProjection

#print axioms PEqualNP.Outside.L_meta_19008.ORProjection.clean_product_star
#print axioms PEqualNP.Outside.L_meta_19008.ORProjection.star_union_merge_loss_le_one
