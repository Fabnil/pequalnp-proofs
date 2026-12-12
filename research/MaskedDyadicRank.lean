import Mathlib

open Finset Finset.Colex

namespace MaskedDyadicRank

variable {I : Type*} [LinearOrder I] (E : Finset (Finset I))

/-- A point is represented by its support. Coordinates are restricted to E. -/
def ev (S : Finset I) (x : ↥E) : ZMod 2 :=
  if S ⊆ x.val then 1 else 0

theorem ev_insert (i : I) (S : Finset I) :
    ev E (insert i S) = ev E {i} * ev E S := by
  funext x
  by_cases hi : i ∈ x.val <;> by_cases hs : S ⊆ x.val <;> simp [ev, hi, hs, insert_subset_iff]

/-- A pivot is retained exactly when its column is outside the span
of the earlier columns, in colexicographic order. -/
def Pivot (S : Finset I) : Prop :=
  ev E S ∉ Submodule.span (ZMod 2) (ev E '' {T | toColex T < toColex S})

theorem insert_earlier {T S : Finset I} {i : I} (hi : i ∉ S)
    (h : toColex T < toColex S) :
    toColex (insert i T) < toColex (insert i S) := by
  obtain ⟨a, ha, ht, hmax⟩ := toColex_lt_toColex_iff_exists_forall_lt.mp h
  apply toColex_lt_toColex_iff_exists_forall_lt.mpr
  refine ⟨a, mem_insert_of_mem ha, ?_, ?_⟩
  · have hn : a ≠ i := fun e ↦ hi (e ▸ ha)
    simp [ht, hn]
  · intro b hb hbs
    have hne : b ≠ i := fun h ↦ hbs (h ▸ mem_insert_self _ _)
    exact hmax b ((mem_insert.mp hb).resolve_left hne) (fun h ↦ hbs (mem_insert_of_mem h))

theorem multiply_span {D F : Set (Finset I)} {i : I}
    (hsub : ∀ S ∈ D, insert i S ∈ F)
    {g : ↥E → ZMod 2} (hg : g ∈ Submodule.span (ZMod 2) (ev E '' D)) :
    ev E {i} * g ∈ Submodule.span (ZMod 2) (ev E '' F) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    rw [← ev_insert]
    exact Submodule.subset_span ⟨_, hsub S hS, rfl⟩
  | zero => simp
  | add g g' _ _ h h' =>
    rw [mul_add]
    exact Submodule.add_mem _ h h'
  | smul c g _ h =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ h

theorem pivot_erase {S : Finset I} {i : I} (h : Pivot E (insert i S)) : Pivot E S := by
  by_cases hi : i ∈ S
  · simpa [insert_eq_of_mem hi] using h
  · intro hm
    apply h
    rw [ev_insert]
    exact multiply_span E (fun _ ht ↦ insert_earlier hi ht) hm

theorem pivot_down {T S : Finset I} (h : Pivot E T) (hsub : S ⊆ T) : Pivot E S := by
  have aux (U : Finset I) : Pivot E (U ∪ S) → Pivot E S := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U _ ih =>
      rw [insert_union]
      exact fun h ↦ ih (pivot_erase E h)
  apply aux T
  rwa [union_eq_left.mpr hsub]

theorem pivot_indep : LinearIndepOn (ZMod 2) (ev E) {S | Pivot E S} := by
  apply linearIndepOn_iff'.mpr
  intro T g hsub hsum i hi
  by_contra hne
  let W := T.filter fun j ↦ g j ≠ 0
  obtain ⟨S, hS, hmax⟩ := exists_max_image W toColex ⟨i, mem_filter.mpr ⟨hi, hne⟩⟩
  obtain ⟨hs, hn⟩ := mem_filter.mp hS
  let V := Submodule.span (ZMod 2) (ev E '' {j | toColex j < toColex S})
  have hm : ∑ j ∈ T.erase S, g j • ev E j ∈ V := by
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨hjs,hjt⟩ := mem_erase.mp hj
    by_cases hz : g j = 0
    · simp [hz]
    have hlt := lt_of_le_of_ne (hmax j (mem_filter.mpr ⟨hjt, hz⟩))
      (fun he ↦ hjs (toColex.injective he))
    exact V.smul_mem _ (Submodule.subset_span ⟨j, hlt, rfl⟩)
  rw [← add_sum_erase T _ hs] at hsum
  have hp : Pivot E S := hsub hs
  apply hp
  apply (V.smul_mem_iff hn).mp
  rw [eq_neg_of_add_eq_zero_left hsum]
  exact V.neg_mem hm

variable [Fintype I]

noncomputable def pivots : Finset (Finset I) := by
  classical
  exact univ.filter (Pivot E)

@[simp] theorem mem_pivots (S : Finset I) : S ∈ pivots E ↔ Pivot E S := by
  classical
  simp [pivots]

/-- All columns are in the span of the pivots. -/
theorem pivots_span (S : Finset I) :
    ev E S ∈ Submodule.span (ZMod 2) (ev E '' (pivots E : Set (Finset I))) := by
  classical
  let V := Submodule.span (ZMod 2) (ev E '' (pivots E : Set (Finset I)))
  let B := univ.filter (fun T ↦ ev E T ∉ V)
  by_contra h
  obtain ⟨T,hT,hmin⟩ := exists_min_image B toColex ⟨S, by simpa [B, V]⟩
  have hbad : ev E T ∉ V := (mem_filter.mp hT).2
  apply hbad
  by_cases ht : Pivot E T
  · exact Submodule.subset_span ⟨T, (mem_pivots E T).mpr ht, rfl⟩
  · have hrel : ev E T ∈ Submodule.span (ZMod 2) (ev E '' {U | toColex U < toColex T}) :=
      not_not.mp ht
    refine (Submodule.span_le.mpr ?_) hrel
    rintro _ ⟨U,hU,rfl⟩
    by_contra hu
    exact (not_le_of_gt hU) (hmin U (mem_filter.mpr ⟨mem_univ _, hu⟩))

/-- All functions on the prescribed rows are spanned, using singleton
indicators obtained by successively imposing coordinate tests. -/
theorem full_span :
    Submodule.span (ZMod 2) (ev E '' (pivots E : Set (Finset I))) = ⊤ := by
  classical
  let V := Submodule.span (ZMod 2) (ev E '' (Set.univ : Set (Finset I)))
  have hle : V ≤ Submodule.span (ZMod 2) (ev E '' (pivots E : Set (Finset I))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨S,_,rfl⟩
    exact pivots_span E S
  let χ (x : ↥E) (S : Finset I) (y : ↥E) : ZMod 2 :=
    if ∀ i ∈ S, (i ∈ y.val ↔ i ∈ x.val) then 1 else 0
  have hχ (x : ↥E) (S : Finset I) : χ x S ∈ V := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show χ x ∅ = ev E ∅ from by ext; simp [χ, ev]]
      exact Submodule.subset_span ⟨_, Set.mem_univ _, rfl⟩
    | @insert i S _ ih =>
      have hm : ev E {i} * χ x S ∈ V :=
        multiply_span E (fun _ _ ↦ Set.mem_univ _) ih
      by_cases hi : i ∈ x.val
      · have h : χ x (insert i S) = ev E {i} * χ x S := by
          ext y
          by_cases hy : i ∈ y.val <;> simp [χ, ev, hi, hy]
        rwa [h]
      · have h : χ x (insert i S) = χ x S - ev E {i} * χ x S := by
          ext y
          by_cases hy : i ∈ y.val <;> simp [χ, ev, hi, hy]
        rw [h]
        exact V.sub_mem ih hm
  rw [eq_top_iff]
  intro f _
  apply hle
  have he : f = ∑ x : ↥E, f x • χ x univ := by
    funext y
    rw [Finset.sum_apply, sum_eq_single y]
    · simp [χ]
    · intro x _ hxy
      have hne : ¬ ∀ i, i ∈ y.val ↔ i ∈ x.val :=
        fun h ↦ hxy (Subtype.ext (Finset.ext h).symm)
      simp [χ, hne]
    · simp
  rw [he]
  exact V.sum_mem (fun x _ ↦ V.smul_mem _ (hχ x univ))

theorem pivots_rank (D : Finset (Finset I)) (h : D ⊆ pivots E) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (ev E '' (D : Set (Finset I)))) =
    D.card := by
  have hind : LinearIndepOn (ZMod 2) (ev E) (D : Set (Finset I)) :=
    (pivot_indep E).mono fun S hs ↦ (mem_pivots E S).mp (h hs)
  let f : ↥D → ↥E → ZMod 2 := ev E ∘ Subtype.val
  have hlin : LinearIndependent (ZMod 2) f := hind
  have hr : Set.range f = ev E '' (D : Set (Finset I)) := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [← hr, finrank_span_eq_card hlin, Fintype.card_coe]

theorem card_pivots : (pivots E).card = E.card := by
  have h := pivots_rank E (pivots E) (Subset.refl _)
  rw [full_span, finrank_top, Module.finrank_pi, Fintype.card_coe] at h
  exact h.symm

/-- For any mask family, its rank deficiency is at most the number of its
members that do not belong to the same pivot down-set. -/
theorem masked_rank_loss (A : Finset (Finset I)) :
    A.card - Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (ev E '' (A : Set (Finset I)))) ≤
    (A \ pivots E).card := by
  let D := A ∩ pivots E
  have h : D.card ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (ev E '' (A : Set (Finset I)))) := by
    rw [← pivots_rank E D inter_subset_right]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    exact Set.image_mono (show (D : Set (Finset I)) ⊆ (A : Set (Finset I))
      from fun _ h ↦ (mem_inter.mp h).1)
  have hc : (A \ pivots E).card + D.card = A.card :=
    card_sdiff_add_card_inter _ _
  omega

/-- The pivot family has exactly the required size, is downward closed,
and controls rank loss simultaneously on every subfamily. -/
theorem exists_downset_bound :
    ∃ D : Finset (Finset I), D.card = E.card ∧
      (∀ T ∈ D, ∀ S ⊆ T, S ∈ D) ∧
      ∀ A : Finset (Finset I), A.card - Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (ev E '' (A : Set (Finset I)))) ≤ (A \ D).card := by
  refine ⟨pivots E, card_pivots E, ?_, masked_rank_loss E⟩
  intro T hT S hS
  exact (mem_pivots E S).mpr (pivot_down E ((mem_pivots E T).mp hT) hS)

end MaskedDyadicRank
