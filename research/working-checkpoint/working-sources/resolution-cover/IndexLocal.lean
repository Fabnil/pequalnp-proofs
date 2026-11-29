import SparseIndex
import SparseLocal

namespace PEqualNP.ResolutionCover

open PEqualNP.SparseTriples (Formula Triple Board Required)
open PEqualNP.SparseDegree

variable {v m : Nat} {len : Fin m → Nat}

noncomputable def indexSelection (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) : Finset (Fin (count ∅ F)) :=
  toIndex ∅ F (rawSelection F positive Y)

private noncomputable def location : RawVertex v len → Fin 3 × Fin (width v len)
  | .inl a => (0,leftEmbed v len a)
  | .inr (.inl b) => (1,middleEmbed v len b)
  | .inr (.inr c) => (2,rightEmbed v len c)

private theorem encoded_touch (w : RawVertex v len) (t : Triple v len) :
    encodeTrip t (location w).1 = (location w).2 ↔ touches w t := by
  rcases w with a | (b | c)
  · change leftEmbed v len t.1 = leftEmbed v len a ↔ touches (.inl a) t
    simp [(leftEmbed v len).injective.eq_iff, touches, eq_comm]
  · change middleEmbed v len t.2.1 = middleEmbed v len b ↔ touches (.inr (.inl b)) t
    simp [(middleEmbed v len).injective.eq_iff, touches, eq_comm]
  · change rightEmbed v len t.2.2 = rightEmbed v len c ↔ touches (.inr (.inr c)) t
    simp [(rightEmbed v len).injective.eq_iff, touches, eq_comm]

private theorem menu_at_location (w : RawVertex v len) :
    (location w).2 ∈ menu (fun _ => false) (location w).1 ↔ needed w := by
  classical
  rcases w with a | (b | c)
  · change leftEmbed v len a ∈
      (Finset.univ.filter (Required (fun _ => false))).image (leftEmbed v len) ↔
        Required (fun _ => false) a
    simp [Finset.mem_image,(leftEmbed v len).injective.eq_iff]
  · change middleEmbed v len b ∈ Finset.univ.image (middleEmbed v len) ↔ True
    exact iff_of_true (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩) trivial
  · change rightEmbed v len c ∈ Finset.univ.image (rightEmbed v len) ↔ True
    exact iff_of_true (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩) trivial

private theorem menu_location {i : Fin 3} {a : Fin (width v len)}
    (hit : a ∈ menu (fun _ => false) i) : ∃ w : RawVertex v len, location w = (i,a) := by
  classical
  fin_cases i
  · change a ∈ (Finset.univ.filter (Required (fun _ => false))).image (leftEmbed v len) at hit
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hit
    exact ⟨.inl u,Prod.ext rfl hu⟩
  · change a ∈ Finset.univ.image (middleEmbed v len) at hit
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hit
    exact ⟨.inr (.inl u),Prod.ext rfl hu⟩
  · change a ∈ Finset.univ.image (rightEmbed v len) at hit
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hit
    exact ⟨.inr (.inr u),Prod.ext rfl hu⟩

private theorem row_location (F : Formula v m len) (i : Fin 3) (r : Fin (count ∅ F)) :
    ∃ w : RawVertex v len, location w = (i,E ∅ F r i) := by
  let t := (enum ∅ F r).val
  fin_cases i
  · exact ⟨.inl t.1,rfl⟩
  · exact ⟨.inr (.inl t.2.1),rfl⟩
  · exact ⟨.inr (.inr t.2.2),rfl⟩

private noncomputable def rawFiber (W : Finset (Triple v len)) (w : RawVertex v len) :
    Finset (Triple v len) :=
  @Finset.filter _ (touches w) (fun _ => Classical.propDecidable _) W

private theorem mem_rawFiber {W : Finset (Triple v len)} {w : RawVertex v len}
    {t : Triple v len} : t ∈ rawFiber W w ↔ t ∈ W ∧ touches w t :=
  @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

private theorem indexed_count (F : Formula v m len) (W : Finset (Triple v len))
    (sub : W ⊆ Board ∅ F) (w : RawVertex v len) :
    ((toIndex ∅ F W).filter (fun r => E ∅ F r (location w).1 = (location w).2)).card =
      (rawFiber W w).card := by
  classical
  let chosen := toIndex ∅ F (rawFiber W w)
  have selected :
      (toIndex ∅ F W).filter (fun r => E ∅ F r (location w).1 = (location w).2) =
        chosen := by
    ext r
    simp only [chosen, Finset.mem_filter, mem_toIndex, mem_rawFiber, E, encoded_touch]
  have supported : rawFiber W w ⊆ Board ∅ F := fun _ ht => sub (mem_rawFiber.mp ht).1
  have injective : Function.Injective (fun r => (enum ∅ F r).val) :=
    fun _ _ same => (enum ∅ F).injective (Subtype.ext same)
  calc
    _ = chosen.card := congrArg Finset.card selected
    _ = (fromIndex ∅ F chosen).card := (Finset.card_image_of_injective _ injective).symm
    _ = (rawFiber W w).card := congrArg Finset.card (from_to ∅ F _ supported)

private theorem guard_scope (F : Formula v m len) (w : RawVertex v len) {h : Fin m}
    (hit : guards w = some h) : vertexSupport F w = clauseScope F h := by
  rcases w with (s | (⟨i,b⟩ | (o | g))) | ((s | (i | o)) | ⟨i | o,b⟩) <;>
    simp_all [guards, vertexSupport]

/-- An indexed fiber depends on at most the variables of one source clause. -/
theorem index_fiber_local (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (size : ∀ h, len h ≤ 3) (i : Fin 3) (a : Fin (width v len)) :
    ∃ (support : Finset (Fin v)) (guard : Option (Fin m)), support.card ≤ 3 ∧
      (∀ h, guard = some h → support = clauseScope F h) ∧
      (∀ {Y Z : Fin v → Bool}, Set.EqOn Y Z ↑support →
        ∀ r, E ∅ F r i = a →
          (r ∈ indexSelection F positive Y ↔ r ∈ indexSelection F positive Z)) ∧
      (∀ Y, (∀ h, guard = some h → clauseHolds F Y h) →
        ((indexSelection F positive Y).filter (fun r => E ∅ F r i = a)).card =
          if a ∈ menu (fun _ => false) i then 1 else 0) := by
  classical
  by_cases found : ∃ w : RawVertex v len, location w = (i,a)
  · obtain ⟨w,label⟩ := found
    have bank : (location w).1 = i := congrArg Prod.fst label
    have number : (location w).2 = a := congrArg Prod.snd label
    rw [← bank, ← number]
    refine ⟨vertexSupport F w,guards w,vertexSupport_le F (by decide) size w,
      fun _ => guard_scope F w,?_,?_⟩
    · intro Y Z agree r hit
      simp only [indexSelection, mem_toIndex]
      exact raw_selection_agrees F positive agree (enum ∅ F r).property
        ((encoded_touch w (enum ∅ F r).val).mp hit)
    · intro Y ready
      change ((toIndex ∅ F (rawSelection F positive Y)).filter _).card = _
      rw [indexed_count F _ (rawSelection_subset F positive Y) w]
      have exact := raw_fiber_exact F positive Y w ready
      change (rawFiber (rawSelection F positive Y) w).card = _ at exact
      by_cases need : needed w
      · simpa only [ite_eq_left need, ite_eq_left ((menu_at_location w).mpr need)] using exact
      · have unrequested : (location w).2 ∉ menu (fun _ => false) (location w).1 :=
          fun hit => need ((menu_at_location w).mp hit)
        simpa only [ite_eq_right need, ite_eq_right unrequested] using exact
  · have unseen (r : Fin (count ∅ F)) : E ∅ F r i ≠ a := by
      intro hit
      obtain ⟨w,label⟩ := row_location F i r
      exact found ⟨w,by simpa only [hit] using label⟩
    have unrequested : a ∉ menu (fun _ => false) i := fun hit => found (menu_location hit)
    refine ⟨∅,none,by simp,by simp,?_,?_⟩
    · intro Y Z _ r hit
      exact (unseen r hit).elim
    · intro Y _
      have empty : (indexSelection F positive Y).filter (fun r => E ∅ F r i = a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hit
        exact unseen r (Finset.mem_filter.mp hit).2
      rw [empty, Finset.card_empty, ite_eq_right unrequested]

end PEqualNP.ResolutionCover
