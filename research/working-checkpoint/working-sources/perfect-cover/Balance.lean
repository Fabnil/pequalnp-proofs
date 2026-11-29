import HighGirthResolutionTripleCover
import Mathlib.Order.Interval.Finset.Nat

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.SparseTriples
  (Formula Left Middle budget liftPort liftPort_required liftPort_injective Required
    card_middle card_right)
open PEqualNP.SparseDegree (width count menu leftEmbed middleEmbed rightEmbed)
open PEqualNP.Outside.L_meta_61145 (IsActive)
open PEqualNP.ResolutionCover.HighGirth (coverDemand)

variable {v m : Nat} {len : Fin m → Nat}

private theorem liftPort_range (X : Fin v → Bool) (positive : ∀ h, 0 < len h)
    (a : Left v len) : (∃ b, liftPort X b = a) ↔ Required X a := by
  constructor
  · rintro ⟨b,rfl⟩
    exact liftPort_required X b
  · intro demanded
    rcases a with q | (⟨i,b⟩ | (o | h))
    · exact ⟨.inl q,rfl⟩
    · change b = X i at demanded
      subst b
      exact ⟨.inr (.inl i),rfl⟩
    · exact ⟨.inr (.inr o),rfl⟩
    · change len h = 0 at demanded
      exact (Nat.ne_of_gt (positive h) demanded).elim

/-- The fixed menu requests the same number of labels in each bank. -/
theorem card_menu (positive : ∀ h, 0 < len h) (i : Fin 3) :
    (menu (len := len) (fun _ : Fin v => false) i).card = budget v len := by
  classical
  let X : Fin v → Bool := fun _ => false
  fin_cases i
  · let asked : Finset (Left v len) := Finset.univ.filter (Required X)
    change (asked.image (leftEmbed v len)).card = _
    have image : (Finset.univ : Finset (Middle v len)).image (liftPort X) = asked := by
      ext a
      simp only [asked, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact liftPort_range X positive a
    rw [Finset.card_image_of_injective _ (leftEmbed v len).injective, ← image,
      Finset.card_image_of_injective _ (liftPort_injective X), Finset.card_univ, card_middle]
  · change (Finset.univ.image (middleEmbed v len)).card = _
    rw [Finset.card_image_of_injective _ (middleEmbed v len).injective, Finset.card_univ, card_middle]
  · change (Finset.univ.image (rightEmbed v len)).card = _
    rw [Finset.card_image_of_injective _ (rightEmbed v len).injective, Finset.card_univ, card_right]

/-- The required old labels and all internal labels of a lifted bank. -/
noncomputable def requiredLabels (s : Nat) (F : Formula v m len) (i : Fin 3) : Finset Nat :=
  (menu (len := len) (fun _ : Fin v => false) i).image Fin.val ∪
    Finset.Ico (width v len) (width v len + 3*s*count ∅ F)

theorem mem_requiredLabels (s : Nat) (F : Formula v m len) (i : Fin 3) (j : Nat) :
    j ∈ requiredLabels s F i ↔ coverDemand s F (i,j) := by
  simp only [requiredLabels, Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
    coverDemand, IsActive]

theorem card_requiredLabels (s : Nat) (F : Formula v m len)
    (positive : ∀ h, 0 < len h) (i : Fin 3) :
    (requiredLabels s F i).card = budget v len + 3*s*count ∅ F := by
  unfold requiredLabels
  have separated : Disjoint ((menu (len := len) (fun _ : Fin v => false) i).image Fin.val)
      (Finset.Ico (width v len) (width v len + 3*s*count ∅ F)) := by
    apply Finset.disjoint_left.mpr
    intro j old internal
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp old
    exact (not_lt_of_ge (Finset.mem_Ico.mp internal).1) a.isLt
  rw [Finset.card_union_of_disjoint separated, Finset.card_image_of_injective _ Fin.val_injective,
    card_menu positive, Nat.card_Ico, Nat.add_sub_cancel_left]

end PEqualNP.ResolutionCover.PerfectCover
