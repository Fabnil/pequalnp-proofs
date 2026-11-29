import PEqualNP.Defs
import Mathlib.GroupTheory.Perm.Fin

namespace PEqualNP.Outside.L_meta_61161.Recurrence

private abbrev Perm (s : Nat) := Equiv.Perm (Fin s)

private def Avoids {s : Nat} (k : Nat) (π : Perm s) : Prop :=
  ∀ i : Fin s, i.val < k → π i ≠ i

private noncomputable def allowed (s k : Nat) : Finset (Perm s) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (Avoids k)

private theorem mem_allowed {s k : Nat} {π : Perm s} :
    π ∈ allowed s k ↔ Avoids k π := by
  unfold allowed
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def pivot (s k : Nat) (hk : k ≤ s) : Fin (s+1) := ⟨k, Nat.lt_succ_of_le hk⟩

private def relabel (s k : Nat) (hk : k ≤ s) : Equiv.Perm (Fin (s+1)) :=
  Equiv.swap 0 (pivot s k hk)

private theorem relabel_zero (s k : Nat) (hk : k ≤ s) :
    relabel s k hk 0 = pivot s k hk := Equiv.swap_apply_left _ _

private theorem relabel_lt {s k : Nat} (hk : k ≤ s) (j : Fin s) :
    (relabel s k hk j.succ).val < k ↔ j.val < k := by
  by_cases he : j.succ = pivot s k hk
  · have hv : j.val+1 = k := congrArg Fin.val he
    simp only [he, relabel, Equiv.swap_apply_right, Fin.val_zero]
    omega
  · have hval : j.val+1 ≠ k := fun h => he (Fin.ext h)
    rw [relabel, Equiv.swap_apply_of_ne_of_ne j.succ_ne_zero he, Fin.val_succ]
    omega

private def relabelPerm {s k : Nat} (hk : k ≤ s) :
    (Fin (s+1) × Perm s) ≃ Perm (s+1) :=
  Equiv.Perm.decomposeFin.symm.trans (relabel s k hk).permCongr

private def lift {s k : Nat} (hk : k ≤ s) (ρ : Perm s) : Perm (s+1) :=
  relabelPerm hk (0,ρ)

private theorem eval_pivot {s k : Nat} (hk : k ≤ s) (b : Fin (s+1)) (ρ : Perm s) :
    relabelPerm hk (b,ρ) (pivot s k hk) = relabel s k hk b := by
  rw [relabelPerm, Equiv.trans_apply, Equiv.permCongr_apply, ← relabel_zero s k hk,
    Equiv.symm_apply_apply, Equiv.Perm.decomposeFin_symm_apply_zero]

private theorem lift_fixes_pivot {s k : Nat} (hk : k ≤ s) (ρ : Perm s) :
    lift hk ρ (pivot s k hk) = pivot s k hk := by
  rw [lift, eval_pivot, relabel_zero]

private theorem lift_apply {s k : Nat} (hk : k ≤ s) (ρ : Perm s) (j : Fin s) :
    lift hk ρ (relabel s k hk j.succ) = relabel s k hk (ρ j).succ := by
  simp [lift, relabelPerm]

private theorem lift_avoids {s k : Nat} (hk : k ≤ s) (ρ : Perm s) :
    Avoids k (lift hk ρ) ↔ Avoids k ρ := by
  constructor
  · intro h j hj hfixed
    have no := h (relabel s k hk j.succ) ((relabel_lt hk j).mpr hj)
    exact no (by rw [lift_apply, hfixed])
  · intro h i hi hfixed
    have hn : (relabel s k hk).symm i ≠ 0 := by
      intro he
      have eq : i = pivot s k hk := by
        rw [← relabel_zero s k hk, ← he, Equiv.apply_symm_apply]
      have iv : i.val = k := congrArg Fin.val eq
      omega
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero hn
    have eq : relabel s k hk j.succ = i := by
      rw [hj, Equiv.apply_symm_apply]
    rw [← eq] at hi hfixed
    rw [lift_apply] at hfixed
    have same := (relabel s k hk).injective hfixed
    exact h j ((relabel_lt hk j).mp hi) (Fin.succ_injective _ same)

private theorem lift_surj_fixed {s k : Nat} (hk : k ≤ s) {π : Perm (s+1)}
    (h : π (pivot s k hk) = pivot s k hk) : ∃ ρ : Perm s, lift hk ρ = π := by
  obtain ⟨⟨b,ρ⟩,rfl⟩ := (relabelPerm hk).surjective π
  rw [eval_pivot, ← relabel_zero s k hk] at h
  have zero : b = 0 := (relabel s k hk).injective h
  subst b
  exact ⟨ρ,rfl⟩

private theorem one_more {s k : Nat} (hk : k ≤ s) (π : Perm (s+1)) :
    Avoids (k+1) π ↔ Avoids k π ∧ π (pivot s k hk) ≠ pivot s k hk := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h (pivot s k hk) (by simp [pivot])⟩
  · rintro ⟨h,fixed⟩ i hi
    by_cases before : i.val < k
    · exact h i before
    · have e : i = pivot s k hk := by
        apply Fin.ext
        change i.val = k
        omega
      simpa only [e] using fixed

theorem step (s k : Nat) (hk : k ≤ s) :
    Base.avoid (s+1) (k+1) + Base.avoid s k = Base.avoid (s+1) k := by
  classical
  let fixes (π : Perm (s+1)) : Prop := π (pivot s k hk) = pivot s k hk
  have addNew : ((allowed (s+1) k).filter fun π => ¬ fixes π) =
      allowed (s+1) (k+1) := by
    ext π
    simp only [Finset.mem_filter, mem_allowed, fixes]
    exact (one_more hk π).symm
  have fixedImage : (allowed s k).image (lift hk) = (allowed (s+1) k).filter fixes := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_image, mem_allowed]
    constructor
    · rintro ⟨ρ,hρ,rfl⟩
      exact ⟨(lift_avoids hk ρ).mpr hρ,lift_fixes_pivot hk ρ⟩
    · rintro ⟨hπ,hp⟩
      obtain ⟨ρ,rfl⟩ := lift_surj_fixed hk hp
      exact ⟨ρ,(lift_avoids hk ρ).mp hπ,rfl⟩
  have lift_inj : Function.Injective (lift hk) := fun a b h =>
    congrArg Prod.snd ((relabelPerm hk).injective h)
  have cards := Finset.card_filter_add_card_filter_not (s := allowed (s+1) k) fixes
  rw [addNew, ← fixedImage, Finset.card_image_of_injective _ lift_inj, Nat.add_comm] at cards
  exact cards

theorem small : Base.avoid 2 2 = 1 ∧ Base.avoid 2 0 = 2 := by
  have projected : ∀ k (inst : DecidablePred (Avoids (s := 2) k)),
      Base.avoid 2 k = (@Finset.filter _ (Avoids k) inst Finset.univ).card := by
    intro k inst
    change (allowed 2 k).card = _
    congr 1
    ext π
    simp only [mem_allowed, Finset.mem_filter, Finset.mem_univ, true_and]
  have allTwo : ((Finset.univ : Finset (Perm 2)).filter
      (fun π => ∀ i : Fin 2, i.val < 2 → π i ≠ i)).card = 1 := by
    decide +kernel
  have none : ((Finset.univ : Finset (Perm 2)).filter
      (fun π => ∀ i : Fin 2, i.val < 0 → π i ≠ i)).card = 2 := by
    decide +kernel
  exact ⟨(projected 2 _).trans allTwo,(projected 0 _).trans none⟩

theorem mod_eq_iff_dvd_add (M a b : Nat) : (a+b)%M = a%M ↔ M ∣ b := by
  constructor
  · intro h
    have h' : a+b ≡ a+0 [MOD M] := by
      simpa only [Nat.ModEq, Nat.add_zero] using h
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' a h')
  · intro h
    have h' := (Nat.modEq_zero_iff_dvd.mpr h).add_left a
    simpa only [Nat.ModEq, Nat.add_zero] using h'

end PEqualNP.Outside.L_meta_61161.Recurrence
