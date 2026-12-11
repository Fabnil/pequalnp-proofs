import Mathlib

namespace RankDefectReadout

open Function

def rank {a b : Type*} [Fintype a] [DecidableEq b] (f : a → b) : ℕ :=
  (Finset.univ.image f).card

def nearMap {n : ℕ} (pivot : Fin n) (hole : Fin (n + 1)) : Fin (n + 1) → Fin (n + 1) :=
  hole.succAbove ∘ pivot.predAbove

/-- An ordered map of rank one below full rank merges one adjacent pair and
    misses one value. -/
theorem nearMap_normal_form {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    (mono : Monotone f) (defect : rank f = n) :
    ∃ (pivot : Fin n) (hole : Fin (n + 1)), f = nearMap pivot hole := by
  classical
  let image : Finset (Fin (n + 1)) := Finset.univ.image f
  have smaller : image.card < (Finset.univ : Finset (Fin (n + 1))).card := by
    change rank f < _
    simp [defect]
  obtain ⟨hole, _, missing⟩ := Finset.exists_mem_notMem_of_card_lt_card smaller
  have avoids (x : Fin (n + 1)) : f x ≠ hole := by
    intro h
    exact missing (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, h⟩)
  have image_subset : image ⊆ Finset.univ.erase hole := by
    intro y mem
    refine Finset.mem_erase.mpr ⟨fun eq => missing (eq ▸ mem), Finset.mem_univ _⟩
  have image_card : (Finset.univ.erase hole).card ≤ image.card := by
    change (Finset.univ.erase hole).card ≤ rank f
    simp [defect, Finset.card_erase_of_mem (Finset.mem_univ hole)]
  have image_eq := Finset.eq_of_subset_of_card_le image_subset image_card
  let g (x : Fin (n + 1)) : Fin n := Classical.choose (Fin.exists_succAbove_eq (avoids x))
  have decode (x : Fin (n + 1)) : hole.succAbove (g x) = f x :=
    Classical.choose_spec (Fin.exists_succAbove_eq (avoids x))
  have mono_g : Monotone g := by
    intro x y h
    apply (Fin.strictMono_succAbove hole).le_iff_le.mp
    simpa only [decode] using mono h
  have onto_g : Surjective g := by
    intro j
    have hmem : hole.succAbove j ∈ image := by
      rw [image_eq]
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
    exact ⟨x, Fin.succAbove_right_injective ((decode x).trans hx)⟩
  have not_strict : ¬ StrictMono g := by
    intro h
    have impossible := Fintype.card_le_of_injective g h.injective
    simp at impossible
  obtain ⟨pivot, no_lt⟩ : ∃ p : Fin n, ¬ g p.castSucc < g p.succ := by
    by_contra! h
    exact not_strict (Fin.strictMono_iff_lt_succ.mpr h)
  have collapse : g pivot.castSucc = g pivot.succ :=
    le_antisymm (mono_g pivot.castSucc_le_succ) (le_of_not_gt no_lt)
  let smallerMap : Fin n → Fin n := g ∘ pivot.castSucc.succAbove
  have onto_small : Surjective smallerMap := by
    intro j
    obtain ⟨x, hx⟩ := onto_g j
    by_cases same : x = pivot.castSucc
    · refine ⟨pivot, ?_⟩
      simpa [smallerMap, same, collapse] using hx
    · refine ⟨pivot.predAbove x, ?_⟩
      simpa [smallerMap, Fin.succAbove_predAbove same] using hx
  have small_eq : smallerMap = id :=
    (mono_g.comp (Fin.strictMono_succAbove _).monotone).strictMono_of_injective
      (onto_small.injective_of_finite (Equiv.refl _)) |>.eq_id
  refine ⟨pivot, hole, funext fun x => ?_⟩
  have gx : g x = pivot.predAbove x := by
    have aux : smallerMap (pivot.predAbove x) = pivot.predAbove x :=
      congrFun small_eq _
    by_cases same : x = pivot.castSucc
    · simpa [smallerMap, same, collapse] using aux
    · simpa [smallerMap, Fin.succAbove_predAbove same] using aux
  simpa [nearMap, gx] using (decode x).symm

theorem nearMap_displacement {n : ℕ} (p : Fin n) (h i : Fin (n + 1)) :
    ((nearMap p h i).val : ℤ) =
      (i.val : ℤ) +
        (if h.val ≤ i.val ∧ i.val ≤ p.val then 1
         else if p.val < i.val ∧ i.val ≤ h.val then -1 else 0) := by
  have pred_val : (p.predAbove i).val = if i.val ≤ p.val then i.val else i.val - 1 := by
    by_cases side : i.val ≤ p.val
    · rw [ite_eq_left side, Fin.predAbove_of_le_castSucc p i side]
      rfl
    · have above : p.castSucc < i := Nat.lt_of_not_ge side
      rw [ite_eq_right side, Fin.predAbove_of_castSucc_lt p i above]
      rfl
  have succ_val (j : Fin n) : (h.succAbove j).val =
      if j.val < h.val then j.val else j.val + 1 := by
    by_cases side : j.val < h.val
    · rw [ite_eq_left side, Fin.succAbove_of_castSucc_lt h j side]
      rfl
    · have below : h ≤ j.castSucc := Nat.le_of_not_gt side
      rw [ite_eq_right side, Fin.succAbove_of_le_castSucc h j below]
      rfl
  change ((h.succAbove (p.predAbove i)).val : ℤ) = _
  rw [succ_val, pred_val]
  split_ifs <;> omega

/-- Once rank is fixed one below full, the first merge and last omitted state
    determine the product. The middle may contain any ordered maps. -/
theorem nearMap_endpoints {n : ℕ} (f g : Fin (n + 1) → Fin (n + 1))
    (mono_f : Monotone f) (mono_g : Monotone g)
    (defect_f : rank f = n) (defect_g : rank g = n)
    (mid : Fin (n + 1) → Fin (n + 1)) (mono_mid : Monotone mid)
    (defect_comp : rank (g ∘ mid ∘ f) = n) :
    ∃ (pivot : Fin n) (hole : Fin (n + 1)),
      (∃ firstHole, f = nearMap pivot firstHole) ∧
      (∃ lastPivot, g = nearMap lastPivot hole) ∧
      g ∘ mid ∘ f = nearMap pivot hole := by
  classical
  obtain ⟨pivot, firstHole, rfl⟩ := nearMap_normal_form f mono_f defect_f
  obtain ⟨lastPivot, hole, rfl⟩ := nearMap_normal_form g mono_g defect_g
  let small := lastPivot.predAbove ∘ mid ∘ firstHole.succAbove
  have small_mono : Monotone small :=
    (Fin.predAbove_right_monotone _).comp (mono_mid.comp (Fin.strictMono_succAbove _).monotone)
  have factors : nearMap lastPivot hole ∘ mid ∘ nearMap pivot firstHole =
      hole.succAbove ∘ small ∘ pivot.predAbove := rfl
  have source : (Finset.univ : Finset (Fin (n + 1))).image pivot.predAbove = Finset.univ :=
    Finset.image_univ_of_surjective (Fin.predAbove_surjective _)
  have small_rank : rank small = n := by
    rw [factors] at defect_comp
    simpa only [rank, ← Finset.image_image, source,
      Finset.card_image_of_injective _ Fin.succAbove_right_injective] using defect_comp
  have onto : Surjective small := by
    intro y
    have top_image : (Finset.univ.image small) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [rank] at small_rank ⊢; omega)
    have present : y ∈ Finset.univ.image small := by rw [top_image]; exact Finset.mem_univ _
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp present
    exact ⟨x, hx⟩
  have small_eq := (small_mono.strictMono_of_injective
    (onto.injective_of_finite (Equiv.refl _))).eq_id
  exact ⟨pivot, hole, ⟨firstHole, rfl⟩, ⟨lastPivot, rfl⟩, by rw [factors, small_eq]; rfl⟩

end RankDefectReadout
