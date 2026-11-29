import InputComplementMatchingLowerBound

namespace PEqualNP.SparsePartite.Collision

open scoped BigOperators

variable {k c : ℕ}

/-- Parts with at most `m` bad outgoing tests keep a test copy of width `m`.
The remaining parts are charged by the number of pairs they start. -/
theorem exists_budgeted_embedding_avoiding_tests (N : Fin k → Finset (Fin c))
    (m d : ℕ) (bad : Finset (Test N (2*m)))
    (leftDegree : ∀ i : Fin k, (Finset.univ.filter (fun p : PartPair N => p.val.1 = i)).card ≤ d) :
    ∃ (ignored : Finset (PartPair N)) (j : Fin k → (Fin m ↪ Fin (2*m))),
      (m+1)*ignored.card ≤ d*bad.card ∧
      ∀ e : Test N m, e.1 ∉ ignored → embedTests N j e ∉ bad := by
  let leftTests (i : Fin k) := bad.filter (fun e => e.1.val.1 = i)
  let heavy := (Finset.univ : Finset (Fin k)).filter (fun i => m < (leftTests i).card)
  let ignored := (Finset.univ : Finset (PartPair N)).filter (fun p => p.val.1 ∈ heavy)
  have totalBad : bad.card = ∑ i : Fin k, (leftTests i).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun e : Test N (2*m) => e.1.val.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have heavyBound : (m+1)*heavy.card ≤ bad.card := by
    calc
      _ = ∑ _ ∈ heavy, (m+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ heavy, (leftTests i).card := by
        refine Finset.sum_le_sum (fun i member => ?_)
        exact Nat.succ_le_of_lt (Finset.mem_filter.mp member).2
      _ ≤ ∑ i : Fin k, (leftTests i).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := totalBad.symm
  have ignoredBound : ignored.card ≤ d*heavy.card := by
    calc
      _ = ∑ i ∈ heavy, (Finset.univ.filter (fun p : PartPair N => p.val.1 = i)).card :=
        (Finset.sum_card_fiberwise_eq_card_filter Finset.univ heavy
          (fun p : PartPair N => p.val.1)).symm
      _ ≤ ∑ _ ∈ heavy, d := Finset.sum_le_sum (fun i _ => leftDegree i)
      _ = _ := by simp [Nat.mul_comm]
  have charged : (m+1)*ignored.card ≤ d*bad.card := by
    calc
      _ ≤ (m+1)*(d*heavy.card) := Nat.mul_le_mul_left _ ignoredBound
      _ = d*((m+1)*heavy.card) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ heavyBound
  let blocked (i : Fin k) : Finset (Fin (2*m)) :=
    if i ∈ heavy then ∅ else (leftTests i).image (fun e => e.2.1)
  have blockedBound (i : Fin k) : (blocked i).card ≤ m := by
    by_cases many : i ∈ heavy
    · simp [blocked, many]
    · have small : (leftTests i).card ≤ m := Nat.le_of_not_gt fun excess =>
        many (Finset.mem_filter.mpr ⟨Finset.mem_univ _, excess⟩)
      simp only [blocked, ite_eq_right many]
      exact Finset.card_image_le.trans small
  let available (i : Fin k) := (Finset.univ : Finset (Fin (2*m))) \ blocked i
  have enough (i : Fin k) : m ≤ (available i).card := by
    change m ≤ ((Finset.univ : Finset (Fin (2*m))) \ blocked i).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have size := blockedBound i
    omega
  let j (i : Fin k) : Fin m ↪ Fin (2*m) :=
    (Fin.castLEEmb (enough i)).trans ((available i).orderEmbOfFin rfl).toEmbedding
  have stays (i : Fin k) (a : Fin m) : j i a ∈ available i :=
    (available i).orderEmbOfFin_mem rfl (Fin.castLEEmb (enough i) a)
  refine ⟨ignored, j, charged, fun e keep hit => ?_⟩
  have light : e.1.val.1 ∉ heavy := fun many =>
    keep (Finset.mem_filter.mpr ⟨Finset.mem_univ _, many⟩)
  have endpoint : (embedTests N j e).2.1 ∈ blocked e.1.val.1 := by
    simp only [blocked, ite_eq_right light]
    exact Finset.mem_image.mpr
      ⟨embedTests N j e, Finset.mem_filter.mpr ⟨hit,rfl⟩, rfl⟩
  exact (Finset.mem_sdiff.mp (stays e.1.val.1 e.2.1)).2 endpoint

end PEqualNP.SparsePartite.Collision
