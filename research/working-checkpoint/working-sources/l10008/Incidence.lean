namespace RectangleJoint

private theorem degree_bound (d : ℕ) : 6 * d ≤ d * (d-1) + 12 := by
  by_cases large : 4 ≤ d
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le large
    rw [show 4 + k - 1 = 3 + k by omega]
    nlinarith [Nat.zero_le (k * k)]
  · interval_cases d <;> decide

theorem incidence_upper {P L : Type*} [DecidableEq P] (inc : P → L → Prop)
    [DecidableRel inc]
    (unique : ∀ p q l m, p ≠ q → inc p l → inc q l → inc p m → inc q m → l = m)
    (X : Finset P) (Y : Finset L) :
    6 * ((X ×ˢ Y).filter (fun e => inc e.1 e.2)).card ≤ X.card * (X.card-1) + 12 * Y.card := by
  let neighbors (l : L) := X.filter (fun p => inc p l)
  let pairs (l : L) := (neighbors l).offDiag
  have disjoint : (Y : Set L).PairwiseDisjoint pairs := by
    intro l _ m _ lm
    apply Finset.disjoint_left.mpr
    intro e hl hm
    obtain ⟨pl, ql, pq⟩ := Finset.mem_offDiag.mp hl
    obtain ⟨pm, qm, _⟩ := Finset.mem_offDiag.mp hm
    exact lm (unique e.1 e.2 l m pq (Finset.mem_filter.mp pl).2 (Finset.mem_filter.mp ql).2
      (Finset.mem_filter.mp pm).2 (Finset.mem_filter.mp qm).2)
  have subset : Y.biUnion pairs ⊆ X.offDiag := by
    intro e he
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp he
    exact Finset.offDiag_mono (Finset.filter_subset (fun p => inc p l) X) hl
  have off_count (S : Finset P) : S.offDiag.card = S.card * (S.card-1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have sumPairs : (∑ l ∈ Y, (pairs l).card) ≤ X.card * (X.card-1) := by
    rw [← Finset.card_biUnion disjoint, ← off_count]
    exact Finset.card_le_card subset
  have sumNeighbors : ((X ×ˢ Y).filter (fun e => inc e.1 e.2)).card = ∑ l ∈ Y, (neighbors l).card := by
    simp only [neighbors, Finset.card_filter]
    rw [Finset.sum_product_right]
  calc
    6 * ((X ×ˢ Y).filter (fun e => inc e.1 e.2)).card =
        ∑ l ∈ Y, 6 * (neighbors l).card := by rw [sumNeighbors, Finset.mul_sum]
    _ ≤ ∑ l ∈ Y, ((pairs l).card + 12) := by
      apply Finset.sum_le_sum
      intro l _
      simpa only [pairs, off_count] using degree_bound (neighbors l).card
    _ = (∑ l ∈ Y, (pairs l).card) + 12 * Y.card := by
      rw [Finset.sum_add_distrib]
      simp [Nat.mul_comm]
    _ ≤ X.card * (X.card-1) + 12 * Y.card := Nat.add_le_add_right sumPairs _

private theorem common_line_unique :
    ∀ p q l m : Fin 31, p ≠ q → RectangleReadPairs.incident p l →
      RectangleReadPairs.incident q l → RectangleReadPairs.incident p m →
      RectangleReadPairs.incident q m → l = m :=
  (RectangleReadPairs.orderFiveRowGeometry RectangleReadPairs.incident
    RectangleReadPairs.rowCount RectangleReadPairs.commonLineCount).2.1

private theorem zero_lower (X Y : Finset (Fin 31)) :
    6 * (X.card * Y.card) ≤ X.card * (X.card-1) + 12 * Y.card +
      6 * ((X ×ˢ Y).filter (fun e => ¬ RectangleReadPairs.incident e.1 e.2)).card := by
  have upper := incidence_upper RectangleReadPairs.incident common_line_unique X Y
  have total := Finset.card_filter_add_card_filter_not (s := X ×ˢ Y)
    (fun e => RectangleReadPairs.incident e.1 e.2)
  rw [Finset.card_product] at total
  omega

theorem submatrix_zeros (X Y : Finset (Fin 31)) (hX : X.card = 11) (hY : Y.card = 11) :
    81 ≤ ((X ×ˢ Y).filter (fun e => ¬ RectangleReadPairs.incident e.1 e.2)).card := by
  have lower := zero_lower X Y
  rw [hX, hY] at lower
  omega

theorem submatrix_zeros_eight (X Y : Finset (Fin 31)) (hX : X.card = 8) (hY : Y.card = 8) :
    39 ≤ ((X ×ˢ Y).filter (fun e => ¬ RectangleReadPairs.incident e.1 e.2)).card := by
  have lower := zero_lower X Y
  rw [hX, hY] at lower
  omega

end RectangleJoint
