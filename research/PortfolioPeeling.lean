import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.PortfolioPeeling

variable {α ι : Type*} [Fintype ι]

/-- The partition indexed by i has slots i + 1 buckets. -/
def Good (slots : ι → ℕ) (bucket : (i : ι) → α → Fin (slots i + 1))
    (cap : ℕ) (pool : Finset α) (i : ι) (j : Fin (slots i + 1)) : Prop :=
  (pool.filter fun a => bucket i a = j).Nonempty ∧
  (pool.filter fun a => bucket i a = j).card ≤ cap ∧
  ∀ a ∈ pool, j ≤ bucket i a

theorem bad_set_above_budget (slots : ι → ℕ)
    (bucket : (i : ι) → α → Fin (slots i + 1)) (cap : ℕ) (pool : Finset α)
    (large : cap * (1 + ∑ i, slots i) < pool.card) :
    ∃ bad : Finset α, bad ⊆ pool ∧ bad.Nonempty ∧
      (∀ i j, ¬ Good slots bucket cap bad i j) ∧
      pool.card ≤ bad.card + cap * (∑ i, slots i) := by
  classical
  let potential (floor : ι → ℕ) := ∑ i, (slots i - floor i)
  have peel (w : ℕ) : ∀ (floor : ι → ℕ) (s : Finset α),
      potential floor = w →
      (∀ a ∈ s, ∀ i, floor i ≤ (bucket i a).val) →
      cap * (w+1) < s.card →
      ∃ bad : Finset α, bad ⊆ s ∧ bad.Nonempty ∧
        (∀ i j, ¬ Good slots bucket cap bad i j) ∧ s.card ≤ bad.card + cap * w := by
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro floor s hw fits hsize
      by_cases available : ∃ i j, Good slots bucket cap s i j
      · obtain ⟨i, j, present, small, first⟩ := available
        let rest := s.filter fun a => bucket i a ≠ j
        have count : (s.filter fun a => bucket i a = j).card + rest.card = s.card :=
          Finset.card_filter_add_card_filter_not (s := s) _
        have oneCap : cap ≤ cap * (w+1) := by
          simpa using Nat.mul_le_mul_left cap (show 1 ≤ w+1 by omega)
        have restNonempty : rest.Nonempty := Finset.card_pos.mp (by omega)
        have floor_le_j : floor i ≤ j.val := by
          obtain ⟨a, ha⟩ := present
          obtain ⟨has, haj⟩ := Finset.mem_filter.mp ha
          simpa [haj] using fits a has i
        have occupiedLater (a : α) (ha : a ∈ rest) : j.val < (bucket i a).val := by
          obtain ⟨has, haj⟩ := Finset.mem_filter.mp ha
          have hlt : j < bucket i a := lt_of_le_of_ne (first a has) (Ne.symm haj)
          exact hlt
        have j_small : j.val < slots i := by
          obtain ⟨a, ha⟩ := restNonempty
          have hb := (bucket i a).isLt
          have hj := occupiedLater a ha
          omega
        let advance := Function.update floor i (j.val + 1)
        have down : potential advance < w := by
          rw [← hw]
          unfold potential
          apply Finset.sum_lt_sum
          · intro k _
            by_cases hk : k = i
            · subst k
              simp only [advance, Function.update_self]
              omega
            · simp [advance, Function.update_of_ne hk]
          · refine ⟨i, Finset.mem_univ _, ?_⟩
            simp only [advance, Function.update_self]
            omega
        have nextFits : ∀ a ∈ rest, ∀ k, advance k ≤ (bucket k a).val := by
          intro a ha k
          by_cases hk : k = i
          · subst k
            simpa [advance] using occupiedLater a ha
          · simpa [advance, Function.update_of_ne hk] using
              fits a (Finset.mem_filter.mp ha).1 k
        have spend : cap * (potential advance+1) ≤ cap * w :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt down)
        have restSize : cap * (potential advance+1) < rest.card := by
          rw [Nat.mul_succ] at hsize
          omega
        obtain ⟨bad, hsub, hn, hg, hc⟩ :=
          ih _ down advance rest rfl nextFits restSize
        refine ⟨bad, hsub.trans (Finset.filter_subset _ _), hn, hg, ?_⟩
        rw [Nat.mul_succ] at spend
        omega
      · have hn : s.Nonempty := Finset.card_pos.mp (by omega)
        exact ⟨s, Finset.Subset.rfl, hn, fun i j h => available ⟨i, j, h⟩, by omega⟩
  simpa [potential] using peel (∑ i, slots i) (fun _ => 0) pool
    (by simp [potential]) (by simp) (by simpa [Nat.add_comm] using large)

end PEqualNP.Research.PortfolioPeeling

#print axioms PEqualNP.Research.PortfolioPeeling.bad_set_above_budget
