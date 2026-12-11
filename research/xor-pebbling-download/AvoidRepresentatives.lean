import Mathlib

namespace AvoidRepresentatives

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

def PreservesAvoidance (family chosen : Finset (Finset α)) (b : ℕ) : Prop :=
  chosen ⊆ family ∧ ∀ forbidden : Finset α, forbidden.card ≤ b →
    (∃ S ∈ family, Disjoint S forbidden) → ∃ S ∈ chosen, Disjoint S forbidden

/-- Families of sets of size at most two admit a small subfamily preserving existence
of a set avoiding any forbidden set of at most `b` elements. -/
theorem exists_small (family : Finset (Finset α)) (b : ℕ)
    (hSize : ∀ S ∈ family, S.card ≤ 2) :
    ∃ chosen, PreservesAvoidance family chosen b ∧ chosen.card + 1 ≤ 2 ^ (b + 1) := by
  classical
  induction b generalizing family with
  | zero =>
    by_cases hn : family.Nonempty
    · obtain ⟨S, hS⟩ := hn
      refine ⟨{S}, ⟨Finset.singleton_subset_iff.mpr hS, ?_⟩, by simp⟩
      intro forbidden hcard _
      have he : forbidden = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨S, Finset.mem_singleton_self _, by simp [he]⟩
    · have he : family = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨∅, ⟨Finset.empty_subset _, by simp [he]⟩, Nat.one_le_two_pow⟩
  | succ b ih =>
    by_cases hn : family.Nonempty
    · obtain ⟨S₀, hS₀⟩ := hn
      let avoiding (x : α) := family.filter (fun S => x ∉ S)
      have hEach : ∀ x, ∃ chosen, PreservesAvoidance (avoiding x) chosen b ∧
          chosen.card + 1 ≤ 2 ^ (b + 1) := by
        intro x
        exact ih (avoiding x) (fun S hS => hSize S (Finset.mem_filter.mp hS).1)
      choose sub hSub using hEach
      let chosen := insert S₀ (S₀.biUnion sub)
      have hIncl : chosen ⊆ family := by
        intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact hS₀
        · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hS
          exact (Finset.mem_filter.mp ((hSub x).1.1 hx)).1
      refine ⟨chosen, ⟨hIncl, ?_⟩, ?_⟩
      · intro forbidden hcard hex
        by_cases hd : Disjoint S₀ forbidden
        · exact ⟨S₀, Finset.mem_insert_self _ _, hd⟩
        · obtain ⟨x, hx₀, hxF⟩ := Finset.not_disjoint_iff.mp hd
          have hforbidden : (forbidden.erase x).card ≤ b := by
            have he := Finset.card_erase_add_one hxF
            omega
          obtain ⟨D, hD, hDF⟩ := hex
          have hxD : x ∉ D := fun hm => Finset.disjoint_left.mp hDF hm hxF
          have hD' : D ∈ avoiding x := Finset.mem_filter.mpr ⟨hD, hxD⟩
          have hDF' : Disjoint D (forbidden.erase x) :=
            hDF.mono_right (Finset.erase_subset _ _)
          obtain ⟨C, hC, hCF⟩ := (hSub x).1.2 (forbidden.erase x) hforbidden ⟨D, hD', hDF'⟩
          refine ⟨C, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hx₀, hC⟩), ?_⟩
          apply Finset.disjoint_left.mpr
          intro y hy hz
          by_cases hxy : y = x
          · subst y
            exact (Finset.mem_filter.mp ((hSub x).1.1 hC)).2 hy
          · exact Finset.disjoint_left.mp hCF hy (Finset.mem_erase.mpr ⟨hxy, hz⟩)
      · have hC := Finset.card_insert_le S₀ (S₀.biUnion sub)
        have hU := Finset.card_biUnion_le (s := S₀) (t := sub)
        have hSum : (∑ x ∈ S₀, (sub x).card) ≤ 2 * (2 ^ (b + 1) - 1) := by
          calc
            _ ≤ ∑ _ ∈ S₀, (2 ^ (b + 1) - 1) :=
              Finset.sum_le_sum (fun x _ => Nat.le_sub_one_of_lt (hSub x).2)
            _ = S₀.card * (2 ^ (b + 1) - 1) := by simp
            _ ≤ _ := Nat.mul_le_mul_right _ (hSize S₀ hS₀)
        have hp : 0 < (2 : ℕ) ^ (b + 1) := pow_pos (by decide) _
        change (insert S₀ (S₀.biUnion sub)).card + 1 ≤ 2 ^ (b + 1 + 1)
        rw [pow_succ]
        omega
    · have he : family = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨∅, ⟨Finset.empty_subset _, by simp [he]⟩, Nat.one_le_two_pow⟩

#print axioms exists_small

end AvoidRepresentatives
