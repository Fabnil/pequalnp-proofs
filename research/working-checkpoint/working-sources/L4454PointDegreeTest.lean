import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
open scoped BigOperators in
theorem planePointDegree {q n : Nat}
    (S : Fin n → Finset (Fin n)) (positive : 0 < q) (size : n = q ^ 2 + q + 1)
    (degree : ∀ l, (S l).card = q + 1)
    (joins : ∀ p r, p ≠ r → ∃! l, p ∈ S l ∧ r ∈ S l) (p : Fin n) :
    (Finset.univ.filter fun l => p ∈ S l).card = q + 1 := by
  classical
  let lines : Finset (Fin n) := Finset.univ.filter fun l => p ∈ S l
  let otherPoints (l : Fin n) := (S l).erase p
  have pointOnLine {l : Fin n} (hl : l ∈ lines) : p ∈ S l := (Finset.mem_filter.mp hl).2
  have fiberCard (l : Fin n) (hl : l ∈ lines) : (otherPoints l).card = q := by
    have h := Finset.card_erase_add_one (pointOnLine hl)
    change (otherPoints l).card + 1 = (S l).card at h
    rw [degree l] at h
    omega
  have pairwise : (↑lines : Set (Fin n)).PairwiseDisjoint otherPoints := by
    intro l hl j hj different
    apply Finset.disjoint_left.mpr
    intro r hrl hrj
    obtain ⟨distinct, hrl⟩ := Finset.mem_erase.mp hrl
    have hrj := (Finset.mem_erase.mp hrj).2
    obtain ⟨_, _, unique⟩ := joins p r distinct.symm
    exact different ((unique l ⟨pointOnLine hl, hrl⟩).trans
      (unique j ⟨pointOnLine hj, hrj⟩).symm)
  have partition : lines.biUnion otherPoints = (Finset.univ : Finset (Fin n)).erase p := by
    ext r
    constructor
    · intro hr
      obtain ⟨l, _, hrl⟩ := Finset.mem_biUnion.mp hr
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hrl).1, Finset.mem_univ r⟩
    · intro hr
      have distinct := (Finset.mem_erase.mp hr).1
      obtain ⟨l, ⟨hp, hr⟩, _⟩ := joins p r distinct.symm
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hp⟩,
        Finset.mem_erase.mpr ⟨distinct, hr⟩⟩
  have count : q * lines.card = n - 1 := by
    calc
      q * lines.card = ∑ _l ∈ lines, q := by simp [Nat.mul_comm]
      _ = ∑ l ∈ lines, (otherPoints l).card := (Finset.sum_congr rfl fiberCard).symm
      _ = (lines.biUnion otherPoints).card := (Finset.card_biUnion pairwise).symm
      _ = n - 1 := by
        rw [partition, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
          Fintype.card_fin]
  have expected : n - 1 = q * (q + 1) := by
    rw [size, Nat.add_sub_cancel, Nat.mul_succ, pow_two]
  exact Nat.eq_of_mul_eq_mul_left positive (count.trans expected)

#print axioms planePointDegree
