import RobustAssignmentPolicies

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

variable {n : ℕ}

/-- Enable the P-edges on A and the Q-edges on B in a single block. -/
def swapMask (P Q : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (v : Input n 1) : ℝ :=
  if (v.2.1 ∈ A ∧ v.2.2 = P v.2.1) ∨ (v.2.1 ∈ B ∧ v.2.2 = Q v.2.1) then 1 else 0

theorem swapMask_binary (P Q : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (v : Input n 1) :
    swapMask P Q A B v = 0 ∨ swapMask P Q A B v = 1 := by
  unfold swapMask
  split <;> simp

def swapMatchedRows (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i ∈ A ∧ R i = P i) ∨ (i ∈ B ∧ R i = Q i)

theorem mem_swapMatchedRows {P Q R : Equiv.Perm (Fin n)} {A B : Finset (Fin n)} {i : Fin n} :
    i ∈ swapMatchedRows P Q R A B ↔ (i ∈ A ∧ R i = P i) ∨ (i ∈ B ∧ R i = Q i) := by
  simp [swapMatchedRows]

theorem score_swapMask (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    score (swapMask P Q A B) (fun _ => R) = ((swapMatchedRows P Q R A B).card : ℝ) := by
  simp only [score, Fin.sum_univ_one, swapMask]
  rw [← Finset.sum_filter]
  simp [swapMatchedRows]

def swapUsedQ (Q R : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => i ∈ B ∧ R i = Q i

theorem mem_swapUsedQ {Q R : Equiv.Perm (Fin n)} {B : Finset (Fin n)} {i : Fin n} :
    i ∈ swapUsedQ Q R B ↔ i ∈ B ∧ R i = Q i := by
  simp [swapUsedQ]

def swapBoundary (P Q : Equiv.Perm (Fin n)) (J : Finset (Fin n)) : Finset (Fin n) :=
  (J.image fun i => P.symm (Q i)) \ J

/-- Missing rows include both those with neither an enabled P-edge nor a used
Q-edge and those whose P-column is taken by another row's used Q-edge. -/
theorem swap_missing_rows (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    let J := swapUsedQ Q R B
    (Aᶜ \ J) ∪ swapBoundary P Q J ⊆ (swapMatchedRows P Q R A B)ᶜ := by
  dsimp only
  intro j hj
  apply Finset.mem_compl.mpr
  intro matched
  have used := mem_swapMatchedRows.mp matched
  rcases Finset.mem_union.mp hj with absent | boundary
  · obtain ⟨outside, notUsed⟩ := Finset.mem_sdiff.mp absent
    exact used.elim (fun byP => Finset.mem_compl.mp outside byP.1)
      (fun byQ => notUsed (mem_swapUsedQ.mpr byQ))
  · obtain ⟨image, notUsed⟩ := Finset.mem_sdiff.mp boundary
    obtain ⟨i, usedI, returns⟩ := Finset.mem_image.mp image
    have sameColumn : P j = Q i := (congrArg P returns.symm).trans (P.apply_symm_apply _)
    rcases used with byP | byQ
    · have sameRow : j = i := R.injective
        (byP.2.trans (sameColumn.trans (mem_swapUsedQ.mp usedI).2.symm))
      exact notUsed (sameRow.symm ▸ usedI)
    · exact notUsed (mem_swapUsedQ.mpr byQ)

theorem swap_near_perfect_union (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (t : ℕ)
    (near : n - t ≤ (swapMatchedRows P Q R A B).card) :
    let J := swapUsedQ Q R B
    J ⊆ B ∧ ((Aᶜ \ J) ∪ swapBoundary P Q J).card ≤ t := by
  refine ⟨fun _ hi => (mem_swapUsedQ.mp hi).1, ?_⟩
  have missing : ((swapMatchedRows P Q R A B)ᶜ).card ≤ t := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact (Finset.card_le_card (swap_missing_rows P Q R A B)).trans missing

theorem swap_near_perfect (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (t : ℕ)
    (near : n - t ≤ (swapMatchedRows P Q R A B).card) :
    let J := swapUsedQ Q R B
    J ⊆ B ∧ (Aᶜ \ J).card ≤ t ∧ (swapBoundary P Q J).card ≤ t := by
  obtain ⟨included, bound⟩ := swap_near_perfect_union P Q R A B t near
  exact ⟨included, (Finset.card_le_card Finset.subset_union_left).trans bound,
    (Finset.card_le_card Finset.subset_union_right).trans bound⟩

end PEqualNP.ResolutionCover.Assignment
