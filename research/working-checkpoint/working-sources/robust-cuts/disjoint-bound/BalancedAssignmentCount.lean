import NearInvariantCount
import SmallSetTail

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval)

variable {s : ℕ}

/-- A balanced cut for each permutation forces exponentially many possible
cut locations. The integer radius bounds the row discrepancies in an exchange. -/
theorem balanced_assignment_gate_bound (t r : ℕ) (sparse : r ≤ 4 * t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (error_nonneg : 0 ≤ ε) (radius : 4 * ε + (t : ℝ) / 4 < (r : ℝ) + 1)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε)
    (cuts : ∀ P : Equiv.Perm (Fin (512 * t)), ∃ (p : MaxPolicy C) (h : Fin s),
      policyEval C p (permutationMask (fun _ => P)) C.output =
        eval C (permutationMask (fun _ => P)) C.output ∧
      128 * t < ((rowsAbove (contextPiece C p h C.output) 1 (1/4096) P)ᶜ).card ∧
      (rowsAbove (policyPiece C p h) (contextScale C p h C.output) (1/4096) P).card ≤ 256 * t) :
    2 ^ (104 * t - 22 * r) ≤ (512 * t + 1) * s := by
  classical
  choose pick gate witness using cuts
  let S (h : Fin s) := Finset.univ.filter fun P => gate P = h
  let capacity := (512 * t + 1) * (2 ^ (24 * t + 21 * r) * (512 * t).factorial)
  have exchangeRadius : 4 * ε + 2 * (1/4096 : ℝ) * ((512 * t : ℕ) : ℝ) < (r : ℝ) + 1 := by
    push_cast
    linarith only [radius]
  have classBound (h : Fin s) : 2 ^ (128 * t - r) * (S h).card ≤ capacity := by
    by_cases nonempty : (S h).Nonempty
    · obtain ⟨P, inP, relatives⟩ := common_cut_boundary C maxOnly ε error_nonneg approx
        (S h) nonempty pick h (fun Q _ => (witness Q).1) (1/4096) (by positivity) r exchangeRadius
      let W := (rowsAbove (contextPiece C (pick P) h C.output) 1 (1/4096) P)ᶜ
      have atP : gate P = h := (Finset.mem_filter.mp inP).2
      have wide : 128 * t < W.card := by
        simpa only [W, atP] using (witness P).2.1
      have enough : 128 * t - r ≤ W.card - r := by omega
      have near : ∀ Q ∈ S h, ∃ J : Finset (Fin (512 * t)), 2 * J.card ≤ 512 * t ∧
          (W \ J).card ≤ r ∧ (swapBoundary P Q J).card ≤ r := by
        intro Q inQ
        obtain ⟨J, included, unionBound⟩ := relatives Q inQ
        have atQ : gate Q = h := (Finset.mem_filter.mp inQ).2
        have narrow := (witness Q).2.2
        rw [atQ] at narrow
        have subCard := Finset.card_le_card included
        exact ⟨J, by omega, (Finset.card_le_card Finset.subset_union_left).trans unionBound,
          (Finset.card_le_card Finset.subset_union_right).trans unionBound⟩
      have small : (smallSets (512 * t) r).card ^ 3 ≤ 2 ^ (24 * t + 21 * r) := by
        calc
          _ ≤ (2 ^ (8 * t + 7 * r)) ^ 3 := Nat.pow_le_pow_left (smallSets_card_512 t r (by omega)) _
          _ = _ := by rw [← pow_mul]; congr 1; omega
      calc
        _ ≤ 2 ^ (W.card - r) * (S h).card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) enough)
        _ ≤ (512 * t + 1) * (smallSets (512 * t) r).card ^ 3 * (512 * t).factorial :=
          near_invariant_permutation_count P W r (S h) near
        _ ≤ capacity := by
          unfold capacity
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
    · have empty : S h = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
      simp [empty]
  have cover : (Finset.univ : Finset (Fin s)).biUnion S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro P
    exact Finset.mem_biUnion.mpr ⟨gate P, Finset.mem_univ _, by simp [S]⟩
  have allCount : (512 * t).factorial ≤ ∑ h : Fin s, (S h).card := by
    have total := Finset.card_biUnion_le (s := Finset.univ) (t := S)
    simpa only [cover, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using total
  have total : 2 ^ (128 * t - r) * (512 * t).factorial ≤ s * capacity := by
    calc
      _ ≤ 2 ^ (128 * t - r) * ∑ h : Fin s, (S h).card := Nat.mul_le_mul_left _ allCount
      _ = ∑ h : Fin s, 2 ^ (128 * t - r) * (S h).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _ : Fin s, capacity := Finset.sum_le_sum fun h _ => classBound h
      _ = _ := by simp
  have pow_split : (2 : ℕ) ^ (128 * t - r) = 2 ^ (104 * t - 22 * r) * 2 ^ (24 * t + 21 * r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [pow_split] at total
  let common := 2 ^ (24 * t + 21 * r) * (512 * t).factorial
  have factored : 2 ^ (104 * t - 22 * r) * common ≤ ((512 * t + 1) * s) * common := by
    simpa only [capacity, common, mul_assoc, mul_comm, mul_left_comm] using total
  exact Nat.le_of_mul_le_mul_right factored
    (Nat.mul_pos (by positivity) (Nat.factorial_pos _))

end PEqualNP.ResolutionCover.Assignment
