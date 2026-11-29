import PolicyCut
import SwapMatching

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval)

variable {n s : ℕ}

/-- The chosen assignment edges whose scaled affine coefficient reaches the cutoff. -/
noncomputable def rowsAbove (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (P : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => cutoff ≤ scale * a.weight (0, (i, P i))

abbrev singleMask (P : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Input n 1 → ℝ :=
  swapMask P P A ∅

private theorem singleMask_full (P : Equiv.Perm (Fin n)) :
    singleMask P Finset.univ = permutationMask (fun _ => P) := by
  funext v
  simp [swapMask, permutationMask, eq_comm]

private theorem piece_eval_single (a : AffinePiece (Input n 1)) (P : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) :
    a.eval (singleMask P A) = a.bias + ∑ i ∈ A, a.weight (0, (i, P i)) := by
  classical
  rw [AffinePiece.eval, Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_prod_type]
  congr 1
  calc
    _ = ∑ i : Fin n, if i ∈ A then a.weight (0, (i, P i)) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A
      · rw [Finset.sum_eq_single (P i)]
        · simp [swapMask, hi]
        · intro j _ hj
          simp [swapMask, hi, hj]
        · simp
      · simp [swapMask, hi]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp

/-- Trimming low coefficients on a permutation mask discards at most the
cutoff times the number of discarded rows, with any real bias. -/
theorem piece_trim_loss (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (P : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (keeps : ∀ i ∉ A, scale * a.weight (0, (i, P i)) ≤ cutoff) :
    scale * (a.eval (permutationMask (fun _ => P)) - a.eval (singleMask P A))
      ≤ cutoff * ((Aᶜ).card : ℝ) := by
  classical
  rw [← singleMask_full, piece_eval_single, piece_eval_single]
  have split := Finset.sum_compl_add_sum A (fun i => a.weight (0, (i, P i)))
  rw [← split]
  have cancel : scale * ((a.bias +
      ((∑ i ∈ Aᶜ, a.weight (0, (i, P i))) + ∑ i ∈ A, a.weight (0, (i, P i)))) -
      (a.bias + ∑ i ∈ A, a.weight (0, (i, P i)))) =
      scale * (∑ i ∈ Aᶜ, a.weight (0, (i, P i))) := by ring
  rw [cancel, Finset.mul_sum]
  calc
    (∑ i ∈ Aᶜ, scale * a.weight (0, (i, P i))) ≤ ∑ _ ∈ Aᶜ, cutoff :=
      Finset.sum_le_sum fun i hi => keeps i (Finset.mem_compl.mp hi)
    _ = cutoff * ((Aᶜ).card : ℝ) := by simp [nsmul_eq_mul, mul_comm]

private theorem omitted_le (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (P : Equiv.Perm (Fin n)) {i : Fin n} (h : i ∉ rowsAbove a scale cutoff P) :
    scale * a.weight (0, (i, P i)) ≤ cutoff := by
  classical
  have fail : ¬ cutoff ≤ scale * a.weight (0, (i, P i)) := by
    simpa [rowsAbove] using h
  exact (lt_of_not_ge fail).le

private theorem trim_le_n (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (nonneg : 0 ≤ cutoff) (P : Equiv.Perm (Fin n)) :
    scale * (a.eval (permutationMask (fun _ => P)) -
      a.eval (singleMask P (rowsAbove a scale cutoff P))) ≤ cutoff * n := by
  have trim := piece_trim_loss a scale cutoff P (rowsAbove a scale cutoff P)
    (fun _ h => omitted_le a scale cutoff P h)
  apply trim.trans
  apply mul_le_mul_of_nonneg_left _ nonneg
  have cap : ((rowsAbove a scale cutoff P)ᶜ).card ≤ n := by
    simpa only [Fintype.card_fin] using ((rowsAbove a scale cutoff P)ᶜ).card_le_univ
  exact_mod_cast cap

private theorem single_le_swap (P Q : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    singleMask P A ≤ swapMask P Q A B ∧ singleMask Q B ≤ swapMask P Q A B := by
  constructor <;> intro v
  · by_cases on : v.2.1 ∈ A ∧ v.2.2 = P v.2.1
    · simp [swapMask, on]
    · simp only [singleMask, swapMask, on, Finset.notMem_empty, false_and, or_false, ite_false]
      split <;> norm_num
  · by_cases on : v.2.1 ∈ B ∧ v.2.2 = Q v.2.1
    · simp [swapMask, on]
    · simp only [singleMask, swapMask, on, Finset.notMem_empty, false_and, or_false, ite_false]
      split <;> norm_num

private theorem full_score (P : Equiv.Perm (Fin n)) :
    score (permutationMask (fun (_ : Fin 1) => P)) (fun _ => P) = (n : ℝ) := by
  simp [score, permutationMask, nsmul_eq_mul]

private theorem full_binary (P : Equiv.Perm (Fin n)) (v : Input n 1) :
    permutationMask (fun (_ : Fin 1) => P) v = 0 ∨
      permutationMask (fun (_ : Fin 1) => P) v = 1 := by
  unfold permutationMask
  split <;> simp

private theorem full_le_one (P : Equiv.Perm (Fin n)) :
    permutationMask (fun (_ : Fin 1) => P) ≤ (fun _ => (1 : ℝ)) := by
  intro v
  exact (full_binary P v).elim (fun h => h.trans_le zero_le_one) (fun h => h.le)

/-- An attaining affine term must give almost every edge of its permutation
a coefficient above any cutoff less than one. -/
theorem attaining_piece_row_deficit (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (P : Equiv.Perm (Fin n)) (p : MaxPolicy C)
    (hit : policyEval C p (permutationMask (fun _ => P)) C.output =
      eval C (permutationMask (fun _ => P)) C.output)
    (cutoff : ℝ) :
    (1 - cutoff) * (((rowsAbove (policyPiece C p C.output) 1 cutoff P)ᶜ).card : ℝ)
      ≤ 2 * ε := by
  classical
  let a := policyPiece C p C.output
  let A := rowsAbove a 1 cutoff P
  have hin := (approx _ (full_binary P)).1 (fun _ => P)
  rw [full_score] at hin
  change (n : ℝ) ≤ eval C (permutationMask (fun _ => P)) C.output + ε at hin
  rw [← hit, ← policyPiece_eval] at hin
  obtain ⟨R, hR⟩ := (approx (singleMask P A) (swapMask_binary P P A ∅)).2
  have card_bound : (swapMatchedRows P P (R 0) A ∅).card ≤ A.card := by
    apply Finset.card_le_card
    intro i hi
    rcases mem_swapMatchedRows.mp hi with hit | hit
    · exact hit.1
    · exact (Finset.notMem_empty _ hit.1).elim
  have upper : a.eval (singleMask P A) ≤ (A.card : ℝ) + ε := by
    have below := policyEval_le C maxOnly p (singleMask P A) C.output
    rw [← policyPiece_eval] at below
    have Rconv : R = fun _ => R 0 := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
    rw [Rconv, score_swapMask] at hR
    have cast_bound : ((swapMatchedRows P P (R 0) A ∅).card : ℝ) ≤ (A.card : ℝ) :=
      Nat.cast_le.mpr card_bound
    exact below.trans (hR.trans (add_le_add cast_bound le_rfl))
  have trim := piece_trim_loss a 1 cutoff P A (fun _ h => omitted_le a 1 cutoff P h)
  rw [one_mul] at trim
  have card_split : ((Aᶜ).card : ℝ) + (A.card : ℝ) = n := by
    exact_mod_cast (by simp : (Aᶜ).card + A.card = n)
  change (1-cutoff) * ((Aᶜ).card : ℝ) ≤ 2*ε
  rw [sub_mul, one_mul]
  linarith only [hin, upper, trim, card_split]

/-- Replacing a gate's term in the smaller-scale context by its term from
the larger-scale context yields a near-perfect matching from retained edges. -/
theorem ordered_scale_swap_score (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (error_nonneg : 0 ≤ ε)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (P Q : Equiv.Perm (Fin n)) (p q : MaxPolicy C) (h : Fin s)
    (hitP : policyEval C p (permutationMask (fun _ => P)) C.output =
      eval C (permutationMask (fun _ => P)) C.output)
    (hitQ : policyEval C q (permutationMask (fun _ => Q)) C.output =
      eval C (permutationMask (fun _ => Q)) C.output)
    (order : contextScale C p h C.output ≤ contextScale C q h C.output)
    (cutoff : ℝ) (cutoff_nonneg : 0 ≤ cutoff) :
    let A := rowsAbove (contextPiece C p h C.output) 1 cutoff P
    let B := rowsAbove (policyPiece C q h) (contextScale C q h C.output) cutoff Q
    ∃ R : Equiv.Perm (Fin n),
      (n : ℝ) - (4 * ε + 2 * cutoff * n) ≤ score (swapMask P Q A B) (fun _ => R) := by
  classical
  let A := rowsAbove (contextPiece C p h C.output) 1 cutoff P
  let B := rowsAbove (policyPiece C q h) (contextScale C q h C.output) cutoff Q
  let wP := permutationMask (fun (_ : Fin 1) => P)
  let wQ := permutationMask (fun (_ : Fin 1) => Q)
  let w := swapMask P Q A B
  let x := contextScale C p h C.output
  let y := contextScale C q h C.output
  let R₁ := contextPiece C p h C.output
  let R₂ := contextPiece C q h C.output
  let U₁ := policyPiece C p h
  let U₂ := policyPiece C q h
  have x_nonneg : 0 ≤ x := contextScale_nonneg C p h C.output
  have y_nonneg : 0 ≤ y := contextScale_nonneg C q h C.output
  have topP : (n : ℝ) ≤ R₁.eval wP + x * U₁.eval wP + ε := by
    have low := (approx wP (full_binary P)).1 (fun _ => P)
    rw [full_score] at low
    change (n : ℝ) ≤ eval C (permutationMask (fun _ => P)) C.output + ε at low
    rw [← hitP, ← policyPiece_eval, ← context_recovers_policy] at low
    exact low
  have topQ : (n : ℝ) ≤ R₂.eval wQ + y * U₂.eval wQ + ε := by
    have low := (approx wQ (full_binary Q)).1 (fun _ => Q)
    rw [full_score] at low
    change (n : ℝ) ≤ eval C (permutationMask (fun _ => Q)) C.output + ε at low
    rw [← hitQ, ← policyPiece_eval, ← context_recovers_policy] at low
    exact low
  have all_upper : eval C (fun _ => 1) C.output ≤ (n : ℝ) + ε := by
    obtain ⟨R, bound⟩ := (approx (fun _ => 1) (fun _ => Or.inr rfl)).2
    simpa [score, nsmul_eq_mul] using bound
  have reverse : R₂.eval wQ + y * U₁.eval wP ≤ (n : ℝ) + ε := by
    exact (add_le_add (R₂.eval_mono (full_le_one Q))
      (mul_le_mul_of_nonneg_left (U₁.eval_mono (full_le_one P)) y_nonneg)).trans
      ((context_swap_le C maxOnly q p h C.output (fun _ => 1)).trans all_upper)
  have local_bound : y * (U₁.eval wP - U₂.eval wQ) ≤ 2 * ε := by
    rw [mul_sub]
    linarith only [topQ, reverse]
  have ordered_bound : x * (U₁.eval wP - U₂.eval wQ) ≤ 2 * ε := by
    by_cases positive : 0 ≤ U₁.eval wP - U₂.eval wQ
    · exact (mul_le_mul_of_nonneg_right order positive).trans local_bound
    · exact (mul_nonpos_of_nonneg_of_nonpos x_nonneg (le_of_not_ge positive)).trans
        (by positivity)
  rw [mul_sub] at ordered_bound
  have Atrim := trim_le_n R₁ 1 cutoff cutoff_nonneg P
  rw [one_mul] at Atrim
  have Btrim := trim_le_n U₂ y cutoff cutoff_nonneg Q
  have Bordered : x * (U₂.eval wQ - U₂.eval (singleMask Q B)) ≤ cutoff * n := by
    have mono : singleMask Q B ≤ wQ := by
      change singleMask Q B ≤ permutationMask (fun _ => Q)
      rw [← singleMask_full Q]
      intro v
      by_cases edge : v.2.2 = Q v.2.1 <;> by_cases hi : v.2.1 ∈ B <;>
        simp [singleMask, swapMask, edge, hi]
    exact (mul_le_mul_of_nonneg_right order (sub_nonneg.mpr (U₂.eval_mono mono))).trans Btrim
  rw [mul_sub] at Bordered
  obtain ⟨R, upper⟩ := (approx w (swapMask_binary P Q A B)).2
  have lower : R₁.eval (singleMask P A) + x * U₂.eval (singleMask Q B) ≤
      score w R + ε := by
    apply le_trans _ ((context_swap_le C maxOnly p q h C.output w).trans upper)
    exact add_le_add (R₁.eval_mono (single_le_swap P Q A B).1)
      (mul_le_mul_of_nonneg_left (U₂.eval_mono (single_le_swap P Q A B).2) x_nonneg)
  have Rconv : R = fun _ => R 0 := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  refine ⟨R 0, ?_⟩
  rw [← Rconv]
  change (n : ℝ) - (4 * ε + 2 * cutoff * n) ≤ score w R
  change R₁.eval wP - R₁.eval (singleMask P A) ≤ cutoff * n at Atrim
  linarith only [topP, ordered_bound, Atrim, Bordered, lower]

/-- A common gate used by a family of attaining choices has a reference
permutation minimizing the context scale. The exchanged partial matchings
restrict every other member through an almost invariant row set. -/
theorem common_cut_boundary (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (error_nonneg : 0 ≤ ε)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (S : Finset (Equiv.Perm (Fin n))) (nonempty : S.Nonempty)
    (choosePolicy : Equiv.Perm (Fin n) → MaxPolicy C) (h : Fin s)
    (hit : ∀ P ∈ S, policyEval C (choosePolicy P) (permutationMask (fun _ => P)) C.output =
      eval C (permutationMask (fun _ => P)) C.output)
    (cutoff : ℝ) (cutoff_nonneg : 0 ≤ cutoff) (t : ℕ)
    (radius : 4 * ε + 2 * cutoff * n < (t : ℝ) + 1) :
    ∃ P ∈ S, ∀ Q ∈ S,
      let A := rowsAbove (contextPiece C (choosePolicy P) h C.output) 1 cutoff P
      let B := rowsAbove (policyPiece C (choosePolicy Q) h) (contextScale C (choosePolicy Q) h C.output)
        cutoff Q
      ∃ J ⊆ B, ((Aᶜ \ J) ∪ swapBoundary P Q J).card ≤ t := by
  classical
  obtain ⟨P, memP, least⟩ := S.exists_min_image
    (fun P => contextScale C (choosePolicy P) h C.output) nonempty
  refine ⟨P, memP, fun Q memQ => ?_⟩
  let A := rowsAbove (contextPiece C (choosePolicy P) h C.output) 1 cutoff P
  let B := rowsAbove (policyPiece C (choosePolicy Q) h)
    (contextScale C (choosePolicy Q) h C.output) cutoff Q
  change ∃ J ⊆ B, ((Aᶜ \ J) ∪ swapBoundary P Q J).card ≤ t
  obtain ⟨R, near⟩ := ordered_scale_swap_score C maxOnly ε error_nonneg approx P Q
    (choosePolicy P) (choosePolicy Q) h (hit P memP) (hit Q memQ) (least Q memQ)
    cutoff cutoff_nonneg
  change (n : ℝ) - (4 * ε + 2 * cutoff * n) ≤ score (swapMask P Q A B) (fun _ => R) at near
  rw [score_swapMask] at near
  have distance : n < (swapMatchedRows P Q R A B).card + t + 1 := by
    exact_mod_cast (show (n : ℝ) < ((swapMatchedRows P Q R A B).card : ℝ) + (t : ℝ) + 1 by
      linarith only [near, radius])
  exact ⟨swapUsedQ Q R B, swap_near_perfect_union P Q R A B t (by omega)⟩

end PEqualNP.ResolutionCover.Assignment
