import BudgetedComplementMatchingLowerBound

namespace PEqualNP.SparsePartite.Collision

open scoped BigOperators
open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover
open PerfectCover (matchingCopies copyRows perfectCNF satisfies_matchingCopies_iff)
open Polytope (point weightedScore)
open MonotoneReal (binary bitValue)
open BinaryWeights (RelativeApproximates markedZeroProjection markedZeroProjection_binary)

variable {k c m h : ℕ} {N : Fin k → Finset (Fin c)}

private noncomputable def copyBlockWeight (B : PartiteMarkedBoard (pairs N m) h)
    (x : Test N m → Bool) (t : ↥B.board) : ℝ :=
  (markedZeroProjection B.mark t).elim id (binary x)

private theorem bit_nonneg {z : ℝ} (bit : z = 0 ∨ z = 1) : 0 ≤ z := by
  rcases bit with rfl | rfl <;> norm_num

private theorem copyBlockWeight_binary (B : PartiteMarkedBoard (pairs N m) h)
    (x : Test N m → Bool) (t : ↥B.board) :
    copyBlockWeight B x t = 0 ∨ copyBlockWeight B x t = 1 :=
  markedZeroProjection_binary B.mark (binary x)
    (fun e => by cases bit : x e <;> simp [binary, bitValue, bit]) t

private theorem copyBlockWeight_bounds (B : PartiteMarkedBoard (pairs N m) h)
    (x : Test N m → Bool) (t : ↥B.board) :
    0 ≤ copyBlockWeight B x t ∧ copyBlockWeight B x t ≤ copyBlockWeight B (fun _ => true) t := by
  refine ⟨bit_nonneg (copyBlockWeight_binary B x t), ?_⟩
  unfold copyBlockWeight
  cases markedZeroProjection B.mark t with
  | inl z => exact le_rfl
  | inr e => cases bit : x e <;> simp [binary, bitValue, bit]

/-- Turn on all marked weights in the first `j` copies. -/
noncomputable def copyPrefixWeight (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin (r+1)) (t : ↥(matchingCopies r B.board)) : ℝ :=
  let row := (copyRows r B.board).symm t
  if row.1.val < j.val then copyBlockWeight B (fun _ => true) row.2 else 0

/-- Fill earlier copies, project copies in `[lo, hi)` to the same tests, and zero later copies. -/
noncomputable def copyActiveWires (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (t : ↥(matchingCopies r B.board)) : ℝ ⊕ Test N m :=
  let row := (copyRows r B.board).symm t
  if row.1.val < lo.val then .inl (copyBlockWeight B (fun _ => true) row.2)
  else if row.1.val < hi.val then markedZeroProjection B.mark row.2 else .inl 0

noncomputable def copyActiveWeight (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (x : Test N m → Bool) (t : ↥(matchingCopies r B.board)) : ℝ :=
  (copyActiveWires B r lo hi t).elim id (binary x)

private theorem copyPrefixWeight_at (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin (r+1)) (i : Fin r) (t : ↥B.board) :
    copyPrefixWeight B r j (copyRows r B.board (i,t)) =
      if i.val < j.val then copyBlockWeight B (fun _ => true) t else 0 := by
  simp only [copyPrefixWeight, Equiv.symm_apply_apply]

private theorem copyActiveWeight_at (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (x : Test N m → Bool) (i : Fin r) (t : ↥B.board) :
    copyActiveWeight B r lo hi x (copyRows r B.board (i,t)) =
      if i.val < lo.val then copyBlockWeight B (fun _ => true) t
      else if i.val < hi.val then copyBlockWeight B x t else 0 := by
  simp only [copyActiveWeight, copyActiveWires, Equiv.symm_apply_apply]
  split_ifs <;> rfl

theorem copyPrefixWeight_mono (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) :
    Monotone (copyPrefixWeight B r) := by
  intro i j ij t
  obtain ⟨⟨l,u⟩,rfl⟩ := (copyRows r B.board).surjective t
  simp only [copyPrefixWeight_at]
  by_cases earlier : l.val < i.val
  · have beforeEnd : l.val < j.val := lt_of_lt_of_le earlier ij
    simp [earlier, beforeEnd]
  · rw [ite_eq_right earlier]
    split
    · exact bit_nonneg (copyBlockWeight_binary B (fun _ => true) u)
    · exact le_rfl

theorem copyPrefixWeight_binary (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin (r+1)) (t : ↥(matchingCopies r B.board)) :
    copyPrefixWeight B r j t = 0 ∨ copyPrefixWeight B r j t = 1 := by
  obtain ⟨⟨i,u⟩,rfl⟩ := (copyRows r B.board).surjective t
  rw [copyPrefixWeight_at]
  split
  · exact copyBlockWeight_binary B _ u
  · exact Or.inl rfl

theorem copyActiveWeight_binary (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (x : Test N m → Bool) (t : ↥(matchingCopies r B.board)) :
    copyActiveWeight B r lo hi x t = 0 ∨ copyActiveWeight B r lo hi x t = 1 := by
  obtain ⟨⟨i,u⟩,rfl⟩ := (copyRows r B.board).surjective t
  rw [copyActiveWeight_at]
  split
  · exact copyBlockWeight_binary B _ u
  · split
    · exact copyBlockWeight_binary B x u
    · exact Or.inl rfl

theorem copyActiveWeight_between (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (ordered : lo ≤ hi) (x : Test N m → Bool) :
    copyPrefixWeight B r lo ≤ copyActiveWeight B r lo hi x ∧
      copyActiveWeight B r lo hi x ≤ copyPrefixWeight B r hi := by
  have atRow (t : ↥(matchingCopies r B.board)) :
      copyPrefixWeight B r lo t ≤ copyActiveWeight B r lo hi x t ∧
        copyActiveWeight B r lo hi x t ≤ copyPrefixWeight B r hi t := by
    obtain ⟨⟨i,u⟩,rfl⟩ := (copyRows r B.board).surjective t
    simp only [copyPrefixWeight_at, copyActiveWeight_at]
    by_cases earlier : i.val < lo.val
    · have beforeEnd : i.val < hi.val := lt_of_lt_of_le earlier ordered
      simp [earlier, beforeEnd]
    · by_cases beforeEnd : i.val < hi.val
      · simpa only [ite_eq_right earlier, ite_eq_left beforeEnd] using copyBlockWeight_bounds B x u
      · simp [earlier, beforeEnd]
  exact ⟨fun t => (atRow t).1, fun t => (atRow t).2⟩

private def copiesBefore (r : ℕ) (j : Fin (r+1)) : Finset (Fin r) :=
  Finset.univ.filter fun i => i.val < j.val

private def activeCopies (r : ℕ) (lo hi : Fin (r+1)) : Finset (Fin r) :=
  Finset.univ.filter fun i => lo.val ≤ i.val ∧ i.val < hi.val

private theorem card_copiesBefore (r : ℕ) (j : Fin (r+1)) : (copiesBefore r j).card = j.val := by
  let embed : Fin j.val ↪ Fin r := Fin.castLEEmb (Nat.le_of_lt_succ j.isLt)
  have rows : copiesBefore r j = Finset.univ.map embed := by
    ext i
    simp only [copiesBefore, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro before
      exact ⟨⟨i.val, before⟩, Fin.ext rfl⟩
    · rintro ⟨l,rfl⟩
      exact l.isLt
  rw [rows, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem card_activeCopies (r : ℕ) (lo hi : Fin (r+1)) (ordered : lo ≤ hi) :
    (activeCopies r lo hi).card = hi.val - lo.val := by
  have rows : activeCopies r lo hi = copiesBefore r hi \ copiesBefore r lo := by
    ext i
    simp only [activeCopies, copiesBefore, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, Nat.not_lt.mpr h.1⟩, fun h => ⟨Nat.le_of_not_gt h.2, h.1⟩⟩
  have subset : copiesBefore r lo ⊆ copiesBefore r hi := by
    intro i before
    simp only [copiesBefore, Finset.mem_filter, Finset.mem_univ, true_and] at before ⊢
    exact lt_of_lt_of_le before ordered
  simp only [rows, Finset.card_sdiff_of_subset subset, card_copiesBefore]

private theorem copyActiveScore (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (ordered : lo ≤ hi) (x : Test N m → Bool)
    (b : ↥(matchingCopies r B.board) → Bool) (choice : Fin r → Fin k → Fin m)
    (reads : ∀ i e, b (copyRows r B.board (i,B.mark e)) = fill (pairs N m) (choice i) (signal e)) :
    weightedScore (copyActiveWeight B r lo hi x) (point b) =
      (hi.val : ℝ)*(collisionPairCount N : ℝ) -
        ∑ i ∈ activeCopies r lo hi, ((lostTests (pairs N m) x (choice i)).card : ℝ) := by
  let I := (collisionPairCount N : ℝ)
  let loss (i : Fin r) := ((lostTests (pairs N m) x (choice i)).card : ℝ)
  have full (i : Fin r) : weightedScore (copyBlockWeight B (fun _ => true))
      (point (fun t => b (copyRows r B.board (i,t)))) = I := by
    unfold copyBlockWeight
    simpa [lostTests, I] using
      zero_projected_partite_score N m B (fun _ => true) _ (choice i) (reads i)
  have beforeTotal : (∑ i : Fin r, if i.val < hi.val then I else 0) = (hi.val : ℝ)*I := by
    rw [← Finset.sum_filter]
    change (∑ _ ∈ copiesBefore r hi, I) = _
    rw [Finset.sum_const, card_copiesBefore, nsmul_eq_mul]
  calc
    weightedScore (copyActiveWeight B r lo hi x) (point b) =
        ∑ i : Fin r, ((if i.val < hi.val then I else 0) -
          (if lo.val ≤ i.val ∧ i.val < hi.val then loss i else 0)) := by
      unfold weightedScore
      rw [← Equiv.sum_comp (copyRows r B.board), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [copyActiveWeight_at]
      by_cases earlier : i.val < lo.val
      · have beforeEnd : i.val < hi.val := lt_of_lt_of_le earlier ordered
        simp only [ite_eq_left earlier, ite_eq_left beforeEnd, Nat.not_le_of_gt earlier, false_and, ite_false,
          sub_zero]
        exact full i
      · by_cases beforeEnd : i.val < hi.val
        · have afterStart : lo.val ≤ i.val := Nat.le_of_not_gt earlier
          simp only [ite_eq_right earlier, ite_eq_left beforeEnd, ite_eq_left (And.intro afterStart beforeEnd)]
          exact zero_projected_partite_score N m B x _ (choice i) (reads i)
        · simp [earlier, beforeEnd]
    _ = (hi.val : ℝ)*I - ∑ i ∈ activeCopies r lo hi, loss i := by
      rw [Finset.sum_sub_distrib, beforeTotal]
      simp only [activeCopies, Finset.sum_filter]

/-- A feasible input reaches the full score through `hi`. A coloring incurs the deficit in each active copy. -/
theorem copy_relative_color_caps (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (ordered : lo ≤ hi)
    (F : (↥(matchingCopies r B.board) → ℝ) → ℝ) (eta : ℝ)
    (etaNonneg : 0 ≤ eta) (cPos : 0 < c)
    (approx : RelativeApproximates (matchingCopies r B.board) F eta) (x : Test N m → Bool) :
    let value := F (copyActiveWeight B r lo hi x)
    let I := (hi.val : ℝ)*(collisionPairCount N : ℝ)
    let D := ((hi.val - lo.val : ℕ) : ℝ)*CliqueValue.colorDeficit k c
    (Feasible (pairs N m) x → (1-eta)*I ≤ value) ∧
      (ColorObstruction (pairs N m) c x → value ≤ (1+eta)*(I-D)) := by
  obtain ⟨lower, upper⟩ := approx _ (copyActiveWeight_binary B r lo hi x)
  constructor
  · intro yes
    obtain ⟨choice, zero⟩ := feasible_lostTests_zero (pairs N m) x yes
    obtain ⟨b, valid, reads⟩ := B.lifts choice
    let flags : ↥(matchingCopies r B.board) → Bool := fun t => b ((copyRows r B.board).symm t).2
    have glued : Satisfies flags (perfectCNF (matchingCopies r B.board)) :=
      (satisfies_matchingCopies_iff r B.board flags).mpr fun _ => by
        simpa only [flags, Equiv.symm_apply_apply] using valid
    have score := copyActiveScore B r lo hi ordered x flags (fun _ => choice) (fun _ e => by
      simpa only [flags, Equiv.symm_apply_apply] using reads e)
    have bound := lower flags glued
    simpa only [score, zero, Nat.cast_zero, Finset.sum_const_zero, sub_zero] using bound
  · intro no
    obtain ⟨b, valid, bound⟩ := upper
    have choices (i : Fin r) : ∃ choose : Fin k → Fin m,
        ∀ e, b (copyRows r B.board (i,B.mark e)) = fill (pairs N m) choose (signal e) :=
      B.reads _ ((satisfies_matchingCopies_iff r B.board b).mp valid i)
    choose choice reads using choices
    have lossBound : ((hi.val - lo.val : ℕ) : ℝ)*CliqueValue.colorDeficit k c ≤
        ∑ i ∈ activeCopies r lo hi, ((lostTests (pairs N m) x (choice i)).card : ℝ) := by
      calc
        _ = ∑ _ ∈ activeCopies r lo hi, CliqueValue.colorDeficit k c := by
          rw [Finset.sum_const, card_activeCopies r lo hi ordered, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => color_lostTests_lower (pairs N m) x (choice i) no cPos
    rw [copyActiveScore B r lo hi ordered x b choice reads] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left lossBound _)
      (by linarith only [etaNonneg]))

end PEqualNP.SparsePartite.Collision

