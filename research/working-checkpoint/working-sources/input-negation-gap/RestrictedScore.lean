import DomainWiring

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover
open PerfectCover (perfectCNF)
open Polytope (point weightedScore)
open MonotoneReal (bitValue)
open BinaryWeights (minimumProbe)
open scoped BigOperators

variable {k c m M h : ℕ} {N : Fin k → Finset (Fin c)}

theorem fill_embedTests (j : Fin k → (Fin m ↪ Fin M)) (choice : Fin k → Fin m) (e : Test N m) :
    fill (pairs N M) (fun i => j i (choice i)) (signal (embedTests N j e)) =
      fill (pairs N m) choice (signal e) := by
  apply Bool.eq_iff_iff.mpr
  change positive N M (fun i => j i (choice i)) (embedTests N j e) = true ↔
    positive N m choice e = true
  simp only [positive_true_iff, pairs_embedTests]
  constructor
  · rintro ⟨left, right⟩
    exact ⟨(j e.1.val.1).injective left, (j e.1.val.2).injective right⟩
  · rintro ⟨left, right⟩
    exact ⟨congrArg (j e.1.val.1) left, congrArg (j e.1.val.2) right⟩

theorem domain_score_zero (B : PickTestBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (x : Test N m → Bool) (yes : Feasible (pairs N m) x) :
    ∃ b : ↥B.board → Bool, Satisfies b (perfectCNF B.board) ∧
      weightedScore (domainBoardWeight B j x) (point b) = 0 := by
  classical
  obtain ⟨choice, present⟩ := yes
  obtain ⟨b, valid, picks, tests⟩ := pick_test_lifts B (fun i => j i (choice i))
  refine ⟨b, valid, ?_⟩
  rw [domain_cover_score]
  apply Finset.sum_eq_zero
  rintro (⟨i,a⟩ | test) _
  · by_cases picked : a = j i (choice i)
    · have inside : ∃ u, j i u = a := ⟨choice i,picked.symm⟩
      simp [domainTagWeight, domainTagWires, inside]
    · simp [point, picks i a, picked]
  · by_cases mapped : ∃ e, embedTests N j e = test
    · obtain ⟨e,rfl⟩ := mapped
      have selected := (tests (embedTests N j e)).trans (fill_embedTests j choice e)
      by_cases chosen : fill (pairs N m) choice (signal e) = true
      · obtain ⟨left, right⟩ := (positive_true_iff N m choice e).mp chosen
        have bit := present e left right
        simp [domainTagWeight, minimumProbe, bitValue, bit]
      · have unused : fill (pairs N m) choice (signal e) = false := Bool.eq_false_iff.mpr chosen
        simp [point, selected, unused]
    · simp [domainTagWeight, domainTagWires_unmapped_test j test mapped]

private theorem domain_cover_score_ge_one_of_mark (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool) (b : ↥B.board → Bool)
    (t : MarkKind k M (Test N M)) (selected : b (B.mark t) = true) (weight : domainTagWeight j x t = 1) :
    1 ≤ weightedScore (domainBoardWeight B j x) (point b) := by
  rw [domain_cover_score]
  have nonneg (u : MarkKind k M (Test N M)) : 0 ≤ domainTagWeight j x u * point b (B.mark u) := by
    have tagNonneg : 0 ≤ domainTagWeight j x u := by
      rcases domainTagWeight_binary j x u with value | value <;> simp [value]
    have pointNonneg : 0 ≤ point b (B.mark u) := by
      cases flag : b (B.mark u) <;> simp [point, flag]
    exact mul_nonneg tagNonneg pointNonneg
  have bound := Finset.single_le_sum (fun u _ => nonneg u) (Finset.mem_univ t)
  simpa [point, selected, weight] using bound

theorem domain_score_ge_one (B : PickTestBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (x : Test N m → Bool) (b : ↥B.board → Bool) (valid : Satisfies b (perfectCNF B.board))
    (no : ColorObstruction (pairs N m) c x) (gap : 0 < CliqueValue.colorDeficit k c) :
    1 ≤ weightedScore (domainBoardWeight B j x) (point b) := by
  classical
  obtain ⟨large, picks, tests⟩ := pick_test_reads B b valid
  by_cases allInside : ∀ i, ∃ a, j i a = large i
  · choose choice maps using allInside
    have cPos : 0 < c := by
      by_contra notPos
      have zero := Nat.eq_zero_of_not_pos notPos
      simp only [CliqueValue.colorDeficit, zero, Nat.cast_zero, div_zero, zero_sub] at gap
      linarith only [gap, Nat.cast_nonneg (α := ℝ) k]
    have lower := color_lostTests_lower (pairs N m) x choice no cPos
    have positiveCard : 0 < ((lostTests (pairs N m) x choice).card : ℝ) := gap.trans_le lower
    have existsLost : 0 < (lostTests (pairs N m) x choice).card := by exact_mod_cast positiveCard
    obtain ⟨e, hit⟩ := Finset.card_pos.mp existsLost
    obtain ⟨selected, absent⟩ := mem_lostTests.mp hit
    apply domain_cover_score_ge_one_of_mark B j x b (.inr (embedTests N j e))
    · rw [tests, ← funext maps, fill_embedTests]
      exact selected
    · simp [domainTagWeight, minimumProbe, bitValue, absent]
  · obtain ⟨i, outside⟩ := not_forall.mp allInside
    apply domain_cover_score_ge_one_of_mark B j x b (.inl (i,large i))
    · simp [picks i (large i)]
    · simp [domainTagWeight, domainTagWires, outside]

end PEqualNP.SparsePartite.Collision
