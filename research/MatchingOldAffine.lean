import MatchingStarCNF
import SparseCanonicalFlagLocality
import PerfectCoverPolytopes

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.SparseDegree (canonicalFlag canonicalFlag_locality count)
open Polytope (point)
open scoped BigOperators

/-- Evaluate a local flag for each possible selected edge of its star. -/
noncomputable def starFlagLinear {n : ℕ} (v : Fin n) (f : (Edge n → Bool) → Bool) :
    (Edge n → ℝ) →ₗ[ℝ] ℝ := by
  classical
  exact ∑ e : Edge n,
    if Incident v e ∧ f (fun j => decide (j = e)) = true then LinearMap.proj e else 0

theorem starFlagLinear_at_matching {n : ℕ} (v : Fin n) (f : (Edge n → Bool) → Bool)
    (locality : ∀ x y : Edge n → Bool, (∀ j, Incident v j → x j = y j) → f x = f y)
    (x : Edge n → Bool) (perfect : PerfectFlag x) :
    starFlagLinear v f (point x) = (if f x then 1 else 0) := by
  classical
  obtain ⟨e,⟨incident,selected⟩,only⟩ := perfect v
  let single : Edge n → Bool := fun j => decide (j = e)
  have agree (j : Edge n) (near : Incident v j) : x j = single j := by
    apply Bool.eq_iff_iff.mpr
    simp only [single, decide_eq_true_eq]
    exact ⟨fun yes => only j ⟨near,yes⟩, fun same => same ▸ selected⟩
  have flag := locality x single agree
  rw [starFlagLinear, LinearMap.sum_apply, Finset.sum_eq_single e]
  · by_cases value : f single = true
    · have good : Incident v e ∧ f (fun j => decide (j = e)) = true := ⟨incident,value⟩
      rw [ite_eq_left good]
      simp [point, selected, flag, value]
    · have bad : ¬ (Incident v e ∧ f (fun j => decide (j = e)) = true) := fun good => value good.2
      rw [ite_eq_right bad]
      simp [flag, value]
  · intro j _ different
    by_cases good : Incident v j ∧ f (fun k => decide (k = j)) = true
    · have zero : x j = false := (agree j good.1).trans (decide_eq_false different)
      rw [ite_eq_left good]
      simp [point,zero]
    · simp [good]
  · simp

noncomputable def matchingRawFlag (m : ℕ) (r : Fin (count ∅ (formula m)))
    (x : Edge (m+1) → Bool) : Bool :=
  canonicalFlag (formula m) (fun _ => false) r (fillEncoded m x)

theorem matchingRawFlag_local (m : ℕ) (r : Fin (count ∅ (formula m))) :
    ∃ v : Fin (m+1), ∀ x y : Edge (m+1) → Bool,
      (∀ j, Incident v j → x j = y j) → matchingRawFlag m r x = matchingRawFlag m r y := by
  rcases canonicalFlag_locality (formula m) (fun _ => false) r with ⟨i,depends⟩ | ⟨c,depends⟩
  · have atCenter : ∃ v, Local v ((encode m).symm i) := by
      cases (encode m).symm i with
      | inl e => exact ⟨e.val.1, Or.inl rfl⟩
      | inr p => exact ⟨p.1, rfl⟩
    obtain ⟨v,center⟩ := atCenter
    exact ⟨v,fun _ _ equal => depends _ _ (fill_local v equal center)⟩
  · obtain ⟨v,center⟩ := clause_local m c
    exact ⟨v,fun _ _ equal => depends _ _ (fun j => fill_local v equal (center j))⟩

noncomputable def matchingOldLinear (m : ℕ) :
    (Edge (m+1) → ℝ) →ₗ[ℝ] (Fin (count ∅ (formula m)) → ℝ) :=
  LinearMap.pi fun r => starFlagLinear (Classical.choose (matchingRawFlag_local m r)) (matchingRawFlag m r)

theorem matchingOldLinear_at_matching (m : ℕ) (x : Edge (m+1) → Bool) (perfect : PerfectFlag x) :
    matchingOldLinear m (point x) = point (fun r => matchingRawFlag m r x) := by
  funext r
  rw [matchingOldLinear, LinearMap.pi_apply]
  exact starFlagLinear_at_matching _ _ (Classical.choose_spec (matchingRawFlag_local m r)) x perfect

end PEqualNP.ResolutionCover.MatchingStarCNF
