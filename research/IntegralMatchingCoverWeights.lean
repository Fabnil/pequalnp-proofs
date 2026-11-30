import MatchingOldAffine
import TrimmedAffineLift
import FixedCoverAffineFlags

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.Outside.L_meta_61145 (Switch Gadget EncTag degree occurs rowAt encodeEmb boardOf)
open PEqualNP.SparseDegree (count E)
open ConnectedGap (FixedCoverExtension)
open PerfectCover (Triple occurrenceBoard trimmedFlagAffine trim_subset)
open HighGirth (coverBoard coverDemand suffixFlagSum tagFlagAffine liftedFlagAffine liftedFlagAffine_apply_tag)
open scoped BigOperators

private noncomputable def rawFlagCoefficient (m : ℕ) (r : Fin (count ∅ (formula m)))
    (e : Edge (m+1)) : ℕ := by
  classical
  exact if Incident (Classical.choose (matchingRawFlag_local m r)) e ∧
      matchingRawFlag m r (fun j => decide (j=e)) = true then 1 else 0

private theorem rawFlagCoefficient_le_one (m : ℕ) (r : Fin (count ∅ (formula m)))
    (e : Edge (m+1)) : rawFlagCoefficient m r e ≤ 1 := by
  unfold rawFlagCoefficient
  split <;> decide

private theorem matchingOldLinear_apply_sum (m : ℕ) (x : Edge (m+1) → ℝ)
    (r : Fin (count ∅ (formula m))) :
    matchingOldLinear m x r = ∑ e, (rawFlagCoefficient m r e : ℝ) * x e := by
  classical
  rw [matchingOldLinear, LinearMap.pi_apply, starFlagLinear, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  unfold rawFlagCoefficient
  split <;> simp_all

private theorem suffixFlagSum_apply {n M : ℕ} (rows : Fin M → Fin 3 → Fin n) (K : Gadget rows)
    (z : Fin M → ℝ) :
    suffixFlagSum rows K z =
      ∑ a ∈ (Finset.univ : Finset (Fin (degree rows K.1 K.2.1))).filter
        (fun a => K.2.2.val ≤ a.val), z (rowAt rows K.1 ⟨K.2.1,a⟩) := rfl

private theorem matchingSuffix_apply_sum (m : ℕ) {n : ℕ}
    (rows : Fin (count ∅ (formula m)) → Fin 3 → Fin n) (K : Gadget rows) :
    ∃ coefficient : Edge (m+1) → ℕ,
      (∀ e, coefficient e ≤ count ∅ (formula m)) ∧
      ∀ x : Edge (m+1) → ℝ,
        suffixFlagSum rows K (matchingOldLinear m x) = ∑ e, (coefficient e : ℝ) * x e := by
  classical
  let T := (Finset.univ : Finset (Fin (degree rows K.1 K.2.1))).filter
    (fun a => K.2.2.val ≤ a.val)
  let coefficient (e : Edge (m+1)) := ∑ a ∈ T, rawFlagCoefficient m (rowAt rows K.1 ⟨K.2.1,a⟩) e
  have size : T.card ≤ count ∅ (formula m) := by
    have fiber : degree rows K.1 K.2.1 ≤ count ∅ (formula m) := by
      unfold degree occurs
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact (Finset.card_filter_le _ _).trans (by simpa using fiber)
  refine ⟨coefficient, ?_, ?_⟩
  · intro e
    calc
      coefficient e ≤ ∑ _a ∈ T, (1 : ℕ) := by
        exact Finset.sum_le_sum fun a _ => rawFlagCoefficient_le_one m _ e
      _ = T.card := by simp
      _ ≤ _ := size
  · intro x
    rw [suffixFlagSum_apply rows K]
    simp_rw [matchingOldLinear_apply_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [coefficient]
    rw [Nat.cast_sum, Finset.sum_mul]

private theorem matchingTag_integral (m : ℕ) {n h s : ℕ}
    (rows : Fin (count ∅ (formula m)) → Fin 3 → Fin n) (S : Switch h s) (tag : EncTag rows S) :
    ∃ (bias : ℤ) (coefficient : Edge (m+1) → ℤ),
      (bias = 0 ∨ bias = 1) ∧ (∀ e, (coefficient e).natAbs ≤ count ∅ (formula m)+1) ∧
      ∀ x : Edge (m+1) → ℝ,
        tagFlagAffine rows S tag (matchingOldLinear m x) = (bias : ℝ) + ∑ e, (coefficient e : ℝ) * x e := by
  classical
  rcases tag with ⟨K,t⟩ | r
  · obtain ⟨coefficient, bound, applySum⟩ := matchingSuffix_apply_sum m rows K
    by_cases active : t.val ∈ S.active
    · refine ⟨0, fun e => (coefficient e : ℤ), Or.inl rfl, ?_, ?_⟩
      · intro e
        simpa only [Int.natAbs_natCast] using (bound e).trans (Nat.le_succ _)
      · intro x
        simpa only [tagFlagAffine, active, ite_true, LinearMap.coe_toAffineMap,
          Int.cast_zero, zero_add, Int.cast_natCast] using applySum x
    · refine ⟨1, fun e => -(coefficient e : ℤ), Or.inr rfl, ?_, ?_⟩
      · intro e
        simpa only [Int.natAbs_neg, Int.natAbs_natCast] using (bound e).trans (Nat.le_succ _)
      · intro x
        simp only [tagFlagAffine, active, ite_false, FunLike.coe_sub, Pi.sub_apply,
          AffineMap.const_apply, LinearMap.coe_toAffineMap]
        rw [applySum, sub_eq_add_neg]
        simp only [Int.cast_one, Int.cast_neg, Int.cast_natCast, neg_mul, Finset.sum_neg_distrib]
  · refine ⟨0, fun e => (rawFlagCoefficient m r e : ℤ), Or.inl rfl, ?_, ?_⟩
    · intro e
      simpa only [Int.natAbs_natCast] using
        (rawFlagCoefficient_le_one m r e).trans (Nat.le_add_left 1 (count ∅ (formula m)))
    · intro x
      simpa only [tagFlagAffine, AffineMap.proj_apply, Int.cast_zero, zero_add, Int.cast_natCast]
        using matchingOldLinear_apply_sum m x r

/-- The exact affine lift to the trimmed occurrence board has integral coefficients.
Each coordinate is a raw flag, a sum of raw flags, or the complement of that sum. -/
theorem matching_trimmed_affine_integral (m : ℕ) {h s : ℕ} (hs : 0 < s) (S : Switch h s) :
    ∃ (bias : ↥(occurrenceBoard hs S (formula m)) → ℤ)
      (coefficient : ↥(occurrenceBoard hs S (formula m)) → Edge (m+1) → ℤ),
      (∀ t, bias t = 0 ∨ bias t = 1) ∧
      (∀ t e, (coefficient t e).natAbs ≤ count ∅ (formula m)+1) ∧
      ∀ (x : Edge (m+1) → ℝ) t,
        trimmedFlagAffine hs S (formula m) (matchingOldLinear m x) t =
          (bias t : ℝ) + ∑ e, (coefficient t e : ℝ) * x e := by
  classical
  let F := formula m
  let D := occurrenceBoard hs S F
  let emb := encodeEmb (E := E ∅ F) hs S
  have sub : D ⊆ boardOf emb := trim_subset (coverBoard hs S F) (coverDemand s F)
  have atRow (t : ↥D) : ∃ (bias : ℤ) (coefficient : Edge (m+1) → ℤ),
      (bias = 0 ∨ bias = 1) ∧ (∀ e, (coefficient e).natAbs ≤ count ∅ F+1) ∧
      ∀ x : Edge (m+1) → ℝ, trimmedFlagAffine hs S F (matchingOldLinear m x) t =
        (bias : ℝ) + ∑ e, (coefficient e : ℝ) * x e := by
    have member : t.val ∈ Finset.univ.map emb := sub t.property
    obtain ⟨tag,_,equals⟩ := Finset.mem_map.mp member
    obtain ⟨bias,coefficient,biasFit,bound,eval⟩ := matchingTag_integral m (E ∅ F) S tag
    have kept : emb tag ∈ D := equals.symm ▸ t.property
    have same : (⟨emb tag,kept⟩ : ↥D) = t := Subtype.ext equals
    refine ⟨bias,coefficient,biasFit,bound,fun x => ?_⟩
    calc
      _ = liftedFlagAffine hs S sub (matchingOldLinear m x) ⟨emb tag,kept⟩ :=
        congrArg (fun u : ↥D => trimmedFlagAffine hs S F (matchingOldLinear m x) u) same.symm
      _ = tagFlagAffine (E ∅ F) S tag (matchingOldLinear m x) :=
        liftedFlagAffine_apply_tag (E := E ∅ F) (B := D) hs S sub (matchingOldLinear m x) tag kept
      _ = _ := eval x
  choose bias coefficient fit using atRow
  exact ⟨bias, coefficient, fun t => (fit t).1, fun t => (fit t).2.1, fun x t => (fit t).2.2 x⟩

/-- Appending a fixed cover preserves the integral coefficient bound. -/
theorem matching_extended_affine_integral (m : ℕ) {h s : ℕ} (hs : 0 < s) (S : Switch h s)
    {B : Finset Triple} (extension : FixedCoverExtension (occurrenceBoard hs S (formula m)) B) :
    ∃ (bias : ↥B → ℤ) (coefficient : ↥B → Edge (m+1) → ℤ),
      (∀ t, bias t = 0 ∨ bias t = 1) ∧
      (∀ t e, (coefficient t e).natAbs ≤ count ∅ (formula m)+1) ∧
      ∀ (x : Edge (m+1) → ℝ) t,
        (extension.flagAffine.comp ((trimmedFlagAffine hs S (formula m)).comp
          (matchingOldLinear m).toAffineMap)) x t = (bias t : ℝ) + ∑ e, (coefficient t e : ℝ) * x e := by
  classical
  obtain ⟨bias,coefficient,biasFit,bound,eval⟩ := matching_trimmed_affine_integral m hs S
  let newBias (t : ↥B) : ℤ :=
    if old : t.val ∈ occurrenceBoard hs S (formula m) then bias ⟨t.val,old⟩
    else if extension.fixed t then 1 else 0
  let newCoefficient (t : ↥B) (e : Edge (m+1)) : ℤ :=
    if old : t.val ∈ occurrenceBoard hs S (formula m) then coefficient ⟨t.val,old⟩ e else 0
  refine ⟨newBias,newCoefficient,?_,?_,?_⟩
  · intro t
    by_cases old : t.val ∈ occurrenceBoard hs S (formula m)
    · simpa only [newBias, dite_eq_left old] using biasFit ⟨t.val,old⟩
    · cases fixed : extension.fixed t <;> simp [newBias, old, fixed]
  · intro t e
    by_cases old : t.val ∈ occurrenceBoard hs S (formula m)
    · simpa only [newCoefficient, dite_eq_left old] using bound ⟨t.val,old⟩ e
    · simp [newCoefficient, old]
  · intro x t
    change extension.flagAffine (trimmedFlagAffine hs S (formula m) (matchingOldLinear m x)) t = _
    rw [FixedCoverExtension.flagAffine, AffineMap.pi_apply]
    by_cases old : t.val ∈ occurrenceBoard hs S (formula m)
    · simp only [newBias, newCoefficient, dite_eq_left old, AffineMap.proj_apply]
      exact eval x ⟨t.val,old⟩
    · cases fixed : extension.fixed t <;> simp [newBias, newCoefficient, old, Polytope.point, fixed]

end PEqualNP.ResolutionCover.MatchingStarCNF
