import BalancedBinaryCost
import FixedCoverExtension

namespace PEqualNP.ResolutionCover.ConnectedGap.FixedCoverExtension

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF boardEmbedding)
open Polytope (point weightedScore)
open RationalSimulation (BalancedBinaryCost)
open scoped BigOperators

variable {B D : Finset Triple}

/-- The first `k` rows of a fixed enumeration of a spare set. The enumeration
depends on the board alone. Its prefix is selected by the input count. -/
noncomputable def sparePrefix (S : Finset Triple) (k : ℕ) : Finset Triple := by
  classical
  exact (S.toList.take k).toFinset

theorem sparePrefix_subset (S : Finset Triple) (k : ℕ) : sparePrefix S k ⊆ S := by
  classical
  intro t ht
  exact Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp ht))

theorem sparePrefix_card (S : Finset Triple) (k : ℕ) (room : k ≤ S.card) :
    (sparePrefix S k).card = k := by
  classical
  unfold sparePrefix
  have nodup : (S.toList.take k).Nodup := S.nodup_toList.take
  rw [List.toFinset_card_of_nodup nodup, List.length_take,
    Finset.length_toList, min_eq_left room]

/-- The number of original rows with cost one. -/
def trueCount {α : Type*} [Fintype α] (x : α → Bool) : ℕ :=
  (Finset.univ.filter fun t => x t = true).card

theorem trueCount_le {α : Type*} [Fintype α] (x : α → Bool) :
    trueCount x ≤ Fintype.card α := by
  simpa [trueCount] using
    (Finset.card_filter_le Finset.univ (fun t => x t = true))

private theorem sum_point {α : Type} [Fintype α] (x : α → Bool) :
    (∑ t, point x t) = (trueCount x : ℝ) := by
  classical
  change (∑ t : α, if x t = true then (1 : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  simp [trueCount]

private noncomputable def mergeRows {α : Type*} (B : Finset Triple)
    (old : ↥B → α) (added : Triple → α) (t : Triple) : α := by
  classical
  exact if member : t ∈ B then old ⟨t, member⟩ else added t

private theorem sum_mergeRows {α : Type*} [AddCommMonoid α] (included : B ⊆ D)
    (old : ↥B → α) (added : Triple → α) :
    (∑ t : ↥D, mergeRows B old added t.val) =
      (∑ t : ↥B, old t) + ∑ t ∈ D \ B, added t := by
  classical
  have original : (∑ t ∈ B, mergeRows B old added t) = ∑ t : ↥B, old t := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl (fun t _ => by simp [mergeRows, t.property])
  have padding : (∑ t ∈ D \ B, mergeRows B old added t) = ∑ t ∈ D \ B, added t := by
    exact Finset.sum_congr rfl (fun t member => by
      simp [mergeRows, (Finset.mem_sdiff.mp member).2])
  calc
    _ = ∑ t ∈ D, mergeRows B old added t := Finset.sum_coe_sort _ _
    _ = (∑ t ∈ D \ B, mergeRows B old added t) + ∑ t ∈ B, mergeRows B old added t :=
      (Finset.sum_sdiff included).symm
    _ = _ := by rw [original, padding, add_comm]

/-- Preserve original costs, fill the deficit to half using spare rows, and
give every other added row cost zero. -/
noncomputable def balancedCostProbeOfSubset (_included : B ⊆ D) (S : Finset Triple)
    (x : ↥B → Bool) (t : ↥D) : ℝ := by
  classical
  exact mergeRows B (point x)
    (fun u => if u ∈ sparePrefix S (D.card / 2 - trueCount x) then 1 else 0) t.val

noncomputable def balancedCostProbe (E : FixedCoverExtension B D) (S : Finset Triple)
    (x : ↥B → Bool) : ↥D → ℝ := balancedCostProbeOfSubset E.included S x

theorem balancedCostProbe_old (E : FixedCoverExtension B D) (S : Finset Triple)
    (x : ↥B → Bool) (t : ↥B) :
    E.balancedCostProbe S x (boardEmbedding E.included t) = point x t := by
  classical
  unfold balancedCostProbe balancedCostProbeOfSubset mergeRows
  rw [show (boardEmbedding E.included t).val = t.val from rfl, dite_eq_left t.property]

/-- A count-sensitive form of the condition for a balanced probe. -/
theorem balancedCostProbeOfSubset_balanced_of_count (included : B ⊆ D)
    (S : Finset Triple) (outside : S ⊆ D \ B) (x : ↥B → Bool)
    (room : trueCount x ≤ D.card / 2) (spare : D.card / 2 - trueCount x ≤ S.card) :
    BalancedBinaryCost D (balancedCostProbeOfSubset included S x) := by
  classical
  let H := sparePrefix S (D.card / 2 - trueCount x)
  let added (t : Triple) : ℝ := if t ∈ H then 1 else 0
  refine ⟨fun t => ?_, ?_⟩
  · change mergeRows B (point x) added t.val = 0 ∨
      mergeRows B (point x) added t.val = 1
    by_cases old : t.val ∈ B
    · cases bit : x ⟨t.val, old⟩ <;> simp [mergeRows, old, point, bit]
    · by_cases pad : t.val ∈ H <;> simp [mergeRows, old, added, pad]
  · have sub : H ⊆ D \ B := (sparePrefix_subset S _).trans outside
    have filter_eq : (D \ B).filter (fun t => t ∈ H) = H := by
      ext t
      exact Finset.mem_filter.trans ⟨And.right, fun ht => ⟨sub ht, ht⟩⟩
    have padding : (∑ t ∈ D \ B, added t) = (H.card : ℝ) := by
      dsimp [added]
      rw [← Finset.sum_filter, filter_eq]
      simp
    change (∑ t : ↥D, mergeRows B (point x) added t.val) = _
    rw [sum_mergeRows included, sum_point, padding, ← Nat.cast_add]
    exact_mod_cast (show trueCount x + H.card = D.card / 2 from by
      rw [sparePrefix_card _ _ spare]
      omega)

theorem balancedCostProbeOfSubset_balanced (included : B ⊆ D) (S : Finset Triple)
    (outside : S ⊆ D \ B) (room : B.card ≤ D.card / 2) (spare : D.card / 2 ≤ S.card)
    (x : ↥B → Bool) : BalancedBinaryCost D (balancedCostProbeOfSubset included S x) :=
  balancedCostProbeOfSubset_balanced_of_count included S outside x
    ((trueCount_le x).trans (by simpa using room)) ((Nat.sub_le _ _).trans spare)

theorem balancedCostProbe_balanced_of_count (E : FixedCoverExtension B D)
    (S : Finset Triple) (outside : S ⊆ D \ B) (x : ↥B → Bool)
    (room : trueCount x ≤ D.card / 2) (spare : D.card / 2 - trueCount x ≤ S.card) :
    BalancedBinaryCost D (E.balancedCostProbe S x) :=
  balancedCostProbeOfSubset_balanced_of_count E.included S outside x room spare

theorem balancedCostProbe_balanced (E : FixedCoverExtension B D) (S : Finset Triple)
    (outside : S ⊆ D \ B) (room : B.card ≤ D.card / 2) (spare : D.card / 2 ≤ S.card)
    (x : ↥B → Bool) : BalancedBinaryCost D (E.balancedCostProbe S x) :=
  balancedCostProbeOfSubset_balanced E.included S outside room spare x

private noncomputable def padTerm (H : Finset Triple) (flags : ↥D → Bool) (t : Triple) : ℝ := by
  classical
  exact if ht : t ∈ D then if t ∈ H then point flags ⟨t, ht⟩ else 0 else 0

private theorem sum_cost (included : B ⊆ D) (S : Finset Triple) (x : ↥B → Bool)
    (flags : ↥D → Bool) :
    weightedScore (balancedCostProbeOfSubset included S x) (point flags) =
      weightedScore (point x) (point (flags ∘ boardEmbedding included)) +
        ∑ t ∈ D \ B, padTerm (sparePrefix S (D.card / 2 - trueCount x)) flags t := by
  classical
  let H := sparePrefix S (D.card / 2 - trueCount x)
  let oldTerm (t : ↥B) : ℝ := point x t * point (flags ∘ boardEmbedding included) t
  have contribution (t : ↥D) :
      balancedCostProbeOfSubset included S x t * point flags t =
        mergeRows B oldTerm (padTerm H flags) t.val := by
    by_cases old : t.val ∈ B
    · have same : boardEmbedding included (⟨t.val, old⟩ : ↥B) = t := Subtype.ext rfl
      simp only [balancedCostProbeOfSubset, mergeRows, dite_eq_left old, oldTerm, point,
        Function.comp_apply, same]
    · change mergeRows B (point x) (fun u => if u ∈ H then 1 else 0) t.val *
        point flags t = mergeRows B oldTerm (padTerm H flags) t.val
      by_cases heavy : t.val ∈ H <;> simp [mergeRows, old, padTerm, t.property, heavy]
  unfold weightedScore
  calc
    _ = ∑ t : ↥D, mergeRows B oldTerm (padTerm H flags) t.val :=
      Finset.sum_congr rfl (fun t _ => contribution t)
    _ = _ := sum_mergeRows included oldTerm (padTerm H flags)

theorem balancedCostProbeOfSubset_score_lower (included : B ⊆ D) (S : Finset Triple)
    (x : ↥B → Bool) (flags : ↥D → Bool) :
    weightedScore (point x) (point (flags ∘ boardEmbedding included)) ≤
      weightedScore (balancedCostProbeOfSubset included S x) (point flags) := by
  classical
  rw [sum_cost included S x flags]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro t mem
  have ht := (Finset.mem_sdiff.mp mem).1
  simp only [padTerm, dite_eq_left ht]
  split
  · simp only [point]
    split <;> norm_num
  · norm_num

theorem balancedCostProbeOfSubset_score_eq (included : B ⊆ D) (S : Finset Triple)
    (x : ↥B → Bool) (flags : ↥D → Bool)
    (zeroFill : ∀ t : ↥D, t.val ∉ B →
      t.val ∈ sparePrefix S (D.card / 2 - trueCount x) → flags t = false) :
    weightedScore (balancedCostProbeOfSubset included S x) (point flags) =
      weightedScore (point x) (point (flags ∘ boardEmbedding included)) := by
  classical
  rw [sum_cost included S x flags]
  suffices (∑ t ∈ D \ B, padTerm (sparePrefix S (D.card / 2 - trueCount x)) flags t) = 0 by
    rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro t mem
  obtain ⟨ht, outside⟩ := Finset.mem_sdiff.mp mem
  by_cases heavy : t ∈ sparePrefix S (D.card / 2 - trueCount x)
  · simp [padTerm, ht, heavy, point, zeroFill ⟨t, ht⟩ outside heavy]
  · simp [padTerm, ht, heavy]

/-- Padding preserves the minimum whenever all covers restrict and every old
cover has an extension of zero added cost. Other added choices may exist. -/
theorem balancedCostProbeOfSubset_minimum_iff (included : B ⊆ D) (S : Finset Triple)
    (x : ↥B → Bool) (value : ℝ)
    (restrictCover : ∀ flags, Satisfies flags (perfectCNF D) →
      Satisfies (flags ∘ boardEmbedding included) (perfectCNF B))
    (extendCover : ∀ flags, Satisfies flags (perfectCNF B) →
      ∃ lifted, Satisfies lifted (perfectCNF D) ∧ lifted ∘ boardEmbedding included = flags ∧
        ∀ t : ↥D, t.val ∉ B → t.val ∈ sparePrefix S (D.card / 2 - trueCount x) →
          lifted t = false) :
    ((∀ flags, Satisfies flags (perfectCNF D) →
      value ≤ weightedScore (balancedCostProbeOfSubset included S x) (point flags)) ∧
      ∃ flags, Satisfies flags (perfectCNF D) ∧
        value = weightedScore (balancedCostProbeOfSubset included S x) (point flags)) ↔
    ((∀ flags, Satisfies flags (perfectCNF B) → value ≤ weightedScore (point x) (point flags)) ∧
      ∃ flags, Satisfies flags (perfectCNF B) ∧ value = weightedScore (point x) (point flags)) := by
  have liftScore (flags) (fit : Satisfies flags (perfectCNF B)) :
      ∃ lifted, Satisfies lifted (perfectCNF D) ∧
        weightedScore (balancedCostProbeOfSubset included S x) (point lifted) =
          weightedScore (point x) (point flags) := by
    obtain ⟨lifted, legal, agreement, zeroFill⟩ := extendCover flags fit
    refine ⟨lifted, legal, ?_⟩
    rw [balancedCostProbeOfSubset_score_eq included S x lifted zeroFill, agreement]
  constructor
  · rintro ⟨lower, flags, fit, exactValue⟩
    have oldLower (a) (valid : Satisfies a (perfectCNF B)) :
        value ≤ weightedScore (point x) (point a) := by
      obtain ⟨lifted, legal, score⟩ := liftScore a valid
      exact (lower lifted legal).trans_eq score
    refine ⟨oldLower, flags ∘ boardEmbedding included, restrictCover flags fit, ?_⟩
    exact le_antisymm (oldLower _ (restrictCover flags fit))
      ((balancedCostProbeOfSubset_score_lower included S x flags).trans_eq exactValue.symm)
  · rintro ⟨lower, flags, fit, exactValue⟩
    obtain ⟨lifted, legal, score⟩ := liftScore flags fit
    exact ⟨fun b valid => (lower _ (restrictCover b valid)).trans
      (balancedCostProbeOfSubset_score_lower included S x b), lifted, legal, exactValue.trans score.symm⟩

/-- Every feasible padded cover has exactly the cost of its restriction. -/
theorem balancedCostProbe_score (E : FixedCoverExtension B D) (S : Finset Triple)
    (outside : S ⊆ D \ B) (unused : ∀ t : ↥D, t.val ∈ S → E.fixed t = false)
    (x : ↥B → Bool) {flags : ↥D → Bool} (valid : Satisfies flags (perfectCNF D)) :
    weightedScore (E.balancedCostProbe S x) (point flags) =
      weightedScore (point x) (point (E.restrict flags)) := by
  apply balancedCostProbeOfSubset_score_eq E.included S x flags
  intro t _ heavy
  have spareRow := sparePrefix_subset S _ heavy
  have newRow := (Finset.mem_sdiff.mp (outside spareRow)).2
  exact (((E.covers_iff flags).mp valid).2 t newRow).trans (unused t spareRow)

/-- Restriction and extension preserve the set of attainable cover costs. -/
theorem balancedCostProbe_achievable_iff (E : FixedCoverExtension B D) (S : Finset Triple)
    (outside : S ⊆ D \ B) (unused : ∀ t : ↥D, t.val ∈ S → E.fixed t = false)
    (x : ↥B → Bool) (value : ℝ) :
    (∃ flags, Satisfies flags (perfectCNF D) ∧
      weightedScore (E.balancedCostProbe S x) (point flags) = value) ↔
    (∃ flags, Satisfies flags (perfectCNF B) ∧ weightedScore (point x) (point flags) = value) := by
  constructor
  · rintro ⟨flags, valid, score⟩
    exact ⟨E.restrict flags, E.restrict_satisfies valid,
      (E.balancedCostProbe_score S outside unused x valid).symm.trans score⟩
  · rintro ⟨flags, valid, score⟩
    have fit := E.extend_satisfies valid
    refine ⟨E.extend flags, fit, ?_⟩
    rw [E.balancedCostProbe_score S outside unused x fit, E.restrict_extend, score]

end PEqualNP.ResolutionCover.ConnectedGap.FixedCoverExtension
