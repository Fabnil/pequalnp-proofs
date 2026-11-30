import FixedRowsScore
import SeparatedBoardUnion

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple boardEmbedding perfectCNF perfect_iff_unique)
open Polytope (point weightedScore)
open scoped BigOperators

def minimizingCover (B : Finset Triple) (w : ↥B → ℝ) (flags : ↥B → Bool) : Prop :=
  Satisfies flags (perfectCNF B) ∧ ∀ other, Satisfies other (perfectCNF B) →
    weightedScore w (point flags) ≤ weightedScore w (point other)

/-- Fixed added rows contribute the same amount to every cover. -/
theorem FixedCoverExtension.minimizingCover_iff {B D : Finset Triple} (E : FixedCoverExtension B D)
    (w : ↥D → ℝ) {flags : ↥D → Bool} (valid : Satisfies flags (perfectCNF D)) :
    minimizingCover D w flags ↔ minimizingCover B (w ∘ boardEmbedding E.included) (E.restrict flags) := by
  constructor
  · intro optimal
    refine ⟨E.restrict_satisfies valid, ?_⟩
    intro b fit
    have lifted := E.extend_satisfies fit
    have order := optimal.2 (E.extend b) lifted
    rw [E.score_eq_old_add_selectedAddedRows w flags valid,
      E.score_eq_old_add_selectedAddedRows w _ lifted, E.restrict_extend] at order
    exact le_of_add_le_add_right order
  · intro optimal
    refine ⟨valid, ?_⟩
    intro b fit
    rw [E.score_eq_old_add_selectedAddedRows w flags valid, E.score_eq_old_add_selectedAddedRows w b fit]
    exact add_le_add (optimal.2 _ (E.restrict_satisfies fit)) le_rfl

theorem FixedCoverExtension.extend_minimizingCover {B D : Finset Triple} (E : FixedCoverExtension B D)
    (w : ↥D → ℝ) {flags : ↥B → Bool}
    (optimal : minimizingCover B (w ∘ boardEmbedding E.included) flags) :
    minimizingCover D w (E.extend flags) ∧
      weightedScore w (point (E.extend flags)) =
        weightedScore (w ∘ boardEmbedding E.included) (point flags) + ∑ t ∈ E.selectedAddedRows, w t := by
  have lifted := E.extend_satisfies optimal.1
  refine ⟨(E.minimizingCover_iff w lifted).mpr (by simpa only [E.restrict_extend] using optimal), ?_⟩
  rw [E.score_eq_old_add_selectedAddedRows w _ lifted, E.restrict_extend]

private theorem mem_map_boardEmbedding {B D : Finset Triple} (included : B ⊆ D) (t : ↥D) :
    t ∈ (Finset.univ : Finset ↥B).map (boardEmbedding included) ↔ t.val ∈ B := by
  constructor
  · intro hit
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hit
    exact b.property
  · intro belongs
    exact Finset.mem_map.mpr ⟨⟨t.val, belongs⟩, Finset.mem_univ _, Subtype.ext rfl⟩

theorem weightedScore_separated_union {B P : Finset Triple} (sep : SeparatedLabels B P)
    (w : ↥(B ∪ P) → ℝ) (flags : ↥(B ∪ P) → Bool) :
    weightedScore w (point flags) =
      weightedScore (w ∘ boardEmbedding Finset.subset_union_left) (point (flags ∘ boardEmbedding Finset.subset_union_left)) +
      weightedScore (w ∘ boardEmbedding Finset.subset_union_right) (point (flags ∘ boardEmbedding Finset.subset_union_right)) := by
  classical
  let left := (Finset.univ : Finset ↥B).map (boardEmbedding (Finset.subset_union_left : B ⊆ B ∪ P))
  let right := (Finset.univ : Finset ↥P).map (boardEmbedding (Finset.subset_union_right : P ⊆ B ∪ P))
  have whole : left ∪ right = Finset.univ := by
    ext t
    simp only [left, right, Finset.mem_union, mem_map_boardEmbedding, Finset.mem_univ, iff_true]
    exact Finset.mem_union.mp t.property
  have disjoint : Disjoint left right := Finset.disjoint_left.mpr fun t inLeft inRight =>
    Finset.disjoint_left.mp sep.disjoint ((mem_map_boardEmbedding _ t).mp inLeft)
      ((mem_map_boardEmbedding _ t).mp inRight)
  calc
    weightedScore w (point flags) = ∑ t ∈ left ∪ right, w t * point flags t := by
      rw [whole]
      rfl
    _ = _ := by
      rw [Finset.sum_union disjoint]
      unfold left right
      rw [Finset.sum_map, Finset.sum_map]
      rfl

private theorem restrict_union_right_cover {B P : Finset Triple} (sep : SeparatedLabels B P)
    {flags : ↥(B ∪ P) → Bool} (cover : Satisfies flags (perfectCNF (B ∪ P))) :
    Satisfies (flags ∘ boardEmbedding Finset.subset_union_right) (perfectCNF P) := by
  classical
  apply (perfect_iff_unique _ _).mpr
  intro i j present
  obtain ⟨p, hp, label⟩ := present
  obtain ⟨t, hit, only⟩ :=
    (perfect_iff_unique _ _).mp cover i j ⟨p, Finset.mem_union_right _ hp, label⟩
  have stays : t.val ∈ P := (Finset.mem_union.mp t.property).resolve_left
    (fun old => sep t.val old p hp i (hit.1.trans label.symm))
  refine ⟨⟨t.val, stays⟩, hit, ?_⟩
  intro u hu
  exact Subtype.ext (congrArg (fun v : ↥(B ∪ P) => v.val)
    (only (boardEmbedding Finset.subset_union_right u) hu))

/-- The minimum on a separated union is the sum of the two minima. -/
theorem minimizingCover_union {B P : Finset Triple} (sep : SeparatedLabels B P)
    (w : ↥(B ∪ P) → ℝ) {b : ↥B → Bool} {p : ↥P → Bool}
    (left : minimizingCover B (w ∘ boardEmbedding Finset.subset_union_left) b)
    (right : minimizingCover P (w ∘ boardEmbedding Finset.subset_union_right) p) :
    ∃ flags, minimizingCover (B ∪ P) w flags ∧
      weightedScore w (point flags) =
        weightedScore (w ∘ boardEmbedding Finset.subset_union_left) (point b) +
          weightedScore (w ∘ boardEmbedding Finset.subset_union_right) (point p) := by
  obtain ⟨flags, fits, readsLeft, readsRight⟩ := extend_union_cover sep left.1 right.1
  have total := weightedScore_separated_union sep w flags
  rw [readsLeft, readsRight] at total
  refine ⟨flags, ⟨fits, ?_⟩, total⟩
  intro other valid
  rw [total, weightedScore_separated_union sep w other]
  exact add_le_add (left.2 _ (restrict_union_cover sep valid)) (right.2 _ (restrict_union_right_cover sep valid))

private theorem cover_from_offsetBoard (k : ℕ) {P : Finset Triple}
    {flags : ↥(offsetBoard k P) → Bool} (fit : Satisfies flags (perfectCNF (offsetBoard k P))) :
    Satisfies (flags ∘ offsetRows k P) (perfectCNF P) := by
  let e := offsetRows k P
  apply (perfect_iff_unique _ _).mpr
  intro i j present
  obtain ⟨t, ht, label⟩ := present
  let shifted := e ⟨t, ht⟩
  have atLabel : shifted.val i = k + j := by
    change k + t i = k + j
    rw [label]
  obtain ⟨u, chosen, only⟩ := (perfect_iff_unique _ _).mp fit i (k + j)
    ⟨shifted.val, shifted.property, atLabel⟩
  have oldLabel : (e.symm u).val i = j := by
    apply Nat.add_left_cancel (n := k)
    rw [← offsetRows_apply k P, Equiv.apply_symm_apply]
    exact chosen.1
  have picked : flags (e (e.symm u)) = true := by rw [Equiv.apply_symm_apply]; exact chosen.2
  refine ⟨e.symm u, ⟨oldLabel, picked⟩, ?_⟩
  intro v hv
  apply e.injective
  rw [Equiv.apply_symm_apply]
  exact only (e v) ⟨congrArg (k + ·) hv.1, hv.2⟩

private theorem weightedScore_offsetBoard (k : ℕ) {P : Finset Triple}
    (w : ↥(offsetBoard k P) → ℝ) (flags : ↥(offsetBoard k P) → Bool) :
    weightedScore w (point flags) =
      weightedScore (w ∘ offsetRows k P) (point (flags ∘ offsetRows k P)) :=
  (Equiv.sum_comp (offsetRows k P) (fun t => w t * point flags t)).symm

theorem minimizingCover_offsetBoard (k : ℕ) {P : Finset Triple}
    (w : ↥(offsetBoard k P) → ℝ) {flags : ↥P → Bool}
    (best : minimizingCover P (w ∘ offsetRows k P) flags) :
    minimizingCover (offsetBoard k P) w (flags ∘ (offsetRows k P).symm) ∧
      weightedScore w (point (flags ∘ (offsetRows k P).symm)) =
        weightedScore (w ∘ offsetRows k P) (point flags) := by
  have reads : (flags ∘ (offsetRows k P).symm) ∘ offsetRows k P = flags := by
    funext t
    simp
  have score := weightedScore_offsetBoard k w (flags ∘ (offsetRows k P).symm)
  rw [reads] at score
  refine ⟨⟨cover_offsetBoard k best.1, ?_⟩, score⟩
  intro other valid
  rw [score, weightedScore_offsetBoard k w other]
  exact best.2 _ (cover_from_offsetBoard k valid)

/-- Each independent copy can choose its cheaper mode, for arbitrary real
row costs. -/
theorem minimum_cover_of_modes {B : Finset Triple} {I : Type} [Fintype I] {s : ℕ}
    (row : (I × Bool × Fin s) ≃ ↥B)
    (modes : ∀ flags, Satisfies flags (perfectCNF B) ↔
      ∃ mode : I → Bool, ∀ p, flags (row p) = (p.2.1 == mode p.1))
    (w : ↥B → ℝ) :
    ∃ flags, minimizingCover B w flags ∧ weightedScore w (point flags) =
      ∑ j : I, min (∑ a : Fin s, w (row (j, false, a))) (∑ a : Fin s, w (row (j, true, a))) := by
  classical
  let cost (j : I) (b : Bool) := ∑ a : Fin s, w (row (j, b, a))
  have score (flags : ↥B → Bool) (mode : I → Bool)
      (chosen : ∀ p, flags (row p) = (p.2.1 == mode p.1)) :
      weightedScore w (point flags) = ∑ j : I, cost j (mode j) := by
    calc
      _ = ∑ p : I × Bool × Fin s, w (row p) * point flags (row p) :=
        (Equiv.sum_comp row (fun t => w t * point flags t)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (mode i)]
        · simp [cost, point, chosen]
        · intro b _ different
          simp [point, chosen, different]
        · simp
  let best (i : I) := if cost i false ≤ cost i true then false else true
  let flags (t : ↥B) := (row.symm t).2.1 == best (row.symm t).1
  have selected (p) : flags (row p) = (p.2.1 == best p.1) := by simp [flags]
  have minimum : weightedScore w (point flags) = ∑ i : I, min (cost i false) (cost i true) := by
    rw [score flags best selected]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases first : cost i false ≤ cost i true
    · simp [best, first]
    · simp [best, first, min_eq_right (le_of_not_ge first)]
  refine ⟨flags, ⟨(modes flags).mpr ⟨best, selected⟩, ?_⟩, minimum⟩
  intro other valid
  obtain ⟨mode, chosen⟩ := (modes other).mp valid
  rw [minimum, score other mode chosen]
  refine Finset.sum_le_sum fun i _ => ?_
  cases bit : mode i
  · exact min_le_left _ _
  · exact min_le_right _ _

end PEqualNP.ResolutionCover.ConnectedGap
