import BinaryApproximateScaledMaxPlusMatching
import MatchingCopies

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF matchingCopies copyRows satisfies_matchingCopies_iff)
open Polytope (point selectedCoordinates weightedScore)
open scoped BigOperators

variable {U V : Type}

/-- One bit per row, copied from an input coordinate or a Boolean constant. -/
def enabled (wires : V → Bool ⊕ U) (x : U → Bool) : V → Bool :=
  fun t => (wires t).elim id x

def FullyEnabled (B : Finset Triple) (w : ↥B → Bool) : Prop :=
  ∃ b, Satisfies b (perfectCNF B) ∧ ∀ t, b t = true → w t = true

/-- Both additive error directions on every binary objective, with a matching
attaining the upper bound for the output. -/
def Approximates (B : Finset Triple) (F : (↥B → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ w, (∀ i, w i = 0 ∨ w i = 1) →
    (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ F w + ε) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b) + ε

private theorem binary_point (w : V → Bool) (i : V) : point w i = 0 ∨ point w i = 1 := by
  cases h : w i <;> simp [point, h]

private theorem binary_score [Fintype V] (w b : V → Bool) :
    weightedScore (point w) (point b) = (((selectedCoordinates b).filter
      (fun t => w t = true)).card : ℝ) := by
  classical
  have atRow (t : V) : point w t * point b t = if b t = true ∧ w t = true then 1 else 0 := by
    cases hw : w t <;> cases hb : b t <;> simp [point, hw, hb]
  unfold weightedScore
  simp_rw [atRow]
  rw [← Finset.sum_filter]
  simp [selectedCoordinates, Finset.filter_filter]

private theorem score_of_fully_enabled (B : Finset Triple) (q : ℕ)
    (bank : (B.image (fun t => t 0)).card = q) (w b : ↥B → Bool)
    (valid : Satisfies b (perfectCNF B)) (all : ∀ t, b t = true → w t = true) :
    weightedScore (point w) (point b) = (q : ℝ) := by
  have h : (selectedCoordinates b).filter (fun t => w t = true) = selectedCoordinates b := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    exact all t (Finset.mem_filter.mp ht).2
  have card : (selectedCoordinates b).card = q := (card_selected_eq_of_perfect B b valid).trans bank
  rw [binary_score, h, card]

private theorem score_of_not_fully_enabled (B : Finset Triple) (q : ℕ)
    (bank : (B.image (fun t => t 0)).card = q) (w b : ↥B → Bool)
    (valid : Satisfies b (perfectCNF B)) (absent : ¬ FullyEnabled B w) :
    weightedScore (point w) (point b) ≤ (q : ℝ)-1 := by
  let R := (selectedCoordinates b).filter (fun t => w t = true)
  have ne : R ≠ selectedCoordinates b := by
    intro same
    apply absent
    refine ⟨b, valid, fun t hb => ?_⟩
    have hit : t ∈ R := by rw [same]; simp [selectedCoordinates, hb]
    exact (Finset.mem_filter.mp hit).2
  have sub : R ⊆ selectedCoordinates b := Finset.filter_subset _ _
  have fewer : R.card < q := by
    rw [← bank, ← card_selected_eq_of_perfect B b valid]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
  have integerBound : R.card + 1 ≤ q := fewer
  have realBound : (R.card : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast integerBound
  rw [binary_score]
  change (R.card : ℝ) ≤ (q : ℝ)-1
  linarith only [realBound]

/-- Wiring repeated across every copy of the board. -/
noncomputable def copyWires (r : ℕ) (B : Finset Triple) (wires : ↥B → Bool ⊕ U) :
    ↥(matchingCopies r B) → Bool ⊕ U := fun t => wires ((copyRows r B).symm t).2

private theorem copy_score (r : ℕ) (B : Finset Triple) (wires : ↥B → Bool ⊕ U)
    (x : U → Bool) (b : ↥(matchingCopies r B) → Bool) :
    weightedScore (point (enabled (copyWires r B wires) x)) (point b) =
      ∑ j : Fin r, weightedScore (point (enabled wires x)) (point (fun t => b (copyRows r B (j,t)))) := by
  unfold weightedScore
  rw [← Equiv.sum_comp (copyRows r B), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  have atRow : enabled (copyWires r B wires) x (copyRows r B (j,t)) = enabled wires x t := by
    simp [enabled, copyWires]
  simp only [point, atRow]

theorem copies_satisfiable (r : ℕ) (B : Finset Triple) (sat : Satisfiable (perfectCNF B)) :
    Satisfiable (perfectCNF (matchingCopies r B)) := by
  obtain ⟨b, hb⟩ := sat
  let flags : ↥(matchingCopies r B) → Bool := fun t => b ((copyRows r B).symm t).2
  refine ⟨flags, (satisfies_matchingCopies_iff r B flags).2 (fun j => ?_)⟩
  simpa [flags] using hb

/-- A binary additive approximation on r copies decides the exact
fixed-board feasibility predicate whenever the error is below r/2. -/
theorem copied_score_threshold (r : ℕ) (B : Finset Triple) (q : ℕ)
    (bank : (B.image (fun t => t 0)).card = q) (wires : ↥B → Bool ⊕ U)
    (F : (↥(matchingCopies r B) → ℝ) → ℝ) (ε : ℝ) (gap : 2*ε < (r : ℝ))
    (approx : Approximates (matchingCopies r B) F ε) (x : U → Bool) :
    (r : ℝ)*(q : ℝ) - (r : ℝ)/2 ≤ F (point (enabled (copyWires r B wires) x)) ↔
      FullyEnabled B (enabled wires x) := by
  let w := enabled wires x
  let v := point (enabled (copyWires r B wires) x)
  have hw := approx v (binary_point _)
  constructor
  · intro above
    by_contra absent
    obtain ⟨b, hb, bound⟩ := hw.2
    have valid := (satisfies_matchingCopies_iff r B b).1 hb
    have cap : weightedScore v (point b) ≤ (r : ℝ)*((q : ℝ)-1) := by
      rw [show v = point (enabled (copyWires r B wires) x) from rfl, copy_score]
      calc
        _ ≤ ∑ _ : Fin r, ((q : ℝ)-1) :=
          Finset.sum_le_sum fun j _ => score_of_not_fully_enabled B q bank w _ (valid j) absent
        _ = _ := by simp [mul_sub]
    change (r : ℝ)*(q : ℝ) - (r : ℝ)/2 ≤ F v at above
    linarith only [above, bound, cap, gap]
  · rintro ⟨b, valid, all⟩
    let flags : ↥(matchingCopies r B) → Bool := fun t => b ((copyRows r B).symm t).2
    have layer (j : Fin r) : (fun t => flags (copyRows r B (j,t))) = b := by
      funext t
      simp [flags]
    have validFlags : Satisfies flags (perfectCNF (matchingCopies r B)) := by
      apply (satisfies_matchingCopies_iff r B flags).2
      intro j
      rw [layer j]
      exact valid
    have score : weightedScore v (point flags) = (r : ℝ)*(q : ℝ) := by
      rw [show v = point (enabled (copyWires r B wires) x) from rfl, copy_score]
      calc
        _ = ∑ _ : Fin r, (q : ℝ) := Finset.sum_congr rfl fun j _ => by
          rw [layer j]
          exact score_of_fully_enabled B q bank w b valid all
        _ = _ := by simp
    have lower := hw.1 flags validFlags
    rw [score] at lower
    change (r : ℝ)*(q : ℝ) - (r : ℝ)/2 ≤ F v
    linarith only [lower, gap]

end PEqualNP.ResolutionCover.BinaryWeights
