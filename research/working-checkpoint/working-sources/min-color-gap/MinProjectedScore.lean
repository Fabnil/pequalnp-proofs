import PoweredRelativeMatching

namespace PEqualNP.ResolutionCover.BinaryWeights

open MonotoneReal (bitValue)

variable {U V : Type}

/-- Assign each unmarked row its base weight and leave marked weights as inputs. -/
noncomputable def minimumWeightWires (mark : U ↪ V) (base : ℝ) : V → ℝ ⊕ U :=
  Sum.map (fun _ => base) id ∘ markedZeroProjection mark

noncomputable def minimumProbe (base scale : ℝ) (x : U → Bool) (u : U) : ℝ :=
  base + scale*bitValue (!(x u))

@[simp] theorem minimumWeightWires_at_mark (mark : U ↪ V) (base : ℝ) (u : U) :
    minimumWeightWires mark base (mark u) = .inr u := by
  simp [minimumWeightWires]

theorem minimumProbe_levels (base scale : ℝ) (x : U → Bool) (u : U) :
    minimumProbe base scale x u = base ∨ minimumProbe base scale x u = base+scale := by
  cases hit : x u <;> simp [minimumProbe, bitValue, hit]

theorem minimumWeightWires_levels (mark : U ↪ V) (base scale : ℝ) (x : U → Bool) (t : V) :
    (minimumWeightWires mark base t).elim id (minimumProbe base scale x) = base ∨
      (minimumWeightWires mark base t).elim id (minimumProbe base scale x) = base+scale := by
  unfold minimumWeightWires
  simp only [Function.comp_apply]
  cases markedZeroProjection mark t with
  | inl _ => exact Or.inl rfl
  | inr u => exact minimumProbe_levels base scale x u

theorem minimumWeightWires_apply (mark : U ↪ V) (base scale : ℝ) (x : U → Bool) (t : V) :
    (minimumWeightWires mark base t).elim id (minimumProbe base scale x) =
      base + scale*((markedZeroProjection mark t).elim id (fun u => bitValue (!(x u)))) := by
  cases hit : markedOneProjection mark t <;>
    simp [minimumWeightWires, minimumProbe, markedZeroProjection, hit]

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover
open PerfectCover (perfectCNF)
open Polytope (point weightedScore selectedCoordinates)
open MonotoneReal (binary bitValue)
open BinaryWeights (minimumWeightWires minimumProbe minimumWeightWires_apply
  markedZeroProjection projected_zero_marked_score)
open scoped BigOperators

variable {k m h : ℕ} {U : Type} [Fintype U] {pairs : TestPairs k m U}

/-- Probe weights charge a common base for each matching row and a penalty
for each selected test whose bit is zero. -/
theorem projected_minimum_score (M : PartiteMarkedBoard pairs h) (base scale : ℝ)
    (x : U → Bool) (b : ↥M.board → Bool) (valid : Satisfies b (perfectCNF M.board))
    (choose : Fin k → Fin m) (reads : ∀ e : U, b (M.mark e) = fill pairs choose (signal e)) :
    weightedScore (fun t => (minimumWeightWires M.mark base t).elim id (minimumProbe base scale x))
      (point b) = base*(M.q : ℝ)+scale*((lostTests pairs x choose).card : ℝ) := by
  let penalty : U → ℝ := fun e => bitValue (!(x e))
  have selected : (selectedCoordinates b).card = M.q :=
    (card_selected_eq_of_perfect M.board b valid).trans (M.balanced 0)
  have total : (∑ t, point b t) = (M.q : ℝ) := by
    rw [← selected]
    unfold point selectedCoordinates
    rw [← Finset.sum_filter]
    simp
  have loss : (∑ e, penalty e * point b (M.mark e)) = ((lostTests pairs x choose).card : ℝ) := by
    rw [← sum_lostTests pairs x choose]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases used : fill pairs choose (signal e) <;> cases hit : x e <;>
      simp [penalty, point, reads e, used, hit, binary, bitValue]
  have weights : (fun t => (minimumWeightWires M.mark base t).elim id (minimumProbe base scale x)) =
      fun t => base + scale*((markedZeroProjection M.mark t).elim id penalty) :=
    funext fun t => minimumWeightWires_apply M.mark base scale x t
  calc
    _ = base * (∑ t, point b t) +
        scale * weightedScore (fun t => (markedZeroProjection M.mark t).elim id penalty) (point b) := by
      rw [weights]
      simp only [weightedScore, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [total, projected_zero_marked_score, loss]

end PEqualNP.SparsePartite
