import CliqueOptimum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Cast

namespace PEqualNP.ResolutionCover.CliqueValue

open PEqualNP.MonotoneMatching (Edge Selected)
open MonotoneReal (binary)
open scoped BigOperators

variable {n c k : ℕ}

private def colorSelection (S : Fin n → Bool) (color : Fin n → Fin c) (j : Fin c) :
    Fin n → Bool := fun i => S i && decide (color i = j)

private theorem selected_colorSelection (S : Fin n → Bool) (color : Fin n → Fin c) (j : Fin c) :
    Selected (colorSelection S color j) = (Selected S).filter (fun i => color i = j) := by
  ext i
  simp [Selected, colorSelection]

/-- A proper coloring forces a deficit from the number of edges of a clique. -/
theorem color_gap (x : Edge n → Bool) (S : Fin n → Bool) (colored : Colored c x)
    (chosen : (Selected S).card = k) (positive : 0 < c) :
    ((k : ℝ)^2 / (c : ℝ) - k) / 2 ≤ cliqueScore k - score (binary x) S := by
  obtain ⟨color, proper⟩ := colored
  let monochromatic := (selectedEdges S).filter (fun e => color e.val.1 = color e.val.2)
  let size : Fin c → ℝ := fun j => ((Selected (colorSelection S color j)).card : ℝ)
  have included : monochromatic ⊆ missingEdges x S := by
    intro e member
    obtain ⟨inside, same⟩ := Finset.mem_filter.mp member
    apply Finset.mem_filter.mpr
    refine ⟨inside, ?_⟩
    cases present : x e
    · rfl
    · exact (proper e present same).elim
  have fiber (j : Fin c) : (monochromatic.filter (fun e => color e.val.1 = j)) =
      selectedEdges (colorSelection S color j) := by
    ext e
    simp only [monochromatic, Finset.mem_filter, mem_selectedEdges, colorSelection,
      Bool.and_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨left, right⟩, same⟩, here⟩
      exact ⟨⟨left, here⟩, ⟨right, same.symm.trans here⟩⟩
    · rintro ⟨⟨left, here⟩, ⟨right, there⟩⟩
      exact ⟨⟨⟨left, right⟩, here.trans there.symm⟩, here⟩
  have monoCard : monochromatic.card = ∑ j : Fin c, (Selected (colorSelection S color j)).card.choose 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Edge n => color e.val.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl (fun j _ => by rw [fiber, selectedEdges_card])
  have total : (∑ j, size j) = (k : ℝ) := by
    have sumCards : (Selected S).card = ∑ j : Fin c, ((Selected S).filter (fun i => color i = j)).card :=
      Finset.card_eq_sum_card_fiberwise (f := color) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    rw [chosen] at sumCards
    simp only [size, selected_colorSelection]
    exact_mod_cast sumCards.symm
  have lower : (k : ℝ)^2 / (c : ℝ) ≤ ∑ j, (size j)^2 := by
    have cPositive : 0 < (c : ℝ) := by exact_mod_cast positive
    apply (div_le_iff₀ cPositive).mpr
    simpa only [total, Finset.card_univ, Fintype.card_fin, mul_comm] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin c))) (f := size))
  have exactMono : (monochromatic.card : ℝ) = ((∑ j, (size j)^2) - k) / 2 := by
    calc
      _ = ∑ j : Fin c, ((Selected (colorSelection S color j)).card.choose 2 : ℝ) := by
        exact_mod_cast monoCard
      _ = ∑ j : Fin c, ((size j)^2 - size j) / 2 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Nat.cast_choose_two ℝ]
        dsimp only [size]
        ring
      _ = _ := by rw [← Finset.sum_div, Finset.sum_sub_distrib, total]
  have missingCard : (monochromatic.card : ℝ) ≤ (missingEdges x S).card := by
    exact_mod_cast Finset.card_le_card included
  have deficit : cliqueScore k - score (binary x) S = ((missingEdges x S).card : ℝ) := by
    simpa only [chosen] using score_deficit_eq_missing x S
  rw [deficit]
  linarith only [lower, exactMono, missingCard]

theorem color_cap (x : Edge n → Bool) (S : Fin n → Bool) (colored : Colored c x)
    (chosen : (Selected S).card = k) (positive : 0 < c) :
    score (binary x) S ≤ (k : ℝ)^2 * (1 - 1 / (c : ℝ)) / 2 := by
  have gap := color_gap x S colored chosen positive
  rw [cliqueScore, Nat.cast_choose_two ℝ] at gap
  calc
    _ ≤ (k : ℝ) * (k - 1) / 2 - ((k : ℝ)^2 / (c : ℝ) - k) / 2 := by
      linarith only [gap]
    _ = _ := by ring

end PEqualNP.ResolutionCover.CliqueValue
