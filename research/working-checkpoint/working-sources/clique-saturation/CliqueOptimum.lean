import SparseDisjointAssignment

namespace PEqualNP.ResolutionCover.CliqueValue

open PEqualNP.MonotoneMatching (Edge Selected IsClique)
open MonotoneReal (binary bitValue)
open scoped BigOperators

variable {n : ℕ}

def selectedEdges (S : Fin n → Bool) : Finset (Edge n) :=
  Finset.univ.filter fun e => S e.val.1 && S e.val.2

@[simp] theorem mem_selectedEdges {S : Fin n → Bool} {e : Edge n} :
    e ∈ selectedEdges S ↔ S e.val.1 = true ∧ S e.val.2 = true := by
  simp [selectedEdges]

noncomputable def score (w : Edge n → ℝ) (S : Fin n → Bool) : ℝ :=
  ∑ e, if S e.val.1 && S e.val.2 then w e else 0

theorem score_eq_sum (w : Edge n → ℝ) (S : Fin n → Bool) :
    score w S = ∑ e ∈ selectedEdges S, w e := by
  rw [selectedEdges, Finset.sum_filter, score]

noncomputable def cliqueScore (k : ℕ) : ℝ := (k.choose 2 : ℝ)

def Colored (c : ℕ) (x : Edge n → Bool) : Prop :=
  ∃ color : Fin n → Fin c, ∀ e, x e = true → color e.val.1 ≠ color e.val.2

def firstSelection (k : Fin (n+1)) (i : Fin n) : Bool := decide (i.val < k.val)

theorem firstSelection_card (k : Fin (n+1)) : (Selected (firstSelection k)).card = k.val := by
  have same : Selected (firstSelection k) = Finset.univ.filter (fun i : Fin n => i.val < k.val) := by
    ext i
    simp [Selected, firstSelection]
  rw [same, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ k.isLt)]

theorem selectedEdges_card (S : Fin n → Bool) : (selectedEdges S).card = (Selected S).card.choose 2 := by
  classical
  let dest : Edge n ↪ (Fin n × Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  have same : (selectedEdges S).map dest = (Selected S ×ˢ Selected S).filter
      (fun ij => ij.1 < ij.2) := by
    ext ij
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨e, inside, eq⟩
      change e.val = ij at eq
      subst ij
      simpa only [Selected, Finset.mem_filter, Finset.mem_univ, true_and, mem_selectedEdges] using
        And.intro (mem_selectedEdges.mp inside) e.property
    · rintro ⟨inside, ord⟩
      refine ⟨⟨ij, ord⟩, ?_, rfl⟩
      simpa only [mem_selectedEdges, Selected, Finset.mem_filter, Finset.mem_univ, true_and] using inside
  rw [← Finset.card_map dest, same, Finset.card_product_filter_lt]

theorem edgeCard (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  have selected : Selected (fun _ : Fin n => true) = Finset.univ := by simp [Selected]
  have edges : selectedEdges (fun _ : Fin n => true) = Finset.univ := by simp [selectedEdges]
  simpa only [edges, selected, Finset.card_univ, Fintype.card_fin] using
    selectedEdges_card (fun _ : Fin n => true)

theorem score_of_isClique {k : Fin (n+1)} {x : Edge n → Bool} {S : Fin n → Bool}
    (clique : IsClique k x S) : score (binary x) S = cliqueScore k.val := by
  rw [score_eq_sum]
  calc
    (∑ e ∈ selectedEdges S, binary x e) = ∑ _ ∈ selectedEdges S, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun e member => ?_
      obtain ⟨left, right⟩ := mem_selectedEdges.mp member
      simp [binary, bitValue, clique.2 e left right]
    _ = cliqueScore k.val := by simp [cliqueScore, selectedEdges_card, clique.1]

def missingEdges (x : Edge n → Bool) (S : Fin n → Bool) : Finset (Edge n) :=
  (selectedEdges S).filter fun e => x e = false

/-- Missing edges in a selected set are exactly its deficit from a clique. -/
theorem score_deficit_eq_missing (x : Edge n → Bool) (S : Fin n → Bool) :
    cliqueScore (Selected S).card - score (binary x) S = ((missingEdges x S).card : ℝ) := by
  calc
    cliqueScore (Selected S).card - score (binary x) S =
        ∑ e ∈ selectedEdges S, (1 - bitValue (x e)) := by
      simp [cliqueScore, score_eq_sum, Finset.sum_sub_distrib, binary, selectedEdges_card]
    _ = ∑ _ ∈ missingEdges x S, (1 : ℝ) := by
      rw [missingEdges, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      cases x e <;> simp [bitValue]
    _ = _ := by simp

/-- Two-sided additive approximation of the maximum, with a feasible witness
for the upper comparison. -/
def Approximates (k : Fin (n+1)) (F : (Edge n → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ w, (∀ e, w e = 0 ∨ w e = 1) →
    (∀ S, (Selected S).card = k.val → score w S ≤ F w + ε) ∧
    ∃ S, (Selected S).card = k.val ∧ F w ≤ score w S + ε

end PEqualNP.ResolutionCover.CliqueValue
