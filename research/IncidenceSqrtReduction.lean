import PEqualNP.Defs
import CircuitCopies
import IncidenceDisjointCopies
import SqrtDeficitAmplification

namespace PnpResearch.IncidenceSqrtReduction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PnpResearch.CircuitCopies PnpResearch.IncidenceDisjointCopies

private def edgeTest {a b : ℕ} (E : Finset (Fin a × Fin b)) (x : Fin (a + b) → Bool) : Prop :=
  ∃ p : Fin a, ∃ l : Fin b,
    (p, l) ∈ E ∧ x (Fin.castAdd b p) = true ∧ x (Fin.natAdd a l) = true

private instance {a b : ℕ} (E : Finset (Fin a × Fin b)) (x : Fin (a + b) → Bool) :
    Decidable (edgeTest E x) := by unfold edgeTest; infer_instance

private def placement {a b k : ℕ} (i : Fin k) : Fin (a + b) → Fin (k * a + k * b) :=
  Fin.addCases (fun p => Fin.castAdd (k * b) (vertex i p))
    (fun l => Fin.natAdd (k * a) (vertex i l))

private theorem copied_test {a b k : ℕ} (E : Finset (Fin a × Fin b))
    (x : Fin (k * a + k * b) → Bool) :
    (List.ofFn (placement (a := a) (b := b) (k := k))).any
      (fun embed => decide (edgeTest E (x ∘ embed))) = decide (edgeTest (copies k E) x) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_ofFn, decide_eq_true_eq]
  change (∃ f, (∃ i, placement i = f) ∧ edgeTest E (x ∘ f)) ↔ edgeTest (copies k E) x
  unfold edgeTest
  rw [exists_edge_iff]
  constructor
  · rintro ⟨f, ⟨i, rfl⟩, p, l, he, hp, hl⟩
    exact ⟨i, p, l, he, by simpa [placement, Function.comp_def] using hp,
      by simpa [placement, Function.comp_def] using hl⟩
  · rintro ⟨i, p, l, he, hp, hl⟩
    exact ⟨placement i, ⟨i, rfl⟩, p, l, he, by simpa [placement, Function.comp_def],
      by simpa [placement, Function.comp_def]⟩

/-- The positive statement underlying Desk refute L-meta-4961, with a specified constant. -/
def Bound (k : ℕ) : Prop :=
  ∀ (a b : ℕ) (E M : Finset (Fin a × Fin b)) (C : Circuit),
    (∀ (p q : Fin a) (l m : Fin b), p ≠ q → l ≠ m →
      ¬ ((p, l) ∈ E ∧ (p, m) ∈ E ∧ (q, l) ∈ E ∧ (q, m) ∈ E)) →
    IsAO2 (a + b) C →
    (∀ x : Fin (a + b) → Bool, circuitFun (a + b) C x = decide (edgeTest E x)) →
    M ⊆ E →
    (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') →
    (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') →
    E.card + M.card ≤ C.size + 1 + k * (a + b + 1).sqrt

/-- A uniform square-root loss is equivalent to no loss at all, by disjoint copies. -/
theorem sqrt_bound_iff_exact : (∃ k : ℕ, Bound k) ↔ Bound 0 := by
  constructor
  · rintro ⟨k, global⟩ a b E M C noC4 ao eval incl left right
    by_contra! violation
    have strict : C.size + 1 < E.card + M.card := by simpa using violation
    have cardM := Finset.card_le_card incl
    obtain ⟨⟨p, l⟩, edge⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
    have accepts : circuitFun (a + b) C (fun _ => true) = true := by
      rw [eval, decide_eq_true_eq]
      exact ⟨p, l, edge, rfl, rfl⟩
    have out : C.output < a + b + C.size := by
      by_contra! far
      change (C.wires (List.ofFn fun _ : Fin (a + b) => true)).getD C.output false = true at accepts
      rw [List.getD_eq_default _ _ (by simpa [wires_length] using far)] at accepts
      contradiction
    obtain ⟨t, tpos, tsqrt⟩ := sqrtDeficitAmplification k (a + b)
    let placements := List.ofFn (placement (a := a) (b := b) (k := t))
    have plen : placements.length = t := by simp [placements]
    have nonempty : placements ≠ [] := by
      intro eq
      rw [eq] at plen
      simp at plen
      omega
    obtain ⟨D, da, _, size, deval⟩ := orCopies C ao out placements nonempty
    have dCorrect (x : Fin (t * a + t * b) → Bool) :
        circuitFun (t * a + t * b) D x = decide (edgeTest (copies t E) x) := by
      rw [deval]
      simp only [eval]
      exact copied_test E x
    have counted := global (t * a) (t * b) (copies t E) (copies t M) D
      (copies_fourCycleFree t noC4) da dCorrect (copies_mono t incl)
      (copies_matchingLeft t left) (copies_matchingRight t right)
    rw [plen] at size
    rw [card_copies, card_copies, size, ← Nat.mul_add, ← Nat.mul_add] at counted
    have multiplied := Nat.mul_le_mul_left t (show C.size + 1 + 1 ≤ E.card + M.card by omega)
    rw [Nat.mul_add, Nat.mul_one] at multiplied
    omega
  · intro exactBound
    exact ⟨0, exactBound⟩

/-- A finite counterexample with one saved gate refutes the original uniform bound. -/
theorem refute_of_finite_deficit {a b : ℕ} {E M : Finset (Fin a × Fin b)} {C : Circuit}
    (noC4 : ∀ (p q : Fin a) (l m : Fin b), p ≠ q → l ≠ m →
      ¬ ((p, l) ∈ E ∧ (p, m) ∈ E ∧ (q, l) ∈ E ∧ (q, m) ∈ E))
    (ao : IsAO2 (a + b) C)
    (eval : ∀ x : Fin (a + b) → Bool, circuitFun (a + b) C x = decide (edgeTest E x))
    (incl : M ⊆ E) (left : ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e')
    (right : ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e')
    (deficit : C.size + 1 < E.card + M.card) : ¬ (∃ k : ℕ, Bound k) := by
  intro existsBound
  have lower := (sqrt_bound_iff_exact.mp existsBound) a b E M C noC4 ao eval incl left right
  simp at lower
  omega

end PnpResearch.IncidenceSqrtReduction
