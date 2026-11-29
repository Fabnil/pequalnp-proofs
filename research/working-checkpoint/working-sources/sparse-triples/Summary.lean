import Exact
import Transfer
import Chain
import ChainCircuit

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61135 (BitCircuit)

def denseLiteral {v m : Nat} {len : Fin m → Nat} (F : Formula v m len)
    (h : Fin m) (i : Fin v) (b : Bool) : Bool :=
  decide (∃ j : Fin (len h), F h j = (i,b))

theorem satisfies_dense_iff {v m : Nat} {len : Fin m → Nat}
    (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool) :
    Satisfies U F X Y ↔
      (∀ i ∈ U, Y i = X i) ∧ ∀ h, ∃ i, denseLiteral F h i (Y i) = true := by
  constructor
  · rintro ⟨pin,clauses⟩
    refine ⟨pin, fun h => ?_⟩
    obtain ⟨j,bit⟩ := clauses h
    exact ⟨(F h j).1, decide_eq_true ⟨j,Prod.ext rfl bit.symm⟩⟩
  · rintro ⟨pin,clauses⟩
    refine ⟨pin, fun h => ?_⟩
    obtain ⟨i,hit⟩ := clauses h
    obtain ⟨j,eq⟩ := of_decide_eq_true hit
    exact ⟨j, by rw [eq]⟩

theorem sparse_reduction {v m : Nat} {len : Fin m → Nat}
    (U : Finset (Fin v)) (F : Formula v m len) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Fintype.card (Left v len) + Fintype.card (Middle v len) + Fintype.card (Right v len) =
      7*v + 6*occurrences len + m ∧
    (Board U F).card ≤ 6 * slots v len ∧
    (∀ X Y, (solutions U F X Y).card = if Satisfies U F X Y then 1 else 0) ∧
    (∀ X Y W, Solves U F X Y W → W.card = budget v len) ∧
    ∀ f : (Fin v → Bool) → Fin v → Bool, (∀ X, Satisfies U F X (f X)) → ∀ g,
      (ListCircuit U F f g → BitCircuit f g) ∧
      (BitCircuit f g → ListCircuit U F f (g + 6*slots v len)) := by
  classical
  refine ⟨card_parts, board_card U F, count_solutions U F, ?_, ?_⟩
  · intro X Y W h
    exact cover_card h.2.1
  · intro f total g
    exact ⟨lists_to_bits, bits_to_lists total⟩

theorem listCircuit_mono {v m : Nat} {len : Fin m → Nat} {U : Finset (Fin v)}
    {F : Formula v m len} {f : (Fin v → Bool) → Fin v → Bool} {g g' : Nat}
    (le : g ≤ g') (fit : ListCircuit U F f g) : ListCircuit U F f g' := by
  obtain ⟨C, ⟨basis, back, out, size⟩, tap, ok⟩ := fit
  exact ⟨C, ⟨basis, back, out, size.trans le⟩, tap, ok⟩

theorem three_cnf_bounds {v m : Nat} {len : Fin m → Nat}
    (U : Finset (Fin v)) (F : Formula v m len) (width : ∀ h, len h ≤ 3) :
    (Board U F).card ≤ 6 * (v + 3*m) ∧
    (∀ X Y W, Solves U F X Y W → W.card ≤ 2 * (v + 3*m)) ∧
    ∀ f : (Fin v → Bool) → Fin v → Bool, (∀ X, Satisfies U F X (f X)) → ∀ g,
      (ListCircuit U F f g → BitCircuit f g) ∧
      (BitCircuit f g → ListCircuit U F f (g + 6 * (v + 3*m))) := by
  have occ : occurrences len ≤ 3*m := by
    unfold occurrences
    calc
      _ ≤ ∑ _ : Fin m, (3 : Nat) := Finset.sum_le_sum fun h _ => width h
      _ = _ := by simp [Nat.mul_comm]
  have leSlots : slots v len ≤ v + 3*m := Nat.add_le_add_left occ _
  refine ⟨(board_card U F).trans (Nat.mul_le_mul_left 6 leSlots), ?_, ?_⟩
  · intro X Y W sol
    rw [cover_card sol.2.1]
    exact Nat.mul_le_mul_left 2 leSlots
  · intro f total g
    exact ⟨lists_to_bits, fun fit =>
      listCircuit_mono (Nat.add_le_add_left (Nat.mul_le_mul_left 6 leSlots) _) (bits_to_lists total fit)⟩

namespace PrefixExample

theorem unique_covering_list {n : Nat} (X : Fin (variableCount n) → Bool) :
    ∃! W : Finset (Triple (variableCount n) (lengths n)),
      W ⊆ Board (pins n) (formula n) ∧ Covers X W := by
  classical
  let sat := selector_satisfies X
  have sel := selected_solves (formula n) sat
  refine ⟨selected (formula n) sat, ⟨sel.1, sel.2.1⟩, ?_⟩
  intro W h
  let Y (i : Fin (variableCount n)) : Bool :=
    @decide (cycleTrip (formula n) (.inl i) true ∈ W) (Classical.propDecidable _)
  have sol : Solves (pins n) (formula n) X Y W :=
    ⟨h.1, h.2, fun i => @decide_eq_true_iff _ (Classical.propDecidable _)⟩
  have same : Y = selector X := selector_unique X Y (solves_requires_sat sol)
  rw [same] at sol
  exact (solves_iff_selected sat W).mp sol

theorem sparse_list_card {n : Nat} {X : Fin (variableCount n) → Bool}
    {W : Finset (Triple (variableCount n) (lengths n))} (cover : Covers X W) :
    W.card = 18 * (n + 1) - 6 :=
  (cover_card cover).trans (list_lengths n).2

theorem chain_list_circuit (n : Nat) :
    ListCircuit (pins n) (formula n) (@selector n) (55 * (n + 1) - 19) := by
  rw [← list_circuit_budget n]
  exact bits_to_lists selector_satisfies (selector_circuit n)

end PrefixExample
end PEqualNP.SparseTriples
