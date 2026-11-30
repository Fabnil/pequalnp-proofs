import UnambiguousSparseCover
import ExactlyOneCircuit
import SparseAssignmentCheck

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_lib_823 (Cb fa_listOr)
open scoped BigOperators

variable {v m : ℕ} {len : Fin m → ℕ}

private noncomputable def ports {R α : Type} (B : Finset R) (coord : R → α)
    (a : α) : List (Fin B.card) := by
  classical
  exact (Finset.univ.filter fun j => coord (boardRows B j).val = a).toList

private theorem ports_any_iff {R α : Type} (B : Finset R) (coord : R → α) (a : α)
    (word : Fin B.card → Bool) :
    (ports B coord a).any word = true ↔ ∃ t ∈ decodedSet B word, coord t = a := by
  simp only [ports, List.any_eq_true, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, loc, bit⟩
    exact ⟨(boardRows B j).val, (boardRows_mem_decodedSet B word j).mpr bit, loc⟩
  · rintro ⟨t, mem, loc⟩
    obtain ⟨j, bit, rfl⟩ := (mem_decodedSet_iff B word).mp mem
    exact ⟨j, loc, bit⟩

private noncomputable def chosenPorts {R α : Type} (B : Finset R) (coord : R → α) (a : α)
    (word : Fin B.card → Bool) : Finset (Fin B.card) := by
  classical
  exact (Finset.univ.filter fun j => word j = true).filter fun j =>
    coord (boardRows B j).val = a

private theorem mem_chosenPorts {R α : Type} (B : Finset R) (coord : R → α) (a : α)
    (word : Fin B.card → Bool) (j : Fin B.card) :
    j ∈ chosenPorts B coord a word ↔ word j = true ∧ coord (boardRows B j).val = a := by
  classical
  simp [chosenPorts]

private theorem filtered_ports_length {R α : Type} (B : Finset R) (coord : R → α) (a : α)
    (word : Fin B.card → Bool) :
    ((ports B coord a).filter word).length = (chosenPorts B coord a word).card := by
  classical
  have distinct : ((ports B coord a).filter word).Nodup :=
    (Finset.nodup_toList _).filter _
  rw [← List.toFinset_card_of_nodup distinct]
  congr 1
  ext j
  simp [ports, mem_chosenPorts, and_comm]

private theorem sum_chosenPorts_card {R α : Type} [Fintype α]
    (B : Finset R) (coord : R → α) (word : Fin B.card → Bool) :
    (∑ a, (chosenPorts B coord a word).card) = (decodedSet B word).card := by
  classical
  rw [decodedSet_card]
  simpa [chosenPorts] using
    Finset.sum_card_fiberwise_eq_card_filter (Finset.univ.filter fun j => word j = true)
      (Finset.univ : Finset α) (fun j => coord (boardRows B j).val)

private theorem sum_ports_length {R α : Type} [Fintype α]
    (B : Finset R) (coord : R → α) : (∑ a, (ports B coord a).length) = B.card := by
  classical
  simpa [ports] using
    Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin B.card))
      (Finset.univ : Finset α) (fun j => coord (boardRows B j).val)

private abbrev leftLabel (t : Triple v len) : Left v len := t.1
private abbrev middleLabel (t : Triple v len) : Middle v len := t.2.1
private abbrev rightLabel (t : Triple v len) : Right v len := t.2.2

private theorem cover_iff_ports (B : Finset (Triple v len))
    (X : Fin v → Bool) (word : Fin B.card → Bool) :
    Covers X (decodedSet B word) ↔
      (∀ a, Required X a ↔ (ports B leftLabel a).any word = true) ∧
      (∀ b, ((ports B middleLabel b).filter word).length = 1) ∧
      (∀ c, (ports B rightLabel c).any word = true) := by
  simp only [ports_any_iff, filtered_ports_length]
  constructor
  · intro cover
    refine ⟨cover.2.1, ?_, cover.2.2.2⟩
    intro b
    rw [Finset.card_eq_one_iff_existsUnique]
    obtain ⟨t, mem, loc⟩ := cover.2.2.1 b
    obtain ⟨j, bit, rfl⟩ := (mem_decodedSet_iff B word).mp mem
    refine ⟨j, (mem_chosenPorts B middleLabel b word j).mpr ⟨bit, loc⟩, ?_⟩
    intro i hi
    obtain ⟨bitI, locI⟩ := (mem_chosenPorts B middleLabel b word i).mp hi
    apply (boardRows B).injective
    apply Subtype.ext
    exact separate_middle cover ((boardRows_mem_decodedSet B word i).mpr bitI) mem
      (locI.trans loc.symm)
  · rintro ⟨left, middle, right⟩
    have count := sum_chosenPorts_card B middleLabel word
    simp only [middle, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one] at count
    rw [card_middle] at count
    refine ⟨count.ge, left, ?_, right⟩
    intro b
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (chosenPorts B middleLabel b word).card by
      rw [middle b]
      decide)
    obtain ⟨bit, loc⟩ := (mem_chosenPorts B middleLabel b word j).mp hj
    exact ⟨(boardRows B j).val, (boardRows_mem_decodedSet B word j).mpr bit, loc⟩

private def requiredBit (a : Left v len) (X : Fin v → Bool) : Bool :=
  match a with
  | .inr (.inl (i,b)) => if b then X i else !X i
  | .inr (.inr (.inr h)) => decide (len h = 0)
  | _ => true

private theorem requiredBit_true_iff (a : Left v len) (X : Fin v → Bool) :
    requiredBit a X = true ↔ Required X a := by
  rcases a with s | (a | (o | h))
  · simp [requiredBit, Required]
  · rcases a with ⟨i,b⟩
    cases b <;> cases value : X i <;> simp [requiredBit, Required, value]
  · simp [requiredBit, Required]
  · simp [requiredBit, Required]

private theorem cb_requiredBit {k : ℕ} (a : Left v len) :
    Cb (Fin v ⊕ Fin k) 1 (fun X => requiredBit a (X ∘ Sum.inl)) := by
  rcases a with s | (a | (o | h))
  · exact Cb.const true
  · rcases a with ⟨i,b⟩
    cases b
    · exact (Cb.var (Sum.inl i)).not
    · exact (Cb.var (Sum.inl i)).mono (by decide)
  · exact Cb.const true
  · exact Cb.const (decide (len h = 0))

private theorem cb_ports_any {ι κ : Type} (L : List κ) (wire : κ → ι) :
    Cb ι (L.length+1) (fun X => L.any (X ∘ wire)) := by
  change Cb ι (L.length+1) (fun X => L.any (fun j => X (wire j)))
  simpa only [Nat.zero_add, Nat.mul_one] using fa_listOr (s := 0) (fun j => Cb.var (wire j)) L

def sparseCoverVerifierBudget (B : Finset (Triple v len)) : ℕ :=
  6*B.card + 8*Fintype.card (Left v len) + 5*Fintype.card (Middle v len) +
    2*Fintype.card (Right v len) + 5

theorem sparseCoverVerifierBudget_le (U : Finset (Fin v)) (F : Formula v m len) :
    sparseCoverVerifierBudget (Board U F) ≤ 74*v+66*occurrences len+8*m+5 := by
  have board := board_card U F
  have parts := card_parts (v := v) (len := len)
  unfold sparseCoverVerifierBudget
  simp only [card_middle, card_right, budget, slots] at parts ⊢
  unfold slots at board
  omega

/-- The checker visits each incidence list once and uses the selected
middle fibers to enforce the size condition. -/
theorem cb_sparseCoverVerifier (U : Finset (Fin v)) (F : Formula v m len) :
    Cb (Fin v ⊕ Fin (Board U F).card) (sparseCoverVerifierBudget (Board U F))
      (fun X => sparseCoverVerifier U F (X ∘ Sum.inl) (X ∘ Sum.inr)) := by
  classical
  let B := Board U F
  let leftTest (a : Left v len) (X : (Fin v ⊕ Fin B.card) → Bool) :=
    !(xor (requiredBit a (X ∘ Sum.inl)) ((ports B leftLabel a).any (X ∘ Sum.inr)))
  have leftCircuit (a : Left v len) :
      Cb (Fin v ⊕ Fin B.card) ((ports B leftLabel a).length+7) (leftTest a) :=
    (((cb_requiredBit a).xor (cb_ports_any (ports B leftLabel a) Sum.inr)).not).mono (by omega)
  have middleCircuit (b : Middle v len) :
      Cb (Fin v ⊕ Fin B.card) (4*(ports B middleLabel b).length+4)
        (fun X => decide (((ports B middleLabel b).filter (X ∘ Sum.inr)).length = 1)) :=
    cb_exactlyOneList (ports B middleLabel b) Sum.inr
  have rightCircuit (c : Right v len) :=
    cb_ports_any (ports B rightLabel c) (Sum.inr : Fin B.card → (Fin v ⊕ Fin B.card))
  have built := (cb_bigAnd_budget _ _ leftCircuit).and
    ((cb_bigAnd_budget _ _ middleCircuit).and (cb_bigAnd_budget _ _ rightCircuit))
  apply Cb.congr (built.mono (by
    change _ ≤ sparseCoverVerifierBudget B
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ports_length,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
    unfold sparseCoverVerifierBudget
    omega))
  intro X
  have equalityTest (a b : Bool) : (!(xor a b)) = true ↔ (a = true ↔ b = true) := by
    cases a <;> cases b <;> decide
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, leftTest, equalityTest, requiredBit_true_iff,
    sparseCoverVerifier_accepts_iff]
  exact (cover_iff_ports B (X ∘ Sum.inl) (X ∘ Sum.inr)).symm

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
