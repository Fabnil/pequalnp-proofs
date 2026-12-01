import OrderedTailCut
import SparsePromiseCmp

namespace PEqualNP.SparseTriples.OrderedSparseWitnessBridge

open PEqualNP.ResolutionCover.SliceComparator
open PEqualNP.ResolutionCover.SliceComparator.OrderedCutBlock (graph schedule encode)
open PEqualNP.ResolutionCover.SliceComparator.OrderedWitnessCut (clearLayer passes)
open PEqualNP.ResolutionCover.SliceComparator.CutWitnessSearch
  (value ofValue value_lt ofValue_value value_ofValue)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {v m p g : ℕ} {len : Fin m → ℕ}

abbrev Pins (v : ℕ) := Finset (Fin v)
abbrev FreeOrder (U : Pins v) (p : ℕ) := Fin p ≃ {i : Fin v // i ∉ U}
abbrev Word (n : ℕ) := Fin n → Bool

/-- Pinned output coordinates are aliases of the raw input wires. -/
def complete (U : Pins v) (order : FreeOrder U p) (X : Word v) (w : Word p) : Word v :=
  fun i => if pinned : i ∈ U then X i else w (order.symm ⟨i, pinned⟩)

def freeWord {U : Pins v} (order : FreeOrder U p) (Y : Word v) : Word p :=
  fun j => Y (order j).val

theorem complete_freeWord {U : Pins v} (order : FreeOrder U p) {X Y : Word v}
    (pins : ∀ i ∈ U, Y i = X i) : complete U order X (freeWord order Y) = Y := by
  funext i
  by_cases pinned : i ∈ U
  · simpa only [complete, dite_eq_left pinned] using (pins i pinned).symm
  · simp [complete, freeWord, pinned]

theorem cmp_complete {U : Pins v} (order : FreeOrder U p) {select : Word v → Word p}
    (compiled : Cmp (Fin v) (Fin p) g select) :
    Cmp (Fin v) (Fin v) g (fun X => complete U order X (select X)) := by
  let ports (i : Fin v) : Fin v ⊕ Fin p :=
    if pinned : i ∈ U then Sum.inl i else Sum.inr (order.symm ⟨i, pinned⟩)
  have network := Cmp.comp compiled.keep (Cmp.wire ports)
  rw [Nat.add_zero] at network
  apply network.congr
  intro X i
  by_cases pinned : i ∈ U <;> simp [ports, complete, pinned]

/-- The abstract list semantics of the verifier, ordered by the binary address.
The list is used in the theorem and is unnecessary in the compiled circuit. -/
noncomputable def testsOf (U : Pins v) (F : Formula v m len) (order : FreeOrder U p)
    (X : Word v) : List Bool := by
  classical
  exact List.ofFn fun j : Fin (2 ^ p) =>
    decide (Satisfies U F X (complete U order X (ofValue p j.val)))

@[simp] theorem testsOf_length (U : Pins v) (F : Formula v m len) (order : FreeOrder U p)
    (X : Word v) : (testsOf U F order X).length = 2 ^ p := by
  simp [testsOf]

theorem passes_iff (U : Pins v) (F : Formula v m len) (order : FreeOrder U p)
    (X : Word v) (y : Word p) :
    passes (testsOf U F order X) (testsOf_length U F order X) y = true ↔
      Satisfies U F X (complete U order X y) := by
  classical
  simp [passes, testsOf, ofValue_value]

def feasible (U : Pins v) (F : Formula v m len) : Set (Word v) :=
  {X | ∃ Y, Satisfies U F X Y}

theorem testsOf_any_iff (U : Pins v) (F : Formula v m len) (order : FreeOrder U p)
    (X : Word v) : (testsOf U F order X).any id = true ↔ X ∈ feasible U F := by
  classical
  constructor
  · intro existsTest
    obtain ⟨bit, occurs, accepted⟩ := List.any_eq_true.mp existsTest
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (show bit ∈
      List.ofFn (fun j : Fin (2 ^ p) => decide (Satisfies U F X
        (complete U order X (ofValue p j.val)))) from occurs)
    rw [← hj] at accepted
    exact ⟨complete U order X (ofValue p j.val), of_decide_eq_true accepted⟩
  · rintro ⟨Y, sat⟩
    let y := freeWord order Y
    have hit : passes (testsOf U F order X) (testsOf_length U F order X) y = true :=
      (passes_iff U F order X y).mpr (by rwa [show complete U order X y = Y from complete_freeWord order sat.1])
    have belongs : passes (testsOf U F order X) (testsOf_length U F order X) y ∈
        testsOf U F order X := List.getElem_mem _
    exact List.any_eq_true.mpr ⟨_, belongs, hit⟩

theorem testsOf_tail_iff (U : Pins v) (F : Formula v m len) (order : FreeOrder U p)
    (X : Word v) (j : ℕ) : OrderedTailCut.tailExists (testsOf U F order X) j = true ↔
      ∃ y : Word p, j ≤ value y ∧ Satisfies U F X (complete U order X y) := by
  rw [OrderedTailCut.tailExists_true_iff]
  constructor
  · rintro ⟨i, lower, accepted⟩
    have inRange : i.val < 2 ^ p := by simpa using i.isLt
    let y := ofValue p i.val
    have atIndex : value y = i.val := value_ofValue inRange
    refine ⟨y, by rwa [atIndex], (passes_iff U F order X y).mp ?_⟩
    unfold passes
    simpa only [atIndex] using accepted
  · rintro ⟨y, lower, sat⟩
    refine ⟨⟨value y, by simpa using value_lt y⟩, lower, ?_⟩
    exact (passes_iff U F order X y).mpr sat

/-- The missing circuit in this statement is just one shared ordered cut.
There is no selector hypothesis. On all feasible pins, the output is a cover. -/
theorem sparseListOn_of_ordered_cut (U : Pins v) (F : Formula v m len)
    (order : FreeOrder U p) {κ : Type} {query : (κ → Bool) → Bool}
    (compiled : Cb κ g query) (wiring : κ → (Fin v ⊕ Bool) ⊕ Fin p)
    (before after : Word v → List (List Bool))
    {c : ∀ X : Word v,
      Fin ((schedule (before X) (testsOf U F order X) (after X)).length + 1) → LayeredWord 2 → Bool}
    (cut : ∀ X, LayeredGraphCut (graph (schedule (before X) (testsOf U F order X) (after X))) (c X))
    (address : ∀ X (y : Word p), query (Sum.elim (Sum.elim X id) y ∘ wiring) =
      c X (clearLayer (before X) (testsOf U F order X) (after X)
        ⟨value y, by rw [testsOf_length]; exact Nat.lt_succ_of_lt (value_lt y)⟩) (encode 1)) :
    ∃ f : Word v → Word v,
      SparseListOn U F (feasible U F) f (p*g+2+6*slots v len) := by
  obtain ⟨select, selectCircuit, sound⟩ := OrderedWitnessCut.cmp_witness_of_ordered_cuts
    compiled wiring before after (testsOf U F order) (testsOf_length U F order) cut address
  let f : Word v → Word v := fun X => complete U order X (select X)
  have sat (X : Word v) (possible : X ∈ feasible U F) : Satisfies U F X (f X) :=
    (passes_iff U F order X (select X)).mp
      (sound X ((testsOf_any_iff U F order X).mpr possible))
  obtain ⟨C, admitted, tap, evaluates⟩ := exists_admissible_taps_of_cmp (cmp_complete order selectCircuit)
  have fit : SelectorOn (feasible U F) f (p*g+2) := ⟨C, admitted, tap, fun X _ => evaluates X⟩
  exact ⟨f, bits_to_sparse_on sat fit⟩

/-- An indexed suffix-existence circuit supplies both the coherent cut and the
pinned sparse-cover circuit, without a prior witness selector. -/
theorem sparseListOn_of_ordered_tail (U : Pins v) (F : Formula v m len)
    (order : FreeOrder U p) {κ : Type} {query : (κ → Bool) → Bool}
    (compiled : Cb κ g query) (wiring : κ → (Fin v ⊕ Bool) ⊕ Fin p)
    (indexedTail : ∀ X (trial : Word p), query (Sum.elim (Sum.elim X id) trial ∘ wiring) = true ↔
      ∃ y : Word p, value trial ≤ value y ∧ Satisfies U F X (complete U order X y)) :
    ∃ f : Word v → Word v,
      SparseListOn U F (feasible U F) f (p*g+2+6*slots v len) := by
  let before := fun _ : Word v => ([] : List (List Bool))
  let after := fun _ : Word v => ([] : List (List Bool))
  have cut (X : Word v) := OrderedTailCut.scheduleCut_valid (before X) (testsOf U F order X) (after X)
  refine sparseListOn_of_ordered_cut U F order compiled wiring before after cut ?_
  intro X trial
  rw [OrderedTailCut.scheduleCut_clear, Bool.eq_iff_iff, testsOf_tail_iff]
  exact indexedTail X trial

end PEqualNP.SparseTriples.OrderedSparseWitnessBridge
