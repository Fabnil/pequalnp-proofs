import PEqualNP.Outside.L_lib_1196

namespace PEqualNP.ResolutionCover.SliceComparator.SharedSignalInversion

open PEqualNP.Outside.L_lib_1196
open DervishBuild1196 (Build)
open DervishBuild1196.Build (Read Ext read_persist sortKit)
open DervishWire1196 (taps_of_indexed)

/-- One Fischer inverter serves any bundle of signals already present in a
shared circuit, including clock parameters and state thresholds together. -/
theorem invert_stock {X : Type} {w k r : ℕ} {input : X → List Bool}
    (inputLength : ∀ x, (input x).length = w) (budget : k < 2 ^ r)
    (stock : Build w) (zeroPort : ℕ) (zeroRead : Read input stock zeroPort (fun _ => false))
    (signal : Fin k → X → Bool) (port : Fin k → ℕ)
    (reads : ∀ j, Read input stock (port j) (signal j)) :
    ∃ (out : Build w) (negative : Fin k → ℕ), Ext stock out ∧
      out.cost ≤ stock.cost + 3*k^2+k ∧ out.nots ≤ stock.nots+r ∧
      ∀ j, Read input out (negative j) (fun x => !(signal j x)) := by
  classical
  let kit := sortKit (input := input) inputLength
  let bits : List (X → Bool) := List.ofFn signal
  have length : bits.length = k := List.length_ofFn
  have value (j : Fin k) : bits.getD j.val (fun _ => false) = signal j := by
    simp [bits, List.getD_eq_getElem?_getD, j.isLt]
  have initial : Sort1196.Taps kit stock bits := by
    apply taps_of_indexed
    intro i within
    let j : Fin k := ⟨i, by simpa only [length] using within⟩
    refine ⟨port j, ?_⟩
    change Read input stock (port j) (bits.getD j.val (fun _ => false))
    rw [value j]
    exact reads j
  obtain ⟨sorted, sortedExt, sortedTaps, sortedCost, sortedNots, restore⟩ :=
    Sort1196.build_sort kit stock bits initial
  obtain ⟨thresholds, thresholdRead⟩ := Sort1196.threshold_taps kit 0 sortedTaps
  have weightBound (x : X) : Sort1196.weight bits x ≤ k :=
    (Sort1196.weight_bound bits x).trans_eq length
  have levels (j : ℕ) (within : j < k) :
      Read input sorted (thresholds j) (fun x => Unary1196Fold.thresh (Sort1196.weight bits x) j) :=
    thresholdRead j (by simpa only [length] using within)
  obtain ⟨inverted, inverse, invertedExt, invertedCost, invertedNots, inverseRead⟩ :=
    Unary1196Fold.invert inputLength r k budget (Sort1196.weight bits) weightBound
      sorted zeroPort (read_persist inputLength sortedExt zeroRead) thresholds levels
  have orderReversed : Sort1196.Taps kit inverted (Sort1196.negs (Sort1196.sortF bits)) := by
    apply taps_of_indexed
    intro j within
    have before : j < bits.length := by
      simpa [Sort1196.negs, Sort1196.sorted_length] using within
    have sortedBefore : j < (Sort1196.sortF bits).length := by
      simpa only [Sort1196.sorted_length] using before
    refine ⟨inverse j, ?_⟩
    rw [Sort1196.negs_getD _ _ sortedBefore, Sort1196.get_threshold bits j before]
    exact inverseRead j (by simpa only [length] using before)
  obtain ⟨out, outExt, outTaps, outCost, outNots⟩ := restore inverted invertedExt orderReversed
  have outputs (i : Fin k) : ∃ negative, Read input out negative (fun x => !(signal i x)) := by
    have within : i.val < bits.length := by simp [length]
    obtain ⟨negative, read⟩ :=
      Sort1196.Taps.at kit outTaps i.val (by simpa [Sort1196.negs] using within)
    change Read input out negative _ at read
    rw [Sort1196.negs_getD _ _ within, value i] at read
    exact ⟨negative, read⟩
  choose negative result using outputs
  change sorted.cost ≤ stock.cost + bits.length*(bits.length-1) at sortedCost
  change sorted.nots = stock.nots at sortedNots
  change out.cost ≤ inverted.cost + 2*(bits.length*(bits.length-1)) at outCost
  change out.nots = inverted.nots at outNots
  rw [length] at sortedCost outCost
  have total := Upper1196Unary.sorting_unsorting_budget k
  rw [Nat.mul_assoc 3] at total
  refine ⟨out, negative, (sortedExt.trans invertedExt).trans outExt, ?_, ?_, result⟩
  · omega
  · omega

end PEqualNP.ResolutionCover.SliceComparator.SharedSignalInversion
