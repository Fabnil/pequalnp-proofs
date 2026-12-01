import SharedSignalInversion
import StateBandAssembly

namespace PEqualNP.ResolutionCover.SliceComparator.StateBandParameters

open PEqualNP.Outside.L_lib_1196.DervishBuild1196 (Build)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196.Build (Read Ext read_persist)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cb)
open MinPlus (shared_read_constant)
open scoped BigOperators

variable {n m h k g r : ℕ}

private theorem input_length (X : Word n) : (input X).length = n + 2 := by
  simp [input]

/-- Reuse one inverter for the h parameters and the k nonconstant upper
thresholds of k+1 bands. Only this inverter adds NOT gates. -/
theorem append_state_band_cut {f : Word m → Word h → Bool}
    (stock : Build (n + 2)) (source : Cb (Fin (m + h)) g (combined f))
    (base width : Fin (k + 1) → ℕ) (room : ∀ j, base j + width j ≤ m)
    (last : base (Fin.last k) + width (Fin.last k) = m)
    (mono : ∀ j, StateBandMonotone (base j) (width j) f)
    (cover : ∀ x : Word m, ∃ j, OnHammingBand (base j) (width j) x)
    (state : Word n → Word m) (parameters : Word n → Word h)
    (statePort : Fin m → ℕ) (paramPort : Fin h → ℕ) (thresholdPort : Fin k → ℕ)
    (stateRead : ∀ i, Read input stock (statePort i) (fun X => state X i))
    (paramRead : ∀ i, Read input stock (paramPort i) (fun X => parameters X i))
    (thresholdRead : ∀ i, Read input stock (thresholdPort i) (fun X =>
      decide (base i.castSucc + width i.castSucc < hammingWeight (state X))))
    (count : k + h < 2 ^ r) :
    ∃ (out : Build (n + 2)) (port : ℕ), Ext stock out ∧
      out.cost ≤ stock.cost + (3*(k+h)^2+(k+h)) +
        (∑ j, bandGateBudget (m+h+h) (width j) (g+4*h+4)) + 2*(k+1) ∧
      out.nots ≤ stock.nots + r ∧ Read input out port (fun X => f (state X) (parameters X)) := by
  let upperTest (i : Fin (k + 1)) (X : Word n) : Bool :=
    decide (base i + width i < hammingWeight (state X))
  let signals : Fin (k + h) → Word n → Bool :=
    Fin.addCases (fun j : Fin k => upperTest j.castSucc) (fun j X => parameters X j)
  let ports : Fin (k + h) → ℕ := Fin.addCases thresholdPort paramPort
  have wires (j : Fin (k + h)) : Read input stock (ports j) (signals j) := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa only [ports, signals, Fin.addCases_left, upperTest] using thresholdRead i
    · intro i
      simpa only [ports, signals, Fin.addCases_right] using paramRead i
  obtain ⟨inverse, inv, ext, small, nots, invRead⟩ :=
    SharedSignalInversion.invert_stock input_length count stock n
      (shared_read_constant stock false) signals ports wires
  let negParam (i : Fin h) : ℕ := inv (Fin.natAdd k i)
  let rails : Fin (m + h + h) → ℕ := Fin.addCases (Fin.addCases statePort paramPort) negParam
  have readRails (j : Fin (m + h + h)) :
      Read input inverse (rails j) (fun X => encode (state X) (parameters X) j) := by
    refine Fin.addCases ?_ ?_ j
    · intro left
      refine Fin.addCases ?_ ?_ left
      · intro i
        simpa only [rails, encode, Fin.addCases_left] using
          read_persist input_length ext (stateRead i)
      · intro i
        simpa only [rails, encode, Fin.addCases_left, Fin.addCases_right] using
          read_persist input_length ext (paramRead i)
    · intro i
      simpa only [rails, encode, Fin.addCases_right, negParam, signals] using
        invRead (Fin.natAdd k i)
  let negThreshold (i : Fin (k + 1)) : ℕ :=
    if prior : i.val < k then inv ((⟨i.val, prior⟩ : Fin k).castAdd h) else n + 1
  have readUpper (i : Fin (k + 1)) :
      Read input inverse (negThreshold i) (fun X => !(upperTest i X)) := by
    by_cases prior : i.val < k
    · have ii : (⟨i.val, prior⟩ : Fin k).castSucc = i := Fin.ext rfl
      simpa only [negThreshold, dite_eq_left prior, signals, Fin.addCases_left, ii] using
        invRead ((⟨i.val, prior⟩ : Fin k).castAdd h)
    · have final : i = Fin.last k := by
        apply Fin.ext
        change i.val = k
        have bound := i.isLt
        omega
      have test : (fun X => !(upperTest i X)) = (fun _ => true) := by
        funext X
        have weight : hammingWeight (state X) ≤ m :=
          (Finset.card_filter_le _ _).trans_eq (by simp)
        simp [upperTest, final, last, not_lt_of_ge weight]
      simpa only [negThreshold, dite_eq_right prior, test, Bool.toNat_true] using shared_read_constant inverse true
  obtain ⟨out, port, doneExt, doneCost, doneNots, result⟩ :=
    append_state_band_cut_of_rails inverse f source base width room mono cover
      state parameters rails readRails negThreshold readUpper
  refine ⟨out, port, ext.trans doneExt, ?_, ?_, result⟩
  · exact doneCost.trans (by omega)
  · exact doneNots.trans_le nots

end PEqualNP.ResolutionCover.SliceComparator.StateBandParameters
