import MinPlusBooleanWireLift
import MonotoneThresholdComposition

namespace PEqualNP.ResolutionCover.MinPlus

open PEqualNP.Outside.L_meta_61135.Compiler (input)
open MonotoneReal (bitValue)
open scoped BigOperators

/-- Sum existing wire taps without rebuilding the circuit that supplies them. -/
theorem exists_min_plus_sum_taps {V : Type} {s : ℕ} (P : Circuit V s)
    (taps : List (Fin s)) (bounded : P.BoundedConstants 1) :
    ∃ (t : ℕ) (C : Circuit V t) (embed : Fin s → Fin t),
      t = s+1+taps.length ∧ C.BoundedConstants 1 ∧
      (∀ w i, C.eval w (embed i) = P.eval w i) ∧
      ∀ w, C.eval w C.output = (taps.map (P.eval w)).sum := by
  induction taps with
  | nil =>
    refine ⟨s+1, P.appendGate (.constant 0), Fin.castSucc, by simp, ?_, ?_, ?_⟩
    · apply P.boundedConstants_appendGate _ bounded
      simp
    · intro w i
      simp
    · intro w
      change (P.appendGate (.constant 0)).eval w (Fin.last s) = _
      simp
  | cons tap rest ih =>
    obtain ⟨t, Q, embed, size, unit, retains, total⟩ := ih
    let C := Q.appendGate (.add (embed tap) Q.output)
    refine ⟨t+1, C, fun i => (embed i).castSucc, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · apply Q.boundedConstants_appendGate _ unit
      simp
    · intro w i
      simpa only [C, Circuit.eval_appendGate_previous] using retains w i
    · intro w
      change C.eval w (Fin.last t) = _
      simp [C, retains, total]

/-- A value at most M is the sum of its M initial-segment threshold bits. -/
theorem sum_bitValue_of_thresholds {M v : ℕ} (b : Fin M → Bool) (cap : v ≤ M)
    (correct : ∀ j, b j = true ↔ j.val+1 ≤ v) :
    (∑ j, bitValue (b j)) = (v:ℝ) := by
  calc
    _ = ∑ j : Fin M, (if j.val < v then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases within : j.val < v
      · have hit : b j = true := (correct j).mpr within
        simp [bitValue, hit, within]
      · have miss : b j = false := Bool.eq_false_iff.mpr (fun h => within ((correct j).mp h))
        simp [bitValue, miss, within]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [Fin.card_filter_val_lt, min_eq_right cap]

-- This is the input stock used by MinPlusSliceWordLift, with one gate per
-- input and the two terminal constant taps.
private def thresholdInputWires (n : ℕ) : BitWires (Fin n) (n+2) where
  circuit := ⟨Fin.addCases (motive := fun i => Gate (Fin n) i.val)
    (fun i => .input i) (fun i => .constant i.val), Fin.natAdd n (0 : Fin 2)⟩
  zero := Fin.natAdd n (0 : Fin 2)
  one := Fin.natAdd n (1 : Fin 2)
  wires := List.ofFn (fun i : Fin n => i.castAdd 2) ++
    [Fin.natAdd n (0 : Fin 2), Fin.natAdd n (1 : Fin 2)]

private theorem thresholdInputWires_unit (n : ℕ) :
    (thresholdInputWires n).circuit.BoundedConstants 1 := by
  intro i c
  refine Fin.addCases (motive := fun j => (thresholdInputWires n).circuit.gates j = .constant c → c ≤ 1)
    ?_ ?_ i
  · intro j h
    simp [thresholdInputWires] at h
  · intro j h
    have equal : j.val = c := by simpa [thresholdInputWires] using h
    have bound := j.isLt
    omega

private theorem thresholdInputWires_const (n : ℕ) (w : Fin n → ℝ) (i : Fin 2) :
    (thresholdInputWires n).circuit.eval w (Fin.natAdd n i) = (i.val:ℝ) := by
  rw [Circuit.eval]
  simp [thresholdInputWires]

private theorem thresholdInputWires_eval_input {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    (thresholdInputWires n).circuit.eval w (i.castAdd 2) = w i := by
  rw [Circuit.eval]
  simp [thresholdInputWires]

private theorem thresholdInputWires_values {n : ℕ} (X : Fin n → Bool) :
    (thresholdInputWires n).values (fun i => bitValue (X i)) = (input X).map bitValue := by
  unfold BitWires.values
  simp only [thresholdInputWires, input, List.map_append, List.map_ofFn, Function.comp_def,
    List.map_cons, List.map_nil]
  change List.ofFn (fun i => (thresholdInputWires n).circuit.eval (fun j => bitValue (X j)) (i.castAdd 2)) ++
    [(thresholdInputWires n).circuit.eval (fun j => bitValue (X j)) (Fin.natAdd n 0),
     (thresholdInputWires n).circuit.eval (fun j => bitValue (X j)) (Fin.natAdd n 1)] = _
  simp [thresholdInputWires_eval_input, thresholdInputWires_const, bitValue]

/-- Exact monotone thresholds of a bounded natural value give one min-plus
circuit for the value on the promise. The inputs and output taps are shared. -/
theorem exists_min_plus_of_monotone_thresholds {n M a : ℕ}
    (P : (Fin n → Bool) → Prop) (F : (Fin n → Bool) → ℕ)
    (G : Fin M → (Fin n → Bool) → Bool)
    (fits : ∀ j, MonotoneDecides a (fun X => G j X = true))
    (cap : ∀ X, P X → F X ≤ M)
    (correct : ∀ X, P X → ∀ j, G j X = true ↔ j.val+1 ≤ F X) :
    ∃ (s : ℕ) (C : Circuit (Fin n) s),
      s ≤ n+3+M*(2*a+1) ∧ C.BoundedConstants 1 ∧
      ∀ X, P X → C.eval (fun i => bitValue (X i)) C.output = (F X:ℝ) := by
  obtain ⟨D, tap, fit, mono, _, evalBit⟩ := monotone_decides_shared G fits
  let W := thresholdInputWires n
  obtain ⟨t, Q, sizeQ, unitQ, constQ, evalQ⟩ :=
    exists_min_plus_literal_wires W D mono (thresholdInputWires_unit n)
  have initialZero (w : Fin n → ℝ) : W.circuit.eval w W.zero = 0 := by
    simpa [W, thresholdInputWires] using thresholdInputWires_const n w 0
  have initialOne (w : Fin n → ℝ) : W.circuit.eval w W.one = 1 := by
    simpa [W, thresholdInputWires] using thresholdInputWires_const n w 1
  let read (j : Fin M) := Q.wires.getD (tap j) Q.zero
  have readBit (X : Fin n → Bool) (j : Fin M) :
      Q.circuit.eval (fun i => bitValue (X i)) (read j) = bitValue (G j X) := by
    let w : Fin n → ℝ := fun i => bitValue (X i)
    have zeroQ : Q.circuit.eval w Q.zero = 0 := (constQ w).1.trans (initialZero w)
    change Q.circuit.eval w (Q.wires.getD (tap j) Q.zero) = _
    rw [Q.eval_read w zeroQ, evalQ w (input X) (initialZero w) (initialOne w)
      (thresholdInputWires_values X)]
    rw [show (0:ℝ) = bitValue false by simp [bitValue], List.getD_map, evalBit X j]
  obtain ⟨s, C, _, size, unit, _, sumOut⟩ :=
    exists_min_plus_sum_taps Q.circuit (List.ofFn read) unitQ
  refine ⟨s, C, ?_, unit, ?_⟩
  · simp only [List.length_ofFn] at size
    have lowerBound : D.size ≤ M*a := fit.2.2.2
    calc
      s = n+3+2*D.size+M := by omega
      _ ≤ n+3+2*(M*a)+M :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 lowerBound) _) _
      _ = _ := by ring
  · intro X legal
    rw [sumOut, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def, readBit]
    exact sum_bitValue_of_thresholds (fun j => G j X) (cap X legal) (correct X legal)

end PEqualNP.ResolutionCover.MinPlus
