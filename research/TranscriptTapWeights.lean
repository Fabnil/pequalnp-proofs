import CalibratedTripleCut
import FreezeNotCode

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit Gate lineDegreeGateOpDecEq)
open PEqualNP.NotBracket (notCount)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

attribute [local instance] lineDegreeGateOpDecEq

namespace NotTranscript

/-- The first NOT input has the most significant weight. -/
def transcriptWeight (r : ℕ) (i : Fin r) : ℕ := 2^(r-1-i.val)

@[simp] theorem transcriptWeight_zero (r : ℕ) :
    transcriptWeight (r+1) 0 = 2^r := by simp [transcriptWeight]

@[simp] theorem transcriptWeight_succ {r : ℕ} (i : Fin r) :
    transcriptWeight (r+1) i.succ = transcriptWeight r i := by
  unfold transcriptWeight
  congr 1
  simp only [Fin.val_succ]
  omega

theorem transcriptRank_eq_sum (bits : List Bool) :
    transcriptRank bits = ∑ i : Fin bits.length, transcriptWeight bits.length i * (bits.get i).toNat := by
  induction bits with
  | nil => simp [transcriptRank]
  | cons b bits ih =>
    simp only [transcriptRank, List.length_cons, Fin.sum_univ_succ, transcriptWeight_zero,
      transcriptWeight_succ, List.get_cons_zero, List.get_cons_succ', ← ih]
    rw [Nat.mul_comm b.toNat]

theorem transcriptRank_eq_sum_of_length {bits : List Bool} {r : ℕ} (size : bits.length = r) :
    transcriptRank bits = ∑ i : Fin r, transcriptWeight r i * (bits.get (Fin.cast size.symm i)).toNat := by
  subst r
  exact transcriptRank_eq_sum bits

theorem transcriptWeight_sum (r : ℕ) : (∑ i : Fin r, transcriptWeight r i) = 2^r-1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    simp only [transcriptWeight_zero, transcriptWeight_succ, ih, pow_succ]
    have positive : 0 < (2:ℕ)^r := by positivity
    omega

private theorem frozenProbes_of_actual (gs : List Gate) (x : List Bool) :
    (frozenTranscript gs x (actualTranscript gs x)).1 = actualTranscript gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    by_cases neg : g.op = .not
    · simp [actualTranscript, frozenTranscript, neg, gateValue_of_not g x neg, ih]
    · simp [actualTranscript, frozenTranscript, neg, ih]

/-- Meet each NOT input at its actual final wire address, using the
designated false wire when a NOT has no input. -/
theorem actualTranscript_eq_map_notInputPorts {gs : List Gate} {x : List Bool} {fallback : ℕ}
    (back : ReadsBack x.length ⟨gs,0⟩) (live : fallback < x.length)
    (low : x.getD fallback false = false) (out : ℕ) :
    actualTranscript gs x =
      (notInputPorts gs fallback).map (fun i => ((Circuit.mk gs out).wires x).getD i false) := by
  have observed := frozenTranscript_probes back live low (actualTranscript gs x)
  rw [frozen_wires_of_transcript_eq gs x (actualTranscript gs x) rfl out,
    frozenProbes_of_actual] at observed
  exact observed.symm

end NotTranscript

open NotTranscript

variable {n s t : ℕ}

private theorem notInputPorts_len (C : Circuit) (n : ℕ) :
    (notInputPorts C.gates n).length = notCount C :=
  (notInputPorts_length C.gates n).trans (gateCount_eq_notCount C)

def transcriptTapPort (n : ℕ) (C : Circuit) (i : Fin (notCount C)) : ℕ :=
  (notInputPorts C.gates n).get (Fin.cast (notInputPorts_len C n).symm i)

theorem transcriptTapPort_live {C : Circuit} (fit : Admissible n s C) (i : Fin (notCount C)) :
    transcriptTapPort n C i < n+2+C.gates.length :=
  notInputPorts_valid fit.2.1 (by omega : n<n+2) _ (List.mem_iff_get.mpr ⟨_, rfl⟩)

private theorem actualTranscript_len (C : Circuit) (X : Fin n → Bool) :
    (actualTranscript C.gates (input X)).length = notCount C :=
  (actualTranscript_length C.gates (input X)).trans (gateCount_eq_notCount C)

theorem transcriptBit_eq_wire {C : Circuit} (fit : Admissible n s C) (X : Fin n → Bool)
    (i : Fin (notCount C)) :
    (actualTranscript C.gates (input X)).get (Fin.cast (actualTranscript_len C X).symm i) =
      (C.wires (input X)).getD (transcriptTapPort n C i) false := by
  let bits := actualTranscript C.gates (input X)
  let ports := notInputPorts C.gates n
  let read := fun w => (C.wires (input X)).getD w false
  have inputLength : (input X).length = n+2 := by simp [input]
  have back : ReadsBack (input X).length ⟨C.gates,0⟩ := by
    rw [inputLength]
    exact fit.2.1
  have low : (input X).getD n false = false := by
    unfold input
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.sub_self]
    rfl
  have trace : bits = ports.map read :=
    actualTranscript_eq_map_notInputPorts back (by omega) low C.output
  have point := congrArg (fun L : List Bool => L.getD i.val false) trace
  have atBits : i.val < bits.length := by
    change i.val < (actualTranscript C.gates (input X)).length
    rw [actualTranscript_len]
    exact i.isLt
  have atPorts : i.val < ports.length := by
    change i.val < (notInputPorts C.gates n).length
    rw [notInputPorts_len]
    exact i.isLt
  change bits.getD i.val false = (ports.map read).getD i.val false at point
  rw [List.getD_eq_getElem bits false atBits,
    List.getD_eq_getElem (ports.map read) false (by simpa using atPorts),
    List.getElem_map] at point
  simpa only [transcriptTapPort, List.get_eq_getElem, Fin.val_cast] using point

theorem notTranscriptRank_eq_taps {C : Circuit} (fit : Admissible n s C) (X : Fin n → Bool) :
    notTranscriptRank n C X = ∑ i : Fin (notCount C),
      transcriptWeight (notCount C) i * ((C.wires (input X)).getD (transcriptTapPort n C i) false).toNat := by
  unfold notTranscriptRank
  rw [transcriptRank_eq_sum_of_length (actualTranscript_len C X)]
  apply Finset.sum_congr rfl
  intro i _
  rw [transcriptBit_eq_wire fit X i]

abbrev TripleTranscriptTap (D : Fin 3 → Circuit) := Σ j : Fin 3, Fin (notCount (D j))

def tripleTapWeight (D : Fin 3 → Circuit) (k : TripleTranscriptTap D) : ℕ :=
  transcriptWeight (notCount (D k.1)) k.2

theorem tripleTapWeight_pos (D : Fin 3 → Circuit) (k : TripleTranscriptTap D) :
    0 < tripleTapWeight D k := by
  unfold tripleTapWeight transcriptWeight
  positivity

def tripleTapValue (D : Fin 3 → Circuit) (k : TripleTranscriptTap D) (X : Fin n → Bool) : Bool :=
  ((D k.1).wires (input X)).getD (transcriptTapPort n (D k.1) k.2) false

theorem tripleTranscriptSum_eq_taps (D : Fin 3 → Circuit)
    (fit : ∀ j, Admissible n s (D j)) (X : Fin n → Bool) :
    tripleTranscriptSum D X = ∑ k : TripleTranscriptTap D, tripleTapWeight D k * (tripleTapValue D k X).toNat := by
  rw [tripleTranscriptSum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  exact notTranscriptRank_eq_taps (fit j) X

theorem tripleTapWeight_sum (D : Fin 3 → Circuit) :
    (∑ k : TripleTranscriptTap D, tripleTapWeight D k) = ∑ j, (2^notCount (D j)-1) := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => transcriptWeight_sum (notCount (D j))

theorem tripleTapWeight_sum_le (D : Fin 3 → Circuit) (limit : ∀ j, notCount (D j) ≤ t) :
    (∑ k : TripleTranscriptTap D, tripleTapWeight D k) ≤ 3*(2^t-1) := by
  rw [tripleTapWeight_sum]
  calc
    _ ≤ ∑ _ : Fin 3, (2^t-1) := Finset.sum_le_sum fun j _ =>
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (limit j)) 1
    _ = _ := by simp

end PEqualNP.ResolutionCover.SliceComparator
