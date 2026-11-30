import CanonicalGuard
import FiniteScan

namespace PEqualNP.PaddedClique.GuardCircuit

open PEqualNP.Outside.L_lib_823
open CanonicalGuard FiniteScan

private theorem cb_wf (n : ℕ) :
    Cb (Fin n) ((n+1)*stepCost WellFormed.WS) (fun x => WellFormed.wfB (List.ofFn x)) := by
  have read := Cb.var (Fin.last n, WellFormed.WS.a)
  have final := Cb.comp (cmp_prefixes n WellFormed.wfD .a) read
  apply Cb.congr (by simpa only [Nat.add_zero] using final)
  intro x
  have all : (List.ofFn x).length ≤ n := by simp
  simp [before, oneHot, WellFormed.wfB, List.take_of_length_le all, eq_comm]

abbrev WidthState := Option (Fin 4 × Option Bool)

private def widthStep : WidthState → Bool → WidthState
  | none, _ => none
  | some (i, none), b => some (i, some b)
  | some (i, some true), _ => some (i, none)
  | some (_, some false), false => some (0, none)
  | some (i, some false), true =>
    if h : i.val < 3 then some (⟨i.val+1, by omega⟩, none) else none

private def widthClosed (state : WidthState) : Bool :=
  decide (∃ i : Fin 4, state = some (i, none))

@[simp] private theorem width_dead (word : List Bool) :
    word.foldl widthStep none = none := by
  induction word with
  | nil => rfl
  | cons b tail ih => simp [widthStep, ih]

private theorem width_run : ∀ (word : List Bool) (i : Fin 4),
    widthClosed (word.foldl widthStep (some (i, none))) = Width.wt i.val word
  | [], i => by simp [widthClosed, Width.wt]
  | [b], i => by cases b <;> simp [widthClosed, widthStep, Width.wt]
  | true :: b :: tail, i => by
    simpa only [List.foldl_cons, widthStep, Width.wt] using width_run tail i
  | false :: false :: tail, _ => by
    simpa only [List.foldl_cons, widthStep, Width.wt, Fin.val_zero] using width_run tail (0 : Fin 4)
  | false :: true :: tail, i => by
    by_cases add : i.val < 3
    · simpa [widthStep, Width.wt, add] using width_run tail ⟨i.val+1, by omega⟩
    · simp [widthStep, Width.wt, widthClosed, add]

private theorem cb_width (n : ℕ) :
    Cb (Fin n) ((n+1)*stepCost WidthState+5) (fun x => Width.wt 0 (List.ofFn x)) := by
  have ending (i : Fin 4) :
      Cb (Fin (n+1) × WidthState) 0 (fun v => v (Fin.last n, some (i, none))) :=
    Cb.var (Fin.last n, some (i, none))
  have compiled := Cb.comp (cmp_prefixes n widthStep (some (0, none))) (Cb.bigOr ending)
  apply Cb.congr (by simpa using compiled)
  intro x
  have exactWidth : widthClosed ((List.ofFn x).foldl widthStep (some (0, none))) =
      Width.wt 0 (List.ofFn x) := width_run (List.ofFn x) (0 : Fin 4)
  rw [← exactWidth]
  rw [Bool.eq_iff_iff]
  simp only [widthClosed, oneHot, before, List.take_of_length_le (by simp :
    (List.ofFn x).length ≤ n), decide_eq_true_eq]
  constructor <;> rintro ⟨i, h⟩ <;> exact ⟨i, h.symm⟩

/-- Canonical width-three CNF words can be recognized at linear gate cost. -/
theorem cb_valid (n : ℕ) :
    Cb (Fin n) ((n+1)*(stepCost WellFormed.WS+stepCost WidthState)+6)
      (fun x => CanonicalGuard.valid (List.ofFn x)) := by
  refine Cb.mono (Cb.and (cb_wf n) (cb_width n)) ?_
  rw [Nat.mul_add]
  omega

end PEqualNP.PaddedClique.GuardCircuit
