import SignedBinaryMaxGates

namespace PEqualNP.SparsePartite.OneHot

open PEqualNP.MonotoneMatching.Cardinality
  (Holds holds_append holds_cons literal_exists_cons prefixCount
    prefixCount_succ prefixCount_last_eq_card literalCount literalCount_append)

variable {A : Type*} {m : Nat}

private def stepClauses (prev pick next : A) : List (List (A × Bool)) :=
  [[(prev, false), (next, true)], [(pick, false), (next, true)],
    [(next, false), (prev, true), (pick, true)], [(prev, false), (pick, false)]]

/-- The prefix starts false, ends true, and only a previously false prefix may advance. -/
def clauses (pick : Fin m → A) (seen : Fin (m+1) → A) : List (List (A × Bool)) :=
  [[(seen 0, false)], [(seen (Fin.last m), true)]] ++
    (List.finRange m).flatMap (fun i => stepClauses (seen i.castSucc) (pick i) (seen i.succ))

private def bitValue (b : Bool) : Nat := if b then 1 else 0

private theorem bitValue_injective : Function.Injective bitValue := by
  intro b c same
  cases b <;> cases c <;> simp_all [bitValue]

private theorem holds_step (Y : A → Bool) (prev pick next : A) :
    Holds Y (stepClauses prev pick next) ↔
      bitValue (Y next) = bitValue (Y prev) + bitValue (Y pick) := by
  simp only [stepClauses, holds_cons, literal_exists_cons]
  cases hprev : Y prev <;> cases hpick : Y pick <;> cases hnext : Y next <;>
    simp_all [Holds, bitValue]

private theorem holds_conditions (Y : A → Bool) (pick : Fin m → A) (seen : Fin (m+1) → A) :
    Holds Y (clauses pick seen) ↔ Y (seen 0) = false ∧ Y (seen (Fin.last m)) = true ∧
      ∀ j : Fin m, bitValue (Y (seen j.succ)) =
        bitValue (Y (seen j.castSucc)) + bitValue (Y (pick j)) := by
  have ends : Holds Y [[(seen 0, false)], [(seen (Fin.last m), true)]] ↔
      Y (seen 0) = false ∧ Y (seen (Fin.last m)) = true := by
    simp [Holds]
  have steps : Holds Y ((List.finRange m).flatMap
      (fun j => stepClauses (seen j.castSucc) (pick j) (seen j.succ))) ↔
      ∀ j : Fin m, bitValue (Y (seen j.succ)) =
        bitValue (Y (seen j.castSucc)) + bitValue (Y (pick j)) := by
    constructor
    · intro sat j
      apply (holds_step Y _ _ _).mp
      intro C hit
      exact sat C (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hit⟩)
    · intro step C hit
      obtain ⟨j, _, mem⟩ := List.mem_flatMap.mp hit
      exact (holds_step Y _ _ _).mpr (step j) C mem
  rw [clauses, holds_append, ends, steps, and_assoc]

private theorem decide_step (i j : Fin m) :
    bitValue (decide (i.val < j.succ.val)) =
      bitValue (decide (i.val < j.castSucc.val)) + bitValue (decide (j = i)) := by
  simp only [bitValue, decide_eq_true_eq, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
  split <;> split <;> split <;> omega

theorem holds_iff (Y : A → Bool) (pick : Fin m → A) (seen : Fin (m+1) → A) :
    Holds Y (clauses pick seen) ↔ ∃ i : Fin m,
      (∀ j, Y (pick j) = decide (j = i)) ∧
      (∀ p : Fin (m+1), Y (seen p) = decide (i.val < p.val)) := by
  rw [holds_conditions]
  constructor
  · rintro ⟨start, finish, steps⟩
    have count_prefix (p : Fin (m+1)) : bitValue (Y (seen p)) = prefixCount Y pick p := by
      induction p using Fin.induction with
      | zero => simp [start, bitValue]
      | succ j ih => rw [steps j, ih, prefixCount_succ, bitValue]
    let chosen := Finset.univ.filter (fun j : Fin m => Y (pick j) = true)
    have one : chosen.card = 1 := by
      change ((Finset.univ : Finset (Fin m)).filter (fun j => Y (pick j) = true)).card = 1
      rw [← prefixCount_last_eq_card Y pick, ← count_prefix (Fin.last m), finish]
      rfl
    obtain ⟨i, singleton⟩ := Finset.card_eq_one.mp one
    have exactPick (j : Fin m) : Y (pick j) = decide (j = i) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      have same : j ∈ chosen ↔ j ∈ ({i} : Finset (Fin m)) := by rw [singleton]
      simpa [chosen] using same
    refine ⟨i, exactPick, fun p => ?_⟩
    induction p using Fin.induction with
    | zero => simp [start]
    | succ j ih =>
      apply bitValue_injective
      rw [steps j, ih, exactPick j, decide_step i j]
  · rintro ⟨i, picks, prefixes⟩
    refine ⟨?_, ?_, fun j => ?_⟩
    · simpa using prefixes 0
    · simpa only [Fin.val_last, decide_eq_true i.isLt] using prefixes (Fin.last m)
    · simp only [prefixes, picks, decide_step]

private theorem steps_literal_count (pick : Fin m → A) (seen : Fin (m+1) → A)
    (js : List (Fin m)) :
    literalCount (js.flatMap (fun j => stepClauses (seen j.castSucc) (pick j) (seen j.succ))) =
      9*js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons, literalCount_append, ih]
    change 9 + 9*js.length = 9*(js.length+1)
    omega

theorem literal_count (pick : Fin m → A) (seen : Fin (m+1) → A) :
    ((clauses pick seen).map List.length).sum = 9*m+2 := by
  change literalCount (clauses pick seen) = _
  rw [clauses, literalCount_append, steps_literal_count, List.length_finRange]
  change 2 + 9*m = 9*m + 2
  omega

theorem clause_length_bounds (pick : Fin m → A) (seen : Fin (m+1) → A)
    (C : List (A × Bool)) (mem : C ∈ clauses pick seen) : 0 < C.length ∧ C.length ≤ 3 := by
  rcases List.mem_append.mp mem with endMem | stepMem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at endMem
    rcases endMem with same | same <;> subst C <;> norm_num
  · obtain ⟨j, _, hit⟩ := List.mem_flatMap.mp stepMem
    simp only [stepClauses, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with same | same | same | same <;> subst C <;> norm_num

theorem clause_length_le (pick : Fin m → A) (seen : Fin (m+1) → A)
    (C : List (A × Bool)) (mem : C ∈ clauses pick seen) : C.length ≤ 3 :=
  (clause_length_bounds pick seen C mem).2

end PEqualNP.SparsePartite.OneHot
