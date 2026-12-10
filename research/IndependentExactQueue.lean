import Mathlib

namespace IndependentExactQueue

def feedback (j u v d e c b tail : Bool) : Bool :=
  j ^^ (u && c) ^^ (v && b) ^^ (d && c && b) ^^ ((b ^^ !e) && tail)

theorem canonicalCoefficients (j u v d e total : Bool) :
    feedback j u v d e false (!e) false = feedback j u v d e (!e) e false →
    feedback j u v d e true (!e) false = feedback j u v d e (!e) e total →
    u = (total ^^ (d && !e)) ∧ v = ((total ^^ d) && !e) := by
  cases j <;> cases u <;> cases v <;> cases d <;> cases e <;> cases total <;> decide

theorem activeControl (j d e total c tail : Bool) :
    feedback j (total ^^ (d && !e)) ((total ^^ d) && !e) d e c e tail =
      (j ^^ ((total ^^ d) && c) ^^ tail) := by
  cases j <;> cases d <;> cases e <;> cases total <;> cases c <;> cases tail <;> decide

def reflect (i : Fin 4) : Fin 4 := ⟨3 - i.val, by omega⟩

def ordinaryZero (left right : Bool) (i : Fin 4) : Fin 4 :=
  if left && (i == 2) then 1 else if right && (i == 3) then 2 else i

def ordinary (phase left right : Bool) (i : Fin 4) : Fin 4 :=
  if phase then reflect (ordinaryZero left right (reflect i)) else ordinaryZero left right i

def resetZero (i : Fin 4) : Fin 4 := if i = 3 then 2 else 1

def reset (phase : Bool) (i : Fin 4) : Fin 4 :=
  if phase then reflect (resetZero (reflect i)) else resetZero i

abbrev middle (i : Fin 4) : Prop := i = 1 ∨ i = 2

theorem ordinaryMiddle (phase left right : Bool) (i : Fin 4) :
    middle i → middle (ordinary phase left right i) := by
  fin_cases i <;> cases phase <;> cases left <;> cases right <;> decide

theorem resetMiddle (phase : Bool) (i : Fin 4) : middle (reset phase i) := by
  fin_cases i <;> cases phase <;> decide

theorem resetConstant (phase : Bool) (i : Fin 4) :
    middle i → reset phase i = reset phase 1 := by
  fin_cases i <;> cases phase <;> decide

def evaluateOrdinary : List (Bool × Bool × Bool) → Fin 4 → Fin 4
  | [], i => i
  | (phase, left, right) :: letters, i => evaluateOrdinary letters (ordinary phase left right i)

theorem evaluateOrdinaryMiddle (letters : List (Bool × Bool × Bool)) (i : Fin 4)
    (hi : middle i) : middle (evaluateOrdinary letters i) := by
  induction letters generalizing i with
  | nil => exact hi
  | cons letter letters ih =>
    rcases letter with ⟨phase, left, right⟩
    exact ih _ (ordinaryMiddle phase left right i hi)

theorem consecutiveResets (first last : Bool) (between : List (Bool × Bool × Bool))
    (i : Fin 4) :
    reset last (evaluateOrdinary between (reset first i)) = reset last 1 := by
  exact resetConstant last _ (evaluateOrdinaryMiddle between _ (resetMiddle first i))

#print axioms canonicalCoefficients
#print axioms activeControl
#print axioms consecutiveResets

end IndependentExactQueue
