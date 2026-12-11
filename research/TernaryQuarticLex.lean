import Mathlib

namespace PEqualNP.Research.TernaryQuarticLex

def ao (mode a b : Bool) : Bool := if mode then a || b else a && b

def bit (b : Bool) : ZMod 3 := if b then 1 else 0

theorem ao_polynomial (mode a b : Bool) :
    bit (ao mode a b) =
      bit a * bit b + bit mode * (bit a + bit b - 2 * bit a * bit b) := by
  cases mode <;> cases a <;> cases b <;> decide

def pad (phase orient : Bool) (colour : Fin 3) : Bool :=
  (colour.val + (phase ^^ orient).toNat) % 3 != 0

theorem pad_polynomial (phase orient : Bool) (colour : Fin 3) :
    bit (pad phase orient colour) =
      ((colour.val : ZMod 3) + bit orient + bit phase * (1 - 2 * bit orient)) ^ 2 := by
  cases phase <;> cases orient <;> fin_cases colour <;> decide

theorem neutral_pad (phase orient : Bool) : pad phase orient 0 = (phase ^^ orient) := by
  cases phase <;> cases orient <;> decide

theorem validation_test_false (colour : Fin 3) :
    (pad false false colour == false) = (colour == 0) := by
  fin_cases colour <;> decide

theorem validation_test_true (colour : Fin 3) :
    (pad false true colour == true) = (colour != 2) := by
  fin_cases colour <;> decide

@[ext] structure State where
  g : Bool
  u : Bool
  v : Bool
  deriving DecidableEq, Fintype

def word (x : State) : ℕ := 4 * x.g.toNat + 2 * x.u.toNat + x.v.toNat

def letter (phase orient : Bool) (colour : Fin 3) (x : State) : State :=
  if phase then
    ⟨ao orient x.g x.u, !orient, pad phase orient colour⟩
  else
    ⟨x.g, ao (!orient) x.u x.v, pad phase orient colour⟩

set_option maxRecDepth 6000 in
theorem letters_are_ordered :
    ∀ (phase orient : Bool) (colour : Fin 3) (x y : State),
      word x ≤ word y → word (letter phase orient colour x) ≤ word (letter phase orient colour y) := by
  decide

theorem active_carry (orient u v : Bool) :
    (ao (!orient) u v == orient) = ((u == orient) && (v == orient)) := by
  cases orient <;> cases u <;> cases v <;> decide

def advance (orient : Bool) (x : State) (colour : Fin 3) : State :=
  letter false orient colour x

def good (orient : Bool) (colour : Fin 3) : Bool := pad false orient colour == orient

theorem scan_top (orient : Bool) (x : State) (colours : List (Fin 3)) :
    (colours.foldl (advance orient) x).g = x.g := by
  induction colours generalizing x with
  | nil => rfl
  | cons a as ih => simpa [advance, letter] using ih (advance orient x a)

theorem scan_recurrence (orient : Bool) (x : State) (colours : List (Fin 3)) :
    let y := colours.foldl (advance orient) x
    ((y.u == orient) && (y.v == orient)) =
      ((x.u == orient) && (x.v == orient) && colours.all (good orient)) := by
  induction colours generalizing x with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.all_cons]
    rw [ih]
    change
      ((ao (!orient) x.u x.v == orient) && (pad false orient a == orient) &&
        as.all (good orient)) = _
    rw [active_carry]
    simp [good, Bool.and_assoc]

theorem scan_final_pad (orient : Bool) (x : State) (before : List (Fin 3)) :
    ((before ++ [0]).foldl (advance orient) x).v = orient := by
  simp [advance, letter, neutral_pad]

theorem scan_armed_at_latch (orient : Bool) (x : State) (before : List (Fin 3)) :
    (((before ++ [0]).foldl (advance orient) x).u == orient) =
      ((x.u == orient) && (x.v == orient) && before.all (good orient)) := by
  have h := scan_recurrence orient x (before ++ [0])
  dsimp only at h
  rw [scan_final_pad] at h
  simpa [good, neutral_pad] using h

theorem latch_writes (orient : Bool) (x : State) (c : Fin 3) :
    (letter true orient c x).g = if x.u == orient then orient else x.g := by
  rcases x with ⟨g, u, v⟩
  cases orient <;> cases u <;> cases g <;> rfl

theorem latch_reads_once (orient : Bool) (x : State) (c d : Fin 3) :
    (letter true orient d (letter true orient c x)).g = (letter true orient c x).g := by
  rw [latch_writes]
  cases orient <;> rfl

theorem latch_boundary (orient : Bool) (x : State) :
    (letter true orient 0 x).u = !orient ∧
      (letter true orient 0 x).v = !orient := by
  cases orient <;> decide +revert

theorem fold_latch_neutral (orient : Bool) (colours : List (Fin 3)) (x : State)
    (h : x.u = !orient) : (colours.foldl (fun x c => letter true orient c x) x).g = x.g := by
  induction colours generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, ih (letter true orient c x) rfl, latch_writes, h]
    cases orient <;> rfl

theorem entire_latch (orient : Bool) (middle : List (Fin 3)) (x : State) :
    ((0 :: (middle ++ [0])).foldl (fun x c => letter true orient c x) x) =
      letter true orient 0 x := by
  apply State.ext
  · rw [List.foldl_cons, fold_latch_neutral _ _ _ rfl]
  · rw [List.foldl_cons, List.foldl_append]
    rfl
  · rw [List.foldl_cons, List.foldl_append]
    rfl

def candidate (orient : Bool) (colours : List (Fin 3)) (x : State) : State :=
  letter true orient 0 ((colours ++ [0]).foldl (advance orient) x)

theorem candidate_effect (orient : Bool) (colours : List (Fin 3)) (x : State) :
    (candidate orient colours x).g =
      if (x.u == orient) && (x.v == orient) && colours.all (good orient)
      then orient else x.g := by
  rw [candidate, latch_writes, scan_armed_at_latch, scan_top]

theorem failed_candidate_normalizes (orient : Bool) (colours : List (Fin 3))
    (bad : colours.all (good orient) = false) (x : State) :
    candidate orient colours x = ⟨x.g, !orient, !orient⟩ := by
  have hg := candidate_effect orient colours x
  simp [bad] at hg
  have h := latch_boundary orient ((colours ++ [0]).foldl (advance orient) x)
  unfold candidate at *
  exact State.ext hg h.1 h.2

def runCandidates : Bool → List (List (Fin 3)) → State → State
  | _, [], x => x
  | orient, cs :: rest, x => runCandidates (!orient) rest (candidate orient cs x)

def lastWriter : Bool → List (List (Fin 3)) → Bool → Bool
  | _, [], g => g
  | orient, cs :: rest, g =>
    lastWriter (!orient) rest (if cs.all (good orient) then orient else g)

theorem alternating_candidate_trajectory (orient : Bool) (cs : List (List (Fin 3))) (x : State)
    (hU : x.u = orient) (hV : x.v = orient) :
    (runCandidates orient cs x).g = lastWriter orient cs x.g := by
  induction cs generalizing orient x with
  | nil => rfl
  | cons colours cs ih =>
    have nextShape := latch_boundary orient ((colours ++ [0]).foldl (advance orient) x)
    simp only [runCandidates, lastWriter]
    rw [ih (!orient) (candidate orient colours x) nextShape.1 nextShape.2, candidate_effect]
    simp [hU, hV]

end PEqualNP.Research.TernaryQuarticLex

#print axioms PEqualNP.Research.TernaryQuarticLex.ao_polynomial
#print axioms PEqualNP.Research.TernaryQuarticLex.pad_polynomial
#print axioms PEqualNP.Research.TernaryQuarticLex.letters_are_ordered
#print axioms PEqualNP.Research.TernaryQuarticLex.validation_test_false
#print axioms PEqualNP.Research.TernaryQuarticLex.validation_test_true
#print axioms PEqualNP.Research.TernaryQuarticLex.scan_armed_at_latch
#print axioms PEqualNP.Research.TernaryQuarticLex.latch_reads_once
#print axioms PEqualNP.Research.TernaryQuarticLex.entire_latch
#print axioms PEqualNP.Research.TernaryQuarticLex.failed_candidate_normalizes
#print axioms PEqualNP.Research.TernaryQuarticLex.alternating_candidate_trajectory
