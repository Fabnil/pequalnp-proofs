import Mathlib

namespace PEqualNP.Research.CubicSeamMoves

def colour (x : ℤ) : Bool := decide (x % 4 = 1 ∨ x % 4 = 2) ^^ decide (0 ≤ x)

def step (letter : Fin 4) (x : ℤ) : ℤ :=
  let y := x - (colour x == letter.val.testBit 1).toNat
  y + (colour y == letter.val.testBit 0).toNat

def run : List (Fin 4) → ℤ → ℤ
  | [], x => x
  | a :: w, x => run w (step a x)

private theorem step_bound (a : Fin 4) (x : ℤ) :
    x - 1 ≤ step a x ∧ step a x ≤ x + 1 := by
  unfold step
  dsimp only
  have h₁ := Bool.toNat_le (colour x == a.val.testBit 1)
  have h₂ := Bool.toNat_le (colour (x - ((colour x == a.val.testBit 1).toNat : ℤ)) == a.val.testBit 0)
  omega

private theorem colour_shift (x k : ℤ) (h : (0 ≤ x + 4*k) ↔ (0 ≤ x)) :
    colour (x + 4*k) = colour x := by
  have h₁ : (x + 4*k) % 4 = x % 4 := by omega
  simp [colour, h₁, h]

def sameHalf (n : ℤ) (x y : ℤ) : Prop :=
  (x + n < 0 ∧ y + n < 0) ∨ (0 ≤ x - n ∧ 0 ≤ y - n)

private theorem step_shift (a : Fin 4) (x k : ℤ) (h : sameHalf 1 x (x+4*k)) :
    step a (x+4*k) = step a x + 4*k := by
  have c₀ : colour (x+4*k) = colour x := colour_shift x k (by
    rcases h with h | h <;> omega)
  unfold step
  rw [c₀]
  generalize ((colour x == a.val.testBit 1)) = b
  have ac : x + 4*k - (b.toNat : ℤ) = x - (b.toNat : ℤ) + 4*k := by omega
  have c₁ : colour (x - (b.toNat : ℤ) + 4*k) = colour (x - (b.toNat : ℤ)) :=
    colour_shift _ _ (by cases b <;> simp <;> rcases h with h | h <;> omega)
  dsimp only
  rw [ac, c₁]
  omega

theorem run_shift (w : List (Fin 4)) (x k : ℤ) (h : sameHalf w.length x (x+4*k)) :
    run w (x+4*k) = run w x + 4*k := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have hstep : sameHalf 1 x (x+4*k) := by
      rcases h with h | h <;> simp [sameHalf] at * <;> omega
    have hs := step_shift a x k hstep
    have h₀ := step_bound a x
    have h₁ := step_bound a (x+4*k)
    simp only [run, hs]
    apply ih
    rcases h with h | h <;> simp [sameHalf] at * <;> omega

def start0 (j : ℤ) : ℤ := if j ≤ 0 then 4*j-1 else 4*j-3
def start1 (j : ℤ) : ℤ := start0 j + (if j = 0 then 1 else 2)
def rep (second : Bool) (j : ℤ) : ℤ := if second then start1 j else start0 j

private theorem rep_left (second : Bool) (j shift : ℤ) (h₀ : j ≤ -6)
    (h₁ : -1 ≤ shift) (h₂ : shift ≤ 1) :
    rep second (j+shift) = rep second (-6+shift) + 4*(j+6) := by
  have hj : j+shift ≤ -5 := by omega
  have hs : -6+shift ≤ -5 := by omega
  cases second <;> simp [rep, start0, start1, show j+shift ≤ 0 by omega,
    show -6+shift ≤ 0 by omega, show j+shift ≠ 0 by omega, show -6+shift ≠ 0 by omega] <;> omega

private theorem rep_right (second : Bool) (j shift : ℤ) (h₀ : 6 ≤ j)
    (h₁ : -1 ≤ shift) (h₂ : shift ≤ 1) :
    rep second (j+shift) = rep second (6+shift) + 4*(j-6) := by
  have hj : 5 ≤ j+shift := by omega
  have hs : 5 ≤ 6+shift := by omega
  cases second <;> simp [rep, start0, start1, show ¬j+shift ≤ 0 by omega,
    show ¬6+shift ≤ 0 by omega, show j+shift ≠ 0 by omega, show 6+shift ≠ 0 by omega] <;> omega

private theorem rep_small (second : Bool) (j : ℤ) (h : j ≤ -5) : rep second j ≤ -19 := by
  cases second <;> simp [rep, start0, start1, show j ≤ 0 by omega, show j ≠ 0 by omega] <;> omega

private theorem rep_large (second : Bool) (j : ℤ) (h : 5 ≤ j) : 17 ≤ rep second j := by
  cases second <;> simp [rep, start0, start1, show ¬j ≤ 0 by omega, show j ≠ 0 by omega] <;> omega

/-- An exact map on this full two-sided chain follows from the bounded integer window:
past its ends each pair step translates with the uniform four-periodic tail. -/
theorem rep_table (w : List (Fin 4)) (hw : w.length ≤ 4) (a b : Bool)
    (inShift outShift exception exceptionShift : ℤ)
    (ha : -1 ≤ inShift ∧ inShift ≤ 1) (hb : -1 ≤ outShift ∧ outShift ≤ 1)
    (hc : -1 ≤ exception ∧ exception ≤ 1)
    (check : ∀ j : Fin 13,
      run w (rep a ((j.val : ℤ)-6+inShift)) =
        rep b ((j.val : ℤ)-6+(if (j.val : ℤ)-6 = exception then exceptionShift else outShift)))
    (j : ℤ) :
    run w (rep a (j+inShift)) =
      rep b (j+(if j = exception then exceptionShift else outShift)) := by
  by_cases hl : j < -6
  · have checker := check (0 : Fin 13)
    have hx : (-6 : ℤ) ≠ exception := by omega
    norm_num at checker
    rw [ite_eq_right (show j ≠ exception by omega), rep_left a j inShift (by omega) ha.1 ha.2,
      rep_left b j outShift (by omega) hb.1 hb.2]
    rw [run_shift]
    · rw [ite_eq_right hx] at checker
      omega
    · left
      have h₀ := rep_small a (-6+inShift) (by omega)
      have h₁ : (w.length : ℤ) ≤ 4 := by exact_mod_cast hw
      omega
  by_cases hr : 6 < j
  · have checker := check (12 : Fin 13)
    have hx : (6 : ℤ) ≠ exception := by omega
    norm_num at checker
    rw [ite_eq_right (show j ≠ exception by omega), rep_right a j inShift (by omega) ha.1 ha.2,
      rep_right b j outShift (by omega) hb.1 hb.2]
    rw [run_shift]
    · rw [ite_eq_right hx] at checker
      omega
    · right
      have h₀ := rep_large a (6+inShift) (by omega)
      have h₁ : (w.length : ℤ) ≤ 4 := by exact_mod_cast hw
      omega
  · let i : Fin 13 := ⟨(j+6).toNat, by omega⟩
    have hi : (i.val : ℤ) - 6 = j := by simp [i]; omega
    simpa only [hi] using check i

def stageWord (x y direction enabled : Bool) : List (Fin 4) :=
  if !y then
    if x then [3,3,1,1] else [1,1,1,1]
  else if !x then
    if direction then
      if enabled then [1,0,3,1] else [2,3,3,1]
    else if enabled then [3,2,1,3] else [0,1,1,3]
  else
    if direction then
      if enabled then [1,0,1,3] else [2,3,1,3]
    else if enabled then [3,2,3,1] else [0,1,3,1]

def rightWord (q : Bool) : List (Fin 4) := if q then [2,2,2,2] else [1,1,1,1]
def leftWord (q : Bool) : List (Fin 4) := if q then [0,0,2,2] else [3,3,1,1]

theorem move_right (j : ℤ) (old q : Bool) :
    run (rightWord q) (rep old j) = rep q (j + (old && !q).toNat) := by
  cases old <;> cases q <;>
    first
    | simpa using rep_table (rightWord false) (by decide) false false 0 0 0 0
        (by decide) (by decide) (by decide) (by decide +kernel) j
    | simpa using rep_table (rightWord true) (by decide) false true 0 0 0 0
        (by decide) (by decide) (by decide) (by decide +kernel) j
    | simpa using rep_table (rightWord false) (by decide) true false 0 1 0 1
        (by decide) (by decide) (by decide) (by decide +kernel) j
    | simpa using rep_table (rightWord true) (by decide) true true 0 0 0 0
        (by decide) (by decide) (by decide) (by decide +kernel) j

theorem move_left (j : ℤ) (old q : Bool) :
    run (leftWord q) (rep old (j - old.toNat)) =
      rep q (j - (old && !q).toNat - q.toNat) := by
  cases old <;> cases q <;>
    first
    | simpa [sub_eq_add_neg] using rep_table (leftWord false) (by decide) false false 0 0 0 0
        (by decide) (by decide) (by decide) (by decide +kernel) j
    | simpa [sub_eq_add_neg] using rep_table (leftWord true) (by decide) false true 0 (-1) 0 (-1)
        (by decide) (by decide) (by decide) (by decide +kernel) j
    | simpa [sub_eq_add_neg] using rep_table (leftWord false) (by decide) true false (-1) (-1) 0 (-1)
        (by decide) (by decide) (by decide) (by decide +kernel) j
    | simpa [sub_eq_add_neg] using rep_table (leftWord true) (by decide) true true (-1) (-1) 0 (-1)
        (by decide) (by decide) (by decide) (by decide +kernel) j

theorem seam_move (j : ℤ) (direction enabled : Bool) :
    run (stageWord false true direction enabled) (start0 j) =
      start0 (j + if enabled ∧ j = (if direction then 1 else 0)
        then if direction then -1 else 1 else 0) := by
  cases direction <;> cases enabled <;>
    first
    | simpa [rep] using rep_table (stageWord false true false false) (by decide) false false 0 0 0 0
        (by decide) (by decide) (by decide) (by decide +kernel) j
    | simpa [rep] using
        rep_table (stageWord false true false true) (by decide) false false 0 0 0 1
          (by decide) (by decide) (by decide) (by decide +kernel) j
    | simpa [rep] using rep_table (stageWord false true true false) (by decide) false false 0 0 0 0
        (by decide) (by decide) (by decide) (by decide +kernel) j
    | simpa [rep] using
        rep_table (stageWord false true true true) (by decide) false false 0 0 1 (-1)
          (by decide) (by decide) (by decide) (by decide +kernel) j

theorem pad_identity (j : ℤ) (direction enabled : Bool) :
    run (stageWord true true direction enabled) (start0 j) = start0 j := by
  have h (d e : Bool) : ∀ j : Fin 13,
      run (stageWord true true d e) (rep false ((j.val : ℤ)-6)) =
        rep false ((j.val : ℤ)-6) := by cases d <;> cases e <;> decide +kernel
  simpa [rep] using
    rep_table (stageWord true true direction enabled) (by cases direction <;> cases enabled <;> decide)
      false false 0 0 0 0 (by decide) (by decide) (by decide) (by simpa using h direction enabled) j

-- Raw bits: phase x,y, direction, enable, pair slot high/low, and writer sign.
def tableBit (i : Fin 128) : Bool :=
  let v := i.val
  let word := stageWord (v.testBit 6) (v.testBit 5) (v.testBit 4) (v.testBit 3)
  let letter := word[v / 2 % 4]?.getD 0
  letter.val.testBit (if v.testBit 0 then 0 else 1)

def coefficient (monomial : Fin 128) : Bool :=
  (List.finRange 128).foldl (fun a assignment =>
    if assignment.val &&& monomial.val == assignment.val then a ^^ tableBit assignment else a) false

theorem static_schedule_cubic :
    ∀ monomial : Fin 128, 3 < (List.finRange 7).countP (fun i => monomial.val.testBit i.val) →
      coefficient monomial = false := by decide +kernel

end PEqualNP.Research.CubicSeamMoves

#print axioms PEqualNP.Research.CubicSeamMoves.run_shift
#print axioms PEqualNP.Research.CubicSeamMoves.rep_table
#print axioms PEqualNP.Research.CubicSeamMoves.move_right
#print axioms PEqualNP.Research.CubicSeamMoves.move_left
#print axioms PEqualNP.Research.CubicSeamMoves.seam_move
#print axioms PEqualNP.Research.CubicSeamMoves.pad_identity
#print axioms PEqualNP.Research.CubicSeamMoves.static_schedule_cubic
