import Mathlib

namespace PEqualNP.Research.OrderedUnitStepBarrier

def AdvancesOne (f : ℕ → ℕ) : Prop := ∀ x, x ≤ f x ∧ f x ≤ x + 1

def RetreatsOne (f : ℕ → ℕ) : Prop := ∀ x, x - 1 ≤ f x ∧ f x ≤ x

def letter (up down : ℕ → ℕ) : Bool → ℕ → ℕ
  | true => up
  | false => down

def run (up down : ℕ → ℕ) : List Bool → ℕ → ℕ
  | [], x => x
  | op :: w, x => run up down w (letter up down op x)

theorem run_append (up down : ℕ → ℕ) (u v : List Bool) (x : ℕ) :
    run up down (u ++ v) x = run up down v (run up down u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons op word ih => simpa only [List.cons_append, run] using ih (letter up down op x)

def Reaches (up down : ℕ → ℕ) (x y : ℕ) : Prop := ∃ w, run up down w x = y

theorem Reaches.trans {up down : ℕ → ℕ} {x y z : ℕ}
    (first : Reaches up down x y) (last : Reaches up down y z) : Reaches up down x z := by
  obtain ⟨u, hu⟩ := first
  obtain ⟨v, hv⟩ := last
  exact ⟨u ++ v, by rw [run_append, hu, hv]⟩

def Connected (up down : ℕ → ℕ) (a x : ℕ) : Prop :=
  Reaches up down a x ∧ Reaches up down x a

theorem Connected.between {up down : ℕ → ℕ} {base x : ℕ} (op : Bool) (w : List Bool)
    (start : Connected up down base x) (finish : Connected up down base (run up down (op :: w) x)) :
    Connected up down base (letter up down op x) := by
  constructor
  · exact start.1.trans ⟨[op], rfl⟩
  · exact Reaches.trans ⟨w, rfl⟩ finish.2

theorem up_wall {up down : ℕ → ℕ} (advances : AdvancesOne up) (retreats : RetreatsOne down)
    {boundary : ℕ} (stays : up boundary = boundary) (w : List Bool)
    {x : ℕ} (inside : x ≤ boundary) : run up down w x ≤ boundary := by
  induction w generalizing x with
  | nil => exact inside
  | cons op w ih =>
    apply ih
    cases op
    · exact (retreats x).2.trans inside
    · change up x ≤ boundary
      by_cases same : x = boundary
      · simp [same, stays]
      · have step := (advances x).2
        omega

theorem down_wall {up down : ℕ → ℕ} (advances : AdvancesOne up) (retreats : RetreatsOne down)
    {boundary : ℕ} (stays : down boundary = boundary) (w : List Bool)
    {x : ℕ} (inside : boundary ≤ x) : boundary ≤ run up down w x := by
  induction w generalizing x with
  | nil => exact inside
  | cons op w ih =>
    apply ih
    cases op
    · change boundary ≤ down x
      by_cases same : x = boundary
      · simp [same, stays]
      · have step := (retreats x).1
        omega
    · exact inside.trans (advances x).1

theorem letter_monotone {up down : ℕ → ℕ} (advances : AdvancesOne up) (retreats : RetreatsOne down)
    (op : Bool) : Monotone (letter up down op) := by
  intro x y between
  rcases eq_or_lt_of_le between with same | different
  · rw [same]
  · cases op
    · change down x ≤ down y
      have left := (retreats x).2
      have right := (retreats y).1
      omega
    · change up x ≤ up y
      have left := (advances x).2
      have right := (advances y).1
      omega

theorem letter_nonexpanding {up down : ℕ → ℕ}
    (advances : AdvancesOne up) (retreats : RetreatsOne down) (op : Bool)
    {base x y : ℕ} (ordered : x ≤ y) (left : Connected up down base x)
    (right : Connected up down base y) :
    letter up down op y - letter up down op x ≤ y - x := by
  rcases eq_or_lt_of_le ordered with same | different
  · simp [same]
  · cases op
    · change down y - down x ≤ y - x
      obtain ⟨w, arrives⟩ := right.2.trans left.1
      have moves : down y < y := by
        by_contra! stuck
        have fixed := le_antisymm (retreats y).2 stuck
        have wall := down_wall advances retreats fixed w (Nat.le_refl y)
        rw [arrives] at wall
        omega
      have step := (retreats x).1
      omega
    · change up y - up x ≤ y - x
      obtain ⟨w, arrives⟩ := left.2.trans right.1
      have moves : x < up x := by
        by_contra! stuck
        have fixed := le_antisymm stuck (advances x).1
        have wall := up_wall advances retreats fixed w (Nat.le_refl x)
        rw [arrives] at wall
        omega
      have step := (advances y).2
      omega

theorem run_nonexpanding {up down : ℕ → ℕ}
    (advances : AdvancesOne up) (retreats : RetreatsOne down) (w : List Bool)
    {base x y : ℕ} (ordered : x ≤ y) (startL : Connected up down base x)
    (startR : Connected up down base y) (finishL : Connected up down base (run up down w x))
    (finishR : Connected up down base (run up down w y)) :
    run up down w y - run up down w x ≤ y - x := by
  induction w generalizing x y with
  | nil => exact le_rfl
  | cons op w ih =>
    have middleL := startL.between op w finishL
    have middleR := startR.between op w finishR
    have middleOrdered := letter_monotone advances retreats op ordered
    exact (ih middleOrdered middleL middleR finishL finishR).trans
      (letter_nonexpanding advances retreats op ordered startL startR)

theorem cannot_realize_three_point_map {up down : ℕ → ℕ}
    (advances : AdvancesOne up) (retreats : RetreatsOne down) (w : List Bool)
    {a b c : ℕ} (first : a < b) (last : b < c)
    (reachB : Connected up down a b) (reachC : Connected up down a c)
    (collapse : run up down w b = a) (keep : run up down w c = c) : False := by
  have base : Connected up down a a := ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩
  have finishL : Connected up down a (run up down w b) := collapse.symm ▸ base
  have finishR : Connected up down a (run up down w c) := keep.symm ▸ reachC
  have bound := run_nonexpanding advances retreats w last.le reachB reachC finishL finishR
  rw [collapse, keep] at bound
  omega

end PEqualNP.Research.OrderedUnitStepBarrier

#print axioms PEqualNP.Research.OrderedUnitStepBarrier.up_wall
#print axioms PEqualNP.Research.OrderedUnitStepBarrier.down_wall
#print axioms PEqualNP.Research.OrderedUnitStepBarrier.letter_monotone
#print axioms PEqualNP.Research.OrderedUnitStepBarrier.letter_nonexpanding
#print axioms PEqualNP.Research.OrderedUnitStepBarrier.run_nonexpanding
#print axioms PEqualNP.Research.OrderedUnitStepBarrier.cannot_realize_three_point_map
