import Mathlib

namespace PEqualNP.Research.DenseQuarticWitnessBlock

private def top (x : Fin 16) : Bool := x.val.testBit 3
private def tail (x : Fin 16) : Fin 8 := Fin.ofNat 8 x.val
private def join (b : Bool) (x : Fin 8) : Fin 16 := Fin.ofNat 16 (8 * b.toNat + x.val)
private def reflect (x : Fin 8) : Fin 8 := Fin.ofNat 8 (7 - x.val)
private def lift (F : Fin 8 → Fin 8) (x : Fin 16) : Fin 16 := join (top x) (F (tail x))

private def scan (e j : Bool) (x : Fin 8) : Fin 8 :=
  Fin.ofNat 8 (2 * (if e then min x.val 3 else x.val - 4) + j.toNat)

def finishLetter (p j : Bool) (x : Fin 16) : Fin 16 :=
  let b := top x
  let a := x.val.testBit 2
  Fin.ofNat 16 (8 * (if p then b || a else b && a).toNat + 6 * (b || a).toNat + j.toNat)

def step (p q final e j : Bool) (x : Fin 16) : Fin 16 :=
  if p = q then
    if final then finishLetter p j x else lift (scan e j) x
  else x

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem step_bits : ∀ (p q final e j : Bool) (x : Fin 16),
    let g := 1 + bit p + bit q
    let f := bit final
    let b := bit (x.val.testBit 3)
    let a := bit (x.val.testBit 2)
    let u := bit (x.val.testBit 1)
    let v := bit (x.val.testBit 0)
    let h := b + a + b * a
    let y := (step p q final e j x).val
    (b + g * f * (b + b * a + bit p * (b + a))).val = y / 8 ∧
    ((1 + g) * a + g * ((1 + f) * (a * u + bit e * (a + u)) + f * h)).val = y / 4 % 2 ∧
    ((1 + g) * u + g * ((1 + f) * (a * v + bit e * (a + v)) + f * h)).val = y / 2 % 2 ∧
    ((1 + g) * v + g * bit j).val = y % 2 := by
  decide +kernel

theorem step_monotone : ∀ p q final e j : Bool, Monotone (step p q final e j) := by
  decide +kernel

private theorem finish_repeat : ∀ (p j k : Bool) (x : Fin 16),
    finishLetter p k (finishLetter p j x) = finishLetter p k x := by
  decide

def finishRun (p : Bool) (earlier : List Bool) (x : Fin 16) : Fin 16 :=
  finishLetter p p (earlier.foldl (fun y j => finishLetter p j y) x)

theorem finishRun_eq (p : Bool) (earlier : List Bool) (x : Fin 16) :
    finishRun p earlier x = finishLetter p p x := by
  induction earlier generalizing x with
  | nil => rfl
  | cons j js ih =>
    change finishRun p js (finishLetter p j x) = _
    rw [ih, finish_repeat]

def prepare (F : Fin 8 → Fin 8) (early : List Bool) (x : Fin 16) : Fin 16 :=
  finishRun false early (lift F x)

def finish (F : Fin 8 → Fin 8) (late : List Bool) (x : Fin 16) : Fin 16 :=
  finishRun true late (lift (fun y => reflect (F (reflect y))) x)

theorem block_certificates (F : Fin 8 → Fin 8) (hit : Bool)
    (h₁ : F 1 = if hit then 6 else 0) (h₇ : F 7 = 6) (early late : List Bool) :
    prepare F early 1 = (if hit then 6 else 0) ∧
      finish F late 6 = (if hit then 1 else 15) ∧
      finish F late (prepare F early 1) = 1 ∧
      finish F late (prepare F early 15) = 15 ∧
      ∀ x, finish F late (prepare F early x) ∈ ({1, 15} : Finset (Fin 16)) := by
  have hp : prepare F early 1 = if hit then 6 else 0 := by
    change finishRun false early (join false (F 1)) = _
    rw [h₁, finishRun_eq]
    cases hit <;> decide
  have hp15 : prepare F early 15 = 14 := by
    change finishRun false early (join true (F 7)) = _
    rw [h₇, finishRun_eq]
    decide
  have hs : finish F late 6 = if hit then 1 else 15 := by
    change finishRun true late (join false (reflect (F 1))) = _
    rw [h₁, finishRun_eq]
    cases hit <;> decide
  have hs0 : finish F late 0 = 1 := by
    change finishRun true late (join false (reflect (F 7))) = _
    rw [h₇, finishRun_eq]
    decide
  have hs14 : finish F late 14 = 15 := by
    change finishRun true late (join true (reflect (F 1))) = _
    rw [h₁, finishRun_eq]
    cases hit <;> decide
  refine ⟨hp, hs, ?_, by rw [hp15, hs14], ?_⟩
  · cases hit <;> simp_all
  · intro x
    have hr : ∀ x : Fin 16, finishLetter true true x ∈ ({1, 15} : Finset (Fin 16)) := by
      decide
    unfold finish
    rw [finishRun_eq]
    exact hr _

theorem forced_hold (F : Fin 8 → Fin 8) (hit : Bool)
    (h₁ : F 1 = if hit then 6 else 0) (h₇ : F 7 = 6)
    (early late : List Bool) (label : Fin 16 → Bool)
    (hreach : label (prepare F early 1) = true)
    (htaboo : ∀ x, finish F late x = 15 → label x = false) : label 6 = hit := by
  obtain ⟨hstart, hend, _⟩ := block_certificates F hit h₁ h₇ early late
  cases hit
  · exact htaboo 6 hend
  · simpa [hstart] using hreach

#print axioms step_bits
#print axioms step_monotone
#print axioms finishRun_eq
#print axioms block_certificates
#print axioms forced_hold

end PEqualNP.Research.DenseQuarticWitnessBlock
