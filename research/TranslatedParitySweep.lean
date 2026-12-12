import Mathlib

namespace PEqualNP.Research.TranslatedParitySweep

def edit (direction source x : ℤ) : ℤ :=
  if x = source then x + direction else x

def sweep (direction : ℤ) (sources : List ℤ) (x : ℤ) : ℤ :=
  sources.foldl (fun z source => edit direction source z) x

theorem edit_mono {direction : ℤ} (lower : -1 ≤ direction) (upper : direction ≤ 1)
    (source : ℤ) : Monotone (edit direction source) := by
  intro x y h
  unfold edit
  split_ifs <;> omega

/-- Read each fixed physical edit in the moving coordinate system. -/
theorem translate_edit (direction center offset x : ℤ) :
    edit direction center (x + offset) - offset =
      edit direction (center - offset) x := by
  unfold edit
  split_ifs <;> omega

/-- One sweep changes each listed source once. The displaced point has
opposite parity and cannot meet another listed source. -/
theorem sweep_eq {direction parity : ℤ} (odd : direction = 1 ∨ direction = -1)
    (sources : List ℤ) (same : ∀ y ∈ sources, y % 2 = parity) (x : ℤ) :
    sweep direction sources x = if x ∈ sources then x + direction else x := by
  induction sources generalizing x with
  | nil => simp [sweep]
  | cons head tail ih =>
    have hhead := same head (by simp)
    have htail : ∀ y ∈ tail, y % 2 = parity := by
      intro y hy
      exact same y (by simp [hy])
    change sweep direction tail (edit direction head x) =
      if x ∈ head :: tail then x + direction else x
    by_cases eq : x = head
    · subst head
      have absent : x + direction ∉ tail := by
        intro mem
        have h := htail (x + direction) mem
        rcases odd with d | d <;> omega
      simp [edit, ih htail, absent]
    · simpa [edit, eq] using ih htail x

end PEqualNP.Research.TranslatedParitySweep

#print axioms PEqualNP.Research.TranslatedParitySweep.edit_mono
#print axioms PEqualNP.Research.TranslatedParitySweep.translate_edit
#print axioms PEqualNP.Research.TranslatedParitySweep.sweep_eq
