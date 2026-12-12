import Mathlib

namespace PEqualNP.Research.CubicOrderedSat

def pack (g u v : Bool) : ℕ :=
  4 * g.toNat + 2 * u.toNat + v.toNat

def collect (b phase u v : Bool) : Bool :=
  if b ^^ phase then u || v else u && v

def emit (b g u : Bool) : Bool :=
  if b then g || u else g && u

def step (commit phase b q g u v : Bool) : ℕ :=
  pack (if commit then emit b g u else g)
    (if commit then !b else collect b phase u v) (b ^^ q)

theorem collect_polynomial (b phase u v : Bool) :
    collect b phase u v = ((u && v) ^^ ((b ^^ phase) && (u ^^ v))) := by
  cases b <;> cases phase <;> cases u <;> cases v <;> decide

theorem emit_polynomial (b g u : Bool) :
    emit b g u = ((g && u) ^^ (b && (g ^^ u))) := by
  cases b <;> cases g <;> cases u <;> decide

theorem step_mono (commit phase b q g₁ u₁ v₁ g₂ u₂ v₂ : Bool) :
    pack g₁ u₁ v₁ ≤ pack g₂ u₂ v₂ →
    step commit phase b q g₁ u₁ v₁ ≤ step commit phase b q g₂ u₂ v₂ := by
  cases commit <;> cases phase <;> cases b <;> cases q <;>
    cases g₁ <;> cases u₁ <;> cases v₁ <;>
    cases g₂ <;> cases u₂ <;> cases v₂ <;> decide

theorem prepare_forces (b u : Bool) : collect b false u b = b := by
  cases b <;> cases u <;> decide

theorem prepare_holds (b v : Bool) : collect b false b v = b := by
  cases b <;> cases v <;> decide

theorem scan_neutral (b u : Bool) : collect b true u b = u := by
  cases b <;> cases u <;> decide

theorem scan_error (b u : Bool) : collect b true u (!b) = !b := by
  cases b <;> cases u <;> decide

theorem scan_absorbing (b v : Bool) : collect b true (!b) v = !b := by
  cases b <;> cases v <;> decide

theorem emit_valid (b g : Bool) : emit b g b = b := by
  cases b <;> cases g <;> decide

theorem emit_invalid (b g : Bool) : emit b g (!b) = g := by
  cases b <;> cases g <;> decide

def scanOutput (initial value accepts : Bool) : Bool :=
  emit value initial (if accepts then value else !value)

theorem scan_pair (accepts : Bool) :
    scanOutput false true accepts = accepts ∧
    scanOutput (scanOutput false true accepts) false accepts = false ∧
    scanOutput true false accepts = !accepts := by
  cases accepts <;> decide

end PEqualNP.Research.CubicOrderedSat

#print axioms PEqualNP.Research.CubicOrderedSat.collect_polynomial
#print axioms PEqualNP.Research.CubicOrderedSat.emit_polynomial
#print axioms PEqualNP.Research.CubicOrderedSat.step_mono
#print axioms PEqualNP.Research.CubicOrderedSat.prepare_forces
#print axioms PEqualNP.Research.CubicOrderedSat.prepare_holds
#print axioms PEqualNP.Research.CubicOrderedSat.scan_neutral
#print axioms PEqualNP.Research.CubicOrderedSat.scan_error
#print axioms PEqualNP.Research.CubicOrderedSat.scan_absorbing
#print axioms PEqualNP.Research.CubicOrderedSat.emit_valid
#print axioms PEqualNP.Research.CubicOrderedSat.emit_invalid
#print axioms PEqualNP.Research.CubicOrderedSat.scan_pair
