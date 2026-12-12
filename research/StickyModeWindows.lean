import Mathlib

namespace PEqualNP.Research.StickyModeWindows

theorem shortSpan_twoBlocks {lo hi width : ℕ} (positive : 0 < width)
    (ordered : lo ≤ hi) (short : hi - lo < width) :
    hi / width ≤ lo / width + 1 := by
  have residue := Nat.mod_lt lo positive
  have division := Nat.mod_add_div lo width
  have near : hi < lo + width := by omega
  have bound : hi < (lo / width + 2) * width := by
    rw [Nat.add_mul, Nat.mul_comm (lo / width) width]
    omega
  have quotient := (Nat.div_lt_iff_lt_mul positive).mpr bound
  omega

def windowQuadratic {X : Type*} {b : ℕ} (common : X → ZMod 2)
    (highTail : Bool → X → ZMod 2) (lowCoupling : Fin b → X → ZMod 2)
    (side : Bool) (lowWord : Fin b → ZMod 2) (offset : ZMod 2) (x : X) : ZMod 2 :=
  common x + highTail side x + ∑ i, lowWord i * lowCoupling i x + offset

theorem profileDeterminesWindow {X : Type*} {b : ℕ} (common : X → ZMod 2)
    (highTail : Bool → X → ZMod 2) (lowCoupling : Fin b → X → ZMod 2)
    {left right : X}
    (purePart : common left = common right)
    (tails : ∀ side, highTail side left = highTail side right)
    (couplings : ∀ i, lowCoupling i left = lowCoupling i right)
    (side : Bool) (lowWord : Fin b → ZMod 2) (offset : ZMod 2) :
    windowQuadratic common highTail lowCoupling side lowWord offset left =
      windowQuadratic common highTail lowCoupling side lowWord offset right := by
  simp only [windowQuadratic, purePart, tails, couplings]

def blockMode (width address : ℕ) : Bool := decide ((address / width) % 2 = 1)

def requiredHead (width address : ℕ) : Bool := !blockMode width address

theorem modeFlipsAcrossRun {width : ℕ} (positive : 0 < width) (address : ℕ) :
    blockMode width (address + width) = !blockMode width address := by
  have quotient : (address + width) / width = address / width + 1 := by
    simpa using Nat.add_mul_div_right address 1 positive
  unfold blockMode
  rw [quotient]
  by_cases odd : (address / width) % 2 = 1
  · have evenNext : ¬ (address / width + 1) % 2 = 1 := by omega
    simp [odd, evenNext]
  · have oddNext : (address / width + 1) % 2 = 1 := by omega
    simp [odd, oddNext]

theorem mediumActiveFeedback {width : ℕ} (positive : 0 < width) (address : ℕ) :
    ((requiredHead width (address + 1) ^^ requiredHead width address) ^^
        blockMode width address) =
      requiredHead width (address + (width + 1)) := by
  have shift : address + (width + 1) = (address + 1) + width := by omega
  rw [shift]
  unfold requiredHead
  rw [modeFlipsAcrossRun positive]
  cases blockMode width (address + 1) <;>
    cases blockMode width address <;> decide

end PEqualNP.Research.StickyModeWindows

#print axioms PEqualNP.Research.StickyModeWindows.shortSpan_twoBlocks
#print axioms PEqualNP.Research.StickyModeWindows.profileDeterminesWindow
#print axioms PEqualNP.Research.StickyModeWindows.modeFlipsAcrossRun
#print axioms PEqualNP.Research.StickyModeWindows.mediumActiveFeedback
