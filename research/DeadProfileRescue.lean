import Mathlib

namespace PEqualNP.Research.DeadProfileRescue

theorem two_children_saturate :
    ∀ f : Fin 4 → Fin 2,
      (∀ x y : Fin 4, x ≤ y → f x ≤ f y) →
      (∀ b : Fin 2, (Finset.univ.filter fun x => f x = b).card ≤ 2) →
      f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 1 ∧ f 3 = 1 := by
  decide +kernel

def inputTail (lost b z : Bool) : ℕ := 4 * lost.toNat + 2 * b.toNat + z.toNat

def outputTail (a lost b z : Bool) : ℕ :=
  2 * (if a then lost else lost || b).toNat + (a && b && z).toNat

theorem outputTail_ordered :
    ∀ a lost b z lost' b' z' : Bool,
      inputTail lost b z ≤ inputTail lost' b' z' →
      outputTail a lost b z ≤ outputTail a lost' b' z' := by decide +kernel

private theorem inputTail_lt : ∀ lost b z : Bool, inputTail lost b z < 8 := by decide

private theorem outputTail_lt : ∀ a lost b z : Bool, outputTail a lost b z < 4 := by decide

def inputCode (half h : ℕ) (a lost b z : Bool) : ℕ :=
  8 * (a.toNat * half + h) + inputTail lost b z

def outputCode (half h : ℕ) (clock a lost b z : Bool) : ℕ :=
  8 * (clock.toNat * half) + 4 * (a.toNat * half + h) + outputTail a lost b z

theorem outputCode_ordered (half h h' : ℕ) (clock a lost b z a' lost' b' z' : Bool)
    (hh : h < half) (hh' : h' < half)
    (hle : inputCode half h a lost b z ≤ inputCode half h' a' lost' b' z') :
    outputCode half h clock a lost b z ≤ outputCode half h' clock a' lost' b' z' := by
  unfold inputCode at hle
  unfold outputCode
  have hi := inputTail_lt lost b z
  have hi' := inputTail_lt lost' b' z'
  have ho := outputTail_lt a lost b z
  have ho' := outputTail_lt a' lost' b' z'
  have hu : a.toNat * half + h ≤ a'.toNat * half + h' := by omega
  rcases lt_or_eq_of_le hu with hlt | heq
  · omega
  · have ha : a = a' := by
      cases a <;> cases a' <;> simp_all [Bool.toNat]
      omega
    subst a'
    have htail : inputTail lost b z ≤ inputTail lost' b' z' := by omega
    have hresult := outputTail_ordered a lost b z lost' b' z' htail
    omega

theorem dead_fixed (half : ℕ) (b z : Bool) :
    outputCode half 0 false false false b z = inputCode half 0 false false b false := by
  cases b <;> cases z <;> simp [inputCode, outputCode, inputTail, outputTail]

theorem dead_fixed_distinct (half : ℕ) :
    inputCode half 0 false false false false ≠ inputCode half 0 false false true false := by
  simp [inputCode, inputTail]

#print axioms two_children_saturate
#print axioms outputTail_ordered
#print axioms outputCode_ordered
#print axioms dead_fixed
#print axioms dead_fixed_distinct

end PEqualNP.Research.DeadProfileRescue
