import Mathlib

namespace PEqualNP.Research.QuadraticFibreKernel

theorem constantOnFibres_iff_kernel {V W R : Type*}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup R]
    (profile : V →+ W) (value : V → R) :
    (∀ x y, profile x = profile y → value x = value y) ↔
      ∀ v, profile v = 0 → value v = value 0 ∧
        ∀ x, value (x + v) - value x - value v + value 0 = 0 := by
  constructor
  · intro constant v inKernel
    have atZero : value v = value 0 :=
      constant v 0 (by simpa only [map_zero] using inKernel)
    refine ⟨atZero, fun x => ?_⟩
    have atPoint : value (x + v) = value x := constant (x + v) x (by simp [inKernel])
    simp [atPoint, atZero]
  · intro localCondition x y sameProfile
    have inKernel : profile (y - x) = 0 := by
      simp [map_sub, sameProfile]
    rcases localCondition (y - x) inKernel with ⟨atZero, polar⟩
    have cancel : x + (y - x) = y := by abel
    have atPoint := polar x
    rw [cancel, atZero] at atPoint
    have sameValue : value y - value x = 0 := by
      simpa using atPoint
    exact (sub_eq_zero.mp sameValue).symm

end PEqualNP.Research.QuadraticFibreKernel

#print axioms PEqualNP.Research.QuadraticFibreKernel.constantOnFibres_iff_kernel
