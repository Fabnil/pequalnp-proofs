import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {q g : ℕ}

/-- Preserve the input tail and erase the first bit when the tail satisfies `phi`. -/
def predicateCollisionMap (phi : (Fin q → Bool) → Bool) (x : Fin (q+1) → Bool) :
    Fin (q+1) → Bool :=
  Fin.cons (x 0 && !(phi (Fin.tail x))) (Fin.tail x)

theorem predicateCollisionMap_injective_iff (phi : (Fin q → Bool) → Bool) :
    Function.Injective (predicateCollisionMap phi) ↔ ∀ y, phi y = false := by
  constructor
  · intro injective y
    cases verdict : phi y
    · rfl
    · have collide : predicateCollisionMap phi (Fin.cons false y) =
          predicateCollisionMap phi (Fin.cons true y) := by
        simp [predicateCollisionMap,verdict]
      have head := congrFun (injective collide) 0
      simp at head
  · intro rejects x y same
    have identity (z : Fin (q+1) → Bool) : predicateCollisionMap phi z = z := by
      simp [predicateCollisionMap,rejects]
    simpa only [identity] using same

/-- Compile the head once and wire every tail coordinate through. -/
theorem cmp_predicateCollisionMap {phi : (Fin q → Bool) → Bool} (compiled : Cb (Fin q) g phi) :
    Cmp (Fin (q+1)) (Fin (q+1)) (g+2) (predicateCollisionMap phi) := by
  have evaluateTail : Cb (Fin (q+1)) g (fun x => phi (Fin.tail x)) :=
    Cmp.sel Fin.succ compiled
  have head := (Cb.var (0 : Fin (q+1))).and evaluateTail.not
  have withTail := Cmp.pair head (Cmp.wire (ι := Fin (q+1)) (κ := Fin q) Fin.succ)
  let out : Fin (q+1) → Unit ⊕ Fin q := Fin.cons (.inl ()) Sum.inr
  apply Cmp.congr ((withTail.comp (Cmp.wire out)).mono (by omega))
  intro x j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [out,predicateCollisionMap,Fin.tail]

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
