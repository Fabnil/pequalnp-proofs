import CriticalPairTransfer

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

variable {a b : ℕ}

/-- The data word contains the image to match and a mask selecting input bits. -/
def imageMaskWord (y : Fin b → Bool) (mask : Fin a → Bool) : Fin (b+a) → Bool :=
  Fin.addCases y mask

def readImage (z : Fin (b+a) → Bool) (j : Fin b) : Bool :=
  z (j.castAdd a)

def readMask (z : Fin (b+a) → Bool) (j : Fin a) : Bool :=
  z (j.natAdd b)

@[simp] theorem readImage_imageMaskWord (y : Fin b → Bool) (mask : Fin a → Bool) :
    readImage (imageMaskWord y mask) = y := by
  funext j
  simp [readImage,imageMaskWord]

@[simp] theorem readMask_imageMaskWord (y : Fin b → Bool) (mask : Fin a → Bool) :
    readMask (imageMaskWord y mask) = mask := by
  funext j
  simp [readMask,imageMaskWord]

def selectedBit (mask x : Fin a → Bool) : Bool :=
  decide (∃ j, mask j = true ∧ x j = true)

@[simp] theorem selectedBit_onehot (x : Fin a → Bool) (i : Fin a) :
    selectedBit (fun j => decide (j = i)) x = x i := by
  apply Bool.eq_iff_iff.mpr
  simp [selectedBit]

def queryWord (y : Fin b → Bool) (i : Fin a) : Fin (b+a) → Bool :=
  imageMaskWord y (fun j => decide (j = i))

@[simp] theorem readImage_queryWord (y : Fin b → Bool) (i : Fin a) :
    readImage (queryWord y i) = y := by
  simp [queryWord]

@[simp] theorem readMask_queryWord (y : Fin b → Bool) (i : Fin a) :
    readMask (queryWord y i) = fun j => decide (j = i) := by
  simp [queryWord]

/-- The witness supplies a preimage, with its first `b` coordinates unused. -/
def inverseVerifier (F : (Fin a → Bool) → Fin b → Bool) (desired : Bool) : PairVerifier (b+a) :=
  fun z u => decide (F (readMask u) = readImage z) &&
    decide (selectedBit (readMask (a := a) (b := b) z) (readMask u) = desired)

theorem inverseVerifier_iff (F : (Fin a → Bool) → Fin b → Bool) (desired : Bool)
    (z u : Fin (b+a) → Bool) : inverseVerifier F desired z u = true ↔
      F (readMask u) = readImage z ∧ selectedBit (readMask (a := a) (b := b) z) (readMask u) = desired := by
  simp [inverseVerifier,Bool.and_eq_true]

@[simp] theorem inverseVerifier_queryWord (F : (Fin a → Bool) → Fin b → Bool) (desired : Bool)
    (y padding : Fin b → Bool) (i : Fin a) (x : Fin a → Bool) :
    inverseVerifier F desired (queryWord y i) (imageMaskWord padding x) = true ↔
      F x = y ∧ x i = desired := by
  simp [inverseVerifier_iff]

theorem inverseVerifier_disjoint (F : (Fin a → Bool) → Fin b → Bool)
    (injective : Function.Injective F) :
    DisjointWitnesses (inverseVerifier F true) (inverseVerifier F false) := by
  intro z u v accept
  apply Bool.eq_false_of_not_eq_true
  intro disagree
  obtain ⟨imageU, bitU⟩ := (inverseVerifier_iff F true z u).mp accept
  obtain ⟨imageV, bitV⟩ := (inverseVerifier_iff F false z v).mp disagree
  have same := injective (imageU.trans imageV.symm)
  rw [same] at bitU
  exact Bool.noConfusion (bitU.symm.trans bitV)

/-- Disjointness of the two indexed inverse tests detects every collision. -/
theorem inverseVerifier_disjoint_iff_injective (F : (Fin a → Bool) → Fin b → Bool) :
    DisjointWitnesses (inverseVerifier F true) (inverseVerifier F false) ↔ Function.Injective F := by
  refine ⟨?_,inverseVerifier_disjoint F⟩
  intro disjoint
  have conflict (x y : Fin a → Bool) (same : F x = F y) (i : Fin a)
      (left : x i = true) (right : y i = false) : False := by
    let z := queryWord (F x) i
    let u := imageMaskWord (fun _ : Fin b => false) x
    let v := imageMaskWord (fun _ : Fin b => false) y
    have positive : inverseVerifier F true z u = true := by simp [z,u,left]
    have negative : inverseVerifier F false z v = true := by simp [z,v,same,right]
    exact Bool.noConfusion (negative.symm.trans (disjoint z u v positive))
  intro x y same
  funext i
  cases hx : x i <;> cases hy : y i
  · rfl
  · exact (conflict y x same.symm i hy hx).elim
  · exact (conflict x y same i hx hy).elim
  · rfl

theorem separator_reads_inverseBit (F : (Fin a → Bool) → Fin b → Bool)
    {d : (Fin (b+a) → Bool) → Bool}
    (separates : Separates (inverseVerifier F true) (inverseVerifier F false) d)
    (x : Fin a → Bool) (i : Fin a) : d (queryWord (F x) i) = x i := by
  let witness := imageMaskWord (fun _ : Fin b => false) x
  cases bit : x i
  · exact separates.2 _ witness (by simp [witness,bit])
  · exact separates.1 _ witness (by simp [witness,bit])

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
