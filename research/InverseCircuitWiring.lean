import IndexedInversePair

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {a b k : ℕ}

/-- Evaluate one indexed separator at each index, using two shared
constant wires for the index words. -/
theorem cmp_inverseBitsBySeparator {d : (Fin (b+a) → Bool) → Bool}
    (compiled : Cb (Fin (b+a)) k d) :
    Cmp (Fin b) (Fin a) (2+a*k) (fun y i => d (queryWord y i)) := by
  have constants : Cmp (Fin b) Bool 2 (fun _ bit => bit) := by
    simpa only [Fintype.card_bool, Nat.mul_one] using
      Cmp.ofBits (ι := Fin b) (fun bit : Bool => Cb.const bit)
  let source (i : Fin a) : Fin (b+a) → Fin b ⊕ Bool :=
    Fin.addCases Sum.inl (fun j => Sum.inr (decide (j=i)))
  let bit (w : (Fin b ⊕ Bool) → Bool) (i : Fin a) :=
    d (imageMaskWord (w ∘ Sum.inl) (fun j => w (.inr (decide (j=i)))))
  have perOutput (i : Fin a) : Cb (Fin b ⊕ Bool) k (fun w => bit w i) := by
    apply Cb.congr (Cmp.sel (source i) compiled)
    intro w
    apply congrArg d
    funext j
    refine Fin.addCases (motive := fun j => w (source i j) =
      imageMaskWord (w ∘ Sum.inl) (fun j => w (.inr (decide (j=i)))) j) ?_ ?_ j
    · intro l
      simp [source,imageMaskWord]
    · intro l
      simp [source,imageMaskWord]
  have outputs : Cmp (Fin b ⊕ Bool) (Fin a) (a*k) bit := by
    simpa only [Fintype.card_fin] using Cmp.ofBits perOutput
  apply Cmp.congr (Cmp.comp constants.keep outputs)
  intro y i
  rfl

theorem cb_selectedBit_of_inverter {I : (Fin b → Bool) → Fin a → Bool}
    (compiled : Cmp (Fin b) (Fin a) k I) :
    Cb (Fin (b+a)) (k+2*a+1) (fun z => selectedBit (readMask z) (I (readImage z))) := by
  let mask : Fin a → Fin (b+a) := Fin.natAdd b
  let image : Fin b → Fin (b+a) := Fin.castAdd a
  have rails := Cmp.pair (Cmp.wire mask) (Cmp.sel image compiled)
  have localBit (i : Fin a) : Cb (Fin a ⊕ Fin a) 1 (fun w => w (.inl i) && w (.inr i)) :=
    (Cb.var (Sum.inl i : Fin a ⊕ Fin a)).and (Cb.var (Sum.inr i : Fin a ⊕ Fin a))
  have test := Cb.bigOr localBit
  have built := Cb.comp rails test
  simp only [Nat.zero_add,Fintype.card_fin] at built
  apply Cb.congr (built.mono (by omega))
  intro z
  simp only [selectedBit,readMask,mask,image,Sum.elim_inl,Sum.elim_inr,Bool.and_eq_true]
  rfl

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
