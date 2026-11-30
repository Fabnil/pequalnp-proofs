import UnambiguousWitnessPair

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

private abbrev VerifierInputs (a b : ℕ) := Fin (a+b) ⊕ Fin (a+b)

private def maskedWitnessBit {a b : ℕ} (X : VerifierInputs a b → Bool) : Bool :=
  selectedBit (readMask (a := b) (b := a) (X ∘ Sum.inl)) (readMask (X ∘ Sum.inr))

private theorem cb_maskedWitnessBit (a b : ℕ) (desired : Bool) :
    Cb (VerifierInputs a b) (2*b+2) (fun X => decide (maskedWitnessBit X = desired)) := by
  let selectedAt (j : Fin b) (X : VerifierInputs a b → Bool) :=
    X (.inl (j.natAdd a)) && X (.inr (j.natAdd a))
  have test (j : Fin b) : Cb (VerifierInputs a b) 1 (selectedAt j) :=
    (Cb.var (ι := VerifierInputs a b) (.inl (j.natAdd a))).and (Cb.var (.inr (j.natAdd a)))
  have joined := Cb.bigOr test
  rw [Fintype.card_fin] at joined
  have bit : Cb (VerifierInputs a b) (2*b+1) maskedWitnessBit := by
    apply Cb.congr (joined.mono (by omega))
    intro X
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, selectedAt, Bool.and_eq_true, maskedWitnessBit,
      selectedBit, readMask, Function.comp_apply]
    exact ⟨decide_eq_true, of_decide_eq_true⟩
  cases desired
  · exact Cb.congr bit.not (fun _ => Bool.decide_eq_false.symm)
  · exact Cb.congr (bit.mono (by omega)) (fun _ => Bool.decide_eq_true.symm)

/-- The original verifier reads its inputs directly. The extra gates test
the selected witness bit and conjoin it with the verifier result. -/
theorem verifierCircuit_witnessVerifier {a b g : ℕ} {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    (compiled : Cb (Fin a ⊕ Fin b) g (fun X => V (X ∘ Sum.inl) (X ∘ Sum.inr)))
    (desired : Bool) : VerifierCircuit (g+2*b+3) (witnessVerifier V desired) := by
  let reads : Fin a ⊕ Fin b → VerifierInputs a b
    | .inl i => .inl (i.castAdd b)
    | .inr j => .inr (j.natAdd a)
  have checked := Cb.comp (Cmp.wire reads) compiled
  rw [Nat.zero_add] at checked
  have built := checked.and (cb_maskedWitnessBit a b desired)
  apply Cb.congr (built.mono (by omega))
  intro X
  rfl

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
