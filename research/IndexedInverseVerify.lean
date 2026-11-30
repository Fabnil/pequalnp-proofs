import IndexedInversePair

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

private theorem cb_equal_words {ι : Type} {b : ℕ} (lhs rhs : Fin b → ι) :
    Cb ι (6*b+1) (fun v => decide ((v ∘ lhs) = (v ∘ rhs))) := by
  let equalAt (j : Fin b) (v : ι → Bool) : Bool := !(xor (v (lhs j)) (v (rhs j)))
  have check (j : Fin b) : Cb ι 5 (equalAt j) :=
    ((Cb.var (lhs j)).xor (Cb.var (rhs j))).not
  have joined := Cb.bigAnd check
  rw [Fintype.card_fin] at joined
  apply Cb.congr (joined.mono (by omega))
  intro v
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have same (x y : Bool) : (!(xor x y)) = true ↔ x = y := by
    cases x <;> cases y <;> decide
  constructor
  · intro equal
    funext j
    exact (same _ _).mp (equal j)
  · intro equal j
    exact (same _ _).mpr (congrFun equal j)

private theorem cb_selected_bit {ι : Type} {a : ℕ} (mask input : Fin a → ι)
    (desired : Bool) :
    Cb ι (2*a+2) (fun v => decide (selectedBit (v ∘ mask) (v ∘ input) = desired)) := by
  let both (j : Fin a) (v : ι → Bool) : Bool := v (mask j) && v (input j)
  have check (j : Fin a) : Cb ι 1 (both j) := (Cb.var (mask j)).and (Cb.var (input j))
  have joined := Cb.bigOr check
  rw [Fintype.card_fin] at joined
  have selected : Cb ι (2*a+1) (fun v => selectedBit (v ∘ mask) (v ∘ input)) := by
    apply Cb.congr (joined.mono (by omega))
    intro v
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, both, Bool.and_eq_true, selectedBit, Function.comp_apply]
  cases desired
  · exact Cb.congr selected.not (fun _ => (Bool.decide_eq_false).symm)
  · apply Cb.congr (selected.mono (by omega))
    intro v
    exact (Bool.decide_eq_true).symm

/-- A single copy of the forward circuit computes all image bits. The
remaining gates compare the image and test the masked input. -/
theorem verifierCircuit_inverseVerifier {a b g : ℕ} {F : (Fin a → Bool) → Fin b → Bool}
    (compiled : Cmp (Fin a) (Fin b) g F) (desired : Bool) :
    VerifierCircuit (g+6*b+2*a+4) (inverseVerifier F desired) := by
  let Inputs := Fin (b+a) ⊕ Fin (b+a)
  let Wires := Inputs ⊕ Fin b
  let input (j : Fin a) : Inputs := .inr (j.natAdd b)
  let observed (j : Fin b) : Wires := .inl (.inl (j.castAdd a))
  let evaluated (j : Fin b) : Wires := .inr j
  let mask (j : Fin a) : Wires := .inl (.inl (j.natAdd b))
  let auxiliary (j : Fin a) : Wires := .inl (input j)
  have kept := Cmp.keep (Cmp.sel input compiled)
  have verify := (cb_equal_words evaluated observed).and (cb_selected_bit mask auxiliary desired)
  have built := Cb.comp kept verify
  apply Cb.congr (built.mono (by omega))
  intro v
  rfl

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
