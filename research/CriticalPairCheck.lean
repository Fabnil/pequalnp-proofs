import CriticalPairLayout
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

private def checkPort {m p : ℕ} (right : Bool) (i : Fin m ⊕ Fin m) (b : Fin 2) :
    Fin (6*m+p) :=
  i.elim (fun j => dataPort j b) (fun j => witnessPort right j b)

private theorem xor_eq_true_iff_opposite (a b : Bool) :
    xor a b = true ↔ a = !b := by
  cases a <;> cases b <;> decide

/-- Wire the positive rails directly into the verifier and conjoin the
two banks of one-hot tests. -/
theorem cb_checkVerifier {m p g : ℕ} {V : PairVerifier m}
    (verified : Cb (Fin m ⊕ Fin m) g (fun X => V (X ∘ Sum.inl) (X ∘ Sum.inr)))
    (right : Bool) :
    Cb (Fin (6*m+p)) (g+10*m+2) (checkVerifier V right) := by
  have projected : Cb (Fin (6*m+p)) g
      (fun X => V (decodeData X) (decodeWitness right X)) := by
    have wired := Cb.comp (Cmp.wire (fun i => checkPort (p := p) right i 1)) verified
    rw [Nat.zero_add] at wired
    exact Cb.congr wired (fun _ => rfl)
  let validRail (i : Fin m ⊕ Fin m) (X : Fin (6*m+p) → Bool) : Bool :=
    xor (X (checkPort right i 0)) (X (checkPort right i 1))
  have railCircuit (i : Fin m ⊕ Fin m) : Cb (Fin (6*m+p)) 4 (validRail i) :=
    (Cb.var (checkPort right i 0)).xor (Cb.var (checkPort right i 1))
  have joined := Cb.bigAnd railCircuit
  simp only [Fintype.card_sum, Fintype.card_fin] at joined
  have correct (X : Fin (6*m+p) → Bool) :
      (∀ i, validRail i X = true) ↔ oneHotAt dataPort X ∧ oneHotAt (witnessPort right) X := by
    constructor
    · intro accept
      exact ⟨fun i => (xor_eq_true_iff_opposite _ _).mp (accept (.inl i)),
        fun i => (xor_eq_true_iff_opposite _ _).mp (accept (.inr i))⟩
    · rintro ⟨dataLegal, witnessLegal⟩ (i | i)
      · exact (xor_eq_true_iff_opposite _ _).mpr (dataLegal i)
      · exact (xor_eq_true_iff_opposite _ _).mpr (witnessLegal i)
  apply Cb.congr ((joined.and projected).mono (by omega))
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, correct]
  by_cases legal : oneHotAt dataPort X ∧ oneHotAt (witnessPort right) X
  · simp [checkVerifier, legal]
  · simp [checkVerifier, legal]

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
