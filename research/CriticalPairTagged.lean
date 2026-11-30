import CriticalPairTransfer

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb)

variable {m p r g h : ℕ}

def taggedPositive (i : Fin m) (V : PairVerifier m) : PairVerifier m :=
  fun z u => z i && V z u

def taggedNegative (i : Fin m) (W : PairVerifier m) : PairVerifier m :=
  fun z v => !z i && W z v

theorem tag_separates (i : Fin m) (V W : PairVerifier m) :
    Separates (taggedPositive i V) (taggedNegative i W) (fun z => z i) := by
  constructor
  · intro z u pass
    exact (Bool.and_eq_true_iff.mp pass).1
  · intro z v pass
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp pass).1

/-- Even when both checkpoint languages can accept, a single data bit
can give a cut while bottom reachability still tests witness existence. -/
theorem taggedPairParity_prefix_iff (p : ℕ) (i : Fin m) (V W : PairVerifier m) (z : Fin m → Bool) :
    ParityReach (pairParity p (taggedPositive i V) (taggedNegative i W))
      (fun _ => false) (pivotWord p z) ↔ z i = true ∧ ∃ u, V z u = true := by
  rw [pairParity_prefix_iff _ _ _ _ (Nat.zero_lt_of_lt i.isLt)]
  constructor
  · rintro ⟨u,pass⟩
    exact ⟨(Bool.and_eq_true_iff.mp pass).1,u,(Bool.and_eq_true_iff.mp pass).2⟩
  · rintro ⟨tag,u,pass⟩
    exact ⟨u,Bool.and_eq_true_iff.mpr ⟨tag,pass⟩⟩

theorem taggedPairParity_negation_compiles (i : Fin m) (shape : 6*m+p+1 = 2*2^r)
    {V W : PairVerifier m} (left : VerifierCircuit g V) (right : VerifierCircuit h W) :
    NegationComputes (pairParityNegationBudget m p r (g+1) (h+2) 0) r
      (pairParity p (taggedPositive i V) (taggedNegative i W)) := by
  have tag := Cb.var (Sum.inl i : Fin m ⊕ Fin m)
  have leftTagged : VerifierCircuit (g+1) (taggedPositive i V) := (tag.and left).mono (by omega)
  have rightTagged : VerifierCircuit (h+2) (taggedNegative i W) := (tag.not.and right).mono (by omega)
  exact pairParity_negation_compiles_of_separator (Nat.zero_lt_of_lt i.isLt) shape
    leftTagged rightTagged (tag_separates i V W) (Cb.var i)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
