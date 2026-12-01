import LayeredCutGraph
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

abbrev FiniteVerifier (m w : ℕ) := LayeredWord m → LayeredWord w → Bool

variable {m a b : ℕ}

def VerifiersDisjoint (U : FiniteVerifier m a) (V : FiniteVerifier m b) : Prop :=
  ∀ x p q, U x p = true → V x q ≠ true

def VerifierSeparator (U : FiniteVerifier m a) (V : FiniteVerifier m b)
    (s : LayeredWord m → Bool) : Prop :=
  (∀ x p, U x p = true → s x = true) ∧ ∀ x q, V x q = true → s x = false

def verifierCircuit (U : FiniteVerifier m a) (x : Fin m ⊕ Fin a → Bool) : Bool :=
  U (x ∘ Sum.inl) (x ∘ Sum.inr)

/-- A separator bound as a function of the public bits, both witness
widths and the sum of the verifier gate bounds. -/
def HasVerifierSeparatorBudget (bound : ℕ → ℕ) : Prop :=
  ∀ {m a b g h : ℕ} {U : FiniteVerifier m a} {V : FiniteVerifier m b},
    Cb (Fin m ⊕ Fin a) g (verifierCircuit U) →
    Cb (Fin m ⊕ Fin b) h (verifierCircuit V) →
    VerifiersDisjoint U V →
    ∃ s, VerifierSeparator U V s ∧ Cb (Fin m) (bound (m+a+b+g+h)) s

end PEqualNP.ResolutionCover.SliceComparator
