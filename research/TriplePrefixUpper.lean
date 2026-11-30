import TripleEndpoint
import PrefixBranchCheck
import ExistentialVerifierKSAT
import PEqualNP.Library.L032

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (NP)
open PEqualNP.Outside.L_lib_823 (Cb)

/-- Polynomial-size 3-SAT circuits give one polynomial size bound for
all three-circuit prefix approximations of a fixed verifier family. -/
theorem polynomialPrefixTriples_of_np_subset_ppoly (small : NP ⊆ PPoly)
    {b g : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool)
    (check : ∀ n, ChecksWitness (g.eval n) (V n)) : PolynomialPrefixTriples V := by
  classical
  obtain ⟨q,ksat⟩ := small PEqualNP.Library.L032.1
  let X : Polynomial ℕ := Polynomial.X
  let M := X+b
  let N := 12*M+5
  let G := g+6*b+4
  let K := 2*q.comp (existentialVerifierWordBudget M G)+3
  let size := tripleCheckpointPolynomialBound N G G K
  refine ⟨size,fun n large => ?_⟩
  let m := n+b.eval n
  let gates := g.eval n+6*b.eval n+4
  let separatorSize := 2*q.eval (existentialVerifierWordBudget m gates)+3
  have positive : 0 < m := by dsimp [m]; omega
  obtain ⟨p,t,shape,arity⟩ := exists_triple_endpoint_padding m
  refine ⟨p,t,shape,arity,fun i => ?_⟩
  let L := prefixBranch (V n) i true
  let R := prefixBranch (V n) i false
  let d (z : Fin m → Bool) : Bool := decide (∃ w, L z w = true)
  have readsLeft : VerifierCircuit gates L := verifierCircuit_prefixBranch (check n) i true
  have readsRight : VerifierCircuit gates R := verifierCircuit_prefixBranch (check n) i false
  have separates : SeparatesConflictFree L R d := by
    constructor
    · intro z w _ accepted
      exact decide_eq_true ⟨w,accepted⟩
    · intro z w free accepted
      exact decide_eq_false (fun left => free ⟨left,⟨w,accepted⟩⟩)
  have decision : Cb (Fin m) separatorSize d := cb_exists_witness_of_ksat ksat readsLeft
  have triple := checkpoint_triple_of_separator positive shape readsLeft readsRight separates decision
  apply triple.mono
  refine (tripleCheckpointBudget_le_polynomial shape).trans ?_
  have Neval : N.eval n = 12*m+5 := by simp [N,M,X,m]
  have Geval : G.eval n = gates := by simp [G,gates]
  have Keval : K.eval n = separatorSize := by
    simp [K,Polynomial.eval_comp,existentialVerifierWordBudget,M,X,Geval,m,separatorSize]
  have size_eval : size.eval n = tripleCheckpointPolynomialBound (12*m+5) gates gates separatorSize := by
    simp [size,tripleCheckpointPolynomialBound,tripleCheckpointScorePolynomialBound,Neval,Geval,Keval]
  rw [size_eval]
  unfold tripleCheckpointPolynomialBound tripleCheckpointScorePolynomialBound
  gcongr

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
