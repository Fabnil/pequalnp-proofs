import RankGuardReverse
import SingleBranchSearch

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {a b m p r s : ℕ}

/-- The branch bit uses exactly the probes of the supplied circuit. -/
def checkpointBit (p : ℕ) (C : Circuit) (z : Fin m → Bool) : Bool :=
  rankThreshold (notTranscriptRank (6*m+p) C) ((3*m+1)/2-1) (pivotWord p z)

theorem checkpointBit_separates (C : Circuit) {V W : PairVerifier m}
    (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r)
    (fit : Admissible (6*m+p) s C) (nots : notCount C ≤ r)
    (complete : CheckpointCompletion p V W (fun X => C.eval (input X))) :
    SeparatesConflictFree V W (checkpointBit p C) := by
  obtain ⟨mono, drops⟩ := notTranscriptRank_order C fit
  exact rankThreshold_separatesConflictFree_of_checkpoint_completion positive shape complete
    (notTranscriptRank _ C) mono drops
    (fun X => (notTranscriptRank_lt C X).trans_le (Nat.pow_le_pow_right (by decide) nots))

def checkpointSelector (p : ℕ) (C : Fin b → Circuit) (x : Fin a → Bool) : Fin b → Bool :=
  branchSelector (fun i z q => checkpointBit p (C i) (Fin.addCases z q)) x

/-- Evaluating the given circuits yields an assignment whenever one exists. -/
theorem checkpointSelector_accepts {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    (C : Fin b → Circuit) (positive : 0 < a+b) (shape : 6*(a+b)+p+1 = 2*2^r)
    (fit : ∀ i, Admissible (6*(a+b)+p) s (C i))
    (nots : ∀ i, notCount (C i) ≤ r)
    (complete : ∀ i, CheckpointCompletion p (prefixBranch V i true) (prefixBranch V i false)
      (fun X => (C i).eval (input X))) (x : Fin a → Bool) :
    V x (checkpointSelector p C x) = true ↔ ∃ u, V x u = true := by
  refine ⟨fun accept => ⟨_, accept⟩, ?_⟩
  exact branchSelector_succeeds_of_prefixBranch_separators (fun i => checkpointBit p (C i))
    (fun i => checkpointBit_separates (C i) positive shape (fit i) (nots i) (complete i)) x

/-- Fix the input and the current prefix in the verifier circuit. -/
def prefixBranchAt (V : (Fin a → Bool) → (Fin b → Bool) → Bool)
    (i : Fin b) (desired : Bool) (z : Fin (a+b) → Bool) : PairVerifier (a+b) :=
  fun _ => prefixBranch V i desired z

theorem prefixBranchAt_disjoint_iff (V : (Fin a → Bool) → (Fin b → Bool) → Bool)
    (i : Fin b) (z : Fin (a+b) → Bool) :
    DisjointWitnesses (prefixBranchAt V i true z) (prefixBranchAt V i false z) ↔
      ConflictFree (prefixBranch V i true) (prefixBranch V i false) z := by
  constructor
  · rintro disjoint ⟨⟨u, yes⟩, ⟨w, no⟩⟩
    have := disjoint z u w yes
    exact Bool.noConfusion (no.symm.trans this)
  · intro free _ u w yes
    apply Bool.eq_false_of_not_eq_true
    exact fun no => free ⟨⟨u, yes⟩, ⟨w, no⟩⟩

def totalOracleBit (p : ℕ) (reply : Option Circuit) (z : Fin m → Bool) : Bool :=
  match reply with
  | none => false
  | some C => checkpointBit p C z

def totalOracleSelector (p : ℕ) (oracle : Fin b → (Fin (a+b) → Bool) → Option Circuit)
    (x : Fin a → Bool) : Fin b → Bool :=
  branchSelector (fun i z q =>
    let data := Fin.addCases z q
    totalOracleBit p (oracle i data) data) x

/-- Only the disjoint queries require a correct synthesis response.
A malformed or absent answer to a conflicting query can be used as a
default bit. One branch can always be followed on a positive input. -/
theorem totalOracleSelector_accepts {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    (oracle : Fin b → (Fin (a+b) → Bool) → Option Circuit)
    (positive : 0 < a+b) (shape : 6*(a+b)+p+1 = 2*2^r)
    (synthesizes : ∀ i z, DisjointWitnesses (prefixBranchAt V i true z)
      (prefixBranchAt V i false z) → ∃ C, oracle i z = some C ∧
      Admissible (6*(a+b)+p) s C ∧ notCount C ≤ r ∧
      ∀ X, C.eval (input X) = pairParity p (prefixBranchAt V i true z)
        (prefixBranchAt V i false z) X) (x : Fin a → Bool) :
    V x (totalOracleSelector p oracle x) = true ↔ ∃ u, V x u = true := by
  let d (i : Fin b) (z : Fin (a+b) → Bool) := totalOracleBit p (oracle i z) z
  have branch (i : Fin b) (z : Fin (a+b) → Bool)
      (free : ConflictFree (prefixBranch V i true) (prefixBranch V i false) z) :
      (∀ u, prefixBranch V i true z u = true → d i z = true) ∧
      ∀ w, prefixBranch V i false z w = true → d i z = false := by
    obtain ⟨C, reply, fit, nots, sound⟩ :=
      synthesizes i z ((prefixBranchAt_disjoint_iff V i z).mpr free)
    have works := checkpointBit_separates C positive shape fit nots (fun X _ => sound X)
    exact ⟨fun u yes => by simpa only [d, reply, totalOracleBit] using works.1 z u free yes,
      fun w no => by simpa only [d, reply, totalOracleBit] using works.2 z w free no⟩
  have safe (i : Fin b) :
      SeparatesConflictFree (prefixBranch V i true) (prefixBranch V i false) (d i) :=
    ⟨fun z u free => (branch i z free).1 u, fun z w free => (branch i z free).2 w⟩
  exact ⟨fun accept => ⟨_, accept⟩, branchSelector_succeeds_of_prefixBranch_separators d safe x⟩

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
