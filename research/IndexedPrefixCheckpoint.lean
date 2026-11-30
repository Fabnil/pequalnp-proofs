import CheckpointOracleSearch
import PrefixBranchCheck

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {a b p r s g : ℕ}

def prefixIndexMarker (i : Fin b) : Fin b → Bool := fun j => decide (j = i)

theorem prefixIndexMarker_injective : Function.Injective (prefixIndexMarker (b := b)) := by
  intro i j same
  have test : prefixIndexMarker j i = true := (congrFun same i).symm.trans
    (by simp [prefixIndexMarker])
  simpa [prefixIndexMarker] using test

def indexedPrefixData (i : Fin b) (z : Fin (a+b) → Bool) : Fin (a+b+b) → Bool :=
  Fin.addCases z (prefixIndexMarker i)

def HasPrefixIndex (z : Fin (a+b+b) → Bool) (i : Fin b) : Prop :=
  ∀ j : Fin b, z (j.natAdd (a+b)) = prefixIndexMarker i j

instance (z : Fin (a+b+b) → Bool) (i : Fin b) : Decidable (HasPrefixIndex (a := a) z i) := by
  unfold HasPrefixIndex
  infer_instance

@[simp] theorem indexedPrefixData_first (i : Fin b) (z : Fin (a+b) → Bool) :
    indexedPrefixData i z ∘ Fin.castAdd b = z := by
  funext j
  simp [indexedPrefixData]

@[simp] theorem indexedPrefixData_hasPrefixIndex_iff (i j : Fin b) (z : Fin (a+b) → Bool) :
    HasPrefixIndex (a := a) (indexedPrefixData i z) j ↔ i = j := by
  constructor
  · intro marked
    apply prefixIndexMarker_injective
    funext k
    simpa [indexedPrefixData] using marked k
  · rintro rfl k
    simp [indexedPrefixData]

/-- One pair of verifier circuits takes the next position as one-hot data. -/
def indexedPrefixBranch (V : (Fin a → Bool) → (Fin b → Bool) → Bool) (desired : Bool) :
    PairVerifier (a+b+b) :=
  fun z w => decide (∃ i : Fin b, HasPrefixIndex (a := a) z i ∧
    prefixBranch V i desired (z ∘ Fin.castAdd b) (w ∘ Fin.castAdd b) = true)

theorem indexedPrefixBranch_accepts_pack (V : (Fin a → Bool) → (Fin b → Bool) → Bool)
    (i : Fin b) (desired : Bool) (z : Fin (a+b) → Bool) (w : Fin (a+b+b) → Bool) :
    indexedPrefixBranch V desired (indexedPrefixData i z) w = true ↔
      prefixBranch V i desired z (w ∘ Fin.castAdd b) = true := by
  simp only [indexedPrefixBranch, decide_eq_true_eq, indexedPrefixData_hasPrefixIndex_iff,
    indexedPrefixData_first]
  constructor
  · rintro ⟨j, rfl, accepted⟩
    exact accepted
  · exact fun accepted => ⟨i, rfl, accepted⟩

theorem indexedPrefixBranch_exists_iff (V : (Fin a → Bool) → (Fin b → Bool) → Bool) (i : Fin b)
    (desired : Bool) (z : Fin (a+b) → Bool) :
    (∃ w, indexedPrefixBranch V desired (indexedPrefixData i z) w = true) ↔
      ∃ u, prefixBranch V i desired z u = true := by
  simp only [indexedPrefixBranch_accepts_pack]
  refine ⟨fun ⟨w, accepted⟩ => ⟨w ∘ Fin.castAdd b, accepted⟩, ?_⟩
  rintro ⟨u, accepted⟩
  let w : Fin (a+b+b) → Bool := Fin.addCases u (fun _ : Fin b => false)
  have head : w ∘ Fin.castAdd b = u := by
    funext j
    simp [w]
  exact ⟨w, by rwa [head]⟩

theorem indexedPrefix_separates_prefixBranch {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    {d : (Fin (a+b+b) → Bool) → Bool}
    (safe : SeparatesConflictFree (indexedPrefixBranch V true) (indexedPrefixBranch V false) d)
    (i : Fin b) :
    SeparatesConflictFree (prefixBranch V i true) (prefixBranch V i false)
      (fun z => d (indexedPrefixData i z)) := by
  have liftFree (z : Fin (a+b) → Bool)
      (free : ConflictFree (prefixBranch V i true) (prefixBranch V i false) z) :
      ConflictFree (indexedPrefixBranch V true) (indexedPrefixBranch V false)
        (indexedPrefixData i z) := by
    rintro ⟨left, right⟩
    exact free ⟨(indexedPrefixBranch_exists_iff V i true z).mp left,
      (indexedPrefixBranch_exists_iff V i false z).mp right⟩
  constructor
  · intro z u free accepted
    obtain ⟨w, yes⟩ := (indexedPrefixBranch_exists_iff V i true z).mpr ⟨u, accepted⟩
    exact safe.1 _ w (liftFree z free) yes
  · intro z u free accepted
    obtain ⟨w, yes⟩ := (indexedPrefixBranch_exists_iff V i false z).mpr ⟨u, accepted⟩
    exact safe.2 _ w (liftFree z free) yes

def indexedCheckpointSelector (p : ℕ) (C : Circuit) (x : Fin a → Bool) : Fin b → Bool :=
  branchSelector (fun i z q => checkpointBit p C (indexedPrefixData i (Fin.addCases z q))) x

/-- Evaluation of a single completion supplies every adaptive prefix choice. -/
theorem indexedCheckpointSelector_accepts {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    (C : Circuit) (positive : 0 < a+b+b) (shape : 6*(a+b+b)+p+1 = 2*2^r)
    (fit : Admissible (6*(a+b+b)+p) s C) (nots : notCount C ≤ r)
    (complete : CheckpointCompletion p (indexedPrefixBranch V true) (indexedPrefixBranch V false)
      (fun X => C.eval (input X))) (x : Fin a → Bool) :
    V x (indexedCheckpointSelector p C x) = true ↔ ∃ u, V x u = true := by
  refine ⟨fun accepted => ⟨_, accepted⟩, ?_⟩
  let d (i : Fin b) (z : Fin (a+b) → Bool) := checkpointBit p C (indexedPrefixData i z)
  have safe := checkpointBit_separates C positive shape fit nots complete
  exact branchSelector_succeeds_of_prefixBranch_separators d
    (fun i => indexedPrefix_separates_prefixBranch safe i) x

private abbrev IndexedPorts (a b : ℕ) := Fin (a+b+b) ⊕ Fin (a+b+b)

private theorem cb_prefixIndexMarker (i : Fin b) :
    Cb (IndexedPorts a b) (2*b+1) (fun z => decide (HasPrefixIndex (a := a) (z ∘ Sum.inl) i)) := by
  let test (j : Fin b) (z : IndexedPorts a b → Bool) :=
    decide (z (.inl (j.natAdd (a+b))) = prefixIndexMarker i j)
  have each (j : Fin b) : Cb (IndexedPorts a b) 1 (test j) := by
    let port : IndexedPorts a b := .inl (j.natAdd (a+b))
    cases bit : prefixIndexMarker i j
    · apply Cb.congr (Cb.var port).not
      intro z
      change (!(z port)) = decide (z port = prefixIndexMarker i j)
      cases z port <;> simp [bit]
    · apply Cb.congr ((Cb.var port).mono (by decide : (0 : ℕ) ≤ 1))
      intro z
      change z port = decide (z port = prefixIndexMarker i j)
      cases z port <;> simp [bit]
  have joined := Cb.bigAnd each
  rw [Fintype.card_fin] at joined
  apply Cb.congr (joined.mono (by omega))
  intro z
  apply Bool.eq_iff_iff.mpr
  simp [test, HasPrefixIndex]

theorem verifierCircuit_indexedPrefixBranch {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    (check : ChecksWitness g V) (desired : Bool) :
    VerifierCircuit (b*(g+8*b+7)+1) (indexedPrefixBranch V desired) := by
  let project : (Fin (a+b) ⊕ Fin (a+b)) → IndexedPorts a b :=
    Sum.map (Fin.castAdd b) (Fin.castAdd b)
  let test (i : Fin b) (z : IndexedPorts a b → Bool) := decide
    (HasPrefixIndex (a := a) (z ∘ Sum.inl) i ∧
      prefixBranch V i desired ((z ∘ Sum.inl) ∘ Fin.castAdd b)
        ((z ∘ Sum.inr) ∘ Fin.castAdd b) = true)
  have each (i : Fin b) : Cb (IndexedPorts a b) (g+8*b+6) (test i) := by
    have branch : Cb (IndexedPorts a b) (g+6*b+4) (fun z => prefixBranch V i desired
        ((z ∘ Sum.inl) ∘ Fin.castAdd b) ((z ∘ Sum.inr) ∘ Fin.castAdd b)) :=
      Cmp.sel project (verifierCircuit_prefixBranch check i desired)
    apply Cb.congr (((cb_prefixIndexMarker (a := a) i).and branch).mono (by omega))
    intro z
    apply Bool.eq_iff_iff.mpr
    simp [test, Bool.and_eq_true]
  have joined := Cb.bigOr each
  rw [Fintype.card_fin] at joined
  apply Cb.congr joined
  intro z
  apply Bool.eq_iff_iff.mpr
  simp [test, indexedPrefixBranch]

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
