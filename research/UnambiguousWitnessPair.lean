import IndexedInversePair

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

variable {a b : ℕ}

def Unambiguous (V : (Fin a → Bool) → (Fin b → Bool) → Bool) : Prop :=
  ∀ z u v, V z u = true → V z v = true → u = v

def SelectsWitness (V : (Fin a → Bool) → (Fin b → Bool) → Bool)
    (S : (Fin a → Bool) → (Fin b → Bool)) : Prop :=
  ∀ z u, V z u = true → S z = u

/-- Verify the witness and its answer to the requested mask. -/
def witnessVerifier (V : (Fin a → Bool) → (Fin b → Bool) → Bool) (desired : Bool) :
    PairVerifier (a+b) :=
  fun z u => V (readImage z) (readMask u) &&
    decide (selectedBit (readMask (a := b) (b := a) z) (readMask u) = desired)

theorem witnessVerifier_iff (V : (Fin a → Bool) → (Fin b → Bool) → Bool) (desired : Bool)
    (z u : Fin (a+b) → Bool) : witnessVerifier V desired z u = true ↔
      V (readImage z) (readMask u) = true ∧
        selectedBit (readMask (a := b) (b := a) z) (readMask u) = desired := by
  simp [witnessVerifier,Bool.and_eq_true]

@[simp] theorem witnessVerifier_queryWord (V : (Fin a → Bool) → (Fin b → Bool) → Bool)
    (desired : Bool) (z padding : Fin a → Bool) (i : Fin b) (u : Fin b → Bool) :
    witnessVerifier V desired (queryWord z i) (imageMaskWord padding u) = true ↔
      V z u = true ∧ u i = desired := by
  simp [witnessVerifier_iff]

theorem witnessVerifier_disjoint_iff_unambiguous (V : (Fin a → Bool) → (Fin b → Bool) → Bool) :
    DisjointWitnesses (witnessVerifier V true) (witnessVerifier V false) ↔ Unambiguous V := by
  constructor
  · intro disjoint z u v acceptU acceptV
    have conflict {x y : Fin b → Bool} (acceptX : V z x = true) (acceptY : V z y = true)
        (i : Fin b) (left : x i = true) (right : y i = false) : False := by
      let px := imageMaskWord (fun _ : Fin a => false) x
      let py := imageMaskWord (fun _ : Fin a => false) y
      have positive : witnessVerifier V true (queryWord z i) px = true := by
        simp [px,acceptX,left]
      have negative : witnessVerifier V false (queryWord z i) py = true := by
        simp [py,acceptY,right]
      exact Bool.noConfusion (negative.symm.trans (disjoint (queryWord z i) px py positive))
    funext i
    cases left : u i <;> cases right : v i
    · rfl
    · exact (conflict acceptV acceptU i right left).elim
    · exact (conflict acceptU acceptV i left right).elim
    · rfl
  · intro unique z u v acceptU
    apply Bool.eq_false_of_not_eq_true
    intro acceptV
    obtain ⟨validU, bitU⟩ := (witnessVerifier_iff V true z u).mp acceptU
    obtain ⟨validV, bitV⟩ := (witnessVerifier_iff V false z v).mp acceptV
    rw [unique _ _ _ validU validV] at bitU
    exact Bool.noConfusion (bitU.symm.trans bitV)

theorem separator_reads_witnessBit (V : (Fin a → Bool) → (Fin b → Bool) → Bool)
    {d : (Fin (a+b) → Bool) → Bool}
    (separates : Separates (witnessVerifier V true) (witnessVerifier V false) d)
    (z : Fin a → Bool) (u : Fin b → Bool) (accepted : V z u = true) (i : Fin b) :
    d (queryWord z i) = u i := by
  let witness := imageMaskWord (fun _ : Fin a => false) u
  cases bit : u i
  · exact separates.2 _ witness (by simp [witness,accepted,bit])
  · exact separates.1 _ witness (by simp [witness,accepted,bit])

def witnessSeparator (S : (Fin a → Bool) → (Fin b → Bool)) (z : Fin (a+b) → Bool) : Bool :=
  selectedBit (readMask (a := b) (b := a) z) (S (readImage z))

theorem witnessSeparator_separates (V : (Fin a → Bool) → (Fin b → Bool) → Bool)
    (S : (Fin a → Bool) → (Fin b → Bool)) (selects : SelectsWitness V S) :
    Separates (witnessVerifier V true) (witnessVerifier V false) (witnessSeparator S) := by
  have agrees {desired : Bool} {z u : Fin (a+b) → Bool}
      (accepted : witnessVerifier V desired z u = true) : witnessSeparator S z = desired := by
    obtain ⟨verified, bit⟩ := (witnessVerifier_iff V desired z u).mp accepted
    simpa only [witnessSeparator, selects _ _ verified] using bit
  exact ⟨fun _ _ => agrees, fun _ _ => agrees⟩

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
