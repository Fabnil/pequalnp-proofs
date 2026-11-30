import SingleBranchSearch

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {a b g : ℕ}

private abbrev BranchPorts (a b : ℕ) := Fin (a+b) ⊕ Fin (a+b)

private def prefixPositionTest (i j : Fin b) (w : BranchPorts a b → Bool) : Bool :=
  if j.val < i.val then decide (w (.inr (j.natAdd a)) = w (.inl (j.natAdd a))) else true

private theorem cb_prefixPositionTest (i j : Fin b) : Cb (BranchPorts a b) 5 (prefixPositionTest i j) := by
  by_cases earlier : j.val < i.val
  · let fixed : BranchPorts a b := .inl (j.natAdd a)
    let witness : BranchPorts a b := .inr (j.natAdd a)
    apply Cb.congr (((Cb.var fixed).xor (Cb.var witness)).not)
    intro w
    simp only [prefixPositionTest,ite_eq_left earlier]
    change (!(xor (w fixed) (w witness))) = decide (w witness = w fixed)
    cases w fixed <;> cases w witness <;> rfl
  · apply Cb.congr ((Cb.const true).mono (by decide : (1 : ℕ) ≤ 5))
    intro w
    simp [prefixPositionTest,earlier]

/-- A branch verifier checks the original witness, the fixed earlier bits and the chosen bit. -/
theorem verifierCircuit_prefixBranch {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    (check : ChecksWitness g V) (i : Fin b) (desired : Bool) :
    VerifierCircuit (g+6*b+4) (prefixBranch V i desired) := by
  let source : Fin a ⊕ Fin b → BranchPorts a b :=
    Sum.elim (fun j => .inl (j.castAdd b)) (fun j => .inr (j.natAdd a))
  have verified : Cb (BranchPorts a b) g (fun w =>
      V ((w ∘ Sum.inl) ∘ Fin.castAdd b) ((w ∘ Sum.inr) ∘ Fin.natAdd a)) :=
    Cmp.sel source check
  have earlier := Cb.bigAnd (fun j : Fin b => cb_prefixPositionTest (a := a) i j)
  rw [Fintype.card_fin] at earlier
  let bit : BranchPorts a b := .inr (i.natAdd a)
  have chosen : Cb (BranchPorts a b) 1 (fun w => decide (w bit = desired)) := by
    cases desired
    · exact (Cb.var bit).not.congr (fun w => by cases w bit <;> rfl)
    · exact ((Cb.var bit).mono (by decide)).congr (fun w => by cases w bit <;> rfl)
  change Cb (BranchPorts a b) (g+6*b+4) (fun w => prefixBranch V i desired (w ∘ Sum.inl) (w ∘ Sum.inr))
  apply Cb.congr (((verified.and earlier).and chosen).mono (by omega))
  intro w
  have same : (∀ j, prefixPositionTest (a := a) i j w = true) ↔
      ∀ j : Fin b, j.val < i.val → w (.inr (j.natAdd a)) = w (.inl (j.natAdd a)) := by
    constructor
    · intro holds j before
      simpa [prefixPositionTest,before] using holds j
    · intro holds j
      by_cases before : j.val < i.val
      · simp [prefixPositionTest,before,holds j before]
      · simp [prefixPositionTest,before]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,prefixBranch,AgreesBefore,Function.comp_apply,bit,same]

def prefixPairParity (p : ℕ) (V : (Fin a → Bool) → (Fin b → Bool) → Bool) (i : Fin b) :
    (Fin (6*(a+b)+p) → Bool) → Bool :=
  pairParity p (prefixBranch V i true) (prefixBranch V i false)

def prefixPairParityOrdinaryBudget (a b p g : ℕ) : ℕ :=
  pairParityGateBudget (a+b) p (g+6*b+4) (g+6*b+4)

theorem cb_prefixPairParity (p : ℕ) {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    (check : ChecksWitness g V) (i : Fin b) :
    Cb (Fin (6*(a+b)+p)) (prefixPairParityOrdinaryBudget a b p g) (prefixPairParity p V i) :=
  cb_pairParity p (verifierCircuit_prefixBranch check i true) (verifierCircuit_prefixBranch check i false)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
