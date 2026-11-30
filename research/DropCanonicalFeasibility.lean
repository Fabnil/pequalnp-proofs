import DropCanonicalBarrier
import NearFischerCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {m g : ℕ}

/-- The parity function with a verifier layer and a forced accepting odd layer. -/
def canonicalVerifierFunction (V : (Fin m → Bool) → (Fin m → Bool) → Bool)
    (padding : ℕ) : (Fin (5*m+padding) → Bool) → Bool :=
  middleParity (2*m) (4*m+1) (verifierMiddle V)

def canonicalVerifierNegationBudget (n g : ℕ) : ℕ :=
  if n+1 < 2*2^n.log2 then nearFischerGateBudget n (2^n.log2) g
  else saturatedNegationGateBudget n (2^n.log2) g (nearFischerThresholdBudget n g)

/-- A circuit for the verifier function suffices for a circuit using
one fewer NOT than the general Fischer bound. -/
theorem canonical_verifier_negation_compiles (V : (Fin m → Bool) → (Fin m → Bool) → Bool)
    (padding : ℕ) (positive : 0 < m)
    (source : Cb (Fin (5*m+padding)) g (canonicalVerifierFunction V padding)) :
    NegationComputes (canonicalVerifierNegationBudget (5*m+padding) g) (5*m+padding).log2
      (canonicalVerifierFunction V padding) := by
  let n := 5*m+padding
  let M := 2^n.log2
  let f := canonicalVerifierFunction V padding
  have room : n < 2*M := by
    simpa only [M, pow_succ, Nat.mul_comm] using (Nat.lt_log2_self (n := n))
  change NegationComputes (canonicalVerifierNegationBudget n g) n.log2 f
  by_cases simple : n+1 < 2*M
  · rw [canonicalVerifierNegationBudget, ite_eq_left simple]
    exact negation_compiles_one_below_fischer source (Or.inl simple)
  · rw [canonicalVerifierNegationBudget, ite_eq_right simple]
    have cutRoom : 2*m < M := by dsimp [n] at room; omega
    have bottom : f (fun _ => false) = true := by
      have weight : hammingWeight (fun _ : Fin n => false) = 0 := by simp [hammingWeight]
      have middle : 0 ≠ 2*m := by omega
      have high : 0 ≠ 4*m+1 := by omega
      change middleParity (2*m) (4*m+1) (verifierMiddle (extra := padding) V)
        (fun _ : Fin n => false) = true
      rw [middleParity, weight, ite_eq_right middle, ite_eq_right high]
      decide
    have upperTrue (X : Fin n → Bool) (atRank : nearFischerRank f X = 2*m+1) : f X = true := by
      have high : 2*(2*m)+1 = 4*m+1 := by omega
      have consistent : f = middleParity (2*m) (2*(2*m)+1) (verifierMiddle (extra := padding) V) := by
        rw [high]
        rfl
      rw [consistent] at bottom atRank ⊢
      exact middleParity_eq_true_of_nextRank (middle := 2*m) (cut := 2*m)
        (verifierMiddle V) (by omega) bottom X atRank
    exact negation_compiles_after_rank_merge (M := M) (r := n.log2) source bottom cutRoom room
      (show M ≤ 2^n.log2 from le_rfl) upperTrue

private theorem cb_oneHotPairs {n : ℕ} (low high : Fin m → Fin n) :
    Cb (Fin n) (5*m+1) (fun Y => decide (∀ i, Y (low i) = !Y (high i))) := by
  have bit (i : Fin m) : Cb (Fin n) 4 (fun Y => decide (Y (low i) = !Y (high i))) := by
    apply Cb.congr (Cb.xor (Cb.var (low i)) (Cb.var (high i)))
    intro Y
    cases Y (low i) <;> cases Y (high i) <;> rfl
  have all := Cb.bigAnd bit
  simp only [Fintype.card_fin, show 4+1 = 5 from rfl, Nat.mul_comm m] at all
  refine Cb.congr all (fun Y => Bool.eq_iff_iff.mpr ?_)
  simp only [decide_eq_true_eq]

private theorem cb_verifier_ports {n : ℕ} {V : (Fin m → Bool) → (Fin m → Bool) → Bool}
    (source : Cb (Fin m ⊕ Fin m) g (fun u => V (fun i => u (.inl i)) (fun i => u (.inr i))))
    (formula0 formula1 witness0 witness1 : Fin m → Fin n) :
    Cb (Fin n) (g+10*m+4) (fun Y =>
      if (∀ i, Y (formula0 i) = !Y (formula1 i)) ∧ (∀ i, Y (witness0 i) = !Y (witness1 i)) then
        V (fun i => Y (formula1 i)) (fun i => Y (witness1 i)) else false) := by
  have check := Cb.and (cb_oneHotPairs formula0 formula1) (cb_oneHotPairs witness0 witness1)
  have call : Cb (Fin n) g (fun Y => V (fun i => Y (formula1 i)) (fun i => Y (witness1 i))) :=
    Cmp.sel (Sum.elim formula1 witness1) source
  apply Cb.congr ((Cb.and check call).mono (by omega))
  intro Y
  by_cases form : ∀ i, Y (formula0 i) = !Y (formula1 i) <;>
    by_cases witness : ∀ i, Y (witness0 i) = !Y (witness1 i) <;> simp [form, witness]

theorem cb_verifierMiddle {padding : ℕ} {V : (Fin m → Bool) → (Fin m → Bool) → Bool}
    (source : Cb (Fin m ⊕ Fin m) g (fun u => V (fun i => u (.inl i)) (fun i => u (.inr i)))) :
    Cb (Fin (5*m+padding)) (g+10*m+4) (verifierMiddle (extra := padding) V) := by
  unfold verifierMiddle
  exact cb_verifier_ports source _ _ _ _

private theorem cb_weight_eq (n k : ℕ) : Cb (Fin n) (2*hammingWeightThresholdBudget n+2)
    (fun Y => decide (hammingWeight Y = k)) := by
  have low := cb_hammingWeight_threshold n k
  have high := cb_hammingWeight_threshold n (k+1)
  apply Cb.congr ((Cb.and low (Cb.not high)).mono (by omega))
  intro Y
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem cb_weight_even (n : ℕ) : Cb (Fin n) (4*n+2)
    (fun Y => decide (hammingWeight Y % 2 = 0)) := by
  have odd := Cb.not (Cb.bigXor (fun i : Fin n => Cb.var i))
  simp only [Fintype.card_fin, Nat.zero_add] at odd
  apply Cb.congr (odd.mono (by omega))
  intro Y
  apply Bool.eq_iff_iff.mpr
  change (!decide (hammingWeight Y % 2 = 1)) = true ↔ decide (hammingWeight Y % 2 = 0) = true
  rw [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

def canonicalVerifierOrdinaryBudget (n m g : ℕ) : ℕ := g+10*m+4*hammingWeightThresholdBudget n+4*n+15

/-- A verifier circuit lifts to the ordinary circuit for the two modified parity layers. -/
theorem cb_canonicalVerifierFunction {V : (Fin m → Bool) → (Fin m → Bool) → Bool}
    (padding : ℕ)
    (source : Cb (Fin m ⊕ Fin m) g (fun u => V (fun i => u (.inl i)) (fun i => u (.inr i)))) :
    Cb (Fin (5*m+padding)) (canonicalVerifierOrdinaryBudget (5*m+padding) m g)
      (canonicalVerifierFunction V padding) := by
  let n := 5*m+padding
  have mid := cb_weight_eq n (2*m)
  have high := cb_weight_eq n (4*m+1)
  have base := Cb.or high (cb_weight_even n)
  have verifier := cb_verifierMiddle (padding := padding) source
  change Cb (Fin n) (canonicalVerifierOrdinaryBudget n m g) (canonicalVerifierFunction V padding)
  apply Cb.congr ((Cb.mux mid verifier base).mono (by unfold canonicalVerifierOrdinaryBudget; omega))
  intro X
  unfold canonicalVerifierFunction middleParity
  by_cases middle : hammingWeight X = 2*m <;> by_cases forced : hammingWeight X = 4*m+1 <;>
    simp [middle, forced]

theorem canonical_verifier_negation_compiles_of_cb
    {V : (Fin m → Bool) → (Fin m → Bool) → Bool} (padding : ℕ) (positive : 0 < m)
    (source : Cb (Fin m ⊕ Fin m) g (fun u => V (fun i => u (.inl i)) (fun i => u (.inr i)))) :
    NegationComputes (canonicalVerifierNegationBudget (5*m+padding)
      (canonicalVerifierOrdinaryBudget (5*m+padding) m g)) (5*m+padding).log2
      (canonicalVerifierFunction V padding) :=
  canonical_verifier_negation_compiles V padding positive (cb_canonicalVerifierFunction padding source)

/-- Computing the canonical threshold can express witness search for a
verifier whose associated Boolean function already has a small bounded-NOT circuit. -/
theorem canonical_verifier_threshold_with_small_negation_circuit
    {V : (Fin m → Bool) → (Fin m → Bool) → Bool} (padding : ℕ) (positive : 0 < m)
    (source : Cb (Fin m ⊕ Fin m) g (fun u => V (fun i => u (.inl i)) (fun i => u (.inr i)))) :
    let n := 5*m+padding
    let f := canonicalVerifierFunction V padding
    NegationComputes (canonicalVerifierNegationBudget n (canonicalVerifierOrdinaryBudget n m g))
      n.log2 f ∧
    ∀ z : Fin m → Bool,
      nearFischerSaturatedThreshold f (dropCount f) (2*m) (verifierTarget padding z) = true ↔
        ∃ u, V z u = true :=
  ⟨canonical_verifier_negation_compiles_of_cb padding positive source,
    fun z => canonical_dropSAT_threshold_iff V z padding positive⟩

end PEqualNP.ResolutionCover.SliceComparator
