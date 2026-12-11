import Mathlib

namespace PEqualNP.Research.WitnessMultiplicity

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def monomialSupport (exponent : ι → ℕ) : Finset ι :=
  Finset.univ.filter fun i => 0 < exponent i

def repeatedVariables (exponent : ι → ℕ) : Finset ι :=
  Finset.univ.filter fun i => 1 < exponent i

def cappedExponent (exponent : ι → ℕ) (changed : Finset ι) (i : ι) : ℕ :=
  if i ∈ changed ∧ 0 < exponent i then 1 else exponent i

def cappedDegree (exponent : ι → ℕ) (changed : Finset ι) : ℕ :=
  ∑ i, cappedExponent exponent changed i

omit [DecidableEq ι] in
private theorem support_card_eq_sum (exponent : ι → ℕ) :
    (monomialSupport exponent).card = ∑ i, if 0 < exponent i then 1 else 0 := by
  simp [monomialSupport]

omit [Fintype ι] in
private theorem one_le_capped (exponent : ι → ℕ) (changed : Finset ι) (i : ι) :
    (if 0 < exponent i then 1 else 0) ≤ cappedExponent exponent changed i := by
  by_cases hzero : exponent i = 0
  · simp [cappedExponent, hzero]
  · have hpos : 0 < exponent i := Nat.pos_of_ne_zero hzero
    simp only [cappedExponent, hpos, and_true, ite_true]
    split <;> omega

theorem support_card_le_cappedDegree (exponent : ι → ℕ) (changed : Finset ι) :
    (monomialSupport exponent).card ≤ cappedDegree exponent changed := by
  rw [support_card_eq_sum]
  exact Finset.sum_le_sum fun i _ => one_le_capped exponent changed i

theorem cappedDegree_eq_support_card_iff (exponent : ι → ℕ) (changed : Finset ι) :
    cappedDegree exponent changed = (monomialSupport exponent).card ↔
      repeatedVariables exponent ⊆ changed := by
  rw [support_card_eq_sum]
  constructor
  · intro hdegree i hrepeated
    have hexp : 1 < exponent i := (Finset.mem_filter.mp hrepeated).2
    by_contra hnot
    have hstrict : (if 0 < exponent i then 1 else 0) < cappedExponent exponent changed i := by
      have hpos : 0 < exponent i := by omega
      simp [cappedExponent, hnot, hpos, hexp]
    have hlt := Finset.sum_lt_sum (fun j _ => one_le_capped exponent changed j)
      ⟨i, Finset.mem_univ i, hstrict⟩
    exact (Nat.ne_of_lt hlt) hdegree.symm
  · intro hrep
    unfold cappedDegree
    apply Finset.sum_congr rfl
    intro i _
    by_cases hzero : exponent i = 0
    · simp [cappedExponent, hzero]
    · have hpos : 0 < exponent i := Nat.pos_of_ne_zero hzero
      by_cases hlarge : 1 < exponent i
      · have hmem : i ∈ changed := hrep (by simp [repeatedVariables, hlarge])
        simp [cappedExponent, hmem, hpos]
      · have hone : exponent i = 1 := by omega
        simp [cappedExponent, hone]

def degreeContribution {R : Type*} [Ring R] (exponent : ι → ℕ)
    (correction : Finset ι) (degree : ℕ) : R :=
  if correction ⊆ repeatedVariables exponent then
    ∑ chosen ∈ correction.powerset.filter
        (fun chosen => cappedDegree exponent chosen = degree),
      (-1 : R) ^ (correction.card - chosen.card)
  else 0

/-- The lowest possible degree survives only for a correction of all repeated variables. -/
theorem degreeContribution_eq {R : Type*} [Ring R] (exponent : ι → ℕ)
    (correction : Finset ι) (d : ℕ) (hmin : d ≤ (monomialSupport exponent).card) :
    degreeContribution (R := R) exponent correction d =
      if (monomialSupport exponent).card = d ∧ correction = repeatedVariables exponent
      then 1 else 0 := by
  by_cases hvalid : correction ⊆ repeatedVariables exponent
  · rw [degreeContribution, ite_eq_left hvalid]
    have hchoice (chosen : Finset ι) :
        chosen ∈ correction.powerset.filter (fun s => cappedDegree exponent s = d) ↔
          chosen ⊆ correction ∧ (monomialSupport exponent).card = d ∧
            repeatedVariables exponent ⊆ chosen := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hdegree⟩
        have hle := support_card_le_cappedDegree exponent chosen
        have hcard : (monomialSupport exponent).card = d := by omega
        exact ⟨hsub, hcard, (cappedDegree_eq_support_card_iff exponent chosen).mp
          (hdegree.trans hcard.symm)⟩
      · rintro ⟨hsub, hcard, hchange⟩
        exact ⟨hsub, ((cappedDegree_eq_support_card_iff exponent chosen).mpr hchange).trans hcard⟩
    by_cases hyes : (monomialSupport exponent).card = d ∧ correction = repeatedVariables exponent
    · rw [ite_eq_left hyes]
      have honly : correction.powerset.filter (fun s => cappedDegree exponent s = d) =
          {correction} := by
        ext chosen
        rw [hchoice, Finset.mem_singleton]
        rw [← hyes.2]
        simp only [hyes.1, true_and]
        exact ⟨fun h => Finset.Subset.antisymm h.1 h.2,
          fun h => h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
      simp [honly]
    · rw [ite_eq_right hyes]
      have hnone : correction.powerset.filter (fun s => cappedDegree exponent s = d) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro chosen h
        obtain ⟨hsub, hcard, hchange⟩ := (hchoice chosen).mp h
        exact hyes ⟨hcard, Finset.Subset.antisymm hvalid (hchange.trans hsub)⟩
      simp [hnone]
  · rw [degreeContribution, ite_eq_right hvalid, ite_eq_right]
    exact fun h => hvalid (h.2 ▸ Finset.Subset.rfl)

open scoped Classical in
/-- Coefficient extraction at a support of minimum size agrees with the Boolean evaluation. -/
theorem min_layer_coefficient_eq_evaluation {R : Type*} [Ring R] (terms : Finset (ι → ℕ))
    (weight : (ι → ℕ) → R) (corrections : Finset (Finset ι)) (support : Finset ι) (d : ℕ)
    (hcard : support.card = d) (hmin : ∀ e ∈ terms, d ≤ (monomialSupport e).card)
    (hcover : ∀ e ∈ terms, monomialSupport e = support → repeatedVariables e ∈ corrections) :
    (∑ e ∈ terms, if monomialSupport e = support then
      weight e * ∑ correction ∈ corrections, degreeContribution (R := R) e correction d
      else 0) =
    ∑ e ∈ terms, if monomialSupport e ⊆ support then weight e else 0 := by
  apply Finset.sum_congr rfl
  intro e he
  by_cases heq : monomialSupport e = support
  · have hcount := (congrArg Finset.card heq).trans hcard
    have hmem := hcover e he heq
    have hsum : (∑ correction ∈ corrections, degreeContribution (R := R) e correction d) = 1 := by
      calc
        _ = ∑ correction ∈ corrections, if correction = repeatedVariables e then (1 : R) else 0 := by
          apply Finset.sum_congr rfl
          intro correction _
          rw [degreeContribution_eq (R := R) e correction d (hmin e he)]
          simp only [hcount, true_and]
        _ = 1 := by simp [hmem]
    simp [heq, hsum]
  · have hnot : ¬ monomialSupport e ⊆ support := by
      intro hsub
      have hle : support.card ≤ (monomialSupport e).card := hcard ▸ hmin e he
      exact heq (Finset.eq_of_subset_of_card_le hsub hle)
    simp [heq, hnot]

#print axioms cappedDegree_eq_support_card_iff
#print axioms degreeContribution_eq
#print axioms min_layer_coefficient_eq_evaluation

end PEqualNP.Research.WitnessMultiplicity
