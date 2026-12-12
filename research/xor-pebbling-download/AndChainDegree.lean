import Mathlib
import PEqualNP.Defs.ProofComplexity

namespace AndChainDegree

open PEqualNP.ProofComplexity

inductive Port where
  | prior | first | second
  deriving DecidableEq

def chainStep : Set (Clause Port) :=
  { {(Port.prior, true), (Port.first, false)},
    {(Port.prior, false), (Port.second, false)} }

def stepAssignment (prior x y : Bool) : Port → Bool
  | .prior => prior
  | .first => x
  | .second => y

/-- The two raw clauses determine a unique lift at either current phase. -/
theorem step_eq_and (prior x y p : Bool) :
    ((x ^^ y) = p ∧ Satisfies (stepAssignment prior x y) chainStep) ↔
      x = (prior && p) ∧ y = (!prior && p) := by
  have sat : Satisfies (stepAssignment prior x y) chainStep ↔
      (prior = true ∨ x = false) ∧ (prior = false ∨ y = false) := by
    simp [chainStep, Satisfies, ClauseSat, stepAssignment, or_and_right, exists_or, or_imp, forall_and]
  rw [sat]
  cases prior <;> cases x <;> cases y <;> cases p <;> decide

def prefixAnd (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => prefixAnd p i && p i

theorem chain_has_lift (p : Nat → Bool) (i : Nat) :
    ((prefixAnd p (i + 1) ^^ (!prefixAnd p i && p i)) = p i) ∧
      Satisfies (stepAssignment (prefixAnd p i) (prefixAnd p (i + 1)) (!prefixAnd p i && p i))
        chainStep := by
  exact (step_eq_and _ _ _ _).2 ⟨rfl, rfl⟩

theorem chain_unique (p a b : Nat → Bool) (N : Nat) (base : a 0 = true)
    (steps : ∀ i < N, (a (i + 1) ^^ b i) = p i ∧
      Satisfies (stepAssignment (a i) (a (i + 1)) (b i)) chainStep) :
    (∀ i ≤ N, a i = prefixAnd p i) ∧
    (∀ i < N, b i = (!prefixAnd p i && p i)) := by
  have a_eq (i : Nat) (hi : i ≤ N) : a i = prefixAnd p i := by
    induction i with
    | zero => exact base
    | succ i ih =>
      have eq := (step_eq_and _ _ _ _).1 (steps i hi)
      simpa only [prefixAnd, ih (Nat.le_of_succ_le hi)] using eq.1
  exact ⟨a_eq, fun i hi => by
    simpa only [a_eq i hi.le] using ((step_eq_and _ _ _ _).1 (steps i hi)).2⟩

section Agreement

variable {I J : Type} [Fintype I] [DecidableEq I]

abbrev F₂ := ZMod 2

def bit (b : Bool) : F₂ := if b then 1 else 0

def monomial (A : Set (I → Bool)) (S : Finset I) : A → F₂ :=
  fun p => ∏ i ∈ S, bit (p.val i)

private theorem monomial_eval (A : Set (I → Bool)) (S : Finset I) (p : A) :
    monomial A S p = if ∀ i ∈ S, p.val i = true then 1 else 0 := by
  classical
  by_cases h : ∀ i ∈ S, p.val i = true
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i hi => by simp [bit, h i hi]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hz⟩ := h
    exact Finset.prod_eq_zero hi (by simp [bit, hz])

private theorem monomial_union (A : Set (I → Bool)) (S T : Finset I) :
    monomial A (S ∪ T) = monomial A S * monomial A T := by
  classical
  ext p
  change monomial A (S ∪ T) p = monomial A S p * monomial A T p
  have both : (∀ i ∈ S ∪ T, p.val i = true) ↔
      (∀ i ∈ S, p.val i = true) ∧ (∀ i ∈ T, p.val i = true) := by
    simp [Finset.mem_union, or_imp, forall_and]
  rw [monomial_eval, monomial_eval, monomial_eval]
  by_cases hs : ∀ i ∈ S, p.val i = true
  · by_cases ht : ∀ i ∈ T, p.val i = true
    · rw [ite_eq_left hs, ite_eq_left ht, ite_eq_left (both.mpr ⟨hs, ht⟩), mul_one]
    · rw [ite_eq_left hs, ite_eq_right ht, ite_eq_right (fun h => ht (both.mp h).2), mul_zero]
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs (both.mp h).1), zero_mul]

noncomputable def allowedSupports (B : J → Finset I) : Finset (Finset I) := by
  classical
  exact Finset.univ.powerset.filter fun U => ∀ j, ¬ B j ⊆ U

theorem monomials_in_allowed_span (A : Set (I → Bool)) (k : Nat)
    (B : J → Finset I) (Q : J → Finset (Finset I))
    (hB : ∀ j, k < (B j).card) (hQ : ∀ j M, M ∈ Q j → M.card ≤ k)
    (eqOn : ∀ j, monomial A (B j) = ∑ M ∈ Q j, monomial A M)
    (U : Finset I) :
    monomial A U ∈ Submodule.span F₂
      (Set.range fun S : {S // S ∈ allowedSupports B} => monomial A S.val) := by
  classical
  induction n : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases allowed : ∀ j, ¬ B j ⊆ U
    · apply Submodule.subset_span
      exact ⟨⟨U, by simp [allowedSupports, allowed]⟩, rfl⟩
    · push Not at allowed
      obtain ⟨j, hj⟩ := allowed
      let excess := U \ B j
      have reduce : monomial A U = ∑ M ∈ Q j, monomial A (excess ∪ M) := by
        calc
          _ = monomial A (excess ∪ B j) := by rw [Finset.sdiff_union_of_subset hj]
          _ = monomial A excess * monomial A (B j) := monomial_union A excess (B j)
          _ = monomial A excess * ∑ M ∈ Q j, monomial A M := by rw [eqOn j]
          _ = _ := by simp only [Finset.mul_sum, monomial_union]
      rw [reduce]
      apply Submodule.sum_mem
      intro M hM
      have bound : (excess ∪ M).card ≤ excess.card + M.card := Finset.card_union_le _ _
      have exactCard : excess.card + (B j).card = U.card := Finset.card_sdiff_add_card_eq_card hj
      apply ih _ (by have hb := hB j; have hq := hQ j M hM; omega) _ rfl

omit [DecidableEq I] in
private theorem pointIndicator (A : Set (I → Bool)) (a p : A) :
    (∏ i : I, (bit (p.val i) + (1 + bit (a.val i)))) = if p = a then 1 else 0 := by
  classical
  by_cases h : p = a
  · subst p
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro i _
    cases a.val i <;> decide
  · rw [ite_eq_right h]
    have hn : ∃ i, p.val i ≠ a.val i := by
      by_contra none
      push Not at none
      exact h (Subtype.ext (funext none))
    obtain ⟨i, hi⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hp : p.val i <;> cases ha : a.val i <;> simp_all [bit] <;> decide

/-- The number of agreement words is at most the number of supports that do
not contain a complete target block. The span theorem needs no information
about which inputs the predictors share. -/
theorem agreement_le_allowed (A : Set (I → Bool)) (k : Nat)
    (B : J → Finset I) (Q : J → Finset (Finset I))
    (hB : ∀ j, k < (B j).card) (hQ : ∀ j M, M ∈ Q j → M.card ≤ k)
    (eqOn : ∀ j, monomial A (B j) = ∑ M ∈ Q j, monomial A M) :
    Nat.card A ≤ (allowedSupports B).card := by
  classical
  let W := Submodule.span F₂
    (Set.range fun S : {S // S ∈ allowedSupports B} => monomial A S.val)
  let _ : Fintype A := Fintype.ofFinite A
  have basisInd (a : A) : (fun p : A => if p = a then (1 : F₂) else 0) ∈ W := by
    let coefficient (S : Finset I) := ∏ i ∈ Finset.univ \ S, (1 + bit (a.val i))
    have expand : (fun p : A => if p = a then (1 : F₂) else 0) =
        ∑ S ∈ (Finset.univ : Finset I).powerset, coefficient S • monomial A S := by
      funext p
      rw [← pointIndicator A a p, Finset.prod_add]
      simp [coefficient, monomial, Finset.sum_apply, mul_comm]
    rw [expand]
    exact W.sum_mem fun S _ => W.smul_mem _
      (monomials_in_allowed_span A k B Q hB hQ eqOn S)
  have spanAll : W = ⊤ := by
    apply le_antisymm le_top
    rw [← (Pi.basisFun F₂ A).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    have eq : (Pi.basisFun F₂ A) a = fun p => if p = a then (1 : F₂) else 0 := by
      funext p
      simp [Pi.basisFun_apply, Pi.single, Function.update_apply]
    rw [eq]
    exact basisInd a
  rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card F₂]
  simpa using finrank_le_of_span_eq_top spanAll

end Agreement

end AndChainDegree

#print axioms AndChainDegree.step_eq_and
#print axioms AndChainDegree.chain_has_lift
#print axioms AndChainDegree.chain_unique
#print axioms AndChainDegree.agreement_le_allowed
