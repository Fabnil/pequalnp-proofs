import BalancedMinPlusCoverSupport

namespace PEqualNP.ResolutionCover.MinPlus

open scoped BigOperators

/-- Penalize a positive constant or the use of a forbidden row by more than
the whole threshold. Every allowed row contributes its multiplicity. -/
def AffineForm.degreeProbe {V : Type} [Fintype V] (f : AffineForm V) (q : ℕ) (allow : V → Bool) : ℕ :=
  (q+1)*f.bias + ∑ t, f.coeff t * (if allow t then 1 else q+2)

theorem AffineForm.degreeProbe_le_iff {V : Type} [Fintype V] (f : AffineForm V) (q : ℕ)
    (allow : V → Bool) : f.degreeProbe q allow ≤ q ↔
      f.bias = 0 ∧ (∑ t, f.coeff t) ≤ q ∧ ∀ t ∈ f.support, allow t = true := by
  classical
  constructor
  · intro small
    have bias : f.bias = 0 := by
      by_contra present
      have gap := Nat.mul_le_mul_left (q+1) (Nat.succ_le_of_lt (Nat.pos_of_ne_zero present))
      dsimp only [AffineForm.degreeProbe] at small
      omega
    have coefficients : (∑ t, f.coeff t) ≤ ∑ t, f.coeff t * (if allow t then 1 else q+2) := by
      apply Finset.sum_le_sum
      intro t _
      have positive : 1 ≤ (if allow t then 1 else q+2 : ℕ) := by
        cases allow t <;> simp
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (f.coeff t) positive
    refine ⟨bias, coefficients.trans (by simpa only [AffineForm.degreeProbe, bias, Nat.mul_zero, zero_add] using small), ?_⟩
    intro v hit
    cases bit : allow v with
    | true => rfl
    | false =>
      have positive := Nat.succ_le_of_lt ((f.mem_support v).mp hit)
      have piece : q+2 ≤ f.coeff v * (if allow v then 1 else q+2) := by
        simpa only [bit, Bool.false_eq_true, ite_false, Nat.one_mul] using Nat.mul_le_mul_right (q+2) positive
      have one := Finset.single_le_sum (f := fun t => f.coeff t * (if allow t then 1 else q+2))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      dsimp only [AffineForm.degreeProbe] at small
      omega
  · rintro ⟨bias,cap,valid⟩
    have same : (∑ t, f.coeff t * (if allow t then 1 else q+2)) = ∑ t, f.coeff t := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases selected : t ∈ f.support
      · simp [valid t selected]
      · have zero : f.coeff t = 0 := by
          exact Nat.eq_zero_of_not_pos fun pos => selected ((f.mem_support t).mpr pos)
        simp [zero]
    simpa only [AffineForm.degreeProbe, bias, Nat.mul_zero, Nat.zero_add, same] using cap

theorem AffineForm.cast_degreeProbe {V : Type} [Fintype V] (f : AffineForm V) (q : ℕ) (allow : V → Bool) :
    (f.degreeProbe q allow : ℝ) = (((q+1)*f.bias : ℕ) : ℝ) +
      ∑ t, (f.coeff t : ℝ) * (if allow t then (1:ℝ) else ((q+2 : ℕ):ℝ)) := by
  rw [AffineForm.degreeProbe, Nat.cast_add, Nat.cast_sum]
  congr 1
  exact Finset.sum_congr rfl (fun t _ => by cases allow t <;> simp)

theorem AffineForm.total_eq_support_sum {V : Type} [Fintype V] (f : AffineForm V) :
    (∑ t, f.coeff t) = ∑ t ∈ f.support, f.coeff t := by
  classical
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ absent
  exact Nat.eq_zero_of_not_pos fun pos => absent ((f.mem_support t).mpr pos)

end PEqualNP.ResolutionCover.MinPlus

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (selectedCoordinates)
open MinPlus (Branch zeroCosts)
open scoped BigOperators

/-- For each perfect cover, one zero branch on its own mask has total
degree at most the number of selected rows. -/
def HasCoverDegreeWitness {B : Finset Triple} {s : ℕ} (C : MinPlus.Circuit ↥B s) (q : ℕ) : Prop :=
  ∀ flags, Satisfies flags (perfectCNF B) → ∃ b : Branch C,
    (C.branchForm b C.output).eval (zeroCosts flags) = 0 ∧
      (∑ t, (C.branchForm b C.output).coeff t) ≤ q

theorem cover_degree_witness_of_multilinear {B : Finset Triple} {q s : ℕ}
    (C : MinPlus.Circuit ↥B s) (half : B.card = 2*q)
    (shore : (B.image (fun t => t 0)).card = q)
    (zeroTest : ∀ allow, BalancedBinaryCost B (zeroCosts allow) →
      (C.eval (zeroCosts allow) C.output = 0 ↔ CoverInAllowed B allow))
    (multilinear : ∀ (b : Branch C) t, (C.branchForm b C.output).coeff t ≤ 1) :
    HasCoverDegreeWitness C q := by
  classical
  intro flags fit
  have size : (selectedCoordinates flags).card = q := (card_selected_eq_of_perfect B flags fit).trans shore
  have balance := balanced_zeroCosts_of_allowed_card half size
  have zero := (zeroTest flags balance).mpr ⟨flags,fit,fun _ h => h⟩
  obtain ⟨b,chosen⟩ := C.exists_attaining_branch (zeroCosts flags)
  let f := C.branchForm b C.output
  have zeroTerm : f.eval (zeroCosts flags) = 0 := (chosen C.output).trans zero
  have inside := (f.eval_zeroCosts_eq_zero_iff flags).mp zeroTerm
  have support : f.support ⊆ selectedCoordinates flags :=
    fun t mem => Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside.2 t mem⟩
  refine ⟨b,zeroTerm,?_⟩
  change (∑ t, f.coeff t) ≤ q
  calc
    _ = ∑ t ∈ f.support, f.coeff t := f.total_eq_support_sum
    _ ≤ ∑ _t ∈ f.support, (1:ℕ) := Finset.sum_le_sum (fun t _ => multilinear b t)
    _ = f.support.card := by simp
    _ ≤ q := (Finset.card_le_card support).trans_eq size

/-- Failure of a degree witness forces every attaining branch at one cover
mask to use some selected row at least twice. -/
theorem exists_cover_forcing_branch_repetition {B : Finset Triple} {q s : ℕ}
    (C : MinPlus.Circuit ↥B s) (half : B.card = 2*q)
    (shore : (B.image (fun t => t 0)).card = q)
    (zeroTest : ∀ allow, BalancedBinaryCost B (zeroCosts allow) →
      (C.eval (zeroCosts allow) C.output = 0 ↔ CoverInAllowed B allow))
    (failure : ¬ HasCoverDegreeWitness C q) :
    ∃ flags, Satisfies flags (perfectCNF B) ∧
      (∃ b : Branch C, (C.branchForm b C.output).eval (zeroCosts flags) = 0) ∧
      ∀ b : Branch C, (C.branchForm b C.output).eval (zeroCosts flags) = 0 →
        ∃ t, flags t = true ∧ 1 < (C.branchForm b C.output).coeff t := by
  classical
  unfold HasCoverDegreeWitness at failure
  push Not at failure
  obtain ⟨flags,fit,large⟩ := failure
  have size : (selectedCoordinates flags).card = q := (card_selected_eq_of_perfect B flags fit).trans shore
  have zero := (zeroTest flags (balanced_zeroCosts_of_allowed_card half size)).mpr ⟨flags,fit,fun _ h => h⟩
  obtain ⟨branch,best⟩ := C.exists_attaining_branch (zeroCosts flags)
  refine ⟨flags,fit,⟨branch,(best C.output).trans zero⟩,?_⟩
  intro b wasZero
  let f := C.branchForm b C.output
  have within := ((f.eval_zeroCosts_eq_zero_iff flags).mp wasZero).2
  have support : f.support ⊆ selectedCoordinates flags :=
    fun t mem => Finset.mem_filter.mpr ⟨Finset.mem_univ _,within t mem⟩
  by_contra absent
  have small : (∑ t, f.coeff t) ≤ q := calc
    _ = ∑ t ∈ f.support, f.coeff t := f.total_eq_support_sum
    _ ≤ ∑ _t ∈ f.support, (1:ℕ) := Finset.sum_le_sum fun t mem =>
      le_of_not_gt (fun hit => absent ⟨t,within t mem,hit⟩)
    _ = f.support.card := by simp
    _ ≤ q := (Finset.card_le_card support).trans_eq size
  exact not_lt_of_ge small (large b wasZero)

end PEqualNP.ResolutionCover.RationalSimulation
