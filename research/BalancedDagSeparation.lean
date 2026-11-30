import BalancedAffineLowerBound
import BalancedModeScores
import BlockMaxAffineCircuit
import PairedBlockAffineLowerBound
import TwoModeSwitchCopies

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.PaddedClique.DistanceCode (codeLength)
open PerfectCover (Triple perfectCNF boardEmbedding)
open Polytope (weightedScore point)
open ConnectedGap (BoardConnected FixedCoverExtension HasSpareComponents)
open RationalSimulation (DescriptionBound noShort_of_card_le_pow)
open ExplicitReal
open BalancedDag
open scoped BigOperators

variable {B : Finset Triple} {m s : ℕ}

private noncomputable def wordWeights (row : (Fin m × Bool × Fin s) ≃ ↥B)
    (z : BlockWord m) (t : ↥B) : ℝ :=
  twoWeight (z (row.symm t).1 (row.symm t).2.1)

private theorem wordWeights_total (row : (Fin m × Bool × Fin s) ≃ ↥B)
    (z : BlockWord m) (balanced : balancedWord z) (size : B.card = 2*(m*s)) :
    (∑ t : ↥B, wordWeights row z t) = ((B.card+m*s : ℕ) : ℝ) := by
  calc
    _ = ∑ p : Fin m × Bool × Fin s, twoWeight (z p.1 p.2.1) := by
      simpa only [Function.comp_apply, wordWeights, Equiv.symm_apply_apply] using
        (Equiv.sum_comp row (wordWeights row z)).symm
    _ = (3 : ℝ)*m*s := sum_block_weights z balanced
    _ = _ := by rw [size]; push_cast; ring

private theorem modeMaximum_wordWeights (row : (Fin m × Bool × Fin s) ≃ ↥B)
    (z : BlockWord m) : modeMaximum row (wordWeights row z) = blockScore s z := by
  simp only [modeMaximum, modeSum, wordWeights, Equiv.symm_apply_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, blockScore, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_max_of_nonneg _ _ (by positivity)).symm

/-- On an explicit family of connected high-girth 3DM boards, binary additions
and maxima give a linear-size exact optimizer. A single maximum of affine forms
needs exponentially many terms even on balanced binary weights at error T/1024. -/
theorem exists_balanced_dag_separation (r : ℕ) :
    ∃ D : Finset Triple, 32*(r+1) ≤ D.card ∧ D.card ≤ 524288*(r+1)^2 ∧
      Even D.card ∧ BoardConnected D ∧ NoShort (D.card.log2 / 2) D ∧
      (∀ i j, (degreeFiber D i j).card ≤ 3) ∧ Satisfiable (perfectCNF D) ∧
      (∃ (u : ℕ) (C : Circuit ↥D u), BinaryMaxAffine C ∧ UnitMaxAffine C ∧
        DescriptionBound C (6*D.card+9) ∧
        ∀ w, (∀ flags, Satisfies flags (perfectCNF D) →
          weightedScore w (point flags) ≤ eval C w C.output) ∧
          ∃ flags, Satisfies flags (perfectCNF D) ∧ eval C w C.output = weightedScore w (point flags)) ∧
      ∀ (F : (↥D → ℝ) → ℝ) (ε : ℝ) (terms : ℕ), 1024*ε ≤ D.card →
        ApproximatesBalanced D F ε → AffineMaximumOn (BalancedInput D) F terms → 2^r ≤ terms := by
  classical
  let m := codeLength r
  let h := 7 + m.log2
  have mLarge : 8 ≤ m := by simp [m, codeLength]
  obtain ⟨s,B,row,sPos,sCap,size,long,degree,modes⟩ :=
    exists_two_mode_switch_copies h m (by dsimp [h]; omega)
  have bSize : B.card = 2*(m*s) := by rw [size]; ring
  have m_le : m ≤ m*s := by
    simpa only [mul_one] using Nat.mul_le_mul_left m (show 1 ≤ s from sPos)
  have spare : HasSpareComponents B := fun t ht =>
    ⟨t,ht,Relation.ReflTransGen.refl,0,degree 0 (t 0)⟩
  obtain ⟨D,E,H,lower,upper,even,connected,longD,degreeD,pad,padCard⟩ :=
    exists_balanced_affine_extension B (by omega) spare
      (fun i j => (degree i j).trans (by decide)) long (m*s) (by omega)
  have Tcap : D.card ≤ 8*s*m := by
    have bound : D.card ≤ 8*(m*s) := by omega
    simpa only [mul_assoc, mul_comm m s] using bound
  have grown : 32*(r+1) ≤ D.card := by
    have first : 4*m ≤ D.card := by omega
    simpa [m, codeLength, ← mul_assoc] using first
  have mh : 64*m ≤ 2^h := by
    have lt : m < 2^(m.log2+1) := Nat.lt_log2_self
    calc
      _ ≤ 64*2^(m.log2+1) := Nat.mul_le_mul_left _ lt.le
      _ = _ := by
        dsimp [h]
        rw [pow_succ 2 m.log2, pow_add 2 7 m.log2, show (2:ℕ)^7 = 128 by decide]
        ring
  have powerCap : 2^h ≤ 128*m := by
    dsimp [h]
    rw [pow_add, show (2:ℕ)^7 = 128 by decide]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  have firstCap : D.card ≤ (64*m)*2^h := calc
    _ ≤ 8*s*m := Tcap
    _ ≤ 8*(8*2^h)*m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 8 sCap)
    _ = _ := by ring
  have quadratic : D.card ≤ 524288*(r+1)^2 := calc
    _ ≤ (64*m)*2^h := firstCap
    _ ≤ (64*m)*(128*m) := Nat.mul_le_mul_left _ powerCap
    _ = _ := by dsimp [m,codeLength]; ring
  have girthCap : D.card ≤ 2^(2*h) := calc
    _ ≤ (64*m)*2^h := firstCap
    _ ≤ 2^h*2^h := Nat.mul_le_mul_right _ mh
    _ = _ := by rw [← pow_add, two_mul]
  have girth := noShort_of_card_le_pow (by omega) (by decide : 0<2) girthCap longD
  obtain ⟨best,fit,_⟩ := (modeMaximum_optimal row modes (fun _ => 1)).2
  refine ⟨D,grown,quadratic,even,connected,girth,degreeD,E.satisfiable ⟨best,fit⟩,?_,?_⟩
  · let added := E.selectedAddedRows
    let pick : Fin added.card ≃ ↥added :=
      (finCongr (Fintype.card_coe added).symm).trans (Fintype.equivFin ↥added).symm
    let left (i : Fin m) (j : Fin s) := boardEmbedding E.included (row (i,false,j))
    let right (i : Fin m) (j : Fin s) := boardEmbedding E.included (row (i,true,j))
    let extra (i : Fin added.card) := (pick i).val
    obtain ⟨u,C,shape,unit,desc,value⟩ := exists_block_max_affine_circuit left right extra
    have sub : 2*m*s + added.card ≤ D.card := by
      have count := E.card_old_add_selectedAddedRows_le
      rw [bSize] at count
      simpa only [added, mul_assoc] using count
    have budget := Nat.add_le_add_right (Nat.mul_le_mul_left 6 sub) 9
    refine ⟨u,C,shape,unit,
      ⟨desc.gates.trans budget, desc.references.trans budget, desc.denominatorBits.trans budget,
        fun a member => (desc.numeratorAbs a member).trans (Nat.pow_le_pow_right (by decide) budget)⟩, ?_⟩
    intro w
    have padding : (∑ i, w (extra i)) = ∑ t ∈ added, w t := by
      rw [← Finset.sum_attach added w]
      exact pick.sum_comp (fun t : ↥added => w t.val)
    have circuit : eval C w C.output = modeMaximum row (w ∘ boardEmbedding E.included) +
        ∑ t ∈ added, w t := by
      rw [value, padding]
      rfl
    have exactOld := modeMaximum_optimal row modes (w ∘ boardEmbedding E.included)
    constructor
    · intro flags valid
      rw [E.score_eq_old_add_selectedAddedRows w flags valid, circuit]
      exact add_le_add (exactOld.1 _ (E.restrict_satisfies valid)) le_rfl
    · obtain ⟨flags,valid,score⟩ := exactOld.2
      refine ⟨E.extend flags,E.extend_satisfies valid,?_⟩
      rw [E.score_eq_old_add_selectedAddedRows w _ (E.extend_satisfies valid),
        E.restrict_extend, score, circuit]
  · intro F ε terms radius accuracy representation
    let probe (z : BlockWord m) := E.extendInputWeights H (wordWeights row z)
    have preserves : PreservesPairSums probe := by
      intro a b c d mass t
      by_cases old : t.val ∈ B
      · simp only [probe, FixedCoverExtension.extendInputWeights, dite_eq_left old, wordWeights]
        exact mass _ _
      · simp only [probe, FixedCoverExtension.extendInputWeights, dite_eq_right old]
    have onLayer (z : BlockWord m) (balanced : balancedWord z) : BalancedInput D (probe z) := by
      apply E.balanced_extendInputWeights H pad padCard (by omega)
      · intro t
        exact twoWeight_range _
      · exact wordWeights_total row z balanced bSize
    have approx (z : BlockWord m) (balanced : balancedWord z) :
        |F (probe z) - ((E.addedScore H : ℝ)+blockScore s z)| ≤ ε := by
      have oldOpt := modeMaximum_optimal row modes (wordWeights row z)
      obtain ⟨flags,valid,achieves⟩ := oldOpt.2
      have above := (accuracy (probe z) (onLayer z balanced)).1 (E.extend flags) (E.extend_satisfies valid)
      have highScore := E.extendInputWeights_score H (wordWeights row z) (E.extend flags)
        (E.extend_satisfies valid)
      rw [E.restrict_extend, achieves, modeMaximum_wordWeights] at highScore
      change weightedScore (probe z) (point (E.extend flags)) = _ at highScore
      obtain ⟨other,good,below⟩ := (accuracy (probe z) (onLayer z balanced)).2
      have lowScore := E.extendInputWeights_score H (wordWeights row z) other good
      change weightedScore (probe z) (point other) = _ at lowScore
      have lowBound := oldOpt.1 _ (E.restrict_satisfies good)
      rw [modeMaximum_wordWeights] at lowBound
      exact abs_le.mpr ⟨by linarith only [above, highScore],by linarith only [below, lowScore, lowBound]⟩
    exact paired_block_affine_lower_bound r s D.card sPos Tcap (E.addedScore H) ε radius
      (BalancedInput D) F probe preserves onLayer approx representation

end PEqualNP.ResolutionCover.BalancedSlice
