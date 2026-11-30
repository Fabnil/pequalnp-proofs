import StableSetReplicaBoards
import CalibratedApproxCorrelation

namespace PEqualNP.ResolutionCover.Polytope

open scoped BigOperators

/-- Any valid inequality with a zero-one coefficient mask remains valid after
adding the ℓ₁ radius to its right-hand side. -/
theorem coordinate_sum_le_of_l1Expansion {V : Type} [Fintype V] {Q : Set (V → ℝ)}
    {δ b : ℝ} (mask : Finset V) (valid : ∀ z ∈ Q, (∑ i ∈ mask, z i) ≤ b)
    {x : V → ℝ} (hx : x ∈ l1Expansion Q δ) : (∑ i ∈ mask, x i) ≤ b+δ := by
  classical
  obtain ⟨z,member,distance⟩ := hx
  have bound : (∑ i ∈ mask, x i) - (∑ i ∈ mask, z i) ≤ l1Distance x z := by
    rw [← Finset.sum_sub_distrib, l1Distance]
    calc
      _ ≤ ∑ i ∈ mask, |x i-z i| := Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ mask)
        (fun _ _ _ => abs_nonneg _)
  linarith only [bound,distance,valid z member]

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation averageRead l1Distance l1Distance_averageRead_le l1Expansion
  matchingPolytope stableSetPolytope stableSet_switch_replica_board)

/-- For sparse stable-set targets the board pays for one replicated track per
vertex. The error budget scales inversely with this linear dimension. -/
theorem matching_calibrated_stableSet_switch_copy_budget {n d r : ℕ}
    (G : SimpleGraph (Fin n)) (nLarge : 18 ≤ n) (rPos : 0 < r)
    (degree : ∀ u, (G.neighborSet u).ncard ≤ d)
    (sizeGirth : 8*(253*(1+2*d))*n ≤ 2^(2*r)) (A : ℕ) (Apos : 0 < A) :
    ∃ (R : ℕ) (B : Finset Triple) (q : ℕ),
      n*R ≤ B.card ∧ B.card ≤ (253*(1+2*d))*n*R ∧
      r ≤ B.card.log2 ∧ B.card.log2 ≤ 4*r ∧ BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ k (C : Circuit ↥B k) (E : ℕ) (ε : ℝ), SharedMinusUnit C → ε ≤ (E:ℝ) →
        RankCoverPeakCertificate B q (fun w => eval C w C.output) ε →
        eval C (fun _ => 3) C.output ≤ 3*(q:ℝ)+(E:ℝ) →
        A*(253*(1+2*d))*n*E ≤ B.card →
        ∃ P : Set (Fin n → ℝ), Nonempty (LinearFormulation P (2*C.maximumGates.card+2*n+3)) ∧
          stableSetPolytope G ⊆ P ∧ P ⊆ l1Expansion (stableSetPolytope G) (345/(A:ℝ)) := by
  obtain ⟨R,B,q,tap,rLower,_,lower,upper,lgLower,lgUpper,connected,girth,qLarge,half,banks,
    degreeThree,possible,injective,projects⟩ :=
    stableSet_switch_replica_board G (by omega) rPos degree sizeGirth
  refine ⟨R,B,q,lower,upper,lgLower,lgUpper,connected,girth,qLarge,half,banks,degreeThree,possible,?_⟩
  intro k C E ε shape error cert calibration budget
  have copiesPos : 0 < R := (by positivity : 0 < (2:ℕ)^r).trans_le rLower
  let factor := (253*(1+2*d))*n
  have factorPos : 0 < factor := by dsimp only [factor]; positivity
  have scaled : A*E ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ factorPos
    calc
      _ = A*(253*(1+2*d))*n*E := by dsimp only [factor]; ring
      _ ≤ B.card := budget
      _ ≤ factor*R := upper
      _ = _ := Nat.mul_comm _ _
  have within : E ≤ R := (by
    simpa only [one_mul] using Nat.mul_le_mul_right E (show 1 ≤ A from Apos) : E ≤ A*E).trans scaled
  have many : 18*R ≤ B.card := (Nat.mul_le_mul_right R nLarge).trans lower
  have room : 3*(2*E+1) ≤ q := by omega
  have contract (x y : ↥B → ℝ) :
      l1Distance (averageRead tap x) (averageRead tap y) ≤ (R:ℝ)⁻¹*l1Distance x y := by
    rw [← div_eq_inv_mul]
    exact l1Distance_averageRead_le tap injective copiesPos x y
  obtain ⟨P,⟨form⟩,inside,outside⟩ := calibrated_approx_projection_formulation C shape half room
    banks degreeThree error cert calibration (averageRead tap) projects (by positivity) contract
  have shrink : (R:ℝ)⁻¹*(345*(E:ℝ)) ≤ 345/(A:ℝ) := by
    have rReal : 0 < (R:ℝ) := by exact_mod_cast copiesPos
    have aReal : 0 < (A:ℝ) := by exact_mod_cast Apos
    have enough : (A:ℝ)*(E:ℝ) ≤ R := by exact_mod_cast scaled
    rw [← div_eq_inv_mul,div_le_div_iff₀ rReal aReal]
    nlinarith only [enough]
  refine ⟨P,⟨?_⟩,inside,?_⟩
  · simpa only [Fintype.card_fin] using form
  · intro x hx
    obtain ⟨z,valid,close⟩ := outside hx
    exact ⟨z,valid,close.trans shrink⟩

end PEqualNP.ResolutionCover.ScaledMaxPlus
