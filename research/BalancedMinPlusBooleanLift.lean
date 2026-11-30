import BalancedMinPlusOptimizers

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.MetaComplexity (HasCircuitSize)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open BalancedSlice (BalancedInput ApproximatesBalanced)
open ExplicitReal ExplicitReal.BooleanLift ExplicitReal.MaxAffineLift
open PerfectCover (Triple perfectCNF)
open MonotoneReal (bitValue)
open ThresholdCNF
open scoped BigOperators

private abbrev coverSize (B : Finset Triple) : ℕ := (B.image (fun t => t 0)).card
private abbrev thresholdCount (B : Finset Triple) : ℕ := 2*coverSize B

def thresholdPulse (B : Finset Triple) (k : Fin (thresholdCount B)) :
    Pulse (Fintype.card ↥B) :=
  k.castLE (by
    have cap : coverSize B ≤ B.card := Finset.card_image_le
    rw [Fintype.card_coe]
    change 2*coverSize B ≤ B.card+B.card
    omega)

/-- Read the board's Boolean vector in the same order as the circuit inputs. -/
noncomputable def thresholdEncoding (B : Finset Triple) (x : ↥B → Bool) :
    Fin (Fintype.card ↥B) → Bool :=
  fun i => x ((Fintype.equivFin ↥B).symm i)

/-- Threshold `k+1` on the maximum cover score with weights one or two. -/
noncomputable def boardThresholdBit (B : Finset Triple) (k : ℕ)
    (x : Fin (Fintype.card ↥B) → Bool) : Bool := by
  classical
  exact decide (∃ b : ↥B → Bool, Satisfies b (perfectCNF B) ∧
    k+1 ≤ boardScore B (fun e => x (Fintype.equivFin ↥B e)) b)

theorem boardThresholdBit_eval (B : Finset Triple) (k : Fin (thresholdCount B))
    (x : ↥B → Bool) :
    bitValue (boardThresholdBit B k.val (thresholdEncoding B x)) =
      thresholdValue B x (thresholdPulse B k) := by
  classical
  have code : (fun e => thresholdEncoding B x (Fintype.equivFin ↥B e)) = x := by
    funext e
    simp [thresholdEncoding]
  simp only [boardThresholdBit, code, thresholdValue, thresholdPulse, Fin.val_castLE, bitValue]
  split <;> simp_all

/-- Boolean threshold circuits need only answer correctly on the balanced
layer. A uniform bound on their sizes gives an exact min-plus optimizer
with bounded natural constants. -/
theorem exists_min_plus_of_balanced_boolean_thresholds (B : Finset Triple)
    (even : Even B.card) (possible : Satisfiable (perfectCNF B)) (h : ℕ)
    (f : Fin (thresholdCount B) → (Fin (Fintype.card ↥B) → Bool) → Bool)
    (small : ∀ k, HasCircuitSize (Fintype.card ↥B) (f k) h)
    (correct : ∀ w, BalancedInput B w → ∀ k,
      bitValue (f k (thresholdEncoding B (decodeWeights w))) =
        thresholdValue B (decodeWeights w) (thresholdPulse B k)) :
    ∃ (s : ℕ) (C : MinPlus.Circuit ↥B s),
      s ≤ 20*B.card*(TopCappedRails.budget B.card+8*h+3)+25*B.card+67 ∧
      C.BoundedConstants (coverSize B) ∧ ExactBalancedCost B (fun x => C.eval x C.output) := by
  classical
  let n := Fintype.card ↥B
  let limit := thresholdCount B
  let S := TopCappedRails.budget n+8*h
  let taps (i : Fin n) : Bool ⊕ ↥B := .inr ((Fintype.equivFin ↥B).symm i)
  have tapped (x : ↥B → Bool) : tappedBits taps x = thresholdEncoding B x := rfl
  have shore : coverSize B ≤ B.card := Finset.card_image_le
  have room : limit ≤ n+n := by
    change 2*coverSize B ≤ n+n
    dsimp [n]
    rw [Fintype.card_coe]
    omega
  have rankCap : B.card/2 ≤ n := by dsimp [n]; rw [Fintype.card_coe]; omega
  have parts (k : Fin limit) : ∃ (r : ℕ) (D : ExplicitReal.Circuit ↥B r),
      BinaryMaxAffine D ∧ IntegralUnitParameters D 1 ∧ DescriptionBound D S ∧
      (∀ w, BalancedInput B w → ExplicitReal.eval D w D.output =
        thresholdValue B (decodeWeights w) (thresholdPulse B k)) ∧
      ExplicitReal.eval D (fun _ => 2) D.output ≤ 1 := by
    obtain ⟨r,D,shape,integral,cost,reads,bits⟩ :=
      exists_top_capped_boolean_lift taps (small k) (B.card/2) rankCap
    refine ⟨r,D,shape,integral,cost,?_,?_⟩
    · intro w balanced
      have total : (∑ e, w e) = ((n+B.card/2:ℕ):ℝ) := by
        simpa only [n,Fintype.card_coe] using balanced.2
      rw [reads w balanced.1 total, tapped, correct w balanced k]
    · rcases bits (fun _ => 2) (fun _ => Or.inr rfl) with value | value
      · rw [value]
        norm_num
      · rw [value]
  choose sz D shape integral desc reads top using parts
  let values (k : Fin limit) (w : ↥B → ℝ) := ExplicitReal.eval (D k) w (D k).output
  obtain ⟨r,R,binary,parameters,cost,sum⟩ :=
    exists_binary_circuit_sum limit S 1 (by decide) values (fun _ => True)
      (fun k => ⟨sz k,D k,shape k,integral k,desc k,fun _ _ => rfl⟩)
  obtain ⟨t,T,convert,unit,evalT⟩ :=
    ScaledMaxPlus.exists_shared_minus_of_binary_max_affine R 1 binary parameters
  let F (w : ↥B → ℝ) := ∑ k : Fin limit, thresholdValue B (decodeWeights w) (thresholdPulse B k)
  have optimum := approximatesOneTwo_zero_of_bounded_threshold_sum B limit room
    (boardCoverScore_le B) possible F (by
      intro x
      have code : decodeWeights (fun e => if x e then 2 else 1) = x := by
        funext e
        cases hx : x e <;> norm_num [decodeWeights,hx]
      change (∑ k : Fin limit, thresholdValue B
        (decodeWeights (fun e => if x e then 2 else 1)) (thresholdPulse B k)) = _
      rw [code]
      exact Finset.sum_congr rfl (fun k _ => congrArg (thresholdValue B x) (Fin.ext rfl)))
  have exactness : ApproximatesBalanced B (fun w => ScaledMaxPlus.eval T w T.output) 0 := by
    intro w balanced
    have agree : ScaledMaxPlus.eval T w T.output = F w := by
      rw [evalT, sum w trivial]
      exact Finset.sum_congr rfl (fun k _ => reads k w balanced)
    simpa only [agree] using optimum w balanced.1
  have topBound : ScaledMaxPlus.eval T (fun _ => 2) T.output ≤ 2*(coverSize B:ℝ) := by
    rw [evalT, sum _ trivial]
    calc
      _ ≤ ∑ _k : Fin limit, (1:ℝ) := Finset.sum_le_sum (fun k _ => top k)
      _ = (limit:ℝ) := by simp
      _ = _ := by simp [limit]
  obtain ⟨u,U,extend,unitU,exactU,diag⟩ :=
    ScaledMaxPlus.exists_endpoint_capped_extension T unit possible exactness topBound
  obtain ⟨s,C,step,constant,answer⟩ :=
    exists_min_plus_of_exact_top even U unitU exactU (diag 2 (by norm_num) le_rfl)
  refine ⟨s,C,?_,constant,answer⟩
  let sumCap := (2*B.card)*(S+3)+1
  have sizeR : r ≤ sumCap :=
    cost.gates.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right (S+3) (Nat.mul_le_mul_left 2 shore)) 1)
  calc
    _ ≤ 5*u+2 := step
    _ ≤ 5*(2*sumCap+5+5*B.card+6)+2 := by omega
    _ = 20*B.card*(S+3)+25*B.card+67 := by dsimp [sumCap]; ring
    _ = _ := by simp [S,n]

theorem exists_min_plus_of_boolean_thresholds (B : Finset Triple)
    (even : Even B.card) (possible : Satisfiable (perfectCNF B)) (h : ℕ)
    (small : ∀ k : Fin (thresholdCount B),
      HasCircuitSize (Fintype.card ↥B) (boardThresholdBit B k.val) h) :
    ∃ (s : ℕ) (C : MinPlus.Circuit ↥B s),
      s ≤ 20*B.card*(TopCappedRails.budget B.card+8*h+3)+25*B.card+67 ∧
      C.BoundedConstants (coverSize B) ∧ ExactBalancedCost B (fun x => C.eval x C.output) :=
  exists_min_plus_of_balanced_boolean_thresholds B even possible h
    (fun k => boardThresholdBit B k.val) small
    (fun w _ k => boardThresholdBit_eval B k (decodeWeights w))

end PEqualNP.ResolutionCover.RationalSimulation
