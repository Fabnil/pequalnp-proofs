import InterceptCoverFace
import HalfCircuitLowerBound

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open BalancedSlice (RankInput ExactRankOptimizer ApproximatesBalanced rankProbe rankInput_rankProbe)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation matchingPolytope readCoordinates correlationPolytope
  correlation_inequality_bound_real weightedScore point)
open scoped BigOperators

/-- The connected half-slice family works whenever each direction has a
natural-slope attainer whose intercept is at least `-γ`. -/
theorem matching_half_integral_attainers_log_girth (n : ℕ) (nPos : 0<n) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 2543452160*n^4 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3≤q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ readCoordinates tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s) (ε γ : ℝ), 0≤ε → 0≤γ → ε+γ<1 → 2*ε<1 →
        IntegralAttainersAbove C γ → ApproximatesBalanced B (fun w => eval C w C.output) ε →
          (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  obtain ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,sat,injective,projects,_⟩ :=
    matching_half_maximum_log_girth n nPos
  refine ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,sat,injective,projects,?_⟩
  intro s C ε γ εNonneg γNonneg margin accuracy attainers approx
  have rankApprox : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε :=
    fun w rank => approx w ((rankInput_iff_balancedInput half w).mp rank)
  obtain ⟨E⟩ := rank_optimizer_formulation_of_integral_attainers C εNonneg γNonneg
    margin accuracy attainers banks degree (by omega) sat rankApprox
  have form : LinearFormulation (correlationPolytope n) (2*C.maximumGates.card) :=
    E.project (readCoordinates tap).toAffineMap projects
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using correlation_inequality_bound_real form

theorem integralAttainersAbove_zero_of_nonnegative_constants {V : Type} [Fintype V] {s : ℕ}
    (C : Circuit V s) (scales : NaturalScales C)
    (constants : ∀ (g : Fin s) (c : ℝ), C.gates g = .constant c → 0≤c) :
    IntegralAttainersAbove C 0 := by
  intro w
  obtain ⟨z,p,valid,value,coeff⟩ := flow_attains_natural_slopes C scales C.output w
  exact ⟨z,p,valid,value,coeff,by
    simpa only [neg_zero] using all_flow_intercepts_nonneg_of_constants C constants C.output z valid⟩

private theorem balanced_error_nonneg {B : Finset Triple} {q : ℕ}
    {F : (↥B → ℝ) → ℝ} {ε : ℝ} (half : B.card=2*q)
    (approx : ApproximatesBalanced B F ε) : 0≤ε := by
  classical
  have size : q≤(Finset.univ : Finset ↥B).card := by
    rw [Finset.card_univ,Fintype.card_coe,half]
    omega
  obtain ⟨S,_,count⟩ := Finset.exists_subset_card_eq size
  have onRank := rankInput_rankProbe S count
  obtain ⟨below,b,fit,above⟩ := approx (rankProbe S)
    ((rankInput_iff_balancedInput half (rankProbe S)).mp onRank)
  have lower := below b fit
  linarith only [lower,above]

/-- Nonnegative real constants supply the required attaining intercept bound. -/
theorem matching_half_nonnegative_constants_log_girth (n : ℕ) (nPos : 0<n) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 2543452160*n^4 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3≤q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ readCoordinates tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s) (ε : ℝ), NaturalScales C →
        (∀ (g : Fin s) (c : ℝ), C.gates g = .constant c → 0≤c) → ε<1/2 →
        ApproximatesBalanced B (fun w => eval C w C.output) ε →
          (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  obtain ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,sat,injective,projects,hard⟩ :=
    matching_half_integral_attainers_log_girth n nPos
  refine ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,sat,injective,projects,?_⟩
  intro s C ε scales constants small approx
  exact hard s C ε 0 (balanced_error_nonneg half approx) (by norm_num)
    (by linarith only [small]) (by linarith only [small])
    (integralAttainersAbove_zero_of_nonnegative_constants C scales constants) approx

private theorem int_le_of_real_lt_succ {a b : ℤ} (h : (a:ℝ) < (b:ℝ)+1) : a≤b := by
  have below : a < b+1 := by exact_mod_cast h
  omega

/-- Integer constants give exactness for an additive error strictly below one. -/
theorem exactRankOptimizer_of_integer_constants {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) (scales : NaturalScales C)
    (constants : ∀ (g : Fin s) (c : ℝ), C.gates g = .constant c → ∃ k : ℤ, c=(k:ℝ))
    {ε : ℝ} (small : ε<1) (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε) :
    ExactRankOptimizer B q (fun w => eval C w C.output) := by
  classical
  intro w rank
  have integerWeight (t : ↥B) : ∃ k : ℤ, w t = (k:ℝ) := by
    rcases rank.1 t with one|two
    · exact ⟨1,by simpa using one⟩
    · exact ⟨2,by simpa using two⟩
  choose amount weights using integerWeight
  have score (b : ↥B → Bool) : ∃ k : ℤ, weightedScore w (point b) = (k:ℝ) := by
    refine ⟨∑ t, if b t then amount t else 0,?_⟩
    rw [Int.cast_sum]
    unfold weightedScore
    apply Finset.sum_congr rfl
    intro t _
    cases flag : b t
    · simp [flag,point]
    · simp [flag,point,weights t]
  obtain ⟨k,hk⟩ := eval_integral_of_natural_scales C scales constants C.output w
    (fun t => ⟨amount t,weights t⟩)
  obtain ⟨below,b,fit,above⟩ := approx w rank
  have exactBelow (d : ↥B → Bool) (valid : Satisfies d (perfectCNF B)) :
      weightedScore w (point d) ≤ eval C w C.output := by
    obtain ⟨j,hj⟩ := score d
    have estimate := below d valid
    change weightedScore w (point d) ≤ eval C w C.output + ε at estimate
    rw [hj,hk] at estimate ⊢
    have order : j≤k := int_le_of_real_lt_succ (by linarith only [estimate,small])
    exact_mod_cast order
  refine ⟨exactBelow,b,fit,le_antisymm ?_ (exactBelow b fit)⟩
  obtain ⟨j,hj⟩ := score b
  change eval C w C.output ≤ weightedScore w (point b) + ε at above
  change eval C w C.output ≤ weightedScore w (point b)
  rw [hj,hk] at above ⊢
  have order : k≤j := int_le_of_real_lt_succ (by linarith only [above,small])
  exact_mod_cast order

/-- Natural constants preserve the unit error threshold on the half layer. -/
theorem matching_half_natural_constants_log_girth (n : ℕ) (nPos : 0<n) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 2543452160*n^4 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3≤q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ readCoordinates tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s) (ε : ℝ), NaturalScales C →
        (∀ (g : Fin s) (c : ℝ), C.gates g = .constant c → ∃ k : ℕ, c=(k:ℝ)) → ε<1 →
        ApproximatesBalanced B (fun w => eval C w C.output) ε →
          (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  obtain ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,sat,injective,projects,hard⟩ :=
    matching_half_nonnegative_constants_log_girth n nPos
  refine ⟨B,q,tap,lower,upper,connected,girth,qThree,half,banks,degree,sat,injective,projects,?_⟩
  intro s C ε scales constants small approx
  have nonnegative (g : Fin s) (c : ℝ) (gate : C.gates g=.constant c) : 0≤c := by
    obtain ⟨k,rfl⟩ := constants g c gate
    exact Nat.cast_nonneg _
  have integers (g : Fin s) (c : ℝ) (gate : C.gates g=.constant c) : ∃ k : ℤ, c=(k:ℝ) := by
    obtain ⟨k,equal⟩ := constants g c gate
    exact ⟨(k:ℤ),by simpa only [Int.cast_natCast] using equal⟩
  have rankApprox : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε :=
    fun w rank => approx w ((rankInput_iff_balancedInput half w).mp rank)
  have rounded := exactRankOptimizer_of_integer_constants C scales integers small rankApprox
  apply hard s C 0 scales nonnegative (by norm_num)
  intro w balance
  obtain ⟨below,b,fit,value⟩ := rounded w ((rankInput_iff_balancedInput half w).mpr balance)
  refine ⟨fun d valid => ?_,b,fit,?_⟩
  · simpa only [add_zero] using below d valid
  · simpa only [add_zero] using value.le

end PEqualNP.ResolutionCover.ScaledMaxPlus
