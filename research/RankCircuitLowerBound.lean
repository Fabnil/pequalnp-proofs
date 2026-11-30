import RankCoverFace
import RankCorrelationBoards

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open BalancedSlice (RankInput ExactRankOptimizer)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation matchingPolytope readCoordinates correlationPolytope
  correlation_inequality_bound_real rank_correlation_polytope_projection weightedScore point)
open scoped BigOperators

/-- The rank tests suffice to transfer the correlation formulation bound. -/
theorem rank_circuit_bound_of_projection {B : Finset Triple} {n q s : ℕ}
    (C : Circuit ↥B s) (natural : NatMaxPlus C)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (exactness : ExactRankOptimizer B q (fun w => eval C w C.output))
    (tap : Pair n → ↥B)
    (projects : readCoordinates tap '' matchingPolytope B = correlationPolytope n) :
    (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  have sat := matching_sat_of_projection B tap projects
  obtain ⟨E⟩ := rank_optimizer_matching_formulation C natural banks degree room sat exactness
  have form : LinearFormulation (correlationPolytope n) (2*C.maximumGates.card) :=
    E.project (readCoordinates tap).toAffineMap projects
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using correlation_inequality_bound_real form

/-- Number of maximum gates for natural max-plus on the rank of a cover. -/
theorem matching_rank_maximum_lower_bound (n h : ℕ) (nPos : 0<n) (hTwo : 2≤h) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 882*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0<q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ q+3≤B.card ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ readCoordinates tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s), NatMaxPlus C →
        ExactRankOptimizer B q (fun w => eval C w C.output) →
          (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  obtain ⟨B,q,tap,lower,upper,girth,qPos,banks,degree,room,injective,projects⟩ :=
    rank_correlation_polytope_projection n h nPos hTwo
  exact ⟨B,q,tap,lower,upper,girth,qPos,banks,degree,room,matching_sat_of_projection B tap projects,
    injective,projects,fun _ C natural exactness =>
      rank_circuit_bound_of_projection C natural banks degree room exactness tap projects⟩

private theorem rank_board_cap {B : Finset Triple} {n h : ℕ} (nPos : 0<n)
    (upper : B.card ≤ 882*2^h*(n+10*n*n)) : B.card ≤ 9702*2^h*n^2 := by
  have square : n ≤ n*n := by
    simpa using Nat.mul_le_mul_left n (show 1≤n by omega)
  calc
    _ ≤ 882*2^h*(n+10*n*n) := upper
    _ ≤ 882*2^h*(n*n+10*n*n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right square _)
    _ = _ := by ring

/-- Parameterize logarithmic girth by `n = 2^h`; the board has at most
`9702 n^3` rows. -/
theorem matching_rank_maximum_growing_girth (h : ℕ) (hTwo : 2≤h) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair (2^h) → ↥B),
      (2^h)^2≤B.card ∧ B.card≤9702*(2^h)^3 ∧ NoShort h B ∧ 0<q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ q+3≤B.card ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ readCoordinates tap '' matchingPolytope B = correlationPolytope (2^h) ∧
      ∀ s (C : Circuit ↥B s), NatMaxPlus C →
        ExactRankOptimizer B q (fun w => eval C w C.output) →
          (3/2 : ℝ)^(2^h) ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  have pos : 0<(2:ℕ)^h := by positivity
  obtain ⟨B,q,tap,lower,upper,girth,qPos,banks,degree,room,sat,injective,projects,hard⟩ :=
    matching_rank_maximum_lower_bound (2^h) h pos hTwo
  have minRows : (2^h)^2≤B.card := by rw [pow_two]; omega
  have maxRows : B.card≤9702*(2^h)^3 := by
    calc
      _ ≤ 9702*2^h*(2^h)^2 := rank_board_cap pos upper
      _ = _ := by ring
  exact ⟨B,q,tap,minRows,maxRows,girth,qPos,banks,degree,room,sat,injective,projects,hard⟩

/-- Stronger girth threshold in terms of the actual row count. -/
theorem matching_rank_maximum_log_girth (n : ℕ) (nPos : 0<n) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n → ↥B),
      n+n*n≤B.card ∧ B.card≤635830272*n^4 ∧ NoShort (B.card.log2/2) B ∧ 0<q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ q+3≤B.card ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ readCoordinates tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s), NatMaxPlus C →
        ExactRankOptimizer B q (fun w => eval C w C.output) →
          (3/2 : ℝ)^n ≤ 2*(C.maximumGates.card : ℝ)+1 := by
  let h := 16+2*n.log2
  let M : ℕ := 2^n.log2
  obtain ⟨B,q,tap,lower,upper,girth,qPos,banks,degree,room,sat,injective,projects,hard⟩ :=
    matching_rank_maximum_lower_bound n h nPos (by dsimp [h]; omega)
  have mLe : M ≤ n := Nat.log2_self_le nPos.ne'
  have twoM : n < 2*M := by
    have next : n < 2^(n.log2+1) := Nat.lt_log2_self
    simpa [M,pow_succ,Nat.mul_comm] using next
  have power : 2^h = 65536*M^2 := by
    dsimp [h,M]
    rw [pow_add,show 2*n.log2=n.log2+n.log2 by omega,pow_add,pow_two]
    norm_num
  have rows := rank_board_cap nPos upper
  have goodPower : 9702*n^2 ≤ 2^h := calc
    _ ≤ 9702*(2*M)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left twoM.le _)
    _ = 38808*M^2 := by ring
    _ ≤ 65536*M^2 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := power.symm
  have sizePower : B.card ≤ 2^(2*h) := calc
    _ ≤ 9702*2^h*n^2 := rows
    _ = 2^h*(9702*n^2) := by ring
    _ ≤ 2^h*2^h := Nat.mul_le_mul_left _ goodPower
    _ = 2^(2*h) := by rw [← pow_add,show h+h=2*h by omega]
  have depth : B.card.log2 < 2*h+1 := (Nat.log2_lt (by omega : B.card ≠ 0)).2
    (sizePower.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have long : NoShort (B.card.log2/2) B := by
    intro l short
    exact girth l (by omega)
  have powerCap : 2^h ≤ 65536*n^2 := by
    rw [power]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mLe _)
  have finalCap : B.card ≤ 635830272*n^4 := calc
    _ ≤ 9702*2^h*n^2 := rows
    _ ≤ 9702*(65536*n^2)*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powerCap)
    _ = _ := by ring
  exact ⟨B,q,tap,lower,finalCap,long,qPos,banks,degree,room,sat,injective,projects,hard⟩

/-- The maximum score can be approximated from above and below on this rank. -/
def ApproximatesRankOptimizer (B : Finset Triple) (q : ℕ) (F : (↥B → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ w, RankInput B q w →
    (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ F w + ε) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b) + ε

private theorem integral_score {V : Type} [Fintype V] (w x : V → ℝ)
    (weights : ∀ v, ∃ k : ℕ, w v = (k:ℝ)) (coefficients : ∀ v, ∃ k : ℕ, x v = (k:ℝ)) :
    ∃ k : ℕ, weightedScore w x = (k:ℝ) := by
  classical
  choose a hA using weights
  choose b hB using coefficients
  refine ⟨∑ v, a v*b v,?_⟩
  rw [Nat.cast_sum]
  unfold weightedScore
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hA v,hB v,Nat.cast_mul]

private theorem nat_le_of_real_lt_succ {j k : ℕ} (h : (j:ℝ) < (k:ℝ)+1) : j ≤ k := by
  have below : j < k+1 := by exact_mod_cast h
  omega

/-- Every cover score and the natural max-plus output are integers on
binary weights. Thus an absolute error strictly below one is already zero. -/
theorem exactRankOptimizer_of_error_lt_one {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) (natural : NatMaxPlus C) {ε : ℝ} (small : ε<1)
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε) :
    ExactRankOptimizer B q (fun w => eval C w C.output) := by
  intro w valid
  have weights (v : ↥B) : ∃ k : ℕ, w v = (k:ℝ) := by
    rcases valid.1 v with one|two
    · exact ⟨1,by simpa using one⟩
    · exact ⟨2,by simpa using two⟩
  have covers (b : ↥B → Bool) : ∃ k : ℕ, weightedScore w (point b) = (k:ℝ) := by
    apply integral_score w (point b) weights
    intro v
    exact ⟨(b v).toNat,by cases bit : b v <;> simp [point,bit]⟩
  have circuit : ∃ k : ℕ, eval C w C.output = (k:ℝ) := by
    obtain ⟨z,p,_,value,coeff⟩ := flow_attains_integral C natural C.output w
    rw [←value,affineEval,flowPoint_none_of_natMaxPlus C natural z,zero_add]
    exact integral_score w (fun i => flowPoint C z (some i)) weights (fun i => ⟨p i,coeff i⟩)
  obtain ⟨k,hk⟩ := circuit
  obtain ⟨below,b,hb,near⟩ := approx w valid
  have atMost (d : ↥B → Bool) (hd : Satisfies d (perfectCNF B)) :
      weightedScore w (point d) ≤ eval C w C.output := by
    obtain ⟨j,hj⟩ := covers d
    have h := below d hd
    change weightedScore w (point d) ≤ eval C w C.output + ε at h
    rw [hj,hk] at h ⊢
    have le : j ≤ k := nat_le_of_real_lt_succ (by linarith only [h,small])
    exact_mod_cast le
  refine ⟨atMost,b,hb,le_antisymm ?_ (atMost b hb)⟩
  obtain ⟨j,hj⟩ := covers b
  change eval C w C.output ≤ weightedScore w (point b) + ε at near
  change eval C w C.output ≤ weightedScore w (point b)
  rw [hj,hk] at near ⊢
  have le : k ≤ j := nat_le_of_real_lt_succ (by linarith only [near,small])
  exact_mod_cast le

end PEqualNP.ResolutionCover.ScaledMaxPlus
