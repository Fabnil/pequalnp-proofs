import AveragedMinusReuse

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open BalancedSlice (ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (averageRead correlationPolytope matchingPolytope)

theorem CorrelationRelaxationBound.mono_shift {n : ℕ} {δ Δ L : ℝ}
    (hard : CorrelationRelaxationBound n Δ L) (le : δ ≤ Δ) :
    CorrelationRelaxationBound n δ L := by
  intro r P F contains shifted
  exact hard r P F contains (fun a x hx => (neg_le_neg le).trans (shifted a x hx))

theorem reuse_room_and_shift_of_sum_le_replicas {T q R K E : ℕ} (rPos : 0 < R)
    (half : T = 2*q) (rows : 18*R ≤ T) (within : K+E ≤ R) :
    3*(2*E+1) ≤ q ∧ (32*(K:ℝ)+78*(E:ℝ))/(R:ℝ) ≤ 78 := by
  refine ⟨by omega, ?_⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr rPos)).mpr
  have budget_real : (K:ℝ)+(E:ℝ) ≤ (R:ℝ) := by exact_mod_cast within
  linarith only [budget_real,Nat.cast_nonneg (α:=ℝ) K]

/-- For a fixed power `u/v < 1/2`, the size is polynomial in the parameter
`m`, and the shift stays constant for a reuse-plus-error budget of
`T^(u/v)`. The correlation dimension is `m^(v-2u)`. -/
theorem matching_averaged_minus_power_budget (m u v : ℕ) (five : 5 ≤ m)
    (below : 2*u < v) :
    let n : ℕ := m^(v-2*u)
    let R : ℕ := 2543452160^u*m^(4*u)
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n × Fin R → ↥B),
      n+n*n*R ≤ B.card ∧ B.card ≤ 2543452160^(2*u+1)*m^(4*v) ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3 ≤ q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun x => x i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ averageRead tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s) (K E : ℕ) (ε L : ℝ), SharedMinusUnit C → ε ≤ (E:ℝ) →
        ApproximatesBalanced B (fun w => eval C w C.output) ε → MinusProbeWitnesses C K →
        (K+E)^v ≤ B.card^u → CorrelationRelaxationBound n 78 L →
          L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  let n : ℕ := m^(v-2*u)
  let R : ℕ := 2543452160^u*m^(4*u)
  have mPos : 0 < m := by omega
  have nFive : 5 ≤ n := five.trans (by
    dsimp [n]
    simpa only [pow_one] using Nat.pow_le_pow_right mPos (by omega : 1 ≤ v-2*u))
  have nPos : 0 < n := by omega
  have rPos : 0 < R := by dsimp [R]; positivity
  obtain ⟨B,q,tap,lower,upper,connected,long,qLarge,half,banks,degree,possible,injective,projects,transfer⟩ :=
    matching_averaged_minus_reuse_log_girth n R nPos rPos
  have nPower : n^4=m^(4*(v-2*u)) := by
    dsimp [n]
    rw [← pow_mul, Nat.mul_comm (v-2*u) 4]
  have rPower : R^2=2543452160^(2*u)*m^(8*u) := by
    dsimp [R]
    rw [mul_pow, ← pow_mul, ← pow_mul, show u*2=2*u by omega, show (4*u)*2=8*u by omega]
  have size_eq : 2543452160*n^4*R^2=2543452160^(2*u+1)*m^(4*v) := calc
    _ = 2543452160^(2*u)*2543452160*(m^(4*(v-2*u))*m^(8*u)) := by rw [nPower,rPower]; ring
    _ = _ := by rw [← pow_succ, ← pow_add, show 4*(v-2*u)+8*u=4*v by omega]
  have cap := upper.trans_eq size_eq
  refine ⟨B,q,tap,lower,cap,connected,long,qLarge,half,banks,degree,possible,injective,projects,?_⟩
  intro s C K E ε L shape error approx witnesses budget hard
  have amplified : B.card^u ≤ R^v := calc
    _ ≤ (2543452160^(2*u+1)*m^(4*v))^u := Nat.pow_le_pow_left cap _
    _ = 2543452160^((2*u+1)*u)*m^((4*v)*u) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 2543452160^(u*v)*m^((4*u)*v) := by
      rw [show (4*v)*u=(4*u)*v by ring]
      have grow : (2*u+1)*u ≤ u*v := by
        simpa only [Nat.mul_comm v u] using Nat.mul_le_mul_right u (by omega : 2*u+1 ≤ v)
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) grow)
    _ = R^v := by dsimp [R]; rw [mul_pow, ← pow_mul, ← pow_mul]
  have within : K+E ≤ R := by
    by_contra! exceeds
    exact (not_lt_of_ge (budget.trans amplified)) (Nat.pow_lt_pow_left exceeds (by omega))
  have large : 18 ≤ n*n := by
    exact (show 18 ≤ 5*5 by decide).trans (Nat.mul_le_mul nFive nFive)
  have atLeast : 18*R ≤ B.card := by
    have multiplied := Nat.mul_le_mul_right R large
    omega
  obtain ⟨room,shift⟩ := reuse_room_and_shift_of_sum_le_replicas rPos half atLeast within
  exact transfer s C K E ε L shape room error approx witnesses (hard.mono_shift shift)

end PEqualNP.ResolutionCover.ScaledMaxPlus
