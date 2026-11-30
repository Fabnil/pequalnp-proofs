import SwitchCopyBounds

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open BalancedSlice (ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (averageRead matchingPolytope correlationPolytope)

theorem switch_copy_girth_size {n b r : ℕ} (cover : n ≤ 2^b) (within : 8+b ≤ r) :
    22184*n*n ≤ 2^(2*r) := calc
  _ ≤ 22184*(2^b)*(2^b) := Nat.mul_le_mul (Nat.mul_le_mul_left 22184 cover) cover
  _ ≤ 65536*(2^b)*(2^b) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  _ = 2^(2*(8+b)) := by
    rw [show (65536:ℕ)=2^16 by decide, ← pow_add, ← pow_add]
    congr 1
    omega
  _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 within)

/-- With switch-internal copies a fixed power budget `T^(u/v)` is admissible
for every `u<v`, including powers above the square root. -/
theorem matching_switch_copy_power_budget (n u v : ℕ) (nFive : 5 ≤ n) (sublinear : u < v) :
    let d := max 1 (2*u)
    ∃ (s : ℕ) (B : Finset Triple) (q : ℕ) (tap : Pair n × Fin s → ↥B),
      n*n*s ≤ B.card ∧ B.card ≤ 22184*2^(16+24*u+2*d)*n^(2+2*d) ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3 ≤ q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun row => row i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ averageRead tap '' matchingPolytope B=correlationPolytope n ∧
      ∀ k (C : Circuit ↥B k) (K E : ℕ) (ε L : ℝ), SharedMinusUnit C → ε ≤ (E:ℝ) →
        ApproximatesBalanced B (fun w => eval C w C.output) ε → MinusProbeWitnesses C K →
        (K+E)^v ≤ B.card^u → CorrelationRelaxationBound n 78 L →
          L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  let b := n.log2+1
  let d := max 1 (2*u)
  let r := 8+12*u+d*b
  have nPos : 0 < n := by omega
  have rPos : 0 < r := by dsimp [r]; omega
  have low : n ≤ 2^b := Nat.lt_log2_self.le
  have high : 2^b ≤ 2*n := by
    dsimp [b]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le nPos.ne')
  have rGirth : 8+b ≤ r := by
    have base : b ≤ d*b := by
      simpa only [one_mul] using Nat.mul_le_mul_right b (le_max_left 1 (2*u))
    dsimp only [r]
    omega
  obtain ⟨s,B,q,tap,sLower,sUpper,lower,upper,connected,girth,qLarge,half,banks,degree,possible,
    injective,projects,transfer⟩ :=
    matching_switch_copy_bound n r nFive rPos (switch_copy_girth_size low rGirth)
  have sPos : 0 < s := (by positivity : 0 < (2:ℕ)^r).trans_le sLower
  have powCap : 2^(2*r) ≤ 2^(16+24*u+2*d)*n^(2*d) := calc
    _ = 2^(16+24*u)*((2^b)^(2*d)) := by
      rw [← pow_mul,← pow_add]
      congr 1
      dsimp only [r]
      ring
    _ ≤ 2^(16+24*u)*(2*n)^(2*d) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
    _ = _ := by rw [mul_pow,pow_add (2:ℕ) (16+24*u) (2*d)]; ring
  have cap : B.card ≤ 22184*2^(16+24*u+2*d)*n^(2+2*d) := calc
    _ ≤ 2773*n*n*(8*2^(2*r)) := upper.trans (Nat.mul_le_mul_left _ sUpper)
    _ = 22184*n*n*2^(2*r) := by ring
    _ ≤ 22184*n*n*(2^(16+24*u+2*d)*n^(2*d)) := Nat.mul_le_mul_left _ powCap
    _ = _ := by rw [pow_add n 2 (2*d),pow_two]; ring
  have manyCopies : (2773*n*n)^u ≤ s := by
    have base : 2*u*b ≤ d*b := Nat.mul_le_mul_right _ (le_max_right _ _)
    have exponents : (12+b+b)*u ≤ r := by
      rw [show (12+b+b)*u=12*u+2*u*b by ring]
      dsimp only [r]
      omega
    calc
      _ ≤ (4096*(2^b)*(2^b))^u := Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 2773≤4096) low) low) _
      _ = 2^((12+b+b)*u) := by
        rw [show (4096:ℕ)=2^12 by decide, ← pow_add, ← pow_add, ← pow_mul]
      _ ≤ 2^r := Nat.pow_le_pow_right (by decide) exponents
      _ ≤ _ := sLower
  have amplified : B.card^u ≤ s^v := calc
    _ ≤ ((2773*n*n)*s)^u := Nat.pow_le_pow_left upper _
    _ = (2773*n*n)^u*s^u := mul_pow _ _ _
    _ ≤ s*s^u := Nat.mul_le_mul_right _ manyCopies
    _ = s^(u+1) := by rw [pow_succ,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right sPos (by omega)
  refine ⟨s,B,q,tap,lower,cap,connected,girth,qLarge,half,banks,degree,possible,injective,projects,?_⟩
  intro k C K E ε L shape error approx witnesses budget hard
  have within : K+E ≤ s :=
    (Nat.pow_le_pow_iff_left (by omega : v≠0)).mp (budget.trans amplified)
  exact transfer k C K E ε L shape error approx witnesses within hard

end PEqualNP.ResolutionCover.ScaledMaxPlus
