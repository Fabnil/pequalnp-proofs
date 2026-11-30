import BooleanCliqueProbe

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.MonotoneMatching (Edge)
open PerfectCover (Triple perfectCNF)
open ExplicitReal BinaryWeights

/-- A single polynomial bounds the rational descriptions on all satisfiable
degree-three boards with the stated logarithmic girth. An optimizer may depend
on the board and must work on its entire weight cube. -/
def OneTwoOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), NoShort (B.card.log2 / 3) B →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : ExplicitReal.Circuit ↥B s) (ε : ℝ),
      DescriptionBound C (p.eval B.card) ∧ ε < 1/2 ∧
      ApproximatesOneTwo B (fun w => eval C w C.output) ε

theorem polynomial_eval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _))

private def compilerGateBound {R : Type} [Semiring R] (T S W : R) : R :=
  let affine := W + 30*(W+1)^2 + 20*(W+1)
  let product := W + 30*(W+1)^2
  let comparison := 20*(W+2)+1+4*W
  T*W*6 + ((1+S*affine+S*(affine+6*W+4*product+3*comparison)) +
    W+product+20*(W+2)+1)

private theorem compiler_cost_le {V : Type} {s : ℕ} (C : ExplicitReal.Circuit V s)
    {T S W u w : ℕ} (inputs : u ≤ T) (gates : s ≤ S) (refs : C.readCount ≤ S)
    (width : w+1 ≤ W) :
    u*(w+1)*6+wordThresholdCost (C.integerize C.commonDenom) w ≤ compilerGateBound T S W := by
  simp only [wordThresholdCost, compiledWordCost_eq, integerize_readCount, affineWordTermCost,
    constantProductCost, compareMuxCost, compilerGateBound]
  rw [show w+3 = (w+1)+2 by omega]
  gcongr

/-- The circuit budget in the external input size, for a polynomial port bound
and a polynomial bound on the rational description in the number of ports. -/
noncomputable def optimizerGatePolynomial (p T : Polynomial ℕ) : Polynomial ℕ :=
  let S := p.comp T
  compilerGateBound T S ((3*S+1)*S+4*T+4)

theorem cb_mono_optimizerGatePolynomial {V U : Type} {s u t n : ℕ}
    {C : ExplicitReal.Circuit V s} {p T : Polynomial ℕ} {test : (U → Bool) → Bool}
    (inputCap : u ≤ T.eval n) (size : DescriptionBound C (p.eval u)) (tCap : t ≤ 4*u+1)
    (compiled :
      let w := fractionMagnitudeBits s (p.eval u) (2*(p.eval u)+1) 1 t
      Cb U (u*(w+1)*6+wordThresholdCost (C.integerize C.commonDenom) w) test) :
    Cb U ((optimizerGatePolynomial p T).eval n) test := by
  let S := p.comp T
  let W := (3*S+1)*S+4*T+4
  have sizeBound : p.eval u ≤ S.eval n := by
    rw [show S.eval n = p.eval (T.eval n) by simp [S, Polynomial.eval_comp]]
    exact polynomial_eval_mono p inputCap
  let w := fractionMagnitudeBits s (p.eval u) (2*(p.eval u)+1) 1 t
  have threshold : t ≤ 4*T.eval n+1 := tCap.trans (by gcongr)
  have wCap : w+1 ≤ W.eval n := calc
    w+1 ≤ (3*(p.eval u)+1)*(p.eval u)+t+3 := size.wordWidth_le t
    _ ≤ (3*(S.eval n)+1)*(S.eval n)+(4*T.eval n+1)+3 := by gcongr
    _ = W.eval n := by simp [W, Polynomial.eval_mul]; omega
  apply Cb.mono compiled
  have cost := compiler_cost_le C inputCap (size.gates.trans sizeBound)
    (size.references.trans sizeBound) wCap
  simpa [optimizerGatePolynomial, S, W, compilerGateBound, Polynomial.eval_mul, Polynomial.eval_pow]
    using cost

noncomputable def cliqueBoardPolynomial : Polynomial ℕ := 1505280*(Polynomial.X+1)^3

theorem clique_board_card_le {u n : ℕ}
    (bounds : u ≤ 5880*2^(8+(n+1).log2)*(n+1)^2) : u ≤ cliqueBoardPolynomial.eval n := calc
  u ≤ 5880*2^(8+(n+1).log2)*(n+1)^2 := bounds
  _ = 1505280*2^((n+1).log2)*(n+1)^2 := by rw [pow_add]; ring
  _ ≤ 1505280*(n+1)*(n+1)^2 := by
    gcongr
    exact Nat.log2_self_le (by omega)
  _ = cliqueBoardPolynomial.eval n := by
    simp [cliqueBoardPolynomial, Polynomial.eval_mul, Polynomial.eval_pow]
    ring

theorem clique_board_card_le_pow {u n : ℕ}
    (bounds : u ≤ 5880*2^(8+(n+1).log2)*(n+1)^2) : u ≤ 2^(3*(8+(n+1).log2)) := by
  let d := (n+1).log2
  let h := 8+d
  have nPow : n+1 ≤ 2^(d+1) := Nat.le_of_lt Nat.lt_log2_self
  calc
    u ≤ 5880*2^h*(n+1)^2 := bounds
    _ ≤ 2^13*2^h*(2^(d+1))^2 := by gcongr; norm_num
    _ = 2^(13+h+(d+1)*2) := by
      rw [pow_add 2 (13+h) ((d+1)*2), pow_add 2 13 h, pow_mul]
    _ ≤ 2^(3*h) := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [h]
      omega

theorem noShort_of_card_le_pow {B : Finset Triple} {h c : ℕ} (nonempty : B.card ≠ 0)
    (cPos : 0<c) (cap : B.card ≤ 2^(c*h)) (girth : NoShort h B) :
    NoShort (B.card.log2/c) B := by
  have logBound : B.card.log2 < c*h+1 := (Nat.log2_lt nonempty).2
    (cap.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have divBound : B.card.log2/c ≤ h := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul cPos, Nat.succ_mul, Nat.mul_comm h c]
    omega
  intro l small
  exact girth l (small.trans divBound)

/-- Polynomial rational descriptions of the board optimizers yield one
polynomial gate bound for every clique slice, uniformly over the slice parameter. -/
theorem clique_fixed_size_of_oneTwo_optimizers {p : Polynomial ℕ} (opt : OneTwoOptimizers p) :
    ∃ b : Polynomial ℕ, ∀ (n : ℕ) (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k) := by
  refine ⟨optimizerGatePolynomial p cliqueBoardPolynomial, ?_⟩
  intro n k
  let h := 8+(n+1).log2
  obtain ⟨B, q, _, upper, girth, degree, possible, qPos, qLe, transfer⟩ :=
    clique_one_two_cb_transfer k h (by dsimp [h]; omega)
  have longCycles := noShort_of_card_le_pow (by omega : B.card ≠ 0)
    (by decide : 0<3) (clique_board_card_le_pow upper) girth
  obtain ⟨s, C, ε, size, err, approx⟩ := opt B longCycles degree possible
  let t := (4*q).log2+1
  have numerator : (4*(q:ℤ)-1).natAbs ≤ 2^t := by
    have natAbs : (4*(q:ℤ)-1).natAbs ≤ 4*q := by
      have nn : 0 ≤ 4*(q:ℤ)-1 := by omega
      have same := Int.natAbs_of_nonneg nn
      omega
    exact natAbs.trans (Nat.le_of_lt Nat.lt_log2_self)
  have denominator : 2≤2^t := by
    have pos : 1 ≤ t := by dsimp [t]; omega
    exact Nat.pow_le_pow_right (by decide : 0<2) pos
  have compiled := transfer s C (p.eval B.card) t size numerator denominator ε err approx
  have tCap : t ≤ 4*B.card+1 :=
    Nat.add_le_add_right ((Nat.log2_le_self _).trans (Nat.mul_le_mul_left _ qLe)) 1
  exact cb_mono_optimizerGatePolynomial (clique_board_card_le upper) size tCap compiled

end PEqualNP.ResolutionCover.RationalSimulation
