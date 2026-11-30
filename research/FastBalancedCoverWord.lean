import MinPlusSliceWordLift
import SliceComparatorInversion
import OptimalCoverWord
import BalancedBinaryCost

open scoped BigOperators

namespace PEqualNP.ResolutionCover.MinPlus

open PEqualNP.Outside.L_lib_823 (Cw)
open MonotoneReal (bitValue)
open SliceComparator (hammingWeight exists_bitonic_slice_inverter)

/-- The bitonic inversion network supplies all complemented input rails on
one Hamming layer. The Boolean data circuit can have any number of outputs. -/
theorem exists_min_plus_of_word_on_hamming_slice {n b g : ℕ}
    (F : (Fin n → Bool) → BitVec b) (compiled : Cw (Fin n) b g F)
    (p q : ℕ) (room : n ≤ 2^p) :
    ∃ (s : ℕ) (C : Circuit (Fin n) s),
      s ≤ n+3+3*2^p*p*(p+1)+4*g+2*b ∧ C.BoundedConstants 1 ∧
      ∀ X, hammingWeight X = q →
        C.eval (fun i => bitValue (X i)) C.output = ((F X).toNat : ℝ) := by
  obtain ⟨I, tap, fit, mono, _, invert⟩ := exists_bitonic_slice_inverter p q room
  let net := 3*2^p*p*(p+1)
  have size : I.size ≤ net/2 := fit.2.2.2
  have double : 2*I.size ≤ net := by omega
  obtain ⟨s, C, bound, constants, run⟩ :=
    exists_min_plus_of_word_on_promise F compiled I mono tap (fun X => hammingWeight X = q) invert
  exact ⟨s, C, bound.trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left double _) _) _), constants, run⟩

private def relabelGate {U V : Type} {j : ℕ} (address : U → V) : Gate U j → Gate V j
  | .input v => .input (address v)
  | .constant n => .constant n
  | .minimum l r => .minimum l r
  | .add l r => .add l r

/-- A change of input addresses leaves the gate order and operand reads intact. -/
def Circuit.relabelInputs {U V : Type} {s : ℕ} (C : Circuit U s) (address : U → V) : Circuit V s :=
  ⟨fun g => relabelGate address (C.gates g), C.output⟩

theorem Circuit.eval_relabelInputs {U V : Type} {s : ℕ}
    (C : Circuit U s) (address : U → V) (w : V → ℝ) (g : Fin s) :
    (C.relabelInputs address).eval w g = C.eval (fun u => w (address u)) g := by
  rw [Circuit.eval.eq_def (C.relabelInputs address), Circuit.eval.eq_def C]
  cases form : C.gates g with
  | input v => simp only [Circuit.relabelInputs, form, relabelGate]
  | constant n => simp only [Circuit.relabelInputs, form, relabelGate]
  | minimum l r =>
    simp only [Circuit.relabelInputs, form, relabelGate]
    exact congrArg₂ min (C.eval_relabelInputs address w (child g l)) (C.eval_relabelInputs address w (child g r))
  | add l r =>
    simp only [Circuit.relabelInputs, form, relabelGate]
    exact congrArg₂ (· + ·) (C.eval_relabelInputs address w (child g l)) (C.eval_relabelInputs address w (child g r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem Circuit.BoundedConstants.relabelInputs {U V : Type} {s q : ℕ} {C : Circuit U s}
    (constants : C.BoundedConstants q) (address : U → V) :
    (C.relabelInputs address).BoundedConstants q := by
  intro g n equal
  cases form : C.gates g with
  | input v => simp [Circuit.relabelInputs, form, relabelGate] at equal
  | constant k =>
    have same : k = n := by simpa [Circuit.relabelInputs, form, relabelGate] using equal
    exact same ▸ constants g k form
  | minimum l r => simp [Circuit.relabelInputs, form, relabelGate] at equal
  | add l r => simp [Circuit.relabelInputs, form, relabelGate] at equal

end PEqualNP.ResolutionCover.MinPlus

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823 (Cmp Cw)
open PEqualNP.ProofComplexity (Satisfies)
open MonotoneReal (bitValue)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open SliceComparator (hammingWeight)

/-- A shared selector is required to return an optimal cover on the
balanced masks. -/
def BalancedOptimalCoverSelector (B : Finset Triple) (select : (↥B → Bool) → ↥B → Bool) : Prop :=
  ∀ mask, BalancedBinaryCost B (point mask) →
    Satisfies (select mask) (perfectCNF B) ∧
    ∀ flags, Satisfies flags (perfectCNF B) →
      weightedScore (point mask) (point (select mask)) ≤ weightedScore (point mask) (point flags)

private theorem hammingWeight_cast {n : ℕ} (X : Fin n → Bool) :
    (hammingWeight X : ℝ) = ∑ i, bitValue (X i) := by
  simp only [hammingWeight, bitValue]
  rw [← Finset.sum_filter]
  simp

/-- Compile a balanced optimal cover selector using a bitonic network padded
to the supplied power of two. -/
theorem exists_fast_balanced_min_plus_of_cover_selector_with_power {B : Finset Triple} {g : ℕ}
    {select : (↥B → Bool) → ↥B → Bool} (compiled : Cmp ↥B ↥B g select)
    (optimal : BalancedOptimalCoverSelector B select) (p : ℕ) (room : B.card ≤ 2^p) :
    ∃ (s : ℕ) (D : MinPlus.Circuit ↥B s),
      s ≤ B.card+3+3*2^p*p*(p+1)+4*(g+OptimalCoverWord.overhead B.card)+2*(B.card.log2+1) ∧
      D.BoundedConstants 1 ∧ ExactBalancedCost B (fun x => D.eval x D.output) := by
  classical
  let e : ↥B ≃ Fin B.card := (Fintype.equivFin ↥B).trans (finCongr (by simp))
  let F (X : Fin B.card → Bool) := OptimalCoverWord.word select (fun t => X (e t))
  have word : Cw (Fin B.card) (B.card.log2+1) (g+OptimalCoverWord.overhead B.card) F := by
    change Cw (Fin B.card) (B.card.log2+1) (g+OptimalCoverWord.overhead B.card)
      (fun X => OptimalCoverWord.word select (fun t => X (e t)))
    simpa only [Nat.zero_add] using
      Cw.comp (Cmp.wire (fun t : ↥B => e t)) (OptimalCoverWord.cw_word compiled)
  obtain ⟨s, C, budget, constants, run⟩ :=
    MinPlus.exists_min_plus_of_word_on_hamming_slice F word p (B.card/2) room
  let D := C.relabelInputs e.symm
  refine ⟨s, D, budget, constants.relabelInputs e.symm, ?_⟩
  intro x legal
  let mask (t : ↥B) : Bool := decide (x t = 1)
  have value : point mask = x := by
    funext t
    rcases legal.1 t with zero | one
    · norm_num [point, mask, zero]
    · simp [point, mask, one]
  let X (i : Fin B.card) := mask (e.symm i)
  have bit (i : Fin B.card) : bitValue (X i) = x (e.symm i) := congrFun value (e.symm i)
  have layerReal : (hammingWeight X : ℝ) = ((B.card/2 : ℕ) : ℝ) := calc
    _ = ∑ i, bitValue (X i) := hammingWeight_cast X
    _ = ∑ i, x (e.symm i) := Finset.sum_congr rfl (fun i _ => bit i)
    _ = ∑ t, x t := Equiv.sum_comp e.symm x
    _ = _ := legal.2
  have layer : hammingWeight X = B.card/2 := by exact_mod_cast layerReal
  have eval : D.eval x D.output = ((F X).toNat : ℝ) := calc
    _ = C.eval (fun i => x (e.symm i)) C.output := C.eval_relabelInputs e.symm x C.output
    _ = C.eval (fun i => bitValue (X i)) C.output := by simp_rw [bit]
    _ = _ := run X layer
  have wordEq : F X = OptimalCoverWord.word select mask := by
    change OptimalCoverWord.word select (fun t => mask (e.symm (e t))) = _
    simp only [Equiv.symm_apply_apply]
  have good := optimal mask (by rw [value]; exact legal)
  have smaller (flags : ↥B → Bool) (fit : Satisfies flags (perfectCNF B)) :
      OptimalCoverWord.score mask (select mask) ≤ OptimalCoverWord.score mask flags := by
    have order := good.2 flags fit
    rw [← OptimalCoverWord.score_cast, ← OptimalCoverWord.score_cast] at order
    exact_mod_cast order
  dsimp only
  rw [eval, wordEq, ← value]
  exact OptimalCoverWord.word_realizes_minimum select mask good.1 smaller

/-- Bounds for the inverter, the shared selector and word accumulator, and
the conversion from the word back to a scalar. -/
def fastBalancedCoverGateBudget (T g : ℕ) : ℕ :=
  let w := T.log2+1
  T+3+6*(T+1)*w*(w+1)+4*(g+(27*T+1)*w)+2*w

theorem exists_fast_balanced_min_plus_of_cover_selector {B : Finset Triple} {g : ℕ}
    {select : (↥B → Bool) → ↥B → Bool} (compiled : Cmp ↥B ↥B g select)
    (optimal : BalancedOptimalCoverSelector B select) :
    ∃ (s : ℕ) (C : MinPlus.Circuit ↥B s),
      s ≤ fastBalancedCoverGateBudget B.card g ∧ C.BoundedConstants 1 ∧
        ExactBalancedCost B (fun x => C.eval x C.output) := by
  let T := B.card
  let w := T.log2+1
  have room : T ≤ 2^w := Nat.lt_log2_self.le
  obtain ⟨s, C, budget, constants, run⟩ :=
    exists_fast_balanced_min_plus_of_cover_selector_with_power compiled optimal w room
  have power : 2^w ≤ 2*(T+1) := by
    have bound : 2^T.log2 ≤ T+1 := by
      by_cases zero : T = 0
      · simp [zero]
      · exact (Nat.log2_self_le zero).trans (Nat.le_succ T)
    dsimp only [w]
    rw [pow_succ, Nat.mul_comm (2^T.log2) 2]
    exact Nat.mul_le_mul_left 2 bound
  have sort : 3*2^w*w*(w+1) ≤ 6*(T+1)*w*(w+1) := calc
    _ ≤ 3*(2*(T+1))*w*(w+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ power))
    _ = _ := by ring
  have count : 4*(g+OptimalCoverWord.overhead T) ≤ 4*(g+(27*T+1)*w) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (OptimalCoverWord.overhead_le T) _)
  refine ⟨s, C, budget.trans ?_, constants, run⟩
  change T+3+3*2^w*w*(w+1)+4*(g+OptimalCoverWord.overhead T)+2*w ≤
    T+3+6*(T+1)*w*(w+1)+4*(g+(27*T+1)*w)+2*w
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left sort _) count) _

end PEqualNP.ResolutionCover.RationalSimulation
