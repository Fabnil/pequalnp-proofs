import PEqualNP.Outside.L_lib_823
import PerfectCoverTernaryRelaxations

namespace PEqualNP.ResolutionCover.RationalSimulation.OptimalCoverWord

open PEqualNP.Outside.L_lib_823 (Cb Cmp Cw fb_add13)
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open scoped BigOperators

def score {I : Type} [Fintype I] (mask flags : I → Bool) : ℕ :=
  ∑ t, (mask t && flags t).toNat

def word {B : Finset Triple} (select : (↥B → Bool) → ↥B → Bool) (mask : ↥B → Bool) :
    BitVec (B.card.log2+1) :=
  BitVec.ofNat (B.card.log2+1) (score mask (select mask))

private def termCost (W : ℕ) : ℕ := W + 13*(W+1)

/-- Cost of the accumulator, beyond the cost of the shared cover selector. -/
def overhead (T : ℕ) : ℕ := (T.log2+1) + T*termCost (T.log2+1)

private theorem cw_bit {I : Type} {W : ℕ} {f : (I → Bool) → Bool} (bit : Cb I 1 f) :
    Cw I W W (fun x => BitVec.ofNat W ((f x).toNat)) := by
  have bits (i : Fin W) : Cb I 1 (fun x => (BitVec.ofNat W ((f x).toNat)).getLsbD i.val) := by
    by_cases lsb : i.val = 0
    · apply Cb.congr bit
      intro x
      rw [BitVec.getLsbD_ofNat, decide_eq_true i.isLt, Bool.true_and]
      cases f x with
      | false => simp
      | true => simp [lsb]
    · apply Cb.congr (Cb.const (ι := I) false)
      intro x
      rw [BitVec.getLsbD_ofNat, decide_eq_true i.isLt, Bool.true_and]
      cases f x with
      | false => simp
      | true =>
        change false = (1 : ℕ).testBit i.val
        symm
        exact Bool.eq_false_iff.mpr fun h => lsb (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
  simpa only [Nat.mul_one] using Cw.ofBits bits

private theorem cw_count {I : Type} {W : ℕ} (rows : List I) :
    Cw (I ⊕ I) W (W + rows.length*termCost W)
      (fun v => BitVec.ofNat W ((rows.map (fun t => (v (.inl t) && v (.inr t)).toNat)).sum)) := by
  induction rows with
  | nil => simpa using Cw.const (ι := I ⊕ I) (0 : BitVec W)
  | cons t rows ih =>
    have bit : Cb (I ⊕ I) 1 (fun v => v (.inl t) && v (.inr t)) :=
      Cb.and (Cb.var (Sum.inl t : I ⊕ I)) (Cb.var (Sum.inr t : I ⊕ I))
    have add := fb_add13 (cw_bit (W := W) bit) ih
    have budget : W + (W + rows.length*termCost W) + 13*(W+1) =
        W + (t :: rows).length*termCost W := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, termCost]
      omega
    rw [← budget]
    apply Cw.congr add
    intro v
    simp only [List.map_cons, List.sum_cons, BitVec.ofNat_add]

/-- Carry the original mask and all selected flags forward, then count their
coordinatewise conjunctions in one word. -/
theorem cw_word {B : Finset Triple} {g : ℕ} {select : (↥B → Bool) → ↥B → Bool}
    (compiled : Cmp ↥B ↥B g select) :
    Cw ↥B (B.card.log2+1) (g + overhead B.card) (word select) := by
  classical
  have count := cw_count (W := B.card.log2+1) (Finset.univ : Finset ↥B).toList
  change Cw ↥B (B.card.log2+1) (g + overhead B.card)
    (fun mask => BitVec.ofNat (B.card.log2+1) (score mask (select mask)))
  simpa only [overhead, score, Finset.length_toList, Finset.card_univ, Fintype.card_coe,
    Finset.sum_map_toList, Sum.elim_inl, Sum.elim_inr] using Cw.comp (Cmp.keep compiled) count

theorem overhead_le (T : ℕ) : overhead T ≤ (27*T+1)*(T.log2+1) := by
  let W := T.log2+1
  have atLeastOne : 1 ≤ W := by dsimp [W]; omega
  have perTerm : termCost W ≤ 27*W := by unfold termCost; omega
  change W + T*termCost W ≤ (27*T+1)*W
  calc
    _ ≤ W + T*(27*W) := Nat.add_le_add_left (Nat.mul_le_mul_left T perTerm) W
    _ = _ := by ring

theorem word_toNat {B : Finset Triple} (select : (↥B → Bool) → ↥B → Bool) (mask : ↥B → Bool) :
    (word select mask).toNat = score mask (select mask) := by
  have bound : score mask (select mask) ≤ B.card := by
    calc
      _ ≤ ∑ _t : ↥B, (1 : ℕ) := Finset.sum_le_sum fun t _ => by
        cases mask t && select mask t <;> simp
      _ = _ := by simp
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound.trans_lt Nat.lt_log2_self)]

theorem score_cast {I : Type} [Fintype I] (mask flags : I → Bool) :
    (score mask flags : ℝ) = weightedScore (point mask) (point flags) := by
  rw [score, Nat.cast_sum, weightedScore]
  apply Finset.sum_congr rfl
  intro t _
  cases m : mask t <;> cases f : flags t <;> norm_num [m, f, point, Bool.toNat]

/-- Where the selector returns an optimal feasible cover, its compiled
word decodes to an attained minimum of the original board objective. -/
theorem word_realizes_minimum {B : Finset Triple}
    (select : (↥B → Bool) → ↥B → Bool) (mask : ↥B → Bool)
    (fit : Satisfies (select mask) (perfectCNF B))
    (optimal : ∀ flags, Satisfies flags (perfectCNF B) →
      score mask (select mask) ≤ score mask flags) :
    (∀ flags, Satisfies flags (perfectCNF B) →
      ((word select mask).toNat : ℝ) ≤ weightedScore (point mask) (point flags)) ∧
    ∃ flags, Satisfies flags (perfectCNF B) ∧
      ((word select mask).toNat : ℝ) = weightedScore (point mask) (point flags) := by
  rw [word_toNat]
  constructor
  · intro flags valid
    rw [← score_cast]
    exact_mod_cast optimal flags valid
  · exact ⟨select mask, fit, score_cast mask (select mask)⟩

end PEqualNP.ResolutionCover.RationalSimulation.OptimalCoverWord
