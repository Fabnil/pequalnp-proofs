import ThresholdCNF
import Mathlib.Data.Nat.Size

namespace PEqualNP.ResolutionCover.RationalSimulation.ThresholdCNF

open PerfectCover (Triple)

/-- A cubic bound on the binary length of every threshold query for a board. -/
def wordLengthCap (n : ℕ) : ℕ := (25*n^2 + 15*n + 1)*(12*n + 38)

private theorem flatMap_length_le {A Z : Type} (xs : List A) (f : A → List Z) (cap : ℕ)
    (localBound : ∀ x ∈ xs, (f x).length ≤ cap) :
    (xs.flatMap f).length ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have first := localBound x (by simp)
    have tail := ih (fun y hy => localBound y (by simp [hy]))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem literal_length_le (l : Search.Literal) {bits : ℕ}
    (bound : l.1.bits.length ≤ bits) : (Search.encodeLiteral l).length ≤ 4+2*bits := by
  have digits := flatMap_length_le l.1.bits (fun b => [true,b]) 2 (by simp)
  simp only [Search.encodeLiteral, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem encoded_length_le {F : Search.CNF} {bits : ℕ} (width : Search.IsKCNF 3 F)
    (address : ∀ c ∈ F, ∀ l ∈ c, l.1.bits.length ≤ bits) :
    (Search.encodeCNF F).length ≤ F.length*(14+6*bits) := by
  unfold Search.encodeCNF
  apply flatMap_length_le
  intro c member
  have clauses := flatMap_length_le c Search.encodeLiteral (4+2*bits)
    (fun l occurs => literal_length_le l (address c member l occurs))
  calc
    (Search.encodeClause c).length = (c.flatMap Search.encodeLiteral).length+2 := by
      simp [Search.encodeClause]
    _ ≤ c.length*(4+2*bits)+2 := Nat.add_le_add_right clauses _
    _ ≤ 3*(4+2*bits)+2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (width c member)) _
    _ = 14+6*bits := by ring

private theorem address_bits_le {n a : ℕ} (address : a < 8*n^2+9*n+1) :
    a.bits.length ≤ 2*n+4 := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  have hn : n+1 ≤ 2^n := Nat.succ_le_of_lt Nat.lt_two_pow_self
  calc
    a < 8*n^2+9*n+1 := address
    _ ≤ 16*(n+1)^2 := by nlinarith
    _ ≤ 16*(2^n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)
    _ = 2^(2*n+4) := by
      rw [show 2*n+4 = n*2+4 by omega, pow_add, pow_mul]
      simp [Nat.mul_comm]

theorem boardThresholdWord_length_le (B : Finset Triple)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (x : ↥B → Bool)
    (k : Pulse (Fintype.card ↥B)) :
    (boardThresholdWord B x k).length ≤ wordLengthCap B.card := by
  let n := Fintype.card ↥B
  let F := thresholdFormula (boardBase B) (x ∘ port.symm) k
  change (Search.encodeCNF F).length ≤ _
  have width : Search.IsKCNF 3 F := threshold_width (width_boardBase B degree) _ _
  have count : F.length ≤ 25*n^2+15*n+1 := by
    dsimp only [F]
    rw [thresholdFormula_length]
    have base : (boardBase B).length ≤ 3*n+n^2 := boardBase_length_le B
    nlinarith
  have dense : ∀ c ∈ F, ∀ l ∈ c, l.1.bits.length ≤ 2*n+4 := by
    intro c hc l hl
    exact address_bits_le (thresholdLiteral_lt hc hl)
  have size : n = B.card := by simp [n]
  calc
    (Search.encodeCNF F).length ≤ F.length*(14+6*(2*n+4)) := encoded_length_le width dense
    _ ≤ (25*n^2+15*n+1)*(14+6*(2*n+4)) := Nat.mul_le_mul_right _ count
    _ = wordLengthCap B.card := by
      rw [← size]
      unfold wordLengthCap
      ring

theorem boardProjection_length_le (B : Finset Triple)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (k : Pulse (Fintype.card ↥B)) :
    (boardProjection B k).length ≤ wordLengthCap B.card := by
  have same := congrArg List.length (boardProjection_word B (fun _ => false) k)
  rw [List.length_map] at same
  rw [same]
  exact boardThresholdWord_length_le B degree (fun _ => false) k

end PEqualNP.ResolutionCover.RationalSimulation.ThresholdCNF

#print axioms PEqualNP.ResolutionCover.RationalSimulation.ThresholdCNF.boardProjection_length_le
