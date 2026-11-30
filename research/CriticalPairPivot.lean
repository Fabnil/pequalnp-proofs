import CriticalPairLayout
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

private def pivotPort {m : ℕ} (p : ℕ) (i : Fin (6*m+p)) : (Fin m ⊕ Fin m) ⊕ Bool :=
  match (layoutIndex m p).symm i with
  | .inl (j, b) => if b = 1 then .inl (.inl j) else .inl (.inr j)
  | .inr (.inl _) => .inr true
  | .inr (.inr _) => .inr false

/-- The pivot uses one complement per data bit and two shared constants. -/
theorem cmp_pivotWord {m : ℕ} (p : ℕ) :
    Cmp (Fin m) (Fin (6*m+p)) (m+2) (pivotWord p) := by
  have negations : Cmp (Fin m) (Fin m) m (fun z i => !z i) := by
    simpa only [Fintype.card_fin, Nat.mul_one] using
      Cmp.ofBits (ι := Fin m) (κ := Fin m) (s := 1) (fun i => (Cb.var i).not)
  have constants : Cmp (Fin m) Bool 2 (fun _ b => b) := by
    simpa only [Fintype.card_bool, Nat.mul_one] using
      Cmp.ofBits (ι := Fin m) (fun b : Bool => Cb.const b)
  have wired := Cmp.comp (Cmp.pair (Cmp.keep negations) constants) (Cmp.wire (pivotPort p))
  rw [Nat.add_zero] at wired
  apply Cmp.congr wired
  intro z i
  cases port : (layoutIndex m p).symm i with
  | inl rail =>
    obtain ⟨j,b⟩ := rail
    by_cases positive : b = 1 <;>
      simp [pivotPort, pivotWord, packWord, railWord, port, positive]
  | inr additional =>
    rcases additional with positive | negative | padding <;>
      simp [pivotPort, pivotWord, packWord, port]

theorem cb_pivotWord_comp {m p h : ℕ} {c : (Fin (6*m+p) → Bool) → Bool}
    (compiled : Cb (Fin (6*m+p)) h c) : Cb (Fin m) (m+2+h) (fun z => c (pivotWord p z)) :=
  Cb.comp (cmp_pivotWord p) compiled

/-- Each one-hot data check is a two-input XOR. -/
theorem cb_dataOneHot (m p : ℕ) :
    Cb (Fin (6*m+p)) (5*m+1) (fun X => decide (oneHotAt (dataPort (p := p) (m := m)) X)) := by
  let validRail (i : Fin m) (X : Fin (6*m+p) → Bool) : Bool :=
    xor (X (dataPort i 0)) (X (dataPort i 1))
  have localCircuit (i : Fin m) : Cb (Fin (6*m+p)) 4 (validRail i) :=
    (Cb.var (dataPort i 0)).xor (Cb.var (dataPort i 1))
  have joined := Cb.bigAnd localCircuit
  simp only [Fintype.card_fin] at joined
  have opposite (a b : Bool) : xor a b = true ↔ a = !b := by
    cases a <;> cases b <;> decide
  apply Cb.congr (joined.mono (by omega))
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, validRail, opposite, oneHotAt]

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
