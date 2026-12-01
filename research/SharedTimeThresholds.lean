import CutWitnessSearch

namespace PEqualNP.ResolutionCover.SliceComparator.SharedTimeThresholds

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open CutWitnessSearch (Word value value_lt)

/-- Compare a binary time word with every constant of its width. -/
def compareAll {h : ℕ} (time : Word h) (k : Fin (2 ^ h)) : Bool :=
  decide (k.val < value time)

private def lowIndex {h : ℕ} (k : Fin (2 ^ (h + 1))) : Fin (2 ^ h) :=
  if low : k.val < 2 ^ h then ⟨k.val, low⟩
  else ⟨k.val - 2 ^ h, by
    have bound : k.val < 2 ^ h + 2 ^ h := by
      simpa only [Nat.pow_succ, Nat.mul_two] using k.isLt
    omega⟩

private def extend {h : ℕ} (newHead : Bool) (old : Fin (2 ^ h) → Bool)
    (k : Fin (2 ^ (h + 1))) : Bool :=
  if k.val < 2 ^ h then newHead || old (lowIndex k)
  else newHead && old (lowIndex k)

private theorem extend_compareAll {h : ℕ} (time : Word (h + 1)) (k : Fin (2 ^ (h + 1))) :
    extend (time 0) (compareAll (Fin.tail time)) k = compareAll time k := by
  have tailSmall := value_lt (Fin.tail time)
  have expanded : value time =
      (if time 0 then 2 ^ h else 0) + value (Fin.tail time) := rfl
  have atZero (head : time 0 = false) : value time = value (Fin.tail time) := by
    simp only [expanded, head, Bool.false_eq_true, ite_false, Nat.zero_add]
  have atOne (head : time 0 = true) : value time = 2 ^ h + value (Fin.tail time) := by
    simp only [expanded, head, ite_true]
  unfold extend compareAll
  by_cases low : k.val < 2 ^ h
  · have index : (lowIndex k).val = k.val := by simp [lowIndex, low]
    rw [ite_eq_left low, index]
    cases head : time 0 with
    | false => rw [atZero head]; rfl
    | true =>
      have bound : k.val < value time := by rw [atOne head]; omega
      rw [decide_eq_true bound]
      rfl
  · have index : (lowIndex k).val = k.val - 2 ^ h := by simp [lowIndex, low]
    rw [ite_eq_right low, index]
    cases head : time 0 with
    | false =>
      have bound : ¬ k.val < value time := by rw [atZero head]; omega
      rw [decide_eq_false bound]
      rfl
    | true =>
      rw [atOne head]
      change decide (k.val - 2 ^ h < value (Fin.tail time)) =
        decide (k.val < 2 ^ h + value (Fin.tail time))
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      omega

/-- Shared outputs for all thresholds of h bits. Each new output uses one
AND or OR of the high bit and one of the previous thresholds. -/
theorem cmp_compareAll (h : ℕ) : Cmp (Fin h) (Fin (2 ^ h)) (2 ^ (h + 1) - 1) compareAll := by
  induction h with
  | zero =>
    have each (k : Fin (2 ^ 0)) : Cb (Fin 0) 1 (fun t => compareAll t k) := by
      exact (Cb.const false).congr fun _ => by simp [compareAll, CutWitnessSearch.value]
    change Cmp (Fin 0) (Fin 1) 1 compareAll
    simpa only [Fintype.card_fin, Nat.pow_zero, Nat.one_mul] using Cmp.ofBits each
  | succ h ih =>
    let tail : Cmp (Fin (h + 1)) (Fin (2 ^ h)) (2 ^ (h + 1) - 1)
        (fun t => compareAll (Fin.tail t)) := by
      have wired := Cmp.comp (Cmp.wire Fin.succ) ih
      rw [Nat.zero_add] at wired
      exact wired.congr fun _ _ => rfl
    let stage (v : (Fin (h + 1) ⊕ Fin (2 ^ h)) → Bool) (k : Fin (2 ^ (h + 1))) :=
      extend (v (Sum.inl 0)) (fun j => v (Sum.inr j)) k
    have per (k : Fin (2 ^ (h + 1))) :
        Cb (Fin (h + 1) ⊕ Fin (2 ^ h)) 1 (fun v => stage v k) := by
      change Cb _ 1 (fun v => if k.val < 2 ^ h then v (Sum.inl 0) || v (Sum.inr (lowIndex k))
        else v (Sum.inl 0) && v (Sum.inr (lowIndex k)))
      by_cases low : k.val < 2 ^ h
      · simpa only [low, ite_true] using (Cb.var (Sum.inl 0)).or (Cb.var (Sum.inr (lowIndex k)))
      · simpa only [low, ite_false] using (Cb.var (Sum.inl 0)).and (Cb.var (Sum.inr (lowIndex k)))
    have next : Cmp (Fin (h + 1) ⊕ Fin (2 ^ h)) (Fin (2 ^ (h + 1))) (2 ^ (h + 1)) stage := by
      simpa only [Fintype.card_fin, Nat.mul_one] using Cmp.ofBits per
    have network := Cmp.comp tail.keep next
    have budget : (2 ^ (h + 1) - 1) + 2 ^ (h + 1) = 2 ^ (h + 1 + 1) - 1 := by
      have positive : 0 < 2 ^ (h + 1) := by positivity
      rw [Nat.pow_succ 2 (h + 1), Nat.mul_two]
      omega
    rw [budget] at network
    exact network.congr extend_compareAll

end PEqualNP.ResolutionCover.SliceComparator.SharedTimeThresholds
