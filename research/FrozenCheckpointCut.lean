import CriticalParityPath

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n lo hi : ℕ} {Key I : Type*}

/-- A single failed checkpoint per key suffices if the key stays fixed
while parity edges pass through the checkpoint band. -/
theorem criticalCut_of_frozen_checkpoints (f : (Fin n → Bool) → Bool)
    (decode : (Fin n → Bool) → Key) (sel : Key → I) (checkpoint : I → ℕ)
    (passes : I → Key → Prop) (loPos : 0 < lo) (hiCap : hi ≤ n)
    (range : ∀ i, lo ≤ checkpoint i ∧ checkpoint i ≤ hi)
    (stable : ∀ ⦃X Y⦄, ParityStep f X Y → lo ≤ hammingWeight X → hammingWeight Y ≤ hi →
      decode X = decode Y)
    (legal : ∀ i X, OnParity f X → hammingWeight X = checkpoint i → passes i (decode X))
    (failure : ∀ z, ¬ passes (sel z) z) :
    CriticalCut f (fun X => decide (hammingWeight X < checkpoint (sel (decode X)))) := by
  constructor
  · apply decide_eq_true
    simpa [hammingWeight] using loPos.trans_le (range (sel (decode (fun _ => false)))).1
  · apply decide_eq_false
    have cap := (range (sel (decode (fun _ => true)))).2.trans hiCap
    simpa [hammingWeight] using Nat.not_lt_of_ge cap
  · intro X Y order next yesX yesY
    apply Bool.le_iff_imp.mpr
    intro selected
    have first : hammingWeight X < checkpoint (sel (decode X)) := of_decide_eq_true selected
    apply decide_eq_true
    by_contra blocked
    have after : checkpoint (sel (decode Y)) ≤ hammingWeight Y := Nat.le_of_not_gt blocked
    have firstCap := (range (sel (decode X))).2
    have secondFloor := (range (sel (decode Y))).1
    have secondCap : hammingWeight Y ≤ hi := by omega
    have lands : hammingWeight Y = checkpoint (sel (decode Y)) := by
      by_cases entered : lo ≤ hammingWeight X
      · rw [stable ⟨order,next,yesX,yesY⟩ entered secondCap] at first
        omega
      · omega
    exact failure (decode Y) (legal (sel (decode Y)) Y yesY lands)

/-- If exactly r checks fail, r omitted indices together with witnesses for
all other checks uniquely identify the failing set. -/
theorem failed_mask_eq [Fintype I] [DecidableEq I] (passes : I → Prop) [DecidablePred passes]
    {r : ℕ} {mask : Finset I}
    (exactCount : (Finset.univ.filter (fun i => ¬ passes i)).card = r)
    (size : mask.card = r) (outside : ∀ i ∉ mask, passes i) :
    mask = Finset.univ.filter (fun i => ¬ passes i) := by
  have contains : (Finset.univ.filter (fun i => ¬ passes i)) ⊆ mask := by
    intro i missing
    by_contra notChosen
    exact (Finset.mem_filter.mp missing).2 (outside i notChosen)
  exact (Finset.eq_of_subset_of_card_le contains (by rw [size,exactCount])).symm

end PEqualNP.ResolutionCover.SliceComparator
