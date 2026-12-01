import LayeredRailTarget

namespace PEqualNP.ResolutionCover.SliceComparator

variable {m L p : ℕ} {G : LayeredCutGraph m L}
variable {c : Fin (L+1) → LayeredWord m → Bool}

def layerRailCut (c : Fin (L+1) → LayeredWord m → Bool) (X : LayerRailWord m L p) : Bool :=
  if hammingWeight X < m then true
  else if railStateWeight m L < hammingWeight X then false
  else
    let i := railActiveBank m L (hammingWeight X)
    c i (layerDecode i X)

/-- Every forward-closed labelling of the layered graph extends to the
parity cube by reading the active bank. -/
theorem criticalCut_of_layeredGraphCut (positive : 0 < m) (cut : LayeredGraphCut G c) :
    CriticalCut (layerRailTarget (p:=p) G) (layerRailCut c) := by
  constructor
  · simp [layerRailCut,hammingWeight,positive]
  · have exit : railStateWeight m L < 2*m*(L+1)+p := railStateWeight_lt_cube positive
    have first : m ≤ railStateWeight m L := by unfold railStateWeight; omega
    have lower : ¬ 2*m*(L+1)+p < m := not_lt_of_ge (first.trans exit.le)
    simp [layerRailCut,hammingWeight,lower,exit]
  · intro X Y order next onX onY
    have legalX := (onParity_layerRailTarget_iff G X).mp onX
    have legalY := (onParity_layerRailTarget_iff G Y).mp onY
    have first : m ≤ railStateWeight m L := by unfold railStateWeight; omega
    by_cases belowX : hammingWeight X < m
    · by_cases belowY : hammingWeight Y < m
      · simp [layerRailCut,belowX,belowY]
      · have atStart : hammingWeight Y = m := by omega
        have early : ¬ railStateWeight m L < hammingWeight Y := by omega
        have bank : railActiveBank m L (hammingWeight Y) = 0 := by
          have initial := railActiveBank_at_state positive (0 : Fin (L+1))
          change railActiveBank m L (railStateWeight m 0) = 0 at initial
          rw [atStart]
          simpa only [railStateWeight_zero] using initial
        have accepts := cut.accepts _ (legalY.1 atStart)
        simp [layerRailCut,belowX,belowY,early,bank,accepts]
    · have belowY : ¬ hammingWeight Y < m := by omega
      by_cases aboveY : railStateWeight m L < hammingWeight Y
      · by_cases aboveX : railStateWeight m L < hammingWeight X
        · simp [layerRailCut,belowX,belowY,aboveX,aboveY]
        · have atFinish : hammingWeight X = railStateWeight m L := by omega
          have bank : railActiveBank m L (hammingWeight X) = Fin.last L := by
            rw [atFinish]
            exact railActiveBank_at_state positive (Fin.last L)
          have rejects := cut.rejects _ (legalX.2.1 atFinish)
          simp [layerRailCut,belowX,belowY,aboveX,aboveY,bank,rejects]
      · have aboveX : ¬ railStateWeight m L < hammingWeight X := by omega
        let a := railActiveBank m L (hammingWeight X)
        let b := railActiveBank m L (hammingWeight Y)
        change layerRailCut c X ≤ layerRailCut c Y
        simp only [layerRailCut,ite_eq_right belowX,ite_eq_right belowY,ite_eq_right aboveX,
          ite_eq_right aboveY]
        change c a (layerDecode a X) ≤ c b (layerDecode b Y)
        have hotX : layerOneHot a X :=
          legalX.2.2.1 a (by omega) (by omega) (railActiveBank_live positive (by omega))
        have hotY : layerOneHot b Y :=
          legalY.2.2.1 b (by omega) (by omega) (railActiveBank_live positive (by omega))
        rcases railActiveBank_next (L:=L) positive next (by omega) with same | ⟨transition,different⟩
        · have equal : a = b := Fin.ext same
          have stable := layerDecode_eq_of_le a order hotX (equal.symm ▸ hotY)
          rw [stable,equal]
        · have nextBank : b.val = a.val+1 := different
          let i : Fin L := ⟨a.val,by have bound := b.isLt; omega⟩
          have left : i.castSucc = a := Fin.ext rfl
          have right : i.succ = b := Fin.ext nextBank.symm
          have atEdge : hammingWeight Y = railEdgeWeight m i.val := transition
          have oldLive : railBankLive m a.val (hammingWeight Y) := by
            change railBankLive m i.val (hammingWeight Y)
            rw [atEdge]
            unfold railBankLive
            rw [railEdgeWeight_eq]
            omega
          have hotOld := legalY.2.2.1 a (by omega) (by omega) oldLive
          have stable := layerDecode_eq_of_le a order hotX hotOld
          have checked := legalY.2.2.2 i atEdge
          rw [left,right,← stable] at checked
          simpa only [left,right] using cut.step i checked

end PEqualNP.ResolutionCover.SliceComparator
