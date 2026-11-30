import DropRankSemantics
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {n t g : ℕ}

abbrev DropCheckInput (n t : ℕ) := Fin n ⊕ (Fin (2*t) × Fin n)

def dropCheckBits (X : Fin n → Bool) (W : Fin (2*t) → Fin n → Bool) : DropCheckInput n t → Bool :=
  Sum.elim X (fun p => W p.1 p.2)

def dropCheckTarget (u : DropCheckInput n t → Bool) (i : Fin n) : Bool := u (.inl i)

def dropCheckWitness (u : DropCheckInput n t → Bool) (j : Fin (2*t)) (i : Fin n) : Bool :=
  u (.inr (j,i))

/-- At the last word the destination is the target. Earlier words point to
their immediate successors in the certificate. -/
private def nextDropWire (j : Fin (2*t)) (i : Fin n) : DropCheckInput n t :=
  if next : j.val+1 < 2*t then .inr (⟨j.val+1,next⟩,i) else .inl i

private def dropCheckOrderBit (p : Fin (2*t) × Fin n) (u : DropCheckInput n t → Bool) : Bool :=
  !u (.inr p) || u (nextDropWire p.1 p.2)

private def dropCheckOrder (u : DropCheckInput n t → Bool) : Bool :=
  decide (∀ p : Fin (2*t) × Fin n, dropCheckOrderBit p u = true)

private def dropCheckLabelBit (f : (Fin n → Bool) → Bool) (j : Fin t)
    (u : DropCheckInput n t → Bool) : Bool :=
  f (dropCheckWitness u (dropBefore j)) && !f (dropCheckWitness u (dropAfter j))

private def dropCheckLabels (f : (Fin n → Bool) → Bool) (u : DropCheckInput n t → Bool) : Bool :=
  decide (∀ j : Fin t, dropCheckLabelBit f j u = true)

/-- Verify a compressed witness using comparisons between adjacent words
and one comparison to the target. -/
def dropCertificateCheck (f : (Fin n → Bool) → Bool) (u : DropCheckInput n t → Bool) : Bool :=
  dropCheckOrder u && dropCheckLabels f u

private theorem bool_implies_true_iff (a b : Bool) : (!a || b) = true ↔ a ≤ b := by
  cases a <;> cases b <;> decide

private theorem adjacent_monotone {m : ℕ} {α : Type*} [Preorder α] {W : Fin m → α}
    (adjacent : ∀ (j : Fin m) (next : j.val+1 < m), W j ≤ W ⟨j.val+1,next⟩) : Monotone W := by
  cases m with
  | zero => intro j; exact Fin.elim0 j
  | succ m => exact Fin.monotone_iff_le_succ.mpr (fun j => adjacent j.castSucc j.succ.isLt)

private theorem dropCheckOrderBit_true_iff (u : DropCheckInput n t → Bool) (j : Fin (2*t)) (i : Fin n) :
    dropCheckOrderBit (j,i) u = true ↔ dropCheckWitness u j i ≤
      if next : j.val+1 < 2*t then dropCheckWitness u ⟨j.val+1,next⟩ i else dropCheckTarget u i := by
  rw [dropCheckOrderBit, bool_implies_true_iff]
  by_cases next : j.val+1 < 2*t <;>
    simp [nextDropWire, dropCheckWitness, dropCheckTarget, next]

private theorem dropCheckOrder_true_iff (u : DropCheckInput n t → Bool) :
    dropCheckOrder u = true ↔ Monotone (dropCheckWitness u) ∧
      ∀ j, dropCheckWitness u j ≤ dropCheckTarget u := by
  rw [dropCheckOrder, decide_eq_true_eq]
  constructor
  · intro all
    have chain : Monotone (dropCheckWitness u) := by
      apply adjacent_monotone
      intro j next i
      simpa only [dite_eq_left next] using (dropCheckOrderBit_true_iff u j i).mp (all (j,i))
    refine ⟨chain, ?_⟩
    intro j
    have within := j.isLt
    let last : Fin (2*t) := ⟨2*t-1, by omega⟩
    have ends : ¬ last.val+1 < 2*t := by change ¬ (2*t-1)+1 < 2*t; omega
    have lastBound : dropCheckWitness u last ≤ dropCheckTarget u := by
      intro i
      simpa only [dite_eq_right ends] using (dropCheckOrderBit_true_iff u last i).mp (all (last,i))
    have beforeLast : j ≤ last := by change j.val ≤ 2*t-1; omega
    exact (chain beforeLast).trans lastBound
  · rintro ⟨chain, bound⟩ ⟨j,i⟩
    apply (dropCheckOrderBit_true_iff u j i).mpr
    by_cases next : j.val+1 < 2*t
    · rw [dite_eq_left next]
      exact (chain (show j ≤ (⟨j.val+1,next⟩ : Fin (2*t)) from Nat.le_succ _)) i
    · rw [dite_eq_right next]
      exact bound j i

theorem dropCertificateCheck_decides (f : (Fin n → Bool) → Bool) (u : DropCheckInput n t → Bool) :
    dropCertificateCheck f u = true ↔ DropCertificate f (dropCheckTarget u) (dropCheckWitness u) := by
  simp only [dropCertificateCheck, Bool.and_eq_true, dropCheckOrder_true_iff,
    dropCheckLabels, decide_eq_true_eq, dropCheckLabelBit, Bool.not_eq_true', DropCertificate, and_assoc]

theorem dropCertificateCheck_correct (f : (Fin n → Bool) → Bool) (X : Fin n → Bool)
    (W : Fin (2*t) → Fin n → Bool) :
    dropCertificateCheck f (dropCheckBits X W) = true ↔ DropCertificate f X W :=
  dropCertificateCheck_decides f (dropCheckBits X W)

private theorem dropCheckOrder_cb : Cb (DropCheckInput n t) (2*t*n*3+1) dropCheckOrder := by
  have bit (p : Fin (2*t) × Fin n) : Cb (DropCheckInput n t) 2 (dropCheckOrderBit p) := by
    unfold dropCheckOrderBit
    exact Cb.or (Cb.not (Cb.var (Sum.inr p : DropCheckInput n t))) (Cb.var (nextDropWire p.1 p.2))
  have joined := Cb.bigAnd bit
  simp only [Fintype.card_prod, Fintype.card_fin, show 2+1 = 3 from rfl] at joined
  refine Cb.congr joined (fun u => Bool.eq_iff_iff.mpr ?_)
  simp [dropCheckOrder]

private theorem dropCheckLabels_cb {f : (Fin n → Bool) → Bool} (compiled : Cb (Fin n) g f) :
    Cb (DropCheckInput n t) (t*(2*g+3)+1) (dropCheckLabels f) := by
  have call (j : Fin (2*t)) : Cb (DropCheckInput n t) g (fun u => f (dropCheckWitness u j)) := by
    unfold dropCheckWitness
    exact Cmp.sel (fun i : Fin n => (Sum.inr (j,i) : DropCheckInput n t)) compiled
  have bit (j : Fin t) : Cb (DropCheckInput n t) (2*g+2) (dropCheckLabelBit f j) :=
    Cb.mono (Cb.and (call (dropBefore j)) (Cb.not (call (dropAfter j)))) (by omega)
  have joined := Cb.bigAnd bit
  simp only [Fintype.card_fin, show (2*g+2)+1 = 2*g+3 by omega] at joined
  refine Cb.congr joined (fun u => Bool.eq_iff_iff.mpr ?_)
  simp [dropCheckLabels]

theorem dropCertificateCheck_cb {f : (Fin n → Bool) → Bool} (compiled : Cb (Fin n) g f) :
    Cb (DropCheckInput n t) (t*(6*n+2*g+3)+3) (dropCertificateCheck f) := by
  have budget : (2*t*n*3+1) + (t*(2*g+3)+1) + 1 = t*(6*n+2*g+3)+3 := by ring
  rw [← budget]
  exact Cb.and dropCheckOrder_cb (dropCheckLabels_cb compiled)

def dropCheckIndex (n t : ℕ) : DropCheckInput n t ≃ Fin (n+2*t*n) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv

def dropCertificateCheckFin (f : (Fin n → Bool) → Bool) (u : Fin (n+2*t*n) → Bool) : Bool :=
  dropCertificateCheck f (fun i => u (dropCheckIndex n t i))

theorem dropCertificateCheck_cb_fin {f : (Fin n → Bool) → Bool} (compiled : Cb (Fin n) g f) :
    Cb (Fin (n+2*t*n)) (t*(6*n+2*g+3)+3) (dropCertificateCheckFin f) :=
  Cmp.sel (dropCheckIndex n t) (dropCertificateCheck_cb compiled)

theorem dropCertificateCheckFin_correct (f : (Fin n → Bool) → Bool) (X : Fin n → Bool)
    (W : Fin (2*t) → Fin n → Bool) :
    dropCertificateCheckFin f (fun i => dropCheckBits X W ((dropCheckIndex n t).symm i)) = true ↔
      DropCertificate f X W := by
  simpa only [dropCertificateCheckFin, Equiv.symm_apply_apply] using dropCertificateCheck_correct f X W

end PEqualNP.ResolutionCover.SliceComparator
