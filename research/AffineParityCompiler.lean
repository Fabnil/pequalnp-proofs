import AffinePathBlocks
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.AffineParityCut

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open scoped BigOperators

variable {V : Type}

theorem field_cases (a : F₂) : a = 0 ∨ a = 1 := by
  exact of_decide_eq_true (p := ∀ x : F₂, x = 0 ∨ x = 1) rfl a

private theorem sum_bit_one (x : Bool) (a : F₂) :
    xor x (decide (a = 1)) = decide (bit x + a = 1) := by
  rcases field_cases a with h | h <;> rw [h] <;> cases x <;> decide

private theorem sum_bit_zero (x : Bool) (a : F₂) :
    (!(xor x (decide (a = 1)))) = decide (bit x + a = 0) := by
  rcases field_cases a with h | h <;> rw [h] <;> cases x <;> decide

private theorem cb_xnor {p q : ℕ} {f g : (V → Bool) → Bool}
    (left : Cb V p f) (right : Cb V q g) :
    Cb V (p+q+4) (fun x => !(xor (f x) (g x))) := by
  have l : Cb (Unit ⊕ Unit) 0 (fun x => x (.inl ())) := Cb.var _
  have r : Cb (Unit ⊕ Unit) 0 (fun x => x (.inr ())) := Cb.var _
  have gate := (l.and r).or (l.or r).not
  have eval := Cmp.comp (Cmp.pair left right) gate
  apply Cmp.congr (eval.mono (by omega))
  intro x z
  simp only [Sum.elim_inl, Sum.elim_inr]
  cases f x <;> cases g x <;> rfl

/-- A nonempty parity uses one input wire and one four-gate XOR
for each additional input. -/
theorem cb_selectedParity {S : Finset V} (nonempty : S.Nonempty) :
    Cb V (4*(S.card-1)) (fun x => decide ((∑ v ∈ S, bit (x v)) = 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty nonempty).elim
  | @insert v S fresh ih =>
    by_cases prior : S.Nonempty
    · have positive := Finset.card_pos.mpr prior
      have budget : 0+4*(S.card-1)+4 ≤ 4*((insert v S).card-1) := by
        rw [Finset.card_insert_of_notMem fresh]
        omega
      apply Cb.congr (((Cb.var v).xor (ih prior)).mono budget)
      intro x
      rw [Finset.sum_insert fresh]
      exact sum_bit_one (x v) _
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp prior
      simp only [Finset.insert_empty, Finset.card_singleton, Nat.sub_self, Nat.mul_zero,
        Finset.sum_singleton]
      apply Cb.congr (Cb.var v)
      intro x
      cases x v <;> decide

theorem cb_parityEquation (S : Finset V) (a : F₂) :
    Cb V (max 1 (4*(S.card-1))) (fun x => decide ((∑ v ∈ S, bit (x v)) = a)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    apply Cb.congr ((Cb.const (ι := V) (decide ((0 : F₂) = a))).mono (le_max_left _ _))
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [Finset.sum_empty]
    exact ⟨fun h => decide_eq_true (of_decide_eq_true h), fun h => decide_eq_true (of_decide_eq_true h)⟩
  | @insert v S fresh _ =>
    by_cases prior : S.Nonempty
    · have positive := Finset.card_pos.mpr prior
      have budget : 0+4*(S.card-1)+4 ≤ max 1 (4*((insert v S).card-1)) := by
        apply le_trans _ (le_max_right _ _)
        rw [Finset.card_insert_of_notMem fresh]
        omega
      rcases field_cases a with rfl | rfl
      · apply Cb.congr ((cb_xnor (Cb.var v) (cb_selectedParity prior)).mono budget)
        intro x
        rw [Finset.sum_insert fresh]
        exact sum_bit_zero (x v) _
      · exact (cb_selectedParity ⟨v, Finset.mem_insert_self _ _⟩).mono (le_max_right _ _)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp prior
      rcases field_cases a with rfl | rfl
      · apply Cb.congr ((Cb.var v).not.mono (le_max_left _ _))
        intro x
        simp only [Finset.insert_empty, Finset.sum_singleton]
        cases x v <;> decide
      · exact (cb_selectedParity ⟨v, Finset.mem_insert_self _ _⟩).mono (le_max_right _ _)

private theorem sum_active [Fintype V] (S : Finset V) (w : V → F₂) (x : V → Bool)
    (vanishes : ∀ v, v ∉ S → w v = 0) :
    (∑ v ∈ S.filter (fun v => w v ≠ 0), bit (x v)) = dot w (fun v => bit (x v)) := by
  classical
  rw [show S.filter (fun v => w v ≠ 0) = Finset.univ.filter (fun v => w v ≠ 0) by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun nz => ⟨by_contra fun outside => nz (vanishes v outside), nz⟩⟩]
  rw [Finset.sum_filter, dot]
  apply Finset.sum_congr rfl
  intro v _
  rcases field_cases (w v) with h | h <;> simp [h]

/-- For two or more supported bits, use XOR on the inputs and choose
XOR or XNOR for the last gate. -/
theorem cb_affine_test [Fintype V] (w : V → F₂) (a : F₂) :
    Cb V (max 1 (4*((Finset.univ.filter (fun v => w v ≠ 0)).card-1)))
      (fun x => decide (dot w (fun v => bit (x v)) = a)) := by
  classical
  refine Cb.congr (cb_parityEquation (Finset.univ.filter (fun v => w v ≠ 0)) a) (fun x => ?_)
  rw [sum_active Finset.univ w x (by simp)]

theorem cb_affine_of_support [Fintype V] (S : Finset V) (w : V → F₂) (a : F₂)
    (vanishes : ∀ v, v ∉ S → w v = 0) :
    Cb V (max 1 (4*(S.card-1))) (fun x => decide (dot w (fun v => bit (x v)) = a)) := by
  classical
  have cap : (S.filter (fun v => w v ≠ 0)).card ≤ S.card := Finset.card_filter_le _ _
  have cost : 4*((S.filter (fun v => w v ≠ 0)).card-1) ≤ 4*(S.card-1) := by omega
  refine Cb.congr ((cb_parityEquation (S.filter (fun v => w v ≠ 0)) a).mono
    (max_le_max le_rfl cost)) (fun x => ?_)
  rw [sum_active S w x vanishes]

end PEqualNP.ResolutionCover.SliceComparator.AffineParityCut
