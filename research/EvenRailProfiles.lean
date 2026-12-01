import LayeredRailTarget

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {m L p : ℕ}

abbrev RailGroup (m L p : ℕ) := (Fin (L+1) × Fin m) ⊕ Fin p

def railGroupIndex (m L p : ℕ) : RailGroup m L p ≃ Fin ((L+1)*m+p) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin p))).trans finSumFinEquiv

def railGroupOf (j : Fin (2*m*(L+1)+p)) : RailGroup m L p :=
  (layerRailIndex m L p).symm j |>.elim (fun r => .inl (r.1,r.2.1)) Sum.inr

@[simp] theorem railGroupOf_data (i : Fin (L+1)) (j : Fin m) (b : Fin 2) :
    railGroupOf (m:=m) (L:=L) (p:=p) (layerDataPort i j b) = .inl (i,j) := by
  simp [railGroupOf, layerDataPort]

@[simp] theorem railGroupOf_pad (j : Fin p) :
    railGroupOf (m:=m) (L:=L) (p:=p) (layerPadPort j) = .inr j := by
  simp [railGroupOf, layerPadPort]

def railProfile (X : LayerRailWord m L p) : RailGroup m L p → ℕ
  | .inl (i,j) => (X (layerDataPort i j 0)).toNat + (X (layerDataPort i j 1)).toNat
  | .inr j => (X (layerPadPort j)).toNat

private theorem weight_as_sum {n : ℕ} (X : Fin n → Bool) :
    hammingWeight X = ∑ j, (X j).toNat := by
  have bit (j) : (X j).toNat = if X j = true then 1 else 0 := by cases X j <;> rfl
  simp_rw [bit]
  rw [← Finset.sum_filter]
  simp [hammingWeight]

theorem weight_eq_sum_railProfile (X : LayerRailWord m L p) :
    hammingWeight X = ∑ g, railProfile X g := by
  let e := layerRailIndex m L p
  rw [weight_as_sum, ← Equiv.sum_comp e (fun j => (X j).toNat)]
  simp [e, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    railProfile, layerDataPort, layerPadPort]

theorem weight_eq_of_railProfile_eq {X Y : LayerRailWord m L p}
    (same : railProfile X = railProfile Y) : hammingWeight X = hammingWeight Y := by
  simp only [weight_eq_sum_railProfile, same]

@[simp] theorem railProfile_bottom (g : RailGroup m L p) :
    railProfile (fun _ => false : LayerRailWord m L p) g = 0 := by
  rcases g with ⟨i,j⟩ | j <;> rfl

@[simp] theorem railProfile_top_data (i : Fin (L+1)) (j : Fin m) :
    railProfile (fun _ => true : LayerRailWord m L p) (.inl (i,j)) = 2 := rfl

@[simp] theorem railProfile_top_pad (j : Fin p) :
    railProfile (fun _ => true : LayerRailWord m L p) (.inr j) = 1 := rfl

private theorem oneHotPairWeight (b : Bool) : (!b).toNat + b.toNat = 1 := by
  cases b <;> decide

@[simp] theorem railProfile_state_data (i k : Fin (L+1)) (z : LayeredWord m) (j : Fin m) :
    railProfile (layerRailWord p i z) (.inl (k,j)) =
      if k < i then 2 else if k = i then 1 else 0 := by
  simp only [railProfile, layerRailWord_dataPort]
  split_ifs <;> simp [oneHotPairWeight]

@[simp] theorem railProfile_state_pad (i : Fin (L+1)) (z : LayeredWord m) (j : Fin p) :
    railProfile (layerRailWord p i z) (.inr j) = 0 := by
  simp [railProfile]

@[simp] theorem railProfile_bridge_data (i : Fin L) (k : Fin (L+1))
    (x y : LayeredWord m) (j : Fin m) :
    railProfile (layerBridgeWord p i x y) (.inl (k,j)) =
      if k < i.castSucc then 2 else if k = i.castSucc ∨ k = i.succ then 1 else 0 := by
  simp only [railProfile, layerBridgeWord_dataPort]
  split_ifs <;> simp_all [oneHotPairWeight]

@[simp] theorem railProfile_bridge_pad (i : Fin L) (x y : LayeredWord m) (j : Fin p) :
    railProfile (layerBridgeWord p i x y) (.inr j) = 0 := by
  simp [railProfile]

theorem railProfile_state_independent (i : Fin (L+1)) (x y : LayeredWord m) :
    railProfile (layerRailWord p i x) = railProfile (layerRailWord p i y) := by
  funext g
  rcases g with ⟨k,j⟩ | j <;> simp

theorem railProfile_bridge_independent (i : Fin L) (x y u v : LayeredWord m) :
    railProfile (layerBridgeWord p i x y) = railProfile (layerBridgeWord p i u v) := by
  funext g
  rcases g with ⟨k,j⟩ | j <;> simp

/-- Fill complete groups in the fixed bank, data pair and padding order. -/
def railFill (A B : LayerRailWord m L p) (k : ℕ) : LayerRailWord m L p :=
  fun j => if (railGroupIndex m L p (railGroupOf j)).val < k then B j else A j

@[simp] theorem railFill_zero (A B : LayerRailWord m L p) : railFill A B 0 = A := by
  funext j
  simp [railFill]

@[simp] theorem railFill_end (A B : LayerRailWord m L p) :
    railFill A B ((L+1)*m+p) = B := by
  funext j
  simp [railFill, (railGroupIndex m L p (railGroupOf j)).isLt]

theorem railFill_lower {A B : LayerRailWord m L p} (ordered : A ≤ B) (k : ℕ) :
    A ≤ railFill A B k := by
  intro j
  unfold railFill
  split <;> simp_all only [le_refl, Pi.le_def]

theorem railFill_upper {A B : LayerRailWord m L p} (ordered : A ≤ B) (k : ℕ) :
    railFill A B k ≤ B := by
  intro j
  unfold railFill
  split <;> simp_all only [le_refl, Pi.le_def]

theorem railFill_mono {A B : LayerRailWord m L p} (ordered : A ≤ B) : Monotone (railFill A B) := by
  intro k l kl j
  unfold railFill
  split_ifs with first last
  · rfl
  · exact False.elim (last (first.trans_le kl))
  · exact ordered j
  · rfl

theorem railProfile_fill (A B : LayerRailWord m L p) (k : ℕ) (g : RailGroup m L p) :
    railProfile (railFill A B k) g =
      if (railGroupIndex m L p g).val < k then railProfile B g else railProfile A g := by
  rcases g with ⟨i,j⟩ | j <;> simp only [railProfile, railFill, railGroupOf_data, railGroupOf_pad] <;>
    split <;> simp_all

theorem railProfile_fill_congr {A B C D : LayerRailWord m L p}
    (left : railProfile A = railProfile C) (right : railProfile B = railProfile D) (k : ℕ) :
    railProfile (railFill A B k) = railProfile (railFill C D k) := by
  funext g
  simp only [railProfile_fill,left,right]

private theorem railFill_weight_step {A B : LayerRailWord m L p}
    (small : ∀ g, railProfile B g ≤ railProfile A g + 1) (k : ℕ) (within : k < (L+1)*m+p) :
    hammingWeight (railFill A B (k+1)) ≤ hammingWeight (railFill A B k) + 1 := by
  let key := (railGroupIndex m L p).symm ⟨k,within⟩
  have atKey : (railGroupIndex m L p key).val = k := by simp [key]
  have same (g : RailGroup m L p) (h : g ∈ Finset.univ.erase key) :
      railProfile (railFill A B (k+1)) g = railProfile (railFill A B k) g := by
    have diff : (railGroupIndex m L p g).val ≠ k := by
      intro eq
      apply (Finset.mem_erase.mp h).1
      exact (railGroupIndex m L p).injective (Fin.ext (eq.trans atKey.symm))
    by_cases earlier : (railGroupIndex m L p g).val < k
    · simp [railProfile_fill, earlier, show (railGroupIndex m L p g).val < k+1 by omega]
    · simp [railProfile_fill, earlier, show ¬ (railGroupIndex m L p g).val < k+1 by omega]
  have sums := Finset.sum_congr rfl same
  have lo := Finset.sum_erase_add Finset.univ (railProfile (railFill A B k)) (Finset.mem_univ key)
  have hi := Finset.sum_erase_add Finset.univ (railProfile (railFill A B (k+1))) (Finset.mem_univ key)
  have old : railProfile (railFill A B k) key = railProfile A key := by
    rw [railProfile_fill, atKey, ite_eq_right (Nat.lt_irrefl k)]
  have new : railProfile (railFill A B (k+1)) key = railProfile B key := by
    rw [railProfile_fill, atKey, ite_eq_left (Nat.lt_succ_self k)]
  rw [weight_eq_sum_railProfile, weight_eq_sum_railProfile, ← lo, ← hi, sums, old, new, Nat.add_assoc]
  exact Nat.add_le_add_left (small key) _

/-- The ordered filling gives a parity path when each group adds at most
one bit and every scheduled point agrees with parity. -/
theorem parityReach_railFill {f : LayerRailWord m L p → Bool} {A B : LayerRailWord m L p}
    (ordered : A ≤ B) (small : ∀ g, railProfile B g ≤ railProfile A g + 1)
    (agree : ∀ k ≤ (L+1)*m+p, OnParity f (railFill A B k)) : ParityReach f A B := by
  have walk (k : ℕ) (within : k ≤ (L+1)*m+p) : ParityReach f A (railFill A B k) := by
    induction k with
    | zero => simpa using (Relation.ReflTransGen.refl : ParityReach f A A)
    | succ k prior =>
      have mono := railFill_mono ordered (show k ≤ k+1 from Nat.le_succ k)
      have low := hammingWeight_mono mono
      have high := railFill_weight_step small k (by omega)
      have start := prior (by omega)
      by_cases same : hammingWeight (railFill A B k) = hammingWeight (railFill A B (k+1))
      · rw [← eq_of_le_of_hammingWeight_eq mono same]
        exact start
      · exact start.tail ⟨mono, by omega, agree k (by omega), agree (k+1) within⟩
  simpa using walk ((L+1)*m+p) (by omega)

end PEqualNP.ResolutionCover.SliceComparator
