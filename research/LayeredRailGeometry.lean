import CriticalPairLayout
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.ResolutionCover.SliceComparator

open CriticalPair (RailPorts railWord oneHotAt)
open scoped BigOperators

variable {m L p : ℕ}

abbrev LayerRailWord (m L p : ℕ) := Fin (2*m*(L+1)+p) → Bool
abbrev LayerRailPorts (m L p : ℕ) := (Fin (L+1) × RailPorts m) ⊕ Fin p

/-- One bank per layer, followed by the padding coordinates. -/
def layerRailIndex (m L p : ℕ) : LayerRailPorts m L p ≃ Fin (2*m*(L+1)+p) :=
  let banks : (Fin (L+1) × RailPorts m) ≃ Fin ((L+1)*(m*2)) :=
    (Equiv.prodCongr (Equiv.refl (Fin (L+1))) finProdFinEquiv).trans finProdFinEquiv
  ((Equiv.sumCongr banks (Equiv.refl (Fin p))).trans finSumFinEquiv).trans (finCongr (by ring))

def layerDataPort (i : Fin (L+1)) (j : Fin m) (b : Fin 2) : Fin (2*m*(L+1)+p) :=
  layerRailIndex m L p (.inl (i,(j,b)))

def layerPadPort (j : Fin p) : Fin (2*m*(L+1)+p) :=
  layerRailIndex m L p (.inr j)

def layerDecode (i : Fin (L+1)) (X : LayerRailWord m L p) : Fin m → Bool :=
  fun j => X (layerDataPort i j 1)

def layerOneHot (i : Fin (L+1)) (X : LayerRailWord m L p) : Prop :=
  oneHotAt (layerDataPort i) X

instance (i : Fin (L+1)) (X : LayerRailWord m L p) : Decidable (layerOneHot i X) :=
  inferInstanceAs (Decidable (oneHotAt (layerDataPort i) X))

private def packLayers (p : ℕ) (banks : Fin (L+1) → RailPorts m → Bool) : LayerRailWord m L p :=
  (Sum.elim (fun r : Fin (L+1) × RailPorts m => banks r.1 r.2) (fun _ : Fin p => false)) ∘
    (layerRailIndex m L p).symm

private def railBank (i : Fin (L+1)) (z : Fin m → Bool) (k : Fin (L+1)) (r : RailPorts m) : Bool :=
  if k < i then true else if k = i then railWord z r else false

private def bridgeBank (i : Fin L) (x y : Fin m → Bool) (k : Fin (L+1)) (r : RailPorts m) : Bool :=
  if k < i.castSucc then true else if k = i.castSucc then railWord x r
    else if k = i.succ then railWord y r else false

/-- Previous banks are full, the active bank is one-hot, and later banks are empty. -/
def layerRailWord (p : ℕ) (i : Fin (L+1)) (z : Fin m → Bool) : LayerRailWord m L p :=
  packLayers p (railBank i z)

/-- Both adjacent active banks are one-hot at the intermediate word. -/
def layerBridgeWord (p : ℕ) (i : Fin L) (x y : Fin m → Bool) : LayerRailWord m L p :=
  packLayers p (bridgeBank i x y)

@[simp] theorem layerRailWord_dataPort (p : ℕ) (i k : Fin (L+1)) (z : Fin m → Bool)
    (j : Fin m) (b : Fin 2) :
    layerRailWord p i z (layerDataPort k j b) =
      if k < i then true else if k = i then railWord z (j,b) else false := by
  simp [layerRailWord,layerDataPort,packLayers,railBank]

@[simp] theorem layerBridgeWord_dataPort (p : ℕ) (i : Fin L) (k : Fin (L+1))
    (x y : Fin m → Bool) (j : Fin m) (b : Fin 2) :
    layerBridgeWord p i x y (layerDataPort k j b) =
      if k < i.castSucc then true else if k = i.castSucc then railWord x (j,b)
        else if k = i.succ then railWord y (j,b) else false := by
  simp [layerBridgeWord,layerDataPort,packLayers,bridgeBank]

@[simp] theorem layerRailWord_padPort (p : ℕ) (i : Fin (L+1)) (z : Fin m → Bool) (j : Fin p) :
    layerRailWord p i z (layerPadPort j) = false := by
  simp [layerRailWord,layerPadPort,packLayers]

@[simp] theorem layerBridgeWord_padPort (p : ℕ) (i : Fin L) (x y : Fin m → Bool) (j : Fin p) :
    layerBridgeWord p i x y (layerPadPort j) = false := by
  simp [layerBridgeWord,layerPadPort,packLayers]

private theorem castSucc_lt_succ (i : Fin L) : i.castSucc < i.succ := by
  change i.val < i.val+1
  omega

@[simp] theorem layerRailWord_oneHot (p : ℕ) (i : Fin (L+1)) (z : Fin m → Bool) :
    layerOneHot i (layerRailWord p i z) := by
  intro j
  simp

@[simp] theorem layerBridgeWord_oneHot_left (p : ℕ) (i : Fin L) (x y : Fin m → Bool) :
    layerOneHot i.castSucc (layerBridgeWord p i x y) := by
  intro j
  simp

@[simp] theorem layerBridgeWord_oneHot_right (p : ℕ) (i : Fin L) (x y : Fin m → Bool) :
    layerOneHot i.succ (layerBridgeWord p i x y) := by
  intro j
  simp [not_lt_of_ge (castSucc_lt_succ i).le, (ne_of_lt (castSucc_lt_succ i)).symm]

@[simp] theorem layerDecode_railWord (p : ℕ) (i : Fin (L+1)) (z : Fin m → Bool) :
    layerDecode i (layerRailWord p i z) = z := by
  funext j
  simp [layerDecode]

@[simp] theorem layerDecode_bridge_left (p : ℕ) (i : Fin L) (x y : Fin m → Bool) :
    layerDecode i.castSucc (layerBridgeWord p i x y) = x := by
  funext j
  simp [layerDecode]

@[simp] theorem layerDecode_bridge_right (p : ℕ) (i : Fin L) (x y : Fin m → Bool) :
    layerDecode i.succ (layerBridgeWord p i x y) = y := by
  funext j
  simp [layerDecode,not_lt_of_ge (castSucc_lt_succ i).le,(ne_of_lt (castSucc_lt_succ i)).symm]

theorem layerDecode_eq_of_le (i : Fin (L+1)) {X Y : LayerRailWord m L p} (order : X ≤ Y)
    (left : layerOneHot i X) (right : layerOneHot i Y) :
    layerDecode i X = layerDecode i Y := by
  funext j
  have high := order (layerDataPort i j 1)
  have low := order (layerDataPort i j 0)
  rw [left j,right j] at low
  change X (layerDataPort i j 1) = Y (layerDataPort i j 1)
  cases hx : X (layerDataPort i j 1) <;> cases hy : Y (layerDataPort i j 1) <;>
    simp_all [Bool.le_iff_imp]

theorem layerOneHot_of_between (i : Fin (L+1)) {A X B : LayerRailWord m L p}
    (lo : A ≤ X) (hi : X ≤ B) (left : layerOneHot i A) (right : layerOneHot i B) :
    layerOneHot i X := by
  have decoded := layerDecode_eq_of_le i (lo.trans hi) left right
  have fixed (j : Fin (2*m*(L+1)+p)) (same : A j = B j) : X j = A j :=
    le_antisymm ((hi j).trans_eq same.symm) (lo j)
  intro j
  have one : A (layerDataPort i j 1) = B (layerDataPort i j 1) := congrFun decoded j
  have zero : A (layerDataPort i j 0) = B (layerDataPort i j 0) := by
    rw [left j,right j,one]
  rw [fixed _ zero,fixed _ one,left j]

private theorem packLayers_mono {A B : Fin (L+1) → RailPorts m → Bool}
    (order : ∀ i r, A i r ≤ B i r) : packLayers p A ≤ packLayers p B := by
  intro j
  rcases place : (layerRailIndex m L p).symm j with ⟨i,r⟩ | rest
  · simpa only [packLayers,Function.comp_apply,place,Sum.elim_inl] using order i r
  · simp [packLayers,place]

theorem layerRailWord_le_bridge (p : ℕ) (i : Fin L) (x y : Fin m → Bool) :
    layerRailWord p i.castSucc x ≤ layerBridgeWord p i x y := by
  apply packLayers_mono
  intro k r
  by_cases before : k < i.castSucc
  · simp [railBank,bridgeBank,before]
  · by_cases same : k = i.castSucc
    · simp [railBank,bridgeBank,same]
    · simp [railBank,bridgeBank,before,same]

theorem layerBridgeWord_le_railWord (p : ℕ) (i : Fin L) (x y : Fin m → Bool) :
    layerBridgeWord p i x y ≤ layerRailWord p i.succ y := by
  apply packLayers_mono
  intro k r
  by_cases before : k < i.succ
  · simp [railBank,before]
  · by_cases same : k = i.succ
    · subst k
      simp [railBank,bridgeBank,not_lt_of_ge (castSucc_lt_succ i).le,
        (ne_of_lt (castSucc_lt_succ i)).symm]
    · have notEarlier : ¬ k < i.castSucc := fun lt => before (lt.trans (castSucc_lt_succ i))
      have notSame : k ≠ i.castSucc := fun eq => before (eq.symm ▸ castSucc_lt_succ i)
      simp [railBank,bridgeBank,before,same,notEarlier,notSame]

private theorem weight_sum {n : ℕ} (X : Fin n → Bool) :
    hammingWeight X = ∑ j, (X j).toNat := by
  have bit (j) : (X j).toNat = if X j = true then 1 else 0 := by cases X j <;> rfl
  simp_rw [bit]
  rw [← Finset.sum_filter]
  simp [hammingWeight]

private theorem packLayers_weight (banks : Fin (L+1) → RailPorts m → Bool) :
    hammingWeight (packLayers p banks) = ∑ k, ∑ r, (banks k r).toNat := by
  let packed : LayerRailPorts m L p → Bool :=
    Sum.elim (fun r : Fin (L+1) × RailPorts m => banks r.1 r.2) (fun _ => false)
  rw [weight_sum]
  change (∑ j, (packed ((layerRailIndex m L p).symm j)).toNat) = _
  rw [Equiv.sum_comp (layerRailIndex m L p).symm (fun j => (packed j).toNat)]
  simp [packed,Fintype.sum_sum_type,Fintype.sum_prod_type]

private theorem oneHot_bank_weight (z : Fin m → Bool) : (∑ r, (railWord z r).toNat) = m := by
  rw [Fintype.sum_prod_type]
  have pair (j : Fin m) : (∑ b : Fin 2, (railWord z (j,b)).toNat) = 1 := by
    rw [Fin.sum_univ_two]
    cases bit : z j <;> simp [bit]
  simp [pair]

private theorem full_bank_weight (i : Fin (L+1)) :
    (∑ k : Fin (L+1), if k < i then 2*m else 0) = 2*m*i.val := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change ((Finset.univ.filter (fun k : Fin (L+1) => k.val < i.val)).card)*(2*m) = _
  rw [Fin.card_filter_val_lt,Nat.min_eq_right i.isLt.le]
  ring

@[simp] theorem layerRailWord_weight (p : ℕ) (i : Fin (L+1)) (z : Fin m → Bool) :
    hammingWeight (layerRailWord p i z) = (2*i.val+1)*m := by
  have bank (k : Fin (L+1)) :
      (∑ r, (railBank i z k r).toNat) =
        (if k < i then 2*m else 0)+(if k = i then m else 0) := by
    by_cases before : k < i
    · simp [railBank,before,ne_of_lt before,Fintype.card_prod]
      omega
    · by_cases same : k = i <;> simp [railBank,before,same,oneHot_bank_weight]
  simp_rw [layerRailWord,packLayers_weight,bank]
  rw [Finset.sum_add_distrib, full_bank_weight]
  simp
  ring

@[simp] theorem layerBridgeWord_weight (p : ℕ) (i : Fin L) (x y : Fin m → Bool) :
    hammingWeight (layerBridgeWord p i x y) = (2*i.val+2)*m := by
  have bank (k : Fin (L+1)) :
      (∑ r, (bridgeBank i x y k r).toNat) = (if k < i.castSucc then 2*m else 0)+
        (if k = i.castSucc then m else 0)+(if k = i.succ then m else 0) := by
    by_cases before : k < i.castSucc
    · simp [bridgeBank,before,ne_of_lt before,ne_of_lt (before.trans (castSucc_lt_succ i)),Fintype.card_prod]
      omega
    · by_cases same : k = i.castSucc
      · subst k
        simp [bridgeBank,ne_of_lt (castSucc_lt_succ i),oneHot_bank_weight]
      · by_cases later : k = i.succ
        · subst k
          simp [bridgeBank,not_lt_of_ge (castSucc_lt_succ i).le,
            (ne_of_lt (castSucc_lt_succ i)).symm,oneHot_bank_weight]
        · simp [bridgeBank,before,same,later]
  simp_rw [layerBridgeWord,packLayers_weight,bank]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,full_bank_weight]
  simp
  ring

end PEqualNP.ResolutionCover.SliceComparator
