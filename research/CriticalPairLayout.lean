import SliceComparatorInversion

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open scoped BigOperators

variable {m p : ℕ}

abbrev PairVerifier (m : ℕ) := (Fin m → Bool) → (Fin m → Bool) → Bool
abbrev RailPorts (m : ℕ) := Fin m × Fin 2
abbrev PairPorts (m p : ℕ) := RailPorts m ⊕ (RailPorts m ⊕ (RailPorts m ⊕ Fin p))

/-- Data, positive witness and negative witness rails, followed by padding. -/
def layoutIndex (m p : ℕ) : PairPorts m p ≃ Fin (6*m+p) :=
  let negative : RailPorts m ⊕ Fin p ≃ Fin (m*2+p) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin p))).trans finSumFinEquiv
  let witnesses : RailPorts m ⊕ (RailPorts m ⊕ Fin p) ≃ Fin (m*2+(m*2+p)) :=
    (Equiv.sumCongr finProdFinEquiv negative).trans finSumFinEquiv
  ((Equiv.sumCongr finProdFinEquiv witnesses).trans finSumFinEquiv).trans (finCongr (by omega))

def dataPort (i : Fin m) (b : Fin 2) : Fin (6*m+p) :=
  layoutIndex m p (.inl (i,b))

/-- `right = false` selects the positive witness and `right = true` selects the negative. -/
def witnessPort (right : Bool) (i : Fin m) (b : Fin 2) : Fin (6*m+p) :=
  layoutIndex m p (.inr (if right then .inr (.inl (i,b)) else .inl (i,b)))

def packWord (data positive negative : RailPorts m → Bool) : Fin (6*m+p) → Bool :=
  (Sum.elim data (Sum.elim positive (Sum.elim negative (fun _ => false)))) ∘
    (layoutIndex m p).symm

@[simp] theorem packWord_dataPort (data positive negative : RailPorts m → Bool)
    (i : Fin m) (b : Fin 2) :
    packWord data positive negative (dataPort (p := p) i b) = data (i,b) := by
  simp [packWord,dataPort]

@[simp] theorem packWord_positivePort (data positive negative : RailPorts m → Bool)
    (i : Fin m) (b : Fin 2) :
    packWord data positive negative (witnessPort (p := p) false i b) = positive (i,b) := by
  simp [packWord,witnessPort]

@[simp] theorem packWord_negativePort (data positive negative : RailPorts m → Bool)
    (i : Fin m) (b : Fin 2) :
    packWord data positive negative (witnessPort (p := p) true i b) = negative (i,b) := by
  simp [packWord,witnessPort]

def railWord (x : Fin m → Bool) (port : RailPorts m) : Bool :=
  if port.2 = 1 then x port.1 else !x port.1

@[simp] theorem railWord_zero (x : Fin m → Bool) (i : Fin m) :
    railWord x (i,0) = !x i := by simp [railWord]

@[simp] theorem railWord_one (x : Fin m → Bool) (i : Fin m) :
    railWord x (i,1) = x i := by simp [railWord]

def decodeData (X : Fin (6*m+p) → Bool) : Fin m → Bool :=
  fun i => X (dataPort i 1)

def decodeWitness (right : Bool) (X : Fin (6*m+p) → Bool) : Fin m → Bool :=
  fun i => X (witnessPort right i 1)

def oneHotAt {α : Type} (port : Fin m → Fin 2 → α) (X : α → Bool) : Prop :=
  ∀ i, X (port i 0) = !X (port i 1)

instance instDecidableOneHotAt {α : Type} (port : Fin m → Fin 2 → α) (X : α → Bool) :
    Decidable (oneHotAt port X) := by
  unfold oneHotAt
  infer_instance

/-- The unused witness block and padding have no effect on this check. -/
def checkVerifier (V : PairVerifier m) (right : Bool) (X : Fin (6*m+p) → Bool) : Bool :=
  if oneHotAt dataPort X ∧ oneHotAt (witnessPort right) X then
    V (decodeData X) (decodeWitness right X)
  else false

theorem checkVerifier_true_iff (V : PairVerifier m) (right : Bool) (X : Fin (6*m+p) → Bool) :
    checkVerifier V right X = true ↔ oneHotAt dataPort X ∧ oneHotAt (witnessPort right) X ∧
      V (decodeData X) (decodeWitness right X) = true := by
  by_cases h : oneHotAt dataPort X ∧ oneHotAt (witnessPort right) X
  · simp [checkVerifier,h]
  · simpa [checkVerifier,h] using
      (show ¬ (oneHotAt dataPort X ∧ oneHotAt (witnessPort right) X ∧
        V (decodeData X) (decodeWitness right X) = true) from fun h' => h ⟨h'.1,h'.2.1⟩)

def lowerWord (p : ℕ) (z u : Fin m → Bool) : Fin (6*m+p) → Bool :=
  packWord (railWord z) (railWord u) (fun _ => false)

def pivotWord (p : ℕ) (z : Fin m → Bool) : Fin (6*m+p) → Bool :=
  packWord (railWord z) (fun _ => true) (fun _ => false)

def upperWord (p : ℕ) (z v : Fin m → Bool) : Fin (6*m+p) → Bool :=
  packWord (railWord z) (fun _ => true) (railWord v)

private theorem hammingWeight_eq_sum {n : ℕ} (X : Fin n → Bool) :
    hammingWeight X = ∑ j, (X j).toNat := by
  have bit (j) : (X j).toNat = if X j = true then 1 else 0 := by cases X j <;> rfl
  simp_rw [bit]
  rw [← Finset.sum_filter]
  simp [hammingWeight]

private theorem packWord_weight (data positive negative : RailPorts m → Bool) :
    hammingWeight (packWord (p := p) data positive negative) =
      (∑ j, (data j).toNat) + (∑ j, (positive j).toNat) + ∑ j, (negative j).toNat := by
  rw [hammingWeight_eq_sum]
  let packed : PairPorts m p → Bool :=
    Sum.elim data (Sum.elim positive (Sum.elim negative (fun _ => false)))
  change (∑ j, (packed ((layoutIndex m p).symm j)).toNat) = _
  rw [Equiv.sum_comp (layoutIndex m p).symm (fun j => (packed j).toNat)]
  simp [packed,Fintype.sum_sum_type,Nat.add_assoc]

private theorem railWord_sum (x : Fin m → Bool) : (∑ j, (railWord x j).toNat) = m := by
  rw [Fintype.sum_prod_type]
  have count (i : Fin m) : (∑ b : Fin 2, (railWord x (i,b)).toNat) = 1 := by
    rw [Fin.sum_univ_two]
    cases hx : x i <;> simp [hx]
  simp [count]

@[simp] theorem lowerWord_weight (p : ℕ) (z u : Fin m → Bool) :
    hammingWeight (lowerWord p z u) = 2*m := by
  simp [lowerWord,packWord_weight,railWord_sum]
  omega

@[simp] theorem pivotWord_weight (p : ℕ) (z : Fin m → Bool) :
    hammingWeight (pivotWord p z) = 3*m := by
  simp [pivotWord,packWord_weight,railWord_sum,Fintype.card_prod]
  omega

@[simp] theorem upperWord_weight (p : ℕ) (z v : Fin m → Bool) :
    hammingWeight (upperWord p z v) = 4*m := by
  simp [upperWord,packWord_weight,railWord_sum,Fintype.card_prod]
  omega

theorem lower_le_pivot (p : ℕ) (z u : Fin m → Bool) : lowerWord p z u ≤ pivotWord p z := by
  intro j
  rcases place : (layoutIndex m p).symm j with a | (b | (c | d)) <;>
    simp [lowerWord,pivotWord,packWord,place]

theorem pivot_le_upper (p : ℕ) (z v : Fin m → Bool) : pivotWord p z ≤ upperWord p z v := by
  intro j
  rcases place : (layoutIndex m p).symm j with a | (b | (c | d)) <;>
    simp [pivotWord,upperWord,packWord,place]

@[simp] theorem decodeData_pivot (p : ℕ) (z : Fin m → Bool) : decodeData (pivotWord p z) = z := by
  funext i
  simp [pivotWord,decodeData]

theorem pivot_data_oneHot (p : ℕ) (z : Fin m → Bool) :
    oneHotAt dataPort (pivotWord p z) := by
  intro i
  simp [pivotWord]

theorem decodeData_eq_of_le {X Y : Fin (6*m+p) → Bool} (order : X ≤ Y)
    (left : oneHotAt dataPort X) (right : oneHotAt dataPort Y) : decodeData X = decodeData Y := by
  funext i
  have high := order (dataPort (p := p) i 1)
  have low := order (dataPort (p := p) i 0)
  rw [left i,right i] at low
  change X (dataPort i 1) = Y (dataPort i 1)
  cases a : X (dataPort i 1) <;> cases b : Y (dataPort i 1) <;>
    simp_all [Bool.le_iff_imp]

@[simp] theorem checkVerifier_lowerWord (V : PairVerifier m) (p : ℕ) (z u : Fin m → Bool) :
    checkVerifier V false (lowerWord p z u) = V z u := by
  have data : oneHotAt dataPort (lowerWord p z u) := by intro i; simp [lowerWord]
  have witness : oneHotAt (witnessPort false) (lowerWord p z u) := by intro i; simp [lowerWord]
  rw [checkVerifier, ite_eq_left (And.intro data witness)]
  congr 1
  · funext i
    simp [decodeData,lowerWord]
  · funext i
    simp [decodeWitness,lowerWord]

@[simp] theorem checkVerifier_upperWord (V : PairVerifier m) (p : ℕ) (z v : Fin m → Bool) :
    checkVerifier V true (upperWord p z v) = V z v := by
  have data : oneHotAt dataPort (upperWord p z v) := by intro i; simp [upperWord]
  have witness : oneHotAt (witnessPort true) (upperWord p z v) := by intro i; simp [upperWord]
  rw [checkVerifier, ite_eq_left (And.intro data witness)]
  congr 1
  · funext i
    simp [decodeData,upperWord]
  · funext i
    simp [decodeWitness,upperWord]

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
