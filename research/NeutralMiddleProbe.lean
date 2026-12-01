import CriticalPairPaths

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open scoped BigOperators

variable {m : ℕ}

/-- Swap the full first positive witness pair of a pivot with its empty
first negative pair. The data rails are unchanged. -/
def neutralProbe (p : ℕ) (z : Fin m → Bool) : Fin (6*m+p) → Bool :=
  packWord (railWord z) (fun port => decide (port.1.val ≠ 0))
    (fun port => decide (port.1.val = 0))

@[simp] theorem decodeData_neutralProbe (p : ℕ) (z : Fin m → Bool) :
    decodeData (neutralProbe p z) = z := by
  funext i
  simp [decodeData, neutralProbe]

theorem neutralProbe_data_oneHot (p : ℕ) (z : Fin m → Bool) :
    oneHotAt dataPort (neutralProbe p z) := by
  intro i
  simp [neutralProbe]

theorem neutralProbe_injective (p : ℕ) : Function.Injective (neutralProbe (m:=m) p) := by
  intro z w equal
  simpa using congrArg decodeData equal

theorem neutralProbe_ne_pivotWord (p : ℕ) (positive : 0 < m) (z w : Fin m → Bool) :
    neutralProbe p z ≠ pivotWord p w := by
  intro equal
  let i : Fin m := ⟨0, positive⟩
  have bit := congrFun equal (witnessPort (p:=p) false i 0)
  simp [i, neutralProbe, pivotWord] at bit

private theorem weight_packWord {p : ℕ} (a b c : RailPorts m → Bool) :
    hammingWeight (packWord (p:=p) a b c) =
      (∑ j, (a j).toNat) + (∑ j, (b j).toNat) + ∑ j, (c j).toNat := by
  have weight_sum (X : Fin (6*m+p) → Bool) : hammingWeight X = ∑ j, (X j).toNat := by
    have bit (j) : (X j).toNat = if X j = true then 1 else 0 := by
      cases X j <;> rfl
    simp_rw [bit]
    rw [← Finset.sum_filter]
    simp [hammingWeight]
  rw [weight_sum]
  let packed : PairPorts m p → Bool :=
    Sum.elim a (Sum.elim b (Sum.elim c (fun _ => false)))
  change (∑ j, (packed ((layoutIndex m p).symm j)).toNat) = _
  rw [Equiv.sum_comp (layoutIndex m p).symm (fun j => (packed j).toNat)]
  simp [packed, Fintype.sum_sum_type, Nat.add_assoc]

@[simp] theorem neutralProbe_weight (p : ℕ) (z : Fin m → Bool) :
    hammingWeight (neutralProbe p z) = 3*m := by
  have dataSum : (∑ j : RailPorts m, (railWord z j).toNat) = m := by
    rw [Fintype.sum_prod_type]
    have count (i : Fin m) : (∑ b : Fin 2, (railWord z (i,b)).toNat) = 1 := by
      rw [Fin.sum_univ_two]
      cases hz : z i <;> simp [hz]
    simp [count]
  have bankSum :
      (∑ j : RailPorts m, (decide (j.1.val ≠ 0)).toNat) +
        (∑ j : RailPorts m, (decide (j.1.val = 0)).toNat) = 2*m := by
    rw [← Finset.sum_add_distrib]
    have count (j : RailPorts m) :
        (decide (j.1.val ≠ 0)).toNat + (decide (j.1.val = 0)).toNat = 1 := by
      by_cases atFirst : j.1.val = 0 <;> simp [atFirst]
    calc
      _ = ∑ _ : RailPorts m, (1 : ℕ) := Finset.sum_congr rfl (fun j _ => count j)
      _ = 2*m := by simp [Fintype.card_prod, Nat.mul_comm]
  rw [neutralProbe, weight_packWord, dataSum]
  omega

theorem neutralProbe_onParity (p : ℕ) (positive : 0 < m) (V W : PairVerifier m)
    (z : Fin m → Bool) : OnParity (pairParity p V W) (neutralProbe p z) := by
  exact (onParity_pairParity_iff p V W _).mpr
    ⟨fun atLower => by simp at atLower; omega,
      fun _ => neutralProbe_data_oneHot p z,
      fun atUpper => by simp at atUpper; omega⟩

theorem no_parity_at_lower_below_neutralProbe (p : ℕ) (positive : 0 < m)
    (V W : PairVerifier m) (z : Fin m → Bool) {X : Fin (6*m+p) → Bool}
    (below : X ≤ neutralProbe p z) (atLower : hammingWeight X = 2*m) :
    ¬ OnParity (pairParity p V W) X := by
  intro parity
  have accepted := ((onParity_pairParity_iff p V W X).mp parity).1 atLower
  have hot := ((checkVerifier_true_iff V false X).mp accepted).2.1
  let first : Fin m := ⟨0, positive⟩
  have empty (b : Fin 2) : X (witnessPort (p:=p) false first b) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro on
    have above := (Bool.le_iff_imp.mp (below (witnessPort (p:=p) false first b))) on
    simp [first, neutralProbe] at above
  have opposite := hot first
  rw [empty 0, empty 1] at opposite
  simp at opposite

theorem no_parity_at_upper (p : ℕ) (V : PairVerifier m) {X : Fin (6*m+p) → Bool}
    (atUpper : hammingWeight X = 4*m) :
    ¬ OnParity (pairParity p V (fun _ _ => false)) X := by
  intro parity
  have accepted := ((onParity_pairParity_iff p V (fun _ _ => false) X).mp parity).2.2 atUpper
  simpa using ((checkVerifier_true_iff (fun _ _ => false) true X).mp accepted).2.2

theorem neutralProbe_no_prefix (p : ℕ) (positive : 0 < m) (V W : PairVerifier m)
    (z : Fin m → Bool) :
    ¬ ParityReach (pairParity p V W) (fun _ => false) (neutralProbe p z) := by
  intro path
  obtain ⟨X, atLower, parity, _, rest⟩ := path.exists_at_weight (k:=2*m)
    (by simp [hammingWeight]) (by simp; omega) (pairParity_bottom p V W positive)
  exact no_parity_at_lower_below_neutralProbe p positive V W z rest.le atLower parity

theorem neutralProbe_no_suffix (p : ℕ) (positive : 0 < m) (V : PairVerifier m)
    (z : Fin m → Bool) :
    ¬ ParityReach (pairParity p V (fun _ _ => false)) (neutralProbe p z) (fun _ => true) := by
  intro path
  obtain ⟨X, atUpper, parity, _, _⟩ := path.exists_at_weight (k:=4*m)
    (by simp; omega) (by simp [hammingWeight]; omega)
    (neutralProbe_onParity p positive V (fun _ _ => false) z)
  exact no_parity_at_upper p V atUpper parity

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
