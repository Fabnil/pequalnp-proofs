import SliceComparatorInversion

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {n q d : ℕ}

/-- The band begins at weight q and ends at weight q+d. -/
def OnHammingBand (q d : ℕ) (X : Fin n → Bool) : Prop :=
  q ≤ hammingWeight X ∧ hammingWeight X ≤ q+d

def HammingBandMonotone (q d : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ ⦃X Y⦄, OnHammingBand q d X → OnHammingBand q d Y → X ≤ Y → f X ≤ f Y

/-- Extend a band function by false below its band and true above it. -/
def bandExtension (q d : ℕ) (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) : Bool :=
  if hammingWeight X < q then false else if hammingWeight X ≤ q+d then f X else true

theorem bandExtension_eq_of_below {f : (Fin n → Bool) → Bool} {X : Fin n → Bool}
    (below : hammingWeight X < q) : bandExtension q d f X = false := by
  simp [bandExtension, below]

theorem bandExtension_eq_of_inside {f : (Fin n → Bool) → Bool} {X : Fin n → Bool}
    (inside : OnHammingBand q d X) : bandExtension q d f X = f X := by
  simp [bandExtension, not_lt_of_ge inside.1, inside.2]

theorem bandExtension_eq_of_above {f : (Fin n → Bool) → Bool} {X : Fin n → Bool}
    (above : q+d < hammingWeight X) : bandExtension q d f X = true := by
  simp [bandExtension, show ¬ hammingWeight X < q by omega, not_le_of_gt above]

def dropBit (i : Fin (n+1)) (X : Fin (n+1) → Bool) : Fin n → Bool :=
  i.removeNth X

def insertBit (i : Fin (n+1)) (bit : Bool) (X : Fin n → Bool) : Fin (n+1) → Bool :=
  i.insertNth bit X

@[simp] theorem dropBit_apply (i : Fin (n+1)) (X : Fin (n+1) → Bool) (j : Fin n) :
    dropBit i X j = X (i.succAbove j) := rfl

@[simp] theorem insertBit_dropBit (i : Fin (n+1)) (X : Fin (n+1) → Bool) :
    insertBit i (X i) (dropBit i X) = X := Fin.insertNth_self_removeNth i X

@[simp] theorem dropBit_insertBit (i : Fin (n+1)) (bit : Bool) (X : Fin n → Bool) :
    dropBit i (insertBit i bit X) = X := Fin.removeNth_insertNth (α := fun _ => Bool) i bit X

theorem insertBit_mono (i : Fin (n+1)) {a b : Bool} (ordered : a ≤ b)
    {X Y : Fin n → Bool} (le : X ≤ Y) : insertBit i a X ≤ insertBit i b Y := by
  intro j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simpa [insertBit] using ordered
  · simpa [insertBit] using le k

private theorem hammingWeight_sum (X : Fin n → Bool) :
    hammingWeight X = ∑ i, (X i).toNat := by
  have bit (i : Fin n) : (X i).toNat = if X i = true then 1 else 0 := by
    cases X i <;> rfl
  simp_rw [bit]
  rw [← Finset.sum_filter]
  simp [hammingWeight]

theorem hammingWeight_insertBit (i : Fin (n+1)) (bit : Bool) (Y : Fin n → Bool) :
    hammingWeight (insertBit i bit Y) = hammingWeight Y + bit.toNat := by
  rw [hammingWeight_sum (insertBit i bit Y), Fin.sum_univ_succAbove _ i, hammingWeight_sum Y]
  simp [insertBit, Nat.add_comm]

theorem hammingWeight_dropBit (i : Fin (n+1)) (X : Fin (n+1) → Bool) :
    hammingWeight (dropBit i X) + (X i).toNat = hammingWeight X := by
  rw [← hammingWeight_insertBit, insertBit_dropBit]

def restrictBit (f : (Fin (n+1) → Bool) → Bool) (i : Fin (n+1)) (bit : Bool) :
    (Fin n → Bool) → Bool := fun Y => f (insertBit i bit Y)

private theorem insertBit_inside_band (i : Fin (n+1)) (bit : Bool) {Y : Fin n → Bool}
    (inside : OnHammingBand q d Y) : OnHammingBand q (d+1) (insertBit i bit Y) := by
  rcases inside with ⟨lo, hi⟩
  unfold OnHammingBand
  rw [hammingWeight_insertBit]
  cases bit <;> simp [Bool.toNat] <;> omega

theorem hammingBandMonotone_restrictBit {f : (Fin (n+1) → Bool) → Bool}
    (mono : HammingBandMonotone q (d+1) f) (i : Fin (n+1)) (bit : Bool) :
    HammingBandMonotone q d (restrictBit f i bit) := by
  intro X Y hx hy le
  exact mono (insertBit_inside_band i bit hx) (insertBit_inside_band i bit hy)
    (insertBit_mono i le_rfl le)

private theorem zero_pin_eq_of_unmarked {f : (Fin (n+1) → Bool) → Bool}
    (X : Fin (n+1) → Bool) (i : Fin (n+1)) (unmarked : X i = false) :
    bandExtension q d (restrictBit f i false) (dropBit i X) = bandExtension q d f X := by
  have weight : hammingWeight (dropBit i X) = hammingWeight X := by
    simpa [unmarked, Bool.toNat] using hammingWeight_dropBit i X
  have join : restrictBit f i false (dropBit i X) = f X := by
    simpa only [unmarked, restrictBit] using congrArg f (insertBit_dropBit i X)
  simp only [bandExtension, weight, join]

/-- At a rejected input, a pinned-zero query can be true only at an
original zero coordinate. -/
theorem zero_pin_false_of_false {f : (Fin (n+1) → Bool) → Bool} {X : Fin (n+1) → Bool}
    (mono : HammingBandMonotone q (d+1) f) (inside : OnHammingBand q (d+1) X)
    (i : Fin (n+1)) (marked : X i = true) (rejected : f X = false) :
    bandExtension q d (restrictBit f i false) (dropBit i X) = false := by
  let Y := dropBit i X
  change bandExtension q d (restrictBit f i false) Y = false
  by_cases below : hammingWeight Y < q
  · exact bandExtension_eq_of_below below
  · have weight : hammingWeight Y + 1 = hammingWeight X := by
      simpa [Y, marked, Bool.toNat] using hammingWeight_dropBit i X
    have high := inside.2
    have legal : OnHammingBand q d Y := ⟨by omega, by omega⟩
    have order : insertBit i false Y ≤ X :=
      (insertBit_mono i (Bool.false_le (X i)) (show Y ≤ Y from le_rfl)).trans_eq (insertBit_dropBit i X)
    have comparison := mono (insertBit_inside_band i false legal) inside order
    rw [rejected] at comparison
    rw [bandExtension_eq_of_inside legal]
    exact Bool.eq_false_of_not_eq_true (fun yes => Bool.noConfusion (Bool.le_iff_imp.mp comparison yes))

/-- At an accepted input, every original zero coordinate has a true
pinned-zero query. -/
theorem zero_pin_true_of_true {f : (Fin (n+1) → Bool) → Bool} {X : Fin (n+1) → Bool}
    (inside : OnHammingBand q (d+1) X) (i : Fin (n+1))
    (unmarked : X i = false) (accepted : f X = true) :
    bandExtension q d (restrictBit f i false) (dropBit i X) = true := by
  rw [zero_pin_eq_of_unmarked X i unmarked]
  simp [bandExtension, not_lt_of_ge inside.1, accepted]

/-- The local vote from the two restrictions in a coordinate. -/
def interpolationBit (q d : ℕ) (f : (Fin (n+1) → Bool) → Bool) (X : Fin (n+1) → Bool)
    (i : Fin (n+1)) : Bool :=
  bandExtension q d (restrictBit f i false) (dropBit i X) ||
    (X i && bandExtension q d (restrictBit f i true) (dropBit i X))

private theorem restricted_extensions_order {f : (Fin (n+1) → Bool) → Bool}
    (mono : HammingBandMonotone q (d+1) f) (i : Fin (n+1)) (Y : Fin n → Bool) :
    bandExtension q d (restrictBit f i false) Y ≤ bandExtension q d (restrictBit f i true) Y := by
  by_cases below : hammingWeight Y < q
  · simp [bandExtension, below]
  · by_cases high : hammingWeight Y ≤ q+d
    · have inside : OnHammingBand q d Y := ⟨Nat.le_of_not_gt below, high⟩
      have order := insertBit_mono i (Bool.false_le true) (show Y ≤ Y from le_rfl)
      simpa only [bandExtension, ite_eq_right below, ite_eq_left high, restrictBit] using
        mono (insertBit_inside_band i false inside) (insertBit_inside_band i true inside) order
    · simp [bandExtension, below, high]

theorem interpolationBit_eq {f : (Fin (n+1) → Bool) → Bool}
    (mono : HammingBandMonotone q (d+1) f) (X : Fin (n+1) → Bool) (i : Fin (n+1)) :
    interpolationBit q d f X i =
      if X i then bandExtension (q+1) d f X else bandExtension q d f X := by
  cases marked : X i with
  | false => simpa [interpolationBit, marked] using zero_pin_eq_of_unmarked (q := q) (d := d) X i marked
  | true =>
    have weight : hammingWeight (dropBit i X) + 1 = hammingWeight X := by
      simpa [marked, Bool.toNat] using hammingWeight_dropBit i X
    have floor : (hammingWeight (dropBit i X) < q) ↔ hammingWeight X < q+1 := by omega
    have ceiling : (hammingWeight (dropBit i X) ≤ q+d) ↔ hammingWeight X ≤ q+1+d := by omega
    have join : restrictBit f i true (dropBit i X) = f X := by
      simpa only [marked, restrictBit] using congrArg f (insertBit_dropBit i X)
    have absorbed := Bool.or_eq_right_iff_imp.mpr
      (Bool.le_iff_imp.mp (restricted_extensions_order mono i (dropBit i X)))
    simp only [interpolationBit, marked, Bool.true_and, absorbed, ite_true]
    simp only [bandExtension, floor, ceiling, join]

private theorem hammingWeight_le (X : Fin n → Bool) : hammingWeight X ≤ n :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)

private theorem hammingWeight_complement (X : Fin n → Bool) :
    hammingWeight (fun i => !X i) = n-hammingWeight X := by
  have parts := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => X i = true)
  have comp : (Finset.univ.filter (fun i => ¬ (X i = true))) =
      Finset.univ.filter (fun i => (!X i) = true) := by
    ext i
    cases h : X i <;> simp [h]
  rw [comp] at parts
  simp only [Finset.card_univ, Fintype.card_fin] at parts
  change hammingWeight X + hammingWeight (fun i => !X i) = n at parts
  omega

private theorem hammingWeight_ite (X : Fin n → Bool) (a b : Bool) :
    hammingWeight (fun i => if X i then a else b) =
      (if a then hammingWeight X else 0)+(if b then n-hammingWeight X else 0) := by
  cases a <;> cases b
  · simp [hammingWeight]
  · have eq : (fun i => if X i then false else true) = fun i => !X i := by
      funext i
      cases X i <;> rfl
    rw [eq, hammingWeight_complement]
    simp
  · have eq : (fun i => if X i then true else false) = X := by
      funext i
      cases X i <;> rfl
    rw [eq]
    simp
  · simp only [ite_true, ite_self, Nat.add_sub_of_le (hammingWeight_le X)]
    simp [hammingWeight]

/-- A threshold on the coordinate votes recovers the canonical extension
one layer beyond the width used for every restricted query. -/
theorem bandExtension_step {f : (Fin (n+1) → Bool) → Bool}
    (room : q+d+1 ≤ n+1) (mono : HammingBandMonotone q (d+1) f) (X : Fin (n+1) → Bool) :
    bandExtension q (d+1) f X = decide (n+1-q ≤ hammingWeight (interpolationBit q d f X)) := by
  have votes : interpolationBit q d f X =
      fun i => if X i then bandExtension (q+1) d f X else bandExtension q d f X :=
    funext (interpolationBit_eq mono X)
  rw [votes, hammingWeight_ite]
  have positive : 0 < n+1-q := by omega
  have allVotes : (n+1-q) ≤ n+1 := Nat.sub_le _ _
  have total := Nat.add_sub_of_le (hammingWeight_le X)
  by_cases below : hammingWeight X < q
  · have below' : hammingWeight X < q+1 := by omega
    rw [bandExtension_eq_of_below below, bandExtension_eq_of_below below', bandExtension_eq_of_below below]
    simp [not_le_of_gt positive]
  · by_cases bottom : hammingWeight X = q
    · have narrow : OnHammingBand q d X := ⟨by omega, by omega⟩
      have wide : OnHammingBand q (d+1) X := ⟨by omega, by omega⟩
      have low : hammingWeight X < q+1 := by omega
      rw [bandExtension_eq_of_inside wide, bandExtension_eq_of_below low, bandExtension_eq_of_inside narrow]
      cases f X <;> simp [bottom, not_le_of_gt positive]
    · by_cases middle : hammingWeight X ≤ q+d
      · have narrow : OnHammingBand q d X := ⟨by omega, middle⟩
        have shifted : OnHammingBand (q+1) d X := ⟨by omega, by omega⟩
        have wide : OnHammingBand q (d+1) X := ⟨by omega, by omega⟩
        rw [bandExtension_eq_of_inside wide, bandExtension_eq_of_inside shifted, bandExtension_eq_of_inside narrow]
        cases f X <;> simp [not_le_of_gt positive, total, allVotes]
      · by_cases top : hammingWeight X = q+(d+1)
        · have shifted : OnHammingBand (q+1) d X := ⟨by omega, by omega⟩
          have wide : OnHammingBand q (d+1) X := ⟨by omega, by omega⟩
          have short : n+1-hammingWeight X < n+1-q := by omega
          rw [bandExtension_eq_of_inside wide, bandExtension_eq_of_inside shifted,
            bandExtension_eq_of_above (Nat.lt_of_not_ge middle)]
          cases f X <;> simp [not_le_of_gt short, total, allVotes]
        · have above : q+(d+1) < hammingWeight X := by omega
          have above' : q+1+d < hammingWeight X := by omega
          rw [bandExtension_eq_of_above above, bandExtension_eq_of_above above',
            bandExtension_eq_of_above (Nat.lt_of_not_ge middle)]
          simp [total, allVotes]

end PEqualNP.ResolutionCover.SliceComparator
