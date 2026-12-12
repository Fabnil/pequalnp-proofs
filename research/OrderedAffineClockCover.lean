import Mathlib

namespace PEqualNP.Research.OrderedAffineClockCover

variable {Row Mark Term : Type*}
variable [Fintype Row] [DecidableEq Row] [DecidableEq Mark]

def affineScore (bias : ℤ) (weight : Row → Mark → ℤ) (table : Row → Finset Mark) : ℤ :=
  bias + ∑ i, ∑ k ∈ table i, weight i k

def singletonRows (word : Row → Mark) : Row → Finset Mark := fun i => {word i}

def crossedRows (x y : Row → Mark) (empty double : Row) : Row → Finset Mark :=
  fun i => if i = empty then ∅ else if i = double then {x i, y i} else {x i}

theorem affine_crossing_preserves_sum
    (bias : ℤ) (weight : Row → Mark → ℤ) (x y : Row → Mark)
    {i j : Row} (different : i ≠ j) (left : x i ≠ y i) (right : x j ≠ y j) :
    affineScore bias weight (crossedRows x y i j) +
        affineScore bias weight (crossedRows y x j i) =
      affineScore bias weight (singletonRows x) + affineScore bias weight (singletonRows y) := by
  have localSum (k : Row) :
      (∑ p ∈ crossedRows x y i j k, weight k p) +
          (∑ p ∈ crossedRows y x j i k, weight k p) =
        (∑ p ∈ singletonRows x k, weight k p) + (∑ p ∈ singletonRows y k, weight k p) := by
    by_cases first : k = i
    · subst k
      simp [crossedRows, singletonRows, different, Ne.symm left, add_comm]
    · by_cases second : k = j
      · subst k
        simp [crossedRows, singletonRows, first, right]
      · simp [crossedRows, singletonRows, first, second]
  have total := Finset.sum_congr (rfl : (Finset.univ : Finset Row) = Finset.univ)
    fun k _ => localSum k
  simp only [Finset.sum_add_distrib] at total
  unfold affineScore
  omega

theorem clearance_of_reserved_slack (minimum value : Row → ℤ) (bias : ℤ)
    {empty reserve : Row} (distinct : empty ≠ reserve)
    (baseline : 0 ≤ bias + ∑ i, minimum i)
    (rowBound : ∀ i, i ≠ empty → minimum i ≤ value i)
    (emptied : value empty = 0)
    (slack : minimum reserve + minimum empty ≤ value reserve) :
    0 ≤ bias + ∑ i, value i := by
  have pointwise (i : Row) : minimum i ≤ value i + (if i = empty then minimum empty else 0) -
      (if i = reserve then minimum empty else 0) := by
    by_cases first : i = empty
    · subst i
      simp [distinct, emptied]
    · by_cases second : i = reserve
      · subst i
        simp [first]
        omega
      · simpa [first, second] using rowBound i first
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pointwise i)
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib] at total
  omega

def HasExactlyOneEmpty (table : Row → Finset Mark) : Prop :=
  ∃ i, table i = ∅ ∧ ∀ j, j ≠ i → (table j).Nonempty

theorem affine_certificate_diameter
    (commonBias termBias : ℤ) (commonWeight termWeight : Row → Mark → ℤ)
    (clearance : ∀ table, HasExactlyOneEmpty table → 0 ≤ affineScore commonBias commonWeight table)
    (sound : ∀ table, 0 ≤ affineScore commonBias commonWeight table →
      0 < affineScore termBias termWeight table → ∀ i, (table i).Nonempty)
    (x y : Row → Mark)
    (leftAccepted : 0 < affineScore termBias termWeight (singletonRows x))
    (rightAccepted : 0 < affineScore termBias termWeight (singletonRows y))
    {i j : Row} (distinct : i ≠ j) (first : x i ≠ y i) : x j = y j := by
  by_contra second
  let z := crossedRows x y i j
  let w := crossedRows y x j i
  have zEmpty : HasExactlyOneEmpty z := by
    refine ⟨i, by simp [z, crossedRows], ?_⟩
    intro k other
    by_cases doubled : k = j <;> simp [z, crossedRows, other, doubled, Ne.symm distinct]
  have wEmpty : HasExactlyOneEmpty w := by
    refine ⟨j, by simp [w, crossedRows], ?_⟩
    intro k other
    by_cases doubled : k = i <;> simp [w, crossedRows, other, doubled, distinct]
  have total : affineScore termBias termWeight z + affineScore termBias termWeight w =
      affineScore termBias termWeight (singletonRows x) +
        affineScore termBias termWeight (singletonRows y) :=
    affine_crossing_preserves_sum termBias termWeight x y distinct first second
  by_cases zAccepted : 0 < affineScore termBias termWeight z
  · simpa [z, crossedRows] using sound z (clearance z zEmpty) zAccepted i
  · have wAccepted : 0 < affineScore termBias termWeight w := by omega
    simpa [w, crossedRows] using sound w (clearance w wEmpty) wAccepted j

variable [Fintype Mark]

theorem diameter_one_card [Nonempty Mark] (family : Finset (Row → Mark))
    (diameter : ∀ x ∈ family, ∀ y ∈ family, ∀ i j, i ≠ j → x i ≠ y i → x j = y j) :
    family.card ≤ Fintype.card Mark := by
  classical
  by_cases allSame : ∀ x ∈ family, ∀ y ∈ family, x = y
  · exact (Finset.card_le_one.mpr allSame).trans Fintype.card_pos
  · push Not at allSame
    obtain ⟨x, hx, y, hy, distinct⟩ := allSame
    have disagree : ∃ i, x i ≠ y i := by
      by_contra! equal
      exact distinct (funext equal)
    obtain ⟨i, difference⟩ := disagree
    have outside (z : Row → Mark) (hz : z ∈ family) (j : Row) (other : j ≠ i) : z j = x j := by
      by_contra uneven
      have matchI := diameter z hz x hx j i other uneven
      have difY : z i ≠ y i := by simpa only [matchI] using difference
      have xyJ := diameter x hx y hy i j (Ne.symm other) difference
      have zyJ := diameter z hz y hy i j (Ne.symm other) difY
      exact uneven (zyJ.trans xyJ.symm)
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun z => z i)
    · exact fun _ _ => Finset.mem_univ _
    · intro z hz v hv same
      funext j
      by_cases atI : j = i
      · simpa only [atI] using same
      · exact (outside z hz j atI).trans (outside v hv j atI).symm

theorem finite_cover_card [Nonempty Mark] [Fintype Term] (family : Term → Finset (Row → Mark))
    (covers : ∀ x, ∃ index, x ∈ family index)
    (diameter : ∀ index, ∀ x ∈ family index, ∀ y ∈ family index,
      ∀ i j, i ≠ j → x i ≠ y i → x j = y j) :
    Fintype.card (Row → Mark) ≤ Fintype.card Term * Fintype.card Mark := by
  classical
  have unionEq : Finset.univ.biUnion family = (Finset.univ : Finset (Row → Mark)) := by
    ext x
    obtain ⟨index, member⟩ := covers x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨index, member⟩
  calc
    _ = (Finset.univ.biUnion family).card := by rw [unionEq, Finset.card_univ]
    _ ≤ ∑ index, (family index).card := Finset.card_biUnion_le
    _ ≤ ∑ _index : Term, Fintype.card Mark :=
      Finset.sum_le_sum fun index _ => diameter_one_card (family index) (diameter index)
    _ = _ := by simp

/-- Once clearance holds on every one-empty-row crossing, a sound affine
cover of the minimal witnesses needs at least `card Mark ^ (card Row - 1)` terms. -/
theorem affine_cover_card [Nonempty Mark] [Fintype Term]
    (commonBias : ℤ) (commonWeight : Row → Mark → ℤ)
    (termBias : Term → ℤ) (termWeight : Term → Row → Mark → ℤ)
    (clearance : ∀ table, HasExactlyOneEmpty table → 0 ≤ affineScore commonBias commonWeight table)
    (sound : ∀ index table, 0 ≤ affineScore commonBias commonWeight table →
      0 < affineScore (termBias index) (termWeight index) table → ∀ i, (table i).Nonempty)
    (covers : ∀ x, ∃ index, 0 < affineScore (termBias index) (termWeight index) (singletonRows x)) :
    Fintype.card (Row → Mark) ≤ Fintype.card Term * Fintype.card Mark := by
  classical
  let family (index : Term) := Finset.univ.filter fun x =>
    0 < affineScore (termBias index) (termWeight index) (singletonRows x)
  apply finite_cover_card family
  · intro x
    obtain ⟨index, accepted⟩ := covers x
    exact ⟨index, by simp [family, accepted]⟩
  · intro index x hx y hy i j distinct first
    exact affine_certificate_diameter commonBias (termBias index) commonWeight (termWeight index)
      clearance (sound index) x y (by simpa [family] using hx) (by simpa [family] using hy)
      distinct first

end PEqualNP.Research.OrderedAffineClockCover

#print axioms PEqualNP.Research.OrderedAffineClockCover.affine_crossing_preserves_sum
#print axioms PEqualNP.Research.OrderedAffineClockCover.clearance_of_reserved_slack
#print axioms PEqualNP.Research.OrderedAffineClockCover.affine_certificate_diameter
#print axioms PEqualNP.Research.OrderedAffineClockCover.finite_cover_card
#print axioms PEqualNP.Research.OrderedAffineClockCover.affine_cover_card
