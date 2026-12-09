import Mathlib

namespace PEqualNP.Research.CubicMomentTrade

abbrev Vertex := Fin 4 → Bool

def parity (v : Vertex) : Bool :=
  xor (xor (v 0) (v 1)) (xor (v 2) (v 3))

def flip (i : Fin 4) (v : Vertex) : Vertex :=
  Function.update v i (!(v i))

theorem flip_involutive (i : Fin 4) : Function.Involutive (flip i) := by
  intro v
  funext j
  by_cases h : j = i
  · subst j
    simp [flip]
  · simp [flip, Function.update_of_ne h]

theorem parity_flip (i : Fin 4) (v : Vertex) : parity (flip i v) = !(parity v) := by
  fin_cases i <;>
    simp [parity, flip, Function.update]

def readBit (base : Bool) (kind : Option (Fin 4)) (v : Vertex) : Bool :=
  match kind with
  | none => base
  | some i => xor base (v i)

def bitValue (b : Bool) : ℝ := if b then 1 else 0

noncomputable def paritySign (v : Vertex) : ℝ := if parity v then -1 else 1

theorem paritySign_flip (i : Fin 4) (v : Vertex) :
    paritySign (flip i v) = -paritySign v := by
  cases h : parity v <;> simp [paritySign, parity_flip, h]

theorem readBit_flip_of_unused (base : Bool) (kind : Option (Fin 4)) (i : Fin 4)
    (h : kind ≠ some i) (v : Vertex) :
    readBit base kind (flip i v) = readBit base kind v := by
  cases kind with
  | none => rfl
  | some j =>
    have hj : j ≠ i := fun hji => h (congrArg some hji)
    simp [readBit, flip, Function.update_of_ne hj]

private theorem exists_unused_type {ι : Type*} (coords : Finset ι) (hcard : coords.card ≤ 3)
    (kind : ι → Option (Fin 4)) :
    ∃ i : Fin 4, ∀ j ∈ coords, kind j ≠ some i := by
  classical
  by_contra! h
  have hsubset :
      Finset.image some (Finset.univ : Finset (Fin 4)) ⊆ Finset.image kind coords := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, hji⟩ := h i
    exact Finset.mem_image.mpr ⟨j, hj, hji⟩
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ (Option.some_injective _)] at hle
  have hd : (coords.image kind).card ≤ coords.card := Finset.card_image_le
  simp at hle
  omega

/-- A monomial in at most three observed bits has equal sums on the two
parities of the four-dimensional cube. -/
theorem alternating_monomial_sum {ι : Type*} (coords : Finset ι)
    (hcard : coords.card ≤ 3) (base : ι → Bool) (kind : ι → Option (Fin 4)) :
    (∑ v : Vertex, paritySign v * ∏ j ∈ coords, bitValue (readBit (base j) (kind j) v)) = 0 := by
  classical
  obtain ⟨i, hi⟩ := exists_unused_type coords hcard kind
  let score : Vertex → ℝ := fun v =>
    paritySign v * ∏ j ∈ coords, bitValue (readBit (base j) (kind j) v)
  have hflip (v : Vertex) : score (flip i v) = -score v := by
    have hprod :
        (∏ j ∈ coords, bitValue (readBit (base j) (kind j) (flip i v))) =
        ∏ j ∈ coords, bitValue (readBit (base j) (kind j) v) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      rw [readBit_flip_of_unused _ _ _ (hi j hj)]
    simp [score, paritySign_flip, hprod]
  let reorder : Vertex ≃ Vertex :=
    ⟨flip i, flip i, flip_involutive i, flip_involutive i⟩
  have hsum := reorder.sum_comp score
  change (∑ v : Vertex, score (flip i v)) = ∑ v : Vertex, score v at hsum
  simp only [hflip, Finset.sum_neg_distrib] at hsum
  change (∑ v : Vertex, score v) = 0
  linarith

/-- Summing any cubic score over the even vertices gives the same result as
summing over the odd vertices. The terms are its distinct multilinear supports. -/
theorem even_odd_cubic_score {ι : Type*} (terms : Finset (Finset ι))
    (hdegree : ∀ a ∈ terms, a.card ≤ 3) (coeff : Finset ι → ℝ)
    (base : ι → Bool) (kind : ι → Option (Fin 4)) :
    let score (v : Vertex) :=
      ∑ a ∈ terms, coeff a * ∏ j ∈ a, bitValue (readBit (base j) (kind j) v)
    (∑ v : Vertex, if parity v then 0 else score v) =
      ∑ v : Vertex, if parity v then score v else 0 := by
  classical
  dsimp only
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  have hsplit (v : Vertex) :
      (if parity v then 0 else ∑ a ∈ terms,
        coeff a * ∏ j ∈ a, bitValue (readBit (base j) (kind j) v)) -
      (if parity v then ∑ a ∈ terms,
        coeff a * ∏ j ∈ a, bitValue (readBit (base j) (kind j) v) else 0) =
      ∑ a ∈ terms, coeff a *
        (paritySign v * ∏ j ∈ a, bitValue (readBit (base j) (kind j) v)) := by
    simp only [← mul_left_comm (paritySign v), ← Finset.mul_sum]
    cases h : parity v <;> simp [paritySign, h]
  simp only [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro a ha
  rw [← Finset.mul_sum, alternating_monomial_sum a (hdegree a ha), mul_zero]

def evenRepresentative (u w : Bool) : Vertex := ![u, w, xor u w, false]

def antipode (v : Vertex) : Vertex := fun i => !(v i)

private theorem parity_solve (a b c d : Bool)
    (h : xor (xor a b) (xor c d) = false) :
    c = xor (xor a b) d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [xor]

/-- The eight even vertices are the four representatives and their antipodes. -/
theorem even_vertex_pairing (v : Vertex) (h : parity v = false) :
    v = if v 3 then antipode (evenRepresentative (!(v 0)) (!(v 1)))
      else evenRepresentative (v 0) (v 1) := by
  have hthird := parity_solve (v 0) (v 1) (v 2) (v 3) h
  funext i
  fin_cases i <;> cases h0 : v 0 <;> cases h1 : v 1 <;> cases h3 : v 3 <;>
    simp_all [evenRepresentative, antipode, xor]

theorem evenRepresentative_even (u w : Bool) :
    parity (evenRepresentative u w) = false := by
  cases u <;> cases w <;> rfl

theorem antipode_evenRepresentative_even (u w : Bool) :
    parity (antipode (evenRepresentative u w)) = false := by
  cases u <;> cases w <;> rfl

theorem readBit_inactive_pair (base : Bool) (v : Vertex) :
    readBit base none (antipode v) = readBit base none v := by
  rfl

theorem readBit_active_pair (base : Bool) (i : Fin 4) (v : Vertex) :
    readBit base (some i) (antipode v) = !(readBit base (some i) v) := by
  cases base <;> cases hi : v i <;> simp [readBit, antipode, xor, hi]

/-- On the four chosen even vertices a uniform nonzero type gives the four
possible ordered pairs of direction bits. -/
def representativeDirections : Fin 4 ≃ Bool × Bool where
  toFun i := (i == 0 || i == 2, i == 1 || i == 2)
  invFun p := if p.1 then (if p.2 then 2 else 0) else (if p.2 then 1 else 3)
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl

theorem readBit_representative (base u w : Bool) (i : Fin 4) :
    readBit base (some i) (evenRepresentative u w) =
      xor base (xor ((representativeDirections i).1 && u)
        ((representativeDirections i).2 && w)) := by
  fin_cases i <;> cases base <;> cases u <;> cases w <;> rfl

end PEqualNP.Research.CubicMomentTrade

#print axioms PEqualNP.Research.CubicMomentTrade.alternating_monomial_sum
#print axioms PEqualNP.Research.CubicMomentTrade.even_odd_cubic_score
#print axioms PEqualNP.Research.CubicMomentTrade.even_vertex_pairing
#print axioms PEqualNP.Research.CubicMomentTrade.readBit_inactive_pair
#print axioms PEqualNP.Research.CubicMomentTrade.readBit_active_pair
#print axioms PEqualNP.Research.CubicMomentTrade.readBit_representative
