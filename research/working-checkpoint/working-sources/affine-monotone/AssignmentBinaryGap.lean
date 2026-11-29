import AffineMonotoneCompression

namespace PEqualNP.ResolutionCover.Assignment

open PEqualNP.MonotoneMatching (Edge)
open scoped BigOperators

abbrev Input (n r : ℕ) := Fin r × (Fin n × Fin n)

def edgeWire {n : ℕ} (i j : Fin n) : Bool ⊕ Edge n :=
  if forward : i < j then .inr ⟨(i, j), forward⟩
  else if backward : j < i then .inr ⟨(j, i), backward⟩
  else .inl false

theorem edgeWire_comm {n : ℕ} (i j : Fin n) : edgeWire i j = edgeWire j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [edgeWire, h, not_lt_of_ge h.le]
  · rfl
  · simp [edgeWire, h, not_lt_of_ge h.le]

@[simp] theorem edgeWire_self {n : ℕ} (i : Fin n) : edgeWire i i = .inl false := by
  simp [edgeWire]

def edgeValue {n : ℕ} (x : Edge n → Bool) (i j : Fin n) : Bool :=
  (edgeWire i j).elim id x

def inputWires (n r : ℕ) : Input n r → Bool ⊕ Edge n := fun t => edgeWire t.2.1 t.2.2

/-- A perfect matching, encoded by the fixed-point-free involution swapping its endpoints. -/
def UndirectedPerfect {n : ℕ} (x : Edge n → Bool) : Prop :=
  ∃ p : Equiv.Perm (Fin n), Function.Involutive p ∧ (∀ i, p i ≠ i) ∧
    ∀ i, edgeValue x i (p i) = true

/-- Some set of rows has its enabled columns in a strictly smaller set. -/
def HallDeficient {n : ℕ} (x : Edge n → Bool) : Prop :=
  ∃ A B : Finset (Fin n), B.card < A.card ∧
    ∀ i ∈ A, ∀ j, edgeValue x i j = true → j ∈ B

noncomputable def score {n r : ℕ} (w : Input n r → ℝ) (P : Fin r → Equiv.Perm (Fin n)) : ℝ :=
  ∑ block, ∑ i, w (block, (i, P block i))

def Approximates (n r : ℕ) (F : (Input n r → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ w, (∀ t, w t = 0 ∨ w t = 1) →
    (∀ P, score w P ≤ F w + ε) ∧ ∃ P, F w ≤ score w P + ε

private theorem weight_eq {n r : ℕ} (x : Edge n → Bool) (block : Fin r) (i j : Fin n) :
    MonotoneReal.inputWeights (inputWires n r) x (block, (i, j)) =
      MonotoneReal.bitValue (edgeValue x i j) := by
  cases image : edgeWire i j <;>
    simp [MonotoneReal.inputWeights, MonotoneReal.projectInput, MonotoneReal.binary,
      inputWires, edgeValue, image]

private theorem binary_weights {n r : ℕ} (x : Edge n → Bool) (t : Input n r) :
    MonotoneReal.inputWeights (inputWires n r) x t = 0 ∨
      MonotoneReal.inputWeights (inputWires n r) x t = 1 := by
  rcases t with ⟨block, i, j⟩
  rw [weight_eq]
  cases edgeValue x i j <;> simp [MonotoneReal.bitValue]

private theorem perm_omits_of_hall {n : ℕ} {x : Edge n → Bool}
    (deficient : HallDeficient x) (p : Equiv.Perm (Fin n)) : ∃ i, edgeValue x i (p i) = false := by
  obtain ⟨A, B, small, neighbors⟩ := deficient
  by_contra missing
  have on (i : Fin n) : edgeValue x i (p i) = true := by
    cases value : edgeValue x i (p i)
    · exact False.elim (missing ⟨i, value⟩)
    · rfl
  have image : A.map p.toEmbedding ⊆ B := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact neighbors i hi (p i) (on i)
  have atMost : A.card ≤ B.card := by simpa only [Finset.card_map] using Finset.card_le_card image
  omega

private theorem deficient_block {n r : ℕ} {x : Edge n → Bool}
    (deficient : HallDeficient x) (block : Fin r) (p : Equiv.Perm (Fin n)) :
    (∑ i, MonotoneReal.inputWeights (inputWires n r) x (block, (i, p i))) ≤ (n : ℝ) - 1 := by
  obtain ⟨i, off⟩ := perm_omits_of_hall deficient p
  let cost (j : Fin n) : ℝ := MonotoneReal.inputWeights (inputWires n r) x (block, (j, p j))
  have cost_zero : cost i = 0 := by simp [cost, weight_eq, off, MonotoneReal.bitValue]
  have nonnegative (j : Fin n) (_ : j ∈ Finset.univ) : 0 ≤ 1 - cost j := by
    rcases binary_weights x (block, (j, p j)) with zero | one
    · simp [cost, zero]
    · simp [cost, one]
  have deficit : (1 : ℝ) ≤ ∑ j, (1 - cost j) := by
    simpa only [cost_zero, sub_zero] using Finset.single_le_sum nonnegative (Finset.mem_univ i)
  have form : (∑ j, (1 - cost j)) = (n : ℝ) - ∑ j, cost j := by
    simp [Finset.sum_sub_distrib]
  change (∑ j, cost j) ≤ (n : ℝ) - 1
  linarith

/-- A perfect matching scores `r*n`; every assignment on a Hall-deficient
input loses at least one unit per copy. -/
theorem assignment_threshold (n r : ℕ) (F : (Input n r → ℝ) → ℝ) (ε : ℝ)
    (gap : 2 * ε < (r : ℝ)) (approx : Approximates n r F ε) :
    (∀ x, UndirectedPerfect x →
      (r : ℝ) * (n : ℝ) - (r : ℝ) / 2 ≤ F (MonotoneReal.inputWeights (inputWires n r) x)) ∧
    (∀ x, HallDeficient x →
      F (MonotoneReal.inputWeights (inputWires n r) x) < (r : ℝ) * (n : ℝ) - (r : ℝ) / 2) := by
  constructor
  · intro x perfect
    obtain ⟨p, _, _, edges⟩ := perfect
    have exact_score : score (MonotoneReal.inputWeights (inputWires n r) x) (fun _ => p) =
        (r : ℝ) * (n : ℝ) := by
      simp [score, weight_eq, edges, MonotoneReal.bitValue, nsmul_eq_mul]
    have lower := (approx _ (binary_weights x)).1 (fun _ => p)
    rw [exact_score] at lower
    linarith
  · intro x deficient
    obtain ⟨P, upper⟩ := (approx _ (binary_weights x)).2
    have cap : score (MonotoneReal.inputWeights (inputWires n r) x) P ≤
        (r : ℝ) * (n : ℝ) - (r : ℝ) := by
      calc
        _ ≤ ∑ _ : Fin r, ((n : ℝ) - 1) := Finset.sum_le_sum fun block _ =>
          deficient_block deficient block (P block)
        _ = _ := by simp [nsmul_eq_mul]
    linarith

end PEqualNP.ResolutionCover.Assignment
