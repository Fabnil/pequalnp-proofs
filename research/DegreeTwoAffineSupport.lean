import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.AffineParityCut.DegreeTwo

open scoped BigOperators

variable {I V : Type*}

/-- Two rows are adjacent when a column occurs in both. -/
def Adjacent (uses : V → Finset I) (i j : I) : Prop :=
  ∃ v, i ∈ uses v ∧ j ∈ uses v

/-- The row component includes an isolated row. -/
def RowComponent (uses : V → Finset I) : Setoid I where
  r := Relation.EqvGen (Adjacent uses)
  iseqv := ⟨Relation.EqvGen.refl, fun h => h.symm _ _, fun h g => h.trans _ _ _ g⟩

abbrev componentOf (uses : V → Finset I) (i : I) : Quotient (RowComponent uses) :=
  Quotient.mk _ i

/-- The indicator multiplier of the component containing the given row. -/
noncomputable def componentMultiplier (uses : V → Finset I) (root : I) (i : I) : ZMod 2 := by
  classical
  exact if componentOf uses i = componentOf uses root then 1 else 0

variable [DecidableEq I]

def partialCoefficient (uses : V → Finset I) (rows : Finset I) (y : I → ZMod 2) (v : V) :
    ZMod 2 :=
  ∑ i ∈ uses v ∩ rows, y i

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have small := ZMod.val_lt a
  have cases : a.val = 0 ∨ a.val = 1 := by omega
  rcases cases with zero | one
  · exact Or.inl (ZMod.val_injective 2 (by simpa using zero))
  · exact Or.inr (ZMod.val_injective 2 (by simpa [ZMod.val_one_eq_one_mod] using one))

private theorem eq_of_add_eq_zero {a b : ZMod 2} (zero : a + b = 0) : a = b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp_all

/-- Each cancelling multiplier is constant along every adjacency edge. -/
theorem multiplier_constant (uses : V → Finset I) (y : I → ZMod 2)
    (degree : ∀ v, (uses v).card ≤ 2) (cancel : ∀ v, ∑ i ∈ uses v, y i = 0)
    {i j : I} (same : componentOf uses i = componentOf uses j) : y i = y j := by
  have related : (RowComponent uses).r i j := Quotient.exact same
  clear same
  induction related with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh
  | rel a b adjacent =>
    rcases adjacent with ⟨v, left, right⟩
    by_cases same : a = b
    · simp [same]
    have inside : ({a,b} : Finset I) ⊆ uses v := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | last
      · exact left
      · simpa using (Finset.mem_singleton.mp last ▸ right : i ∈ uses v)
    have pair : ({a,b} : Finset I) = uses v :=
      Finset.eq_of_subset_of_card_le inside (by rw [Finset.card_pair_eq_two_iff.mpr same]; exact degree v)
    have s := cancel v
    rw [← pair, Finset.sum_insert (by simpa using same), Finset.sum_singleton] at s
    exact eq_of_add_eq_zero s

/-- Restricting to a selected component can only remove partial coefficients. -/
theorem partial_zero_of_partial_zero (uses : V → Finset I) (y : I → ZMod 2)
    (degree : ∀ v, (uses v).card ≤ 2) (cancel : ∀ v, ∑ i ∈ uses v, y i = 0)
    {root : I} (selected : y root = 1) (rows : Finset I) (v : V)
    (zero : partialCoefficient uses rows y v = 0) :
    partialCoefficient uses rows (componentMultiplier uses root) v = 0 := by
  classical
  by_cases hits : ∃ j ∈ uses v, componentOf uses j = componentOf uses root
  · obtain ⟨j, h, hit⟩ := hits
    have each : ∀ i ∈ uses v ∩ rows, componentOf uses i = componentOf uses root := by
      intro i hi
      have adj : Adjacent uses i j := ⟨v, (Finset.mem_inter.mp hi).1, h⟩
      have same : componentOf uses i = componentOf uses j := Quotient.sound (.rel i j adj)
      exact same.trans hit
    calc
      partialCoefficient uses rows (componentMultiplier uses root) v =
          partialCoefficient uses rows y v := by
        unfold partialCoefficient
        apply Finset.sum_congr rfl
        intro i hi
        have same := each i hi
        simp [componentMultiplier, same, multiplier_constant uses y degree cancel same, selected]
      _ = 0 := zero
  · unfold partialCoefficient
    apply Finset.sum_eq_zero
    intro i hi
    have absent : componentOf uses i ≠ componentOf uses root :=
      fun same => hits ⟨i, (Finset.mem_inter.mp hi).1, same⟩
    simp [componentMultiplier, absent]

/-- A globally cancelling row combination with odd RHS can be replaced by a
single connected component. Every prescribed zero partial coefficient survives. -/
theorem single_component_certificate [Fintype I] (uses : V → Finset I)
    (b y : I → ZMod 2) (degree : ∀ v, (uses v).card ≤ 2)
    (cancel : ∀ v, ∑ i ∈ uses v, y i = 0) (odd : ∑ i, y i * b i = 1) :
    ∃ root, y root = 1 ∧
      (∀ v, ∑ i ∈ uses v, componentMultiplier uses root i = 0) ∧
      (∑ i, componentMultiplier uses root i * b i) = 1 ∧
      ∀ (rows : Finset I) v, partialCoefficient uses rows y v = 0 →
        partialCoefficient uses rows (componentMultiplier uses root) v = 0 := by
  classical
  let classes := Finset.univ.image (componentOf uses)
  let weight (c : Quotient (RowComponent uses)) : ZMod 2 :=
    ∑ i ∈ Finset.univ.filter (fun i => componentOf uses i = c), y i * b i
  have groups : ∑ c ∈ classes, weight c = 1 := by
    have maps : ∀ i ∈ (Finset.univ : Finset I), componentOf uses i ∈ classes := by
      intro i _
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    unfold weight
    rw [Finset.sum_fiberwise_of_maps_to maps]
    exact odd
  obtain ⟨c, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (groups.trans_ne one_ne_zero)
  have nonzero : (∑ i ∈ Finset.univ.filter (fun i => componentOf uses i = c), y i * b i) ≠ 0 := hn
  obtain ⟨root, hr, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  have hit : componentOf uses root = c := (Finset.mem_filter.mp hr).2
  have selected : y root = 1 := by
    have yn : y root ≠ 0 := fun h => hv (by rw [h, zero_mul])
    exact (bit_cases (y root)).resolve_left yn
  refine ⟨root, selected, ?_, ?_, partial_zero_of_partial_zero uses y degree cancel selected⟩
  · intro v
    simpa [partialCoefficient] using partial_zero_of_partial_zero uses y degree cancel selected
      Finset.univ v (by simpa [partialCoefficient] using cancel v)
  · have one : weight c = 1 := (bit_cases (weight c)).resolve_left hn
    rw [← one]
    unfold weight
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : componentOf uses i = componentOf uses root
    · have yi := multiplier_constant uses y degree cancel same
      simp [componentMultiplier, same, hit, yi, selected]
    · have absent : componentOf uses i ≠ c := fun h => same (h.trans hit.symm)
      simp [componentMultiplier, same, absent]

omit [DecidableEq I] in
/-- A selected component cancels exactly when none of its rows has a
column with a single occurrence. -/
theorem component_cancels_iff_no_terminal (uses : V → Finset I) (root : I)
    (degree : ∀ v, (uses v).card ≤ 2) :
    (∀ v, ∑ i ∈ uses v, componentMultiplier uses root i = 0) ↔
      ∀ v i, uses v = {i} → componentOf uses i ≠ componentOf uses root := by
  classical
  constructor
  · intro cancels v i single same
    have h := cancels v
    rw [single, Finset.sum_singleton] at h
    exact one_ne_zero (by simpa only [componentMultiplier, ite_eq_left same] using h)
  · intro closed v
    by_cases hits : ∃ i ∈ uses v, componentOf uses i = componentOf uses root
    · obtain ⟨i, hi, same⟩ := hits
      have each : ∀ j ∈ uses v, componentOf uses j = componentOf uses root := by
        intro j hj
        have adj : Adjacent uses j i := ⟨v, hj, hi⟩
        exact (Quotient.sound (Relation.EqvGen.rel j i adj)).trans same
      have no_single : (uses v).card ≠ 1 := by
        intro count
        obtain ⟨j, eq⟩ := Finset.card_eq_one.mp count
        exact closed v j eq (each j (by simp [eq]))
      have positive : 0 < (uses v).card := Finset.card_pos.mpr ⟨i, hi⟩
      have pair : (uses v).card = 2 := by have := degree v; omega
      calc
        (∑ j ∈ uses v, componentMultiplier uses root j) = ∑ _j ∈ uses v, (1 : ZMod 2) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [componentMultiplier, each j hj]
        _ = 0 := by
          rw [Finset.sum_const, pair, nsmul_eq_mul, mul_one]
          exact ZMod.natCast_self 2
    · apply Finset.sum_eq_zero
      intro j hj
      have absent : componentOf uses j ≠ componentOf uses root :=
        fun same => hits ⟨j, hj, same⟩
      simp [componentMultiplier, absent]

def rowSupport [Fintype I] (A : I → V → ZMod 2) (v : V) : Finset I :=
  Finset.univ.filter (fun i => A i v = 1)

theorem partialCoefficient_rowSupport [Fintype I] (A : I → V → ZMod 2)
    (rows : Finset I) (y : I → ZMod 2) (v : V) :
    partialCoefficient (rowSupport A) rows y v = ∑ i ∈ rows, y i * A i v := by
  have eq : rowSupport A v ∩ rows = rows.filter (fun i => A i v = 1) := by
    ext i
    simp [rowSupport, and_comm]
  rw [partialCoefficient, eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases bit_cases (A i v) with zero | one
  · simp [zero]
  · simp [one]

omit [DecidableEq I] in
/-- Matrix form of component localization, with all row subsets kept
simultaneously. -/
theorem matrix_single_component_certificate [Fintype I] (A : I → V → ZMod 2)
    (b y : I → ZMod 2) (degree : ∀ v, (rowSupport A v).card ≤ 2)
    (cancel : ∀ v, ∑ i, y i * A i v = 0) (odd : ∑ i, y i * b i = 1) :
    ∃ root, y root = 1 ∧
      (∀ v, ∑ i, componentMultiplier (rowSupport A) root i * A i v = 0) ∧
      (∑ i, componentMultiplier (rowSupport A) root i * b i) = 1 ∧
      ∀ (rows : Finset I) v, (∑ i ∈ rows, y i * A i v) = 0 →
        (∑ i ∈ rows, componentMultiplier (rowSupport A) root i * A i v) = 0 := by
  classical
  have relation (u : I → ZMod 2) (v : V) :
      (∑ i ∈ rowSupport A v, u i) = ∑ i, u i * A i v := by
    simpa only [partialCoefficient, Finset.inter_univ] using
      partialCoefficient_rowSupport A Finset.univ u v
  obtain ⟨root, yes, zero, rhs, supports⟩ :=
    single_component_certificate (rowSupport A) b y degree
      (fun v => (relation y v).trans (cancel v)) odd
  refine ⟨root, yes, fun v => (relation _ v).symm.trans (zero v), rhs, ?_⟩
  intro rows v no
  rw [← partialCoefficient_rowSupport]
  exact supports rows v ((partialCoefficient_rowSupport A rows y v).trans no)

end PEqualNP.ResolutionCover.SliceComparator.AffineParityCut.DegreeTwo
