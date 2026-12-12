import Mathlib

namespace PEqualNP.Research.CubicFoldCapacity

/-- Three separate sets of `k` increasing pivots cannot fit in a prefix with
only `2k` available higher outputs. -/
theorem three_runs_exceed_capacity {k : ℕ} (hk : 0 < k)
    (run : Fin 3 → Fin k → Fin (2 * k))
    (within : ∀ i, Function.Injective (run i))
    (between : ∀ i j, i ≠ j → ∀ u v, run i u ≠ run j v) : False := by
  let output : Fin 3 × Fin k → Fin (2 * k) := fun x => run x.1 x.2
  have inj : Function.Injective output := by
    intro ⟨i, u⟩ ⟨j, v⟩ heq
    by_cases h : i = j
    · subst j
      exact congrArg (fun w => (i, w)) (within i heq)
    · exact (between i j h u v heq).elim
  have capacity := Fintype.card_le_of_injective output inj
  simp only [Fintype.card_prod, Fintype.card_fin] at capacity
  omega

abbrev Cube (n : ℕ) := Fin n → Bool

def addThree {n : ℕ} (x y z : Cube n) : Cube n := fun i => (x i ^^ y i) ^^ z i

def IsAffine {n : ℕ} (f : Cube n → Bool) : Prop :=
  ∀ x y z, f (addThree x y z) = ((f x ^^ f y) ^^ f z)

/-- Two nonzero affine flags with disjoint supports are complementary. -/
theorem disjoint_affine_flags {n : ℕ} (f g : Cube n → Bool)
    (fAffine : IsAffine f) (gAffine : IsAffine g)
    (fNonzero : ∃ x, f x = true) (gNonzero : ∃ y, g y = true)
    (separate : ∀ z, f z = true → g z = false) : ∀ z, g z = !(f z) := by
  obtain ⟨x, hx⟩ := fNonzero
  obtain ⟨y, hy⟩ := gNonzero
  have hgx := separate x hx
  have hfy : f y = false := by
    cases h : f y
    · rfl
    · have contra := separate y h
      simp [hy] at contra
  intro z
  cases hfz : f z
  · cases hgz : g z
    · have h1 : f (addThree x y z) = true := by simp [fAffine x y z, hx, hfy, hfz]
      have h2 : g (addThree x y z) = true := by simp [gAffine x y z, hgx, hy, hgz]
      have h3 := separate _ h1
      simp [h2] at h3
    · rfl
  · exact separate z hfz

theorem no_three_spaced_levels {n : ℕ} (flag : ℕ → Cube n → Bool)
    (affine : ∀ i, IsAffine (flag i))
    (separate : ∀ i j, i + 1 < j → ∀ t, flag i t = true → flag j t = false)
    {i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hi : ∃ x, flag i x = true) (hj : ∃ x, flag j x = true)
    (hk : ∃ x, flag k x = true) : False := by
  have ij := disjoint_affine_flags _ _ (affine i) (affine j) hi hj (separate i j hij)
  have jk := disjoint_affine_flags _ _ (affine j) (affine k) hj hk (separate j k hjk)
  obtain ⟨t, ht⟩ := hi
  have hk' : flag k t = true := by simp [jk t, ij t, ht]
  have hk'' := separate i k (by omega) t ht
  simp [hk'] at hk''

theorem four_levels_form_complementary_pairs {n : ℕ} (flag : ℕ → Cube n → Bool)
    (affine : ∀ i, IsAffine (flag i))
    (separate : ∀ i j, i + 1 < j → ∀ t, flag i t = true → flag j t = false)
    {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : ∃ x, flag a x = true) (hb : ∃ x, flag b x = true)
    (hc : ∃ x, flag c x = true) (hd : ∃ x, flag d x = true) :
    b = a + 1 ∧ d = c + 1 ∧
      ∀ t, flag b t = flag a t ∧ flag c t = !(flag a t) ∧ flag d t = !(flag a t) := by
  have ac := disjoint_affine_flags _ _ (affine a) (affine c) ha hc (separate a c (by omega))
  have ad := disjoint_affine_flags _ _ (affine a) (affine d) ha hd (separate a d (by omega))
  have bd := disjoint_affine_flags _ _ (affine b) (affine d) hb hd (separate b d (by omega))
  have ab (t : Cube n) : flag b t = flag a t := by
    have h := (bd t).symm.trans (ad t)
    simpa using h
  have adjacentLow : b = a + 1 := by
    by_contra h
    obtain ⟨t, ht⟩ := ha
    have h' := separate a b (by omega) t ht
    simp [ab t, ht] at h'
  have adjacentHigh : d = c + 1 := by
    by_contra h
    obtain ⟨t, ht⟩ := hc
    have h' := separate c d (by omega) t ht
    rw [ad t, ← ac t, ht] at h'
    contradiction
  exact ⟨adjacentLow, adjacentHigh, fun t => ⟨ab t, ac t, ad t⟩⟩

private def upper (isAnd a b : Bool) : Bool :=
  if isAnd then a && b else a || b

private def adjacentRow (aSlope bSlope cSlope bias a b c : Bool) : Bool :=
  (((b && c) ^^ (aSlope && a)) ^^ ((bSlope && b) ^^ (cSlope && c))) ^^ bias

private def adjacentProjection (isAnd aSlope bSlope cSlope bias : Bool) (x : Fin 8) : Fin 4 :=
  let a := x.val.testBit 2
  let b := x.val.testBit 1
  let c := x.val.testBit 0
  Fin.ofNat 4 (2 * (upper isAnd a b).toNat +
    (adjacentRow aSlope bSlope cSlope bias a b c).toNat)

/-- Once an upper two-bit fold stays within its input prefix, the adjacent
fold's quadratic signature is already excluded on the eight-point slice. -/
theorem adjacent_folds_do_not_order :
    ∀ isAnd aSlope bSlope cSlope bias,
      ¬ Monotone (adjacentProjection isAnd aSlope bSlope cSlope bias) := by
  decide +kernel

def two_adjacent_interactions (x : Fin 8) : Fin 8 :=
  let a := x.val.testBit 2
  let b := x.val.testBit 1
  let c := x.val.testBit 0
  Fin.ofNat 8 (4 * (a && b).toNat + 2 * (((b && c) ^^ a) ^^ (a && b)).toNat)

theorem two_adjacent_interactions_order : Monotone two_adjacent_interactions := by
  decide +kernel

#print axioms three_runs_exceed_capacity
#print axioms disjoint_affine_flags
#print axioms no_three_spaced_levels
#print axioms four_levels_form_complementary_pairs
#print axioms adjacent_folds_do_not_order
#print axioms two_adjacent_interactions_order

end PEqualNP.Research.CubicFoldCapacity
