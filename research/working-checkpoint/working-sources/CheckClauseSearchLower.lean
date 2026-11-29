import PEqualNP.Defs
import Mathlib.FieldTheory.Finite.Polynomial

namespace SmoothClauseSearch

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] [Fintype V]

def flip (v : V) (x : V → Bool) : V → Bool := Function.update x v (!x v)

omit [Fintype V] in
private theorem flipTwice (v : V) : Function.Involutive (flip v) := by
  intro x
  funext u
  by_cases eq : u = v
  · subst u
    simp [flip]
  · simp [flip, Function.update_of_ne eq]

def Smooth (μ : (V → Bool) → ℝ) (R : ℕ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ 0 < ∑ x, μ x ∧ ∀ x v, μ x ≤ (R : ℝ) * μ (flip v x)

noncomputable def cylinder (x : V → Bool) (pins : Finset V) : Finset (V → Bool) := by
  classical
  exact Finset.univ.filter fun y => ∀ v ∈ pins, y v = x v

/-- Conditioning on one coordinate costs at most a factor of `R+1`. -/
private theorem pinMass (μ : (V → Bool) → ℝ) (R : ℕ) (smooth : Smooth μ R)
    (src : Finset (V → Bool)) (v : V) (bit : Bool)
    (stable : ∀ y, flip v y ∈ src ↔ y ∈ src) :
    (∑ y ∈ src, μ y) ≤ ((R : ℝ) + 1) * ∑ y ∈ src.filter (fun y => y v = bit), μ y := by
  classical
  let pass := src.filter fun y => y v = bit
  let fail := src.filter fun y => ¬ y v = bit
  have opposite (y : V → Bool) : flip v y v = bit ↔ y v ≠ bit := by
    simp only [flip, Function.update_self]
    cases y v <;> cases bit <;> decide
  have onto : fail.image (flip v) = pass := by
    ext y
    simp only [Finset.mem_image, fail, pass, Finset.mem_filter]
    constructor
    · rintro ⟨z, ⟨mem, wrong⟩, rfl⟩
      exact ⟨(stable z).mpr mem, (opposite z).mpr wrong⟩
    · intro mem
      refine ⟨flip v y, ⟨(stable y).mpr mem.1, ?_⟩, flipTwice v y⟩
      intro eq
      exact (opposite y).mp eq mem.2
  have failBound : (∑ y ∈ fail, μ y) ≤ (R : ℝ) * ∑ y ∈ pass, μ y := by
    calc
      _ ≤ ∑ y ∈ fail, (R : ℝ) * μ (flip v y) := Finset.sum_le_sum fun y _ => smooth.2.2 y v
      _ = ∑ y ∈ fail.image (flip v), (R : ℝ) * μ y := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ eq => (flipTwice v).injective eq
      _ = _ := by rw [onto, Finset.mul_sum]
  have splitMass : (∑ y ∈ pass, μ y) + (∑ y ∈ fail, μ y) = ∑ y ∈ src, μ y :=
    Finset.sum_filter_add_sum_filter_not src (fun y => y v = bit) _
  change _ ≤ ((R : ℝ) + 1) * ∑ y ∈ pass, μ y
  rw [← splitMass, add_mul, one_mul]
  linarith

theorem conditionalCylinderMass (μ : (V → Bool) → ℝ) (R : ℕ) (smooth : Smooth μ R)
    (src : Finset (V → Bool)) (x : V → Bool) (pins : Finset V)
    (stable : ∀ v ∈ pins, ∀ y, flip v y ∈ src ↔ y ∈ src) :
    (∑ y ∈ src, μ y) ≤ ((R : ℝ) + 1)^pins.card * ∑ y ∈ src ∩ cylinder x pins, μ y := by
  classical
  induction pins using Finset.induction_on with
  | empty => simp [cylinder]
  | @insert v pins fresh prior =>
    have previous := prior (fun u hu => stable u (Finset.mem_insert_of_mem hu))
    have keepPinned (y : V → Bool) : flip v y ∈ cylinder x pins ↔ y ∈ cylinder x pins := by
      simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and, flip]
      apply forall₂_congr
      intro u hu
      have different : u ≠ v := fun eq => fresh (eq ▸ hu)
      rw [Function.update_of_ne different]
    have keeps (y : V → Bool) : flip v y ∈ src ∩ cylinder x pins ↔ y ∈ src ∩ cylinder x pins := by
      simp only [Finset.mem_inter, stable v (Finset.mem_insert_self _ _) y, keepPinned]
    have addPin : (src ∩ cylinder x pins).filter (fun y => y v = x v) =
        src ∩ cylinder x (insert v pins) := by
      ext y
      simp [cylinder, and_left_comm, and_comm]
    have mass := pinMass μ R smooth (src ∩ cylinder x pins) v (x v) keeps
    rw [addPin] at mass
    rw [Finset.card_insert_of_notMem fresh, pow_succ, mul_assoc]
    exact previous.trans (mul_le_mul_of_nonneg_left mass (by positivity))

theorem cylinderMass (μ : (V → Bool) → ℝ) (R : ℕ) (smooth : Smooth μ R)
    (x : V → Bool) (pins : Finset V) :
    (∑ y, μ y) ≤ ((R : ℝ) + 1)^pins.card * ∑ y ∈ cylinder x pins, μ y := by
  simpa using conditionalCylinderMass μ R smooth Finset.univ x pins (by simp)

/-- One true literal in each clause suffices to preserve all of them. -/
theorem satisfyingCylinder (C : Finset (Clause V)) (x : V → Bool)
    (sat : ∀ cl ∈ C, ClauseSat x cl) :
    ∃ pins : Finset V, pins.card ≤ C.card ∧
      ∀ y ∈ cylinder x pins, ∀ cl ∈ C, ClauseSat y cl := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert cl C fresh prior =>
    obtain ⟨pins, count, holds⟩ := prior (fun a ha => sat a (Finset.mem_insert_of_mem ha))
    obtain ⟨l, inClause, trueL⟩ := sat cl (Finset.mem_insert_self _ _)
    refine ⟨insert l.1 pins, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_insert_of_notMem fresh]; omega)
    · intro y mem a ha
      have agrees : ∀ u ∈ insert l.1 pins, y u = x u := (Finset.mem_filter.mp mem).2
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨l, inClause, (agrees l.1 (Finset.mem_insert_self _ _)).trans trueL⟩
      · exact holds y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun u hu => agrees u (Finset.mem_insert_of_mem hu)⟩) a ha

/-- A satisfiable union of listed clauses gives an accuracy ceiling. -/
theorem accuracyLeUnion (μ : (V → Bool) → ℝ) (R h : ℕ) (smooth : Smooth μ R)
    (C : Finset (Clause V)) (x : V → Bool) (sat : ∀ cl ∈ C, ClauseSat x cl)
    (bad : Finset (V → Bool)) (allSatisfiedBad : ∀ y, (∀ cl ∈ C, ClauseSat y cl) → y ∈ bad)
    (accurate : (2 : ℝ)^h * (∑ y ∈ bad, μ y) ≤ ∑ y, μ y) :
    h ≤ Nat.clog 2 (R+1) * C.card := by
  classical
  obtain ⟨pins, count, satis⟩ := satisfyingCylinder C x sat
  have mass := cylinderMass μ R smooth x pins
  have sub : cylinder x pins ⊆ bad := fun y mem => allSatisfiedBad y (satis y mem)
  have more : (∑ y ∈ cylinder x pins, μ y) ≤ ∑ y ∈ bad, μ y :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => smooth.1 y)
  have positive : 0 < ∑ y ∈ bad, μ y := by
    by_contra! nonpos
    exact (not_le_of_gt smooth.2.1) (mass.trans (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (more.trans nonpos)))
  have ceiling : (2 : ℝ)^h ≤ ((R : ℝ)+1)^pins.card := by
    apply le_of_mul_le_mul_right _ positive
    exact accurate.trans (mass.trans (mul_le_mul_of_nonneg_left more (by positivity)))
  have power : ((R : ℝ)+1) ≤ (2 : ℝ)^Nat.clog 2 (R+1) := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (R+1))
  have bound : (2 : ℝ)^h ≤ (2 : ℝ)^(Nat.clog 2 (R+1) * C.card) := calc
    _ ≤ ((R : ℝ)+1)^pins.card := ceiling
    _ ≤ ((2 : ℝ)^Nat.clog 2 (R+1))^pins.card := by gcongr
    _ ≤ _ := by
      rw [← pow_mul]
      gcongr
      norm_num
  exact (pow_le_pow_iff_right₀ (by norm_num : 1 < (2 : ℝ))).mp bound

noncomputable def hitsEveryRow (rows : List (Finset V)) : Finset (V → Bool) := by
  classical
  exact Finset.univ.filter fun y => ∀ row ∈ rows, ∃ v ∈ row, y v = true

/-- On disjoint rows, the mass of seeing no all-zero row decays geometrically
even when the source coordinates are correlated. -/
theorem allRowsHitMass (μ : (V → Bool) → ℝ) (R d : ℕ) (smooth : Smooth μ R)
    (rows : List (Finset V)) (disjoint : rows.Pairwise Disjoint)
    (width : ∀ row ∈ rows, row.card ≤ d) :
    let Z := ((R : ℝ) + 1)^d
    Z^rows.length * (∑ y ∈ hitsEveryRow rows, μ y) ≤ (Z-1)^rows.length * ∑ y, μ y := by
  classical
  let Z := ((R : ℝ) + 1)^d
  have oneBase : 1 ≤ (R : ℝ) + 1 := by
    have nonneg : 0 ≤ (R : ℝ) := by positivity
    linarith
  have large : 1 ≤ Z := one_le_pow₀ oneBase
  have base : 0 ≤ Z := le_trans (by norm_num) large
  have residual : 0 ≤ Z-1 := sub_nonneg.mpr large
  change Z^rows.length * (∑ y ∈ hitsEveryRow rows, μ y) ≤ (Z-1)^rows.length * ∑ y, μ y
  induction rows with
  | nil => simp [hitsEveryRow]
  | cons row rows prior =>
    obtain ⟨apart, tail⟩ := List.pairwise_cons.mp disjoint
    let src := hitsEveryRow rows
    let zero := cylinder (fun _ : V => false) row
    have memSrc (y : V → Bool) : y ∈ src ↔ ∀ r ∈ rows, ∃ v ∈ r, y v = true := by
      simp [src, hitsEveryRow]
    have stable (v : V) (inRow : v ∈ row) (y : V → Bool) : flip v y ∈ src ↔ y ∈ src := by
      simp only [memSrc]
      apply forall₂_congr
      intro r hr
      apply exists_congr
      intro u
      apply and_congr_right
      intro hu
      have ne : u ≠ v := fun eq => (Finset.disjoint_left.mp (apart r hr)) inRow (eq ▸ hu)
      simp [flip, Function.update_of_ne ne]
    have cond := conditionalCylinderMass μ R smooth src (fun _ => false) row stable
    change (∑ y ∈ src, μ y) ≤ ((R : ℝ)+1)^row.card * (∑ y ∈ src ∩ zero, μ y) at cond
    have scaled : (∑ y ∈ src, μ y) ≤ Z * (∑ y ∈ src ∩ zero, μ y) := by
      apply cond.trans (mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun y _ => smooth.1 y))
      exact pow_right_mono₀ oneBase (width row (by simp))
    have hasHit (y : V → Bool) : (∃ v ∈ row, y v = true) ↔ y ∉ zero := by
      simp [zero, cylinder, not_forall, not_imp]
    have keep : src.filter (fun y => y ∉ zero) = hitsEveryRow (row :: rows) := by
      ext y
      simp only [Finset.mem_filter, memSrc, hitsEveryRow, Finset.mem_univ, true_and,
        List.forall_mem_cons, and_comm]
      exact and_congr (by simpa only [and_comm] using (hasHit y).symm) Iff.rfl
    have drop : src.filter (fun y => ¬ y ∉ zero) = src ∩ zero := by
      ext y
      simp
    have split : (∑ y ∈ hitsEveryRow (row :: rows), μ y) + (∑ y ∈ src ∩ zero, μ y) = ∑ y ∈ src, μ y := by
      rw [← keep, ← drop]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have step : Z * (∑ y ∈ hitsEveryRow (row :: rows), μ y) ≤ (Z-1) * (∑ y ∈ src, μ y) := by
      linarith only [scaled, congrArg (fun x : ℝ => Z*x) split, split]
    have previous := prior tail (fun r hr => width r (List.mem_cons_of_mem _ hr))
    change _ ≤ (Z-1)^rows.length * ∑ y, μ y at previous
    calc
      _ = Z^rows.length * (Z * (∑ y ∈ hitsEveryRow (row :: rows), μ y)) := by
        rw [List.length_cons, pow_succ, mul_assoc]
      _ ≤ Z^rows.length * ((Z-1) * ∑ y ∈ src, μ y) :=
        mul_le_mul_of_nonneg_left step (pow_nonneg base _)
      _ = (Z-1) * (Z^rows.length * ∑ y ∈ src, μ y) := by ring
      _ ≤ (Z-1) * ((Z-1)^rows.length * ∑ y, μ y) := mul_le_mul_of_nonneg_left previous residual
      _ = _ := by rw [List.length_cons, pow_succ]; ring

private theorem halfAfterBlock (n : ℕ) (pos : 0 < n) :
    (((n : ℝ)-1)/(n : ℝ))^n ≤ 1/2 := by
  obtain one | large := eq_or_lt_of_le (Nat.succ_le_of_lt pos)
  · subst n
    norm_num
  · have oneLt : 1 < (n : ℝ) := by exact_mod_cast large
    have denom : 0 < (n : ℝ)-1 := sub_pos.mpr oneLt
    have ratio : 1 ≤ (n : ℝ)/((n : ℝ)-1) := (le_div_iff₀ denom).mpr (by linarith)
    have bern := one_add_mul_sub_le_pow (by linarith : -1 ≤ (n : ℝ)/((n : ℝ)-1)) n
    have term : (n : ℝ) * ((n : ℝ)/((n : ℝ)-1)-1) = (n : ℝ)/((n : ℝ)-1) := by
      field_simp [ne_of_gt denom]
      ring
    rw [term] at bern
    have two : (2 : ℝ) ≤ ((n : ℝ)/((n : ℝ)-1))^n := by linarith
    rw [div_pow] at two ⊢
    have h := (le_div_iff₀ (pow_pos denom n)).mp two
    apply (div_le_iff₀ (pow_pos (by linarith : 0 < (n : ℝ)) n)).mpr
    linarith

theorem rowTestingAccuracy (μ : (V → Bool) → ℝ) (R d h : ℕ) (smooth : Smooth μ R)
    (rows : List (Finset V)) (disjoint : rows.Pairwise Disjoint)
    (width : ∀ row ∈ rows, row.card ≤ d) (enough : (R+1)^d*h ≤ rows.length) :
    (2 : ℝ)^h * (∑ y ∈ hitsEveryRow rows, μ y) ≤ ∑ y, μ y := by
  let n := (R+1)^d
  let Z : ℝ := n
  let q := (Z-1)/Z
  have nPos : 0 < n := by dsimp [n]; positivity
  have zPos : 0 < Z := by
    change 0 < (n : ℝ)
    exact_mod_cast nPos
  have zOne : 1 ≤ Z := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast Nat.succ_le_of_lt nPos
  have qNonneg : 0 ≤ q := div_nonneg (by linarith) zPos.le
  have qOne : q ≤ 1 := (div_le_iff₀ zPos).mpr (by linarith)
  have zEq : ((R : ℝ)+1)^d = Z := by simp [Z, n, Nat.cast_pow]
  have raw := allRowsHitMass μ R d smooth rows disjoint width
  dsimp only at raw
  rw [zEq] at raw
  have mass : (∑ y ∈ hitsEveryRow rows, μ y) ≤ q^rows.length * ∑ y, μ y := by
    dsimp only [q]
    rw [div_pow, div_mul_eq_mul_div]
    exact (le_div_iff₀ (pow_pos zPos _)).mpr (by simpa only [mul_comm] using raw)
  have half : q^n ≤ (1/2 : ℝ) := halfAfterBlock n nPos
  have decay : q^rows.length ≤ (1/2 : ℝ)^h := calc
    _ ≤ q^(n*h) := pow_le_pow_of_le_one qNonneg qOne enough
    _ = (q^n)^h := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg qNonneg _) half h
  calc
    _ ≤ (2 : ℝ)^h * (q^rows.length * ∑ y, μ y) :=
      mul_le_mul_of_nonneg_left mass (by positivity)
    _ ≤ (2 : ℝ)^h * ((1/2 : ℝ)^h * ∑ y, μ y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right decay smooth.2.1.le) (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

end SmoothClauseSearch

-- Supporting lemmas from PEqualNP/ProofComplexity/Helpers/PCToolkit.lean
-- and BoolVanish.lean, under a local namespace.
namespace ClauseSearchPC.Toolkit

open MvPolynomial PEqualNP.ProofComplexity

variable {σ : Type}

/-- Monotonicity of polynomial calculus in the axioms and in the degree bound. -/
theorem pcDerivable_mono {F F' : Set (MvPolynomial σ (ZMod 2))} {B B' : ℕ}
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F B p) (hB : B ≤ B') (hF : F ⊆ F') :
    PCDerivable F' B' p := by
  induction h with
  | ax hp hdeg => exact .ax (hF hp) (hdeg.trans hB)
  | zero => exact .zero
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | mulX j _ hdeg ih => exact .mulX j ih (hdeg.trans hB)

/-- Multiplication of a derived line by a monomial, inside a fixed degree bound. -/
theorem pcDerivable_monomial_mul {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (a : σ →₀ ℕ) : ∀ {g : MvPolynomial σ (ZMod 2)}, PCDerivable F B g →
      (a.sum fun _ e => e) + g.totalDegree ≤ B → PCDerivable F B (monomial a 1 * g) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    intro g hg _
    have : (monomial (0 : σ →₀ ℕ) (1 : ZMod 2)) = 1 := rfl
    rw [this, one_mul]
    exact hg
  | add a b iha ihb =>
    intro g hg hdeg
    have hsplit : monomial (a + b) (1 : ZMod 2) * g = monomial a 1 * (monomial b 1 * g) := by
      rw [← mul_assoc, monomial_mul_monomial, one_mul]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hdeg
    have hb : (monomial b (1 : ZMod 2) * g).totalDegree
        ≤ (b.sum fun _ e => e) + g.totalDegree :=
      (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_monomial_le b 1) _)
    rw [hsplit]
    exact iha (ihb hg (by omega)) (by omega)
  | single j n =>
    induction n with
    | zero =>
      intro g hg _
      have : (monomial (Finsupp.single j 0) (1 : ZMod 2)) = 1 := by simp
      rw [this, one_mul]
      exact hg
    | succ n ih =>
      intro g hg hdeg
      have hsplit : monomial (Finsupp.single j (n + 1)) (1 : ZMod 2) * g
          = X j * (monomial (Finsupp.single j n) 1 * g) := by
        rw [← mul_assoc, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add,
          add_comm 1 n]
      have hd1 : ((Finsupp.single j (n + 1)).sum fun _ e => e) = n + 1 :=
        Finsupp.sum_single_index rfl
      have hd2 : ((Finsupp.single j n).sum fun _ e => e) = n :=
        Finsupp.sum_single_index rfl
      rw [hd1] at hdeg
      have hlow : (monomial (Finsupp.single j n) (1 : ZMod 2) * g).totalDegree
          ≤ n + g.totalDegree :=
        (totalDegree_mul _ _).trans (Nat.add_le_add_right
          ((totalDegree_monomial_le _ 1).trans_eq hd2) _)
      rw [hsplit]
      refine .mulX j (ih hg (by omega)) ?_
      refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_X (R := ZMod 2) j
      omega

/-- Finite sums of derived lines are derived. -/
theorem pcDerivable_sum {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ} {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial σ (ZMod 2)) (h : ∀ i ∈ s, PCDerivable F B (f i)) :
    PCDerivable F B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PCDerivable.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- Multiplication of a derived line by an arbitrary polynomial: the degree bound grows to
at most the sum of the two degrees. -/
theorem pcDerivable_mul_left {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    {g : MvPolynomial σ (ZMod 2)} (hg : PCDerivable F B g) (q : MvPolynomial σ (ZMod 2)) :
    PCDerivable F (max B (q.totalDegree + g.totalDegree)) (q * g) := by
  have hg' : PCDerivable F (max B (q.totalDegree + g.totalDegree)) g :=
    pcDerivable_mono hg (le_max_left _ _) subset_rfl
  have hq : q * g = ∑ a ∈ q.support, monomial a (q.coeff a) * g := by
    conv_lhs => rw [q.as_sum]
    rw [Finset.sum_mul]
  rw [hq]
  refine pcDerivable_sum _ _ fun a ha => ?_
  have hc : q.coeff a = 1 := by
    have h0 : q.coeff a ≠ 0 := mem_support_iff.mp ha
    generalize q.coeff a = c at h0
    revert h0; revert c; decide
  rw [hc]
  refine pcDerivable_monomial_mul a hg' ?_
  have : (a.sum fun _ e => e) ≤ q.totalDegree := le_totalDegree ha
  exact (Nat.add_le_add_right this _).trans (le_max_right _ _)

/-- Soundness of polynomial calculus: a common zero of the axioms is a zero of every derived
line. -/
theorem pcDerivable_eval_eq_zero {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F B p) (a : σ → ZMod 2)
    (ha : ∀ f ∈ F, eval a f = 0) : eval a p = 0 := by
  induction h with
  | ax hp _ => exact ha _ hp
  | zero => simp
  | add _ _ ih1 ih2 => simp [ih1, ih2]
  | mulX j _ _ ih => simp [ih]

end ClauseSearchPC.Toolkit

namespace ClauseSearchPC.Toolkit.BoolVanish

open MvPolynomial PEqualNP.ProofComplexity ClauseSearchPC.Toolkit

variable {σ : Type}

/-- The Boolean axioms. -/
noncomputable def boolAxioms (σ : Type) : Set (MvPolynomial σ (ZMod 2)) :=
  Set.range fun v : σ => X v * X v + X v

/-- Clamp every exponent to at most `1`. -/
noncomputable def mlin (a : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.mapRange (fun n => min n 1) (by simp) a

theorem mlin_apply (a : σ →₀ ℕ) (v : σ) : mlin a v = min (a v) 1 := by
  simp [mlin]

theorem boolDerivable_monomial (d : ℕ) :
    ∀ (n : ℕ) (a : σ →₀ ℕ), (a.sum fun _ e => e) = n → n ≤ d →
      PCDerivable (boolAxioms σ) d (monomial a 1 + monomial (mlin a) 1) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn hd
  by_cases hall : ∀ v, a v ≤ 1
  · have : mlin a = a := by
      ext v; rw [mlin_apply]; have := hall v; omega
    rw [this, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
    exact .zero
  simp only [not_forall, not_le] at hall
  obtain ⟨v, hv⟩ := hall
  set b := a - Finsupp.single v 2 with hb
  have ha : a = b + Finsupp.single v 2 := by
    ext w
    simp only [hb, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  set a' := b + Finsupp.single v 1 with ha'
  have hsum : ∀ c : σ →₀ ℕ, ∀ k, ((c + Finsupp.single v k).sum fun _ e => e)
      = (c.sum fun _ e => e) + k := by
    intro c k
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have hmlin : mlin a' = mlin a := by
    ext w
    simp only [mlin_apply, ha, ha', Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hna : (a.sum fun _ e => e) = (b.sum fun _ e => e) + 2 := by rw [ha, hsum]
  have hna' : (a'.sum fun _ e => e) = (b.sum fun _ e => e) + 1 := by rw [ha', hsum]
  have hstep : PCDerivable (boolAxioms σ) d (monomial a 1 + monomial a' 1) := by
    have hid : monomial a (1 : ZMod 2) + monomial a' 1
        = monomial b 1 * (X v * X v + X v) := by
      rw [mul_add, X, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
        ← Finsupp.single_add, ha, ha', one_mul, one_mul]
    rw [hid]
    have hax : PCDerivable (boolAxioms σ) d (X v * X v + X v) := by
      refine .ax ⟨v, rfl⟩ ?_
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]; omega
      · rw [totalDegree_X]; omega
    refine pcDerivable_monomial_mul b hax ?_
    have : (X v * X v + X v : MvPolynomial σ (ZMod 2)).totalDegree ≤ 2 := by
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
      · rw [totalDegree_X]; omega
    omega
  have hrest := ih _ (by omega) a' rfl (by omega)
  rw [hmlin] at hrest
  have := PCDerivable.add hstep hrest
  have e : monomial a (1 : ZMod 2) + monomial a' 1 + (monomial a' 1 + monomial (mlin a) 1)
      = monomial a 1 + monomial (mlin a) 1 := by
    rw [add_assoc, ← add_assoc (monomial a' 1), ← two_smul (ZMod 2) (monomial a' 1),
      show (2 : ZMod 2) = 0 from rfl, zero_smul, zero_add]
  rwa [e] at this

/-- A multilinear polynomial over `ZMod 2` vanishing at every point is zero. -/
theorem eq_zero_of_multilinear (q : MvPolynomial σ (ZMod 2))
    (hq : ∀ a ∈ q.support, ∀ v, a v ≤ 1) (h0 : ∀ x : σ → ZMod 2, eval x q = 0) : q = 0 := by
  classical
  obtain ⟨s, r, rfl⟩ := exists_finset_rename q
  have hinj : Function.Injective (Subtype.val : s → σ) := Subtype.val_injective
  have hr : r = 0 := by
    refine MvPolynomial.eq_zero_of_eval_eq_zero s (ZMod 2) r (fun y => ?_) ?_
    · have := h0 (fun v => if h : v ∈ s then y ⟨v, h⟩ else 0)
      rw [eval_rename] at this
      have hy : ((fun v => if h : v ∈ s then y ⟨v, h⟩ else 0) ∘ Subtype.val) = y := by
        funext w
        simp
      rwa [hy] at this
    · rw [mem_restrictDegree]
      intro c hc i
      have hc' : Finsupp.mapDomain Subtype.val c ∈ (rename Subtype.val r).support := by
        rw [mem_support_iff, coeff_rename_mapDomain _ hinj]
        exact mem_support_iff.mp hc
      have := hq _ hc' i
      rw [Finsupp.mapDomain_apply_of_injective hinj] at this
      simpa using this
  rw [hr, map_zero]

theorem vanish_derivable : ∀ (σ : Type) (F : Set (MvPolynomial σ (ZMod 2))) (d : ℕ) (p : MvPolynomial σ (ZMod 2)), (∀ v : σ, MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v ∈ F) → p.totalDegree ≤ d → (∀ x : σ → ZMod 2, MvPolynomial.eval x p = 0) → PEqualNP.ProofComplexity.PCDerivable F d p := by
  classical
  intro σ F d p hF hd hvan
  set p' : MvPolynomial σ (ZMod 2) :=
    ∑ a ∈ p.support, monomial (mlin a) (p.coeff a) with hp'
  have hcoeff : ∀ a ∈ p.support, p.coeff a = 1 := by
    intro a ha
    have h0 : p.coeff a ≠ 0 := mem_support_iff.mp ha
    generalize p.coeff a = c at h0
    revert h0; revert c; decide
  have hder : PCDerivable (boolAxioms σ) d (p + p') := by
    have : p + p' = ∑ a ∈ p.support, (monomial a 1 + monomial (mlin a) 1) := by
      conv_lhs => rw [p.as_sum]
      rw [hp', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hcoeff a ha]
    rw [this]
    refine pcDerivable_sum _ _ fun a ha => boolDerivable_monomial d _ a rfl ?_
    exact (le_totalDegree ha).trans hd
  have hbool : ∀ x : σ → ZMod 2, ∀ f ∈ boolAxioms σ, eval x f = 0 := by
    rintro x f ⟨v, rfl⟩
    simp only [map_add, map_mul, eval_X]
    generalize x v = c
    revert c; decide
  have hp'0 : p' = 0 := by
    refine eq_zero_of_multilinear p' ?_ ?_
    · intro c hc v
      obtain ⟨a, -, hca⟩ := Finset.mem_biUnion.mp (support_sum hc)
      rw [support_monomial] at hca
      split_ifs at hca
      · simp at hca
      · rw [Finset.mem_singleton.mp hca, mlin_apply]; omega
    · intro x
      have h1 := pcDerivable_eval_eq_zero hder x (hbool x)
      rwa [map_add, hvan x, zero_add] at h1
  have hpp : p = p + p' := by rw [hp'0, add_zero]
  rw [hpp]
  refine pcDerivable_mono hder le_rfl ?_
  rintro f ⟨v, rfl⟩
  exact hF v

end ClauseSearchPC.Toolkit.BoolVanish

namespace ClauseSearchPC

open MvPolynomial PEqualNP.ProofComplexity ClauseSearchPC.Toolkit

variable {V : Type}

abbrev Poly (V : Type) := MvPolynomial V (ZMod 2)

private theorem degreeOnePlus (p : Poly V) : (1 + p).totalDegree ≤ p.totalDegree :=
  (totalDegree_add _ _).trans (by simp)

private theorem clauseDegree (C : Clause V) : (clausePoly C).totalDegree ≤ C.card := by
  classical
  unfold clausePoly
  have bound (l : Literal V) :
      (if l.2 = true then 1 + X l.1 else (X l.1 : Poly V)).totalDegree ≤ 1 := by
    split_ifs
    · exact (degreeOnePlus _).trans_eq (totalDegree_X _)
    · exact (totalDegree_X _).le
  calc
    _ ≤ ∑ l ∈ C, (if l.2 = true then 1 + X l.1 else (X l.1 : Poly V)).totalDegree :=
      totalDegree_finsetProd _ _
    _ ≤ ∑ _l ∈ C, 1 := Finset.sum_le_sum (fun l _ => bound l)
    _ = _ := by simp

private theorem addSelf (p : Poly V) : p + p = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]

noncomputable def allSatisfied (out : Finset (Clause V)) : Poly V :=
  ∏ cl ∈ out, (1 + clausePoly cl)

private theorem degreeAllSatisfied (out : Finset (Clause V)) (w : ℕ)
    (width : ∀ cl ∈ out, cl.card ≤ w) : (allSatisfied out).totalDegree ≤ w * out.card := by
  unfold allSatisfied
  calc
    _ ≤ ∑ cl ∈ out, (1 + clausePoly cl).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _cl ∈ out, w := Finset.sum_le_sum (fun cl mem =>
      (degreeOnePlus _).trans ((clauseDegree cl).trans (width cl mem)))
    _ = _ := by simp [Nat.mul_comm]

/-- Multiplying an indicator by the simultaneous clause-satisfaction
polynomial changes it by a bounded-degree consequence of those clauses. -/
private theorem replaceByIndicator (F : Set (Clause V)) (p : Poly V)
    (out : Finset (Clause V)) (w B : ℕ) (inside : ∀ cl ∈ out, cl ∈ F)
    (width : ∀ cl ∈ out, cl.card ≤ w) (budget : p.totalDegree + w * out.card ≤ B) :
    PCDerivable (cnfSystem F) B (p * allSatisfied out + p) := by
  classical
  induction out using Finset.induction_on with
  | empty =>
    simpa [allSatisfied, addSelf] using (PCDerivable.zero (F := cnfSystem F) (B := B))
  | @insert cl out new prior =>
    have widthTail c (hc : c ∈ out) := width c (Finset.mem_insert_of_mem hc)
    have widthHead := width cl (Finset.mem_insert_self cl out)
    rw [Finset.card_insert_of_notMem new, Nat.mul_succ] at budget
    have previous := prior (fun c hc => inside c (Finset.mem_insert_of_mem hc)) widthTail (by omega)
    have axiomCl : PCDerivable (cnfSystem F) B (clausePoly cl) :=
      .ax (Or.inr ⟨cl, inside cl (Finset.mem_insert_self cl out), rfl⟩)
        ((clauseDegree cl).trans (widthHead.trans (by omega)))
    have partDegree := (totalDegree_mul p (allSatisfied out)).trans
      (Nat.add_le_add_left (degreeAllSatisfied out w widthTail) _)
    have clauseBound := (clauseDegree cl).trans widthHead
    have added := pcDerivable_mul_left axiomCl (p * allSatisfied out)
    have extra := pcDerivable_mono added (max_le le_rfl (by omega)) subset_rfl
    rw [allSatisfied, Finset.prod_insert new, ← allSatisfied]
    have identity : p * ((1 + clausePoly cl) * allSatisfied out) + p =
        (p * allSatisfied out + p) + (p * allSatisfied out) * clausePoly cl := by ring
    rw [identity]
    exact .add previous extra

/-- Exact clause search on a partition with indicators of degree at most
`r`, using lists of up to `k` clauses of width `w`, refutes the CNF in
polynomial calculus of degree at most `r + w*k`. -/
theorem refuteFromIndicators {I : Type} (F : Set (Clause V)) (cells : Finset I)
    (indicator : I → Poly V) (out : I → Finset (Clause V)) (r w k : ℕ)
    (degree : ∀ i ∈ cells, (indicator i).totalDegree ≤ r)
    (width : ∀ i ∈ cells, ∀ cl ∈ out i, cl ∈ F ∧ cl.card ≤ w)
    (capacity : ∀ i ∈ cells, (out i).card ≤ k)
    (partition : ∀ x : V → ZMod 2, ∑ i ∈ cells, eval x (indicator i) = 1)
    (correct : ∀ i ∈ cells, ∀ x : V → ZMod 2, eval x (indicator i) = 1 →
      ∃ cl ∈ out i, eval x (clausePoly cl) = 1) : PCRefutable (cnfSystem F) (r + w*k) := by
  classical
  let B := r + w*k
  have boolean (v : V) : X v * X v + X v ∈ cnfSystem F := Or.inl ⟨v, rfl⟩
  have derive (i : I) (mem : i ∈ cells) : PCDerivable (cnfSystem F) B (indicator i) := by
    have localWidth cl (h : cl ∈ out i) := (width i mem cl h).2
    have count := Nat.mul_le_mul_left w (capacity i mem)
    have budget : (indicator i).totalDegree + w*(out i).card ≤ B := Nat.add_le_add (degree i mem) count
    let product := indicator i * allSatisfied (out i)
    have degreeProduct : product.totalDegree ≤ B :=
      (totalDegree_mul _ _).trans ((Nat.add_le_add_left (degreeAllSatisfied _ w localWidth) _).trans budget)
    have van (x : V → ZMod 2) : eval x product = 0 := by
      change eval x (indicator i * allSatisfied (out i)) = 0
      rw [map_mul]
      by_cases eq : eval x (indicator i) = 1
      · obtain ⟨cl, hit, hfalse⟩ := correct i mem x eq
        have outputZero : eval x (allSatisfied (out i)) = 0 := by
          rw [allSatisfied, map_prod]
          exact Finset.prod_eq_zero hit (by rw [map_add, map_one, hfalse]; decide)
        rw [outputZero, mul_zero]
      · have zero : eval x (indicator i) = 0 := by
          generalize eval x (indicator i) = a at eq ⊢
          revert a
          decide
        rw [zero, zero_mul]
    have zeroLine := BoolVanish.vanish_derivable V (cnfSystem F) B product boolean degreeProduct van
    have delta := replaceByIndicator F (indicator i) (out i) w B
      (fun cl h => (width i mem cl h).1) localWidth budget
    have result := PCDerivable.add delta zeroLine
    have cancel : product + indicator i + product = indicator i := calc
      _ = indicator i + (product + product) := by ac_rfl
      _ = _ := by rw [addSelf, add_zero]
    change PCDerivable (cnfSystem F) B (product + indicator i + product) at result
    rwa [cancel] at result
  let total := ∑ i ∈ cells, indicator i
  have deriveTotal : PCDerivable (cnfSystem F) B total := pcDerivable_sum cells indicator derive
  have totalDegreeBound : total.totalDegree ≤ r := totalDegree_finsetSum_le degree
  have vanished := BoolVanish.vanish_derivable V (cnfSystem F) B (total + 1) boolean
    ((totalDegree_add _ _).trans (max_le (totalDegreeBound.trans (Nat.le_add_right _ _)) (by simp)))
    (fun x => by change eval x ((∑ i ∈ cells, indicator i) + 1) = 0
                 rw [map_add, map_sum, map_one, partition x]; decide)
  have contradiction := PCDerivable.add deriveTotal vanished
  have cancel : total + (total + 1) = 1 := by rw [← add_assoc, addSelf, zero_add]
  rwa [cancel] at contradiction

private theorem bitCases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private theorem productBit (a b : ZMod 2) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b
  decide

theorem clauseFalse (cl : Clause V) (x : V → ZMod 2) :
    eval x (clausePoly cl) = 1 ↔ ¬ ClauseSat (fun v => decide (x v = 1)) cl := by
  classical
  have factor (a : ZMod 2) (b : Bool) :
      (if b = true then 1 + a else a) = 1 ↔ decide (a = 1) ≠ b := by
    revert a b
    decide
  induction cl using Finset.induction_on with
  | empty => simp [clausePoly, ClauseSat]
  | @insert l cl fresh prev =>
    have head : eval x (if l.2 = true then 1 + X l.1 else (X l.1 : Poly V)) = 1 ↔
        decide (x l.1 = 1) ≠ l.2 := by
      rw [apply_ite (eval x)]
      simpa using factor (x l.1) l.2
    have insertSat : ClauseSat (fun v => decide (x v = 1)) (insert l cl) ↔
        decide (x l.1 = 1) = l.2 ∨ ClauseSat (fun v => decide (x v = 1)) cl := by
      simp only [ClauseSat, Finset.mem_insert]
      constructor
      · rintro ⟨a, (rfl | hit), value⟩
        · exact Or.inl value
        · exact Or.inr ⟨a, hit, value⟩
      · rintro (hit | ⟨a, mem, hit⟩)
        · exact ⟨l, Or.inl rfl, hit⟩
        · exact ⟨a, Or.inr mem, hit⟩
    have split : clausePoly (insert l cl) =
        (if l.2 = true then 1 + X l.1 else X l.1) * clausePoly cl := by
      simp only [clausePoly, Finset.prod_insert fresh]
    rw [split, map_mul, productBit]
    exact (and_congr head prev).trans (not_or.symm.trans (not_congr insertSat.symm))

noncomputable def affineCell (equations : List (Poly V)) : Poly V :=
  (equations.map fun p => 1 + p).prod

private theorem affineCellDegree (equations : List (Poly V))
    (degree : ∀ p ∈ equations, p.totalDegree ≤ 1) : (affineCell equations).totalDegree ≤ equations.length := by
  induction equations with
  | nil => simp [affineCell]
  | cons p equations prior =>
    have first := (degreeOnePlus p).trans (degree p (List.mem_cons_self ..))
    have rest := prior (fun q mem => degree q (List.mem_cons_of_mem _ mem))
    simpa only [affineCell, List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm] using
      ((totalDegree_mul (1+p) (affineCell equations)).trans (Nat.add_le_add first rest))

private theorem affineCellTruth (equations : List (Poly V)) (x : V → ZMod 2) :
    eval x (affineCell equations) = 1 ↔ ∀ p ∈ equations, eval x p = 0 := by
  have bit (a : ZMod 2) : 1+a = 1 ↔ a = 0 := by
    revert a
    decide
  induction equations with
  | nil => simp [affineCell]
  | cons p equations prior =>
    change eval x ((1+p)*affineCell equations) = 1 ↔ _
    rw [map_mul, productBit, map_add, map_one]
    simpa only [List.forall_mem_cons] using and_congr (bit (eval x p)) prior

/-- If every assignment belongs to a unique affine cell and the list for
that cell always contains a violated clause, the cell and list budgets
give a polynomial calculus degree bound. -/
theorem refuteFromAffinePartition {I : Type} (F : Set (Clause V)) (cells : Finset I)
    (equations : I → List (Poly V)) (out : I → Finset (Clause V)) (r w k : ℕ)
    (affine : ∀ i ∈ cells, ∀ p ∈ equations i, p.totalDegree ≤ 1)
    (codim : ∀ i ∈ cells, (equations i).length ≤ r)
    (width : ∀ i ∈ cells, ∀ cl ∈ out i, cl ∈ F ∧ cl.card ≤ w)
    (capacity : ∀ i ∈ cells, (out i).card ≤ k)
    (partition : ∀ x : V → ZMod 2, ∃! i : {j // j ∈ cells}, ∀ p ∈ equations i.val, eval x p = 0)
    (correct : ∀ i ∈ cells, ∀ x : V → ZMod 2, (∀ p ∈ equations i, eval x p = 0) →
      ∃ cl ∈ out i, ¬ ClauseSat (fun v => decide (x v = 1)) cl) :
    PCRefutable (cnfSystem F) (r + w*k) := by
  classical
  let indicator i := affineCell (equations i)
  refine refuteFromIndicators F cells indicator out r w k
    (fun i hi => (affineCellDegree _ (affine i hi)).trans (codim i hi)) width capacity ?_ ?_
  · intro x
    obtain ⟨⟨i, hi⟩, belongs, unique⟩ := partition x
    rw [Finset.sum_eq_single i]
    · exact (affineCellTruth _ x).mpr belongs
    · intro j hj diff
      rcases bitCases (eval x (indicator j)) with zero | one
      · exact zero
      · exact (diff (congrArg Subtype.val (unique ⟨j, hj⟩ ((affineCellTruth _ x).mp one)))).elim
    · exact (fun miss => (miss hi).elim)
  · intro i hi x one
    obtain ⟨cl, mem, notSat⟩ := correct i hi x ((affineCellTruth _ x).mp one)
    exact ⟨cl, mem, (clauseFalse cl x).mpr notSat⟩

section QuotientEquations

variable [Fintype V] [DecidableEq V]

noncomputable def linearPolynomial (l : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2) : Poly V :=
  ∑ v, C (l (Pi.single v 1)) * X v

private theorem linearDegree (l : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    (linearPolynomial l).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro v _
  exact (totalDegree_mul _ _).trans (by simp)

private theorem evalLinear (l : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2) (x : V → ZMod 2) :
    eval x (linearPolynomial l) = l x := by
  classical
  have expands : (∑ v, x v • (Pi.single v 1 : V → ZMod 2)) = x := by
    ext u
    simp [Pi.single_apply, Pi.smul_apply]
  calc
    _ = l (∑ v, x v • (Pi.single v 1 : V → ZMod 2)) := by
      simp [linearPolynomial, mul_comm]
    _ = _ := congrArg l expands

/-- A coset has one linear equation per dimension of the quotient. -/
theorem equationsForTranslate (U : Submodule (ZMod 2) (V → ZMod 2)) (origin : V → ZMod 2) :
    ∃ equations : List (Poly V),
      equations.length = Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) ∧
      (∀ p ∈ equations, p.totalDegree ≤ 1) ∧
      ∀ x, (∀ p ∈ equations, eval x p = 0) ↔ x - origin ∈ U := by
  classical
  let basis := Module.finBasis (ZMod 2) ((V → ZMod 2) ⧸ U)
  let coord i := (basis.coord i).comp U.mkQ
  let equation i := linearPolynomial (coord i) - C (coord i origin)
  refine ⟨List.ofFn equation, by simp, ?_, ?_⟩
  · intro p mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact (totalDegree_sub_C_le _ _).trans (linearDegree _)
  · intro x
    have eqEval (i : Fin (Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U))) :
        eval x (equation i) = 0 ↔ coord i x = coord i origin := by
      simp [equation, evalLinear, sub_eq_zero]
    have quotient : U.mkQ x = U.mkQ origin ↔ x - origin ∈ U := by
      rw [← sub_eq_zero, ← map_sub]
      exact Submodule.Quotient.mk_eq_zero U
    rw [← quotient]
    constructor
    · intro all
      apply basis.repr.injective
      ext i
      exact (eqEval i).mp (all (equation i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · intro eq p mem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
      exact (eqEval i).mpr (congrArg (basis.coord i) eq)

theorem refuteFromCosets {I : Type} (F : Set (Clause V)) (cells : Finset I)
    (origin : I → V → ZMod 2) (U : I → Submodule (ZMod 2) (V → ZMod 2))
    (out : I → Finset (Clause V)) (r w k : ℕ)
    (codim : ∀ i ∈ cells, Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U i) ≤ r)
    (width : ∀ i ∈ cells, ∀ cl ∈ out i, cl ∈ F ∧ cl.card ≤ w)
    (capacity : ∀ i ∈ cells, (out i).card ≤ k)
    (partition : ∀ x, ∃! i : {j // j ∈ cells}, x - origin i.val ∈ U i.val)
    (correct : ∀ i ∈ cells, ∀ x, x - origin i ∈ U i →
      ∃ cl ∈ out i, ¬ ClauseSat (fun v => decide (x v = 1)) cl) :
    PCRefutable (cnfSystem F) (r + w*k) := by
  classical
  choose eqs length small truth using fun i : I => equationsForTranslate (U i) (origin i)
  exact refuteFromAffinePartition F cells eqs out r w k (fun i _ => small i)
    (fun i mem => (length i).trans_le (codim i mem)) width capacity
    (fun x => by simpa only [truth] using partition x)
    (fun i hi x all => correct i hi x ((truth i x).mp all))

omit [DecidableEq V] in
private theorem refineCodimension {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y]
    (U : Submodule (ZMod 2) (V → ZMod 2)) (M : (V → ZMod 2) →ₗ[ZMod 2] Y) :
    Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ (U ⊓ LinearMap.ker M)) =
      Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) +
        Module.finrank (ZMod 2) (LinearMap.range (M.comp U.subtype)) := by
  let M' := M.comp U.subtype
  let U' := U ⊓ LinearMap.ker M
  let into : U' →ₗ[ZMod 2] LinearMap.ker M' :=
    { toFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let iden := LinearEquiv.ofBijective into ⟨by
       intro z u eq
       exact Subtype.ext (congrArg (fun a : LinearMap.ker M' => a.val.val) eq), by
       intro z
       exact ⟨⟨z.val.val, ⟨z.val.property, z.property⟩⟩, rfl⟩⟩
  have first := U.finrank_quotient_add_finrank
  have refined := U'.finrank_quotient_add_finrank
  have rankNull := M'.finrank_range_add_finrank_ker
  have equal := LinearEquiv.finrank_eq iden
  change Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U') =
    Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) + Module.finrank (ZMod 2) (LinearMap.range M')
  omega

/-- Refine each coset by its message. The local rank of the message map is
the additional codimension, regardless of the message dimension. -/
theorem refuteFromPiecewiseMessages {I Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y]
    (F : Set (Clause V)) (cells : Finset I)
    (origin : I → V → ZMod 2) (U : I → Submodule (ZMod 2) (V → ZMod 2))
    (offset : I → Y) (M : I → (V → ZMod 2) →ₗ[ZMod 2] Y)
    (out : Y → Finset (Clause V)) (r s w k : ℕ)
    (codim : ∀ i ∈ cells, Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U i) ≤ r)
    (ranks : ∀ i ∈ cells, Module.finrank (ZMod 2) (LinearMap.range ((M i).comp (U i).subtype)) ≤ s)
    (partition : ∀ x, ∃! i : {j // j ∈ cells}, x - origin i.val ∈ U i.val)
    (width : ∀ i ∈ cells, ∀ x, x - origin i ∈ U i →
      ∀ cl ∈ out (offset i + M i (x - origin i)), cl ∈ F ∧ cl.card ≤ w)
    (capacity : ∀ i ∈ cells, ∀ x, x - origin i ∈ U i →
      (out (offset i + M i (x - origin i))).card ≤ k)
    (correct : ∀ i ∈ cells, ∀ x, x - origin i ∈ U i →
      ∃ cl ∈ out (offset i + M i (x - origin i)), ¬ ClauseSat (fun v => decide (x v = 1)) cl) :
    PCRefutable (cnfSystem F) (r + s + w*k) := by
  classical
  let word i (x : V → ZMod 2) := offset i + M i (x - origin i)
  let inputs i := (Finset.univ : Finset (V → ZMod 2)).filter fun x => x - origin i ∈ U i
  let refined := cells.biUnion fun i => (inputs i).image fun x => (i, word i x)
  have live (p : I × Y) : p ∈ refined ↔ p.1 ∈ cells ∧
      ∃ x, x - origin p.1 ∈ U p.1 ∧ word p.1 x = p.2 := by
    constructor
    · intro mem
      obtain ⟨i, hi, image⟩ := Finset.mem_biUnion.mp mem
      obtain ⟨x, xin, rfl⟩ := Finset.mem_image.mp image
      exact ⟨hi, x, (Finset.mem_filter.mp xin).2, rfl⟩
    · rintro ⟨hi, x, xin, eq⟩
      exact Finset.mem_biUnion.mpr ⟨p.1, hi, Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, xin⟩, Prod.ext rfl eq⟩⟩
  let J := {p : I × Y // p ∈ refined}
  have origins (p : J) : ∃ x, x - origin p.val.1 ∈ U p.val.1 ∧ word p.val.1 x = p.val.2 :=
    ((live p.val).mp p.property).2
  choose newOrigin originProperty using origins
  let newU (p : J) := U p.val.1 ⊓ LinearMap.ker (M p.val.1)
  have hits (p : J) (x : V → ZMod 2) : x - newOrigin p ∈ newU p ↔
      x - origin p.val.1 ∈ U p.val.1 ∧ word p.val.1 x = p.val.2 := by
    have translate : x - newOrigin p = (x - origin p.val.1) - (newOrigin p - origin p.val.1) := by abel
    have sameCoset : x - newOrigin p ∈ U p.val.1 ↔ x - origin p.val.1 ∈ U p.val.1 := by
      rw [translate]
      exact (U p.val.1).sub_mem_iff_left (originProperty p).1
    have sameWord : x - newOrigin p ∈ LinearMap.ker (M p.val.1) ↔ word p.val.1 x = p.val.2 := by
      rw [translate, LinearMap.mem_ker, map_sub, sub_eq_zero, ← (originProperty p).2]
      simp only [word, add_right_inj]
    exact and_congr sameCoset sameWord
  have firstMem (p : J) : p.val.1 ∈ cells := ((live p.val).mp p.property).1
  apply refuteFromCosets F (Finset.univ : Finset J) newOrigin newU (fun p => out p.val.2) (r+s) w k
  · intro p _
    change Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ (U p.val.1 ⊓ LinearMap.ker (M p.val.1))) ≤ r+s
    rw [refineCodimension]
    exact Nat.add_le_add (codim _ (firstMem p)) (ranks _ (firstMem p))
  · intro p _
    rw [← (originProperty p).2]
    exact width _ (firstMem p) _ (originProperty p).1
  · intro p _
    rw [← (originProperty p).2]
    exact capacity _ (firstMem p) _ (originProperty p).1
  · intro x
    obtain ⟨⟨i, hi⟩, inCell, unique⟩ := partition x
    let p : J := ⟨(i, word i x), (live _).mpr ⟨hi, x, inCell, rfl⟩⟩
    refine ⟨⟨p, Finset.mem_univ _⟩, (hits p x).mpr ⟨inCell, rfl⟩, ?_⟩
    intro q contains
    have ⟨contains0, wordEq⟩ := (hits q.val x).mp contains
    have idEq : q.val.val.1 = i := congrArg Subtype.val (unique ⟨q.val.val.1, firstMem q.val⟩ contains0)
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext idEq (wordEq.symm.trans (congrArg (fun j => word j x) idEq))
  · intro p _ x mem
    have ⟨old, eq⟩ := (hits p x).mp mem
    rw [← eq]
    exact correct _ (firstMem p) _ old

/-- A failed input extends to a whole affine set of failures. Besides the
cell and message constraints, each satisfied clause costs at most one
additional coordinate constraint. -/
theorem cosetAroundFailure {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y]
    (origin x₀ : V → ZMod 2) (U : Submodule (ZMod 2) (V → ZMod 2))
    (M : (V → ZMod 2) →ₗ[ZMod 2] Y) (out : Finset (Clause V))
    (mem : x₀ - origin ∈ U) (satisfied : ∀ cl ∈ out, ClauseSat (fun v => decide (x₀ v = 1)) cl) :
    ∃ W : Submodule (ZMod 2) (V → ZMod 2),
      Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ W) ≤
        Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) +
          Module.finrank (ZMod 2) (LinearMap.range (M.comp U.subtype)) + out.card ∧
      ∀ x, x - x₀ ∈ W → x - origin ∈ U ∧ M (x - origin) = M (x₀ - origin) ∧
        ∀ cl ∈ out, ClauseSat (fun v => decide (x v = 1)) cl := by
  classical
  have chooseLiteral (c : {cl // cl ∈ out}) :
      ∃ l ∈ c.val, decide (x₀ l.1 = 1) = l.2 := satisfied c.val c.property
  choose lit hit value using chooseLiteral
  let pins := Finset.univ.image fun c => (lit c).1
  have count : pins.card ≤ out.card := (Finset.card_image_le).trans_eq (by simp)
  let fix : (V → ZMod 2) →ₗ[ZMod 2] (pins → ZMod 2) :=
    LinearMap.pi fun v : pins => LinearMap.proj v.val
  let fiber := U ⊓ LinearMap.ker M
  let W := fiber ⊓ LinearMap.ker fix
  refine ⟨W, ?_, ?_⟩
  · have extra := Submodule.finrank_le (LinearMap.range (fix.comp fiber.subtype))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at extra
    change Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ (fiber ⊓ LinearMap.ker fix)) ≤ _
    rw [refineCodimension]
    change Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ (U ⊓ LinearMap.ker M)) + _ ≤ _
    rw [refineCodimension]
    exact Nat.add_le_add_left (extra.trans count) _
  · intro x hx
    obtain ⟨⟨inU, equal⟩, pinned⟩ := hx
    have split : x - origin = (x - x₀) + (x₀ - origin) := by abel
    have old : x - origin ∈ U := split ▸ U.add_mem inU mem
    have same : M (x - origin) = M (x₀ - origin) := by
      rw [split, map_add, LinearMap.mem_ker.mp equal, zero_add]
    refine ⟨old, same, fun cl hc => ?_⟩
    let c : {cl // cl ∈ out} := ⟨cl, hc⟩
    have inPins : (lit c).1 ∈ pins := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have fixed := congrFun (LinearMap.mem_ker.mp pinned) (⟨_, inPins⟩ : pins)
    have atBit : x (lit c).1 = x₀ (lit c).1 := sub_eq_zero.mp fixed
    exact ⟨lit c, hit c, by simpa only [atBit] using value c⟩

end QuotientEquations

end ClauseSearchPC

namespace ClauseSearchCircuitCells

open PEqualNP.ProofComplexity PEqualNP.CircuitLowerBounds

variable {V : Type}

-- Affine forms and the one-gate evaluation lemma are from the accepted L-pcx-401.
/-- An affine form over the two-element field: coefficients and a constant. -/
abbrev Af (V : Type) := (V → ZMod 2) × ZMod 2

/-- The value of an affine form. -/
def av [Fintype V] (f : Af V) (y : V → ZMod 2) : ZMod 2 := (∑ v, f.1 v * y v) + f.2

lemma av_add [Fintype V] (f g : Af V) (y : V → ZMod 2) : av (f + g) y = av f y + av g y := by
  simp only [av, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma av_zero [Fintype V] (y : V → ZMod 2) : av (0 : Af V) y = 0 := by
  simp [av]

lemma av_one [Fintype V] (y : V → ZMod 2) : av (((0 : V → ZMod 2), (1 : ZMod 2)) : Af V) y = 1 := by
  simp [av]

lemma av_list_sum [Fintype V] (l : List (Af V)) (y : V → ZMod 2) :
    av l.sum y = (l.map (fun f => av f y)).sum := by
  induction l with
  | nil => simp [av_zero]
  | cons f l ih => simp [List.sum_cons, av_add, ih]

lemma av_vadd [Fintype V] (f : Af V) (y u : V → ZMod 2) :
    av f (y + u) = av f y + ∑ v, f.1 v * u v := by
  simp only [av, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

def isNL (g : Gate) : Bool :=
  match g.op with
  | .and => true
  | .or => true
  | _ => false

def nl (gs : List Gate) : ℕ := gs.countP isNL

def rd (w : List (Af V)) (l : List ℕ) : List (Af V) := l.map (fun i => w.getD i 0)

def qform (g : Gate) (w : List (Af V)) : Af V := (rd w g.inputs).headD 0

def stepOp : GateOp → List (Af V) → Bool → Af V
  | .and, l, β => if β then l.getD 1 0 else 0
  | .or, l, β => if β then ((0 : V → ZMod 2), (1 : ZMod 2)) else l.getD 1 0
  | .not, l, _ => ((0 : V → ZMod 2), (1 : ZMod 2)) + l.headD 0
  | .mod _, l, _ => ((0 : V → ZMod 2), (1 : ZMod 2)) + l.sum
  | .maj, _, _ => 0

def stepF (g : Gate) (w : List (Af V)) (β : Bool) : Af V := stepOp g.op (rd w g.inputs) β

def Shape (g : Gate) : Prop :=
  ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2) ∨ g.op = .mod 2 ∨
    (g.op = .not ∧ g.inputs.length = 1)

def Agree [Fintype V] (w : List (Af V)) (wb : List Bool) (y : V → ZMod 2) : Prop :=
  w.length = wb.length ∧ ∀ i, av (w.getD i 0) y = ((wb.getD i false).toNat : ZMod 2)

lemma agree_append [Fintype V] {w : List (Af V)} {wb : List Bool} {y : V → ZMod 2}
    (hA : Agree w wb y) {a : Af V} {c : Bool} (hac : av a y = (c.toNat : ZMod 2)) :
    Agree (w ++ [a]) (wb ++ [c]) y := by
  obtain ⟨hl, h⟩ := hA
  refine ⟨by simp [hl], fun i => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i w.length with hi | hi | hi
  · rw [List.getElem?_append_left hi, List.getElem?_append_left (hl ▸ hi),
      ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
    exact h i
  · subst hi
    rw [List.getElem?_append_right le_rfl, List.getElem?_append_right (le_of_eq hl.symm)]
    simp [hl, hac]
  · rw [List.getElem?_append_right hi.le, List.getElem?_append_right (hl ▸ hi.le)]
    have h1 : [a][i - w.length]? = none := by
      rw [List.getElem?_eq_none_iff]; simp; omega
    have h2 : [c][i - wb.length]? = none := by
      rw [List.getElem?_eq_none_iff]; simp; omega
    rw [h1, h2]
    simp [av_zero]

lemma count_cast (l : List Bool) :
    ((l.count true : ℕ) : ZMod 2) = (l.map (fun c => (c.toNat : ZMod 2))).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    cases c
    · simp [ih]
    · simp [ih]
      ring

lemma mod_cast2 (c : ℕ) : ((decide (c % 2 = 0)).toNat : ZMod 2) = 1 + (c : ZMod 2) := by
  rw [← ZMod.natCast_mod c 2]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] <;> decide

lemma step_ok [Fintype V] (y : V → ZMod 2) (g : Gate) (hg : Shape g) (w : List (Af V))
    (wb : List Bool) (hA : ∀ i, av (w.getD i 0) y = ((wb.getD i false).toNat : ZMod 2))
    (β : Bool) (hβ : isNL g = true → (β = true ↔ av (qform g w) y = 1)) :
    av (stepF g w β) y = ((g.op.eval (g.inputs.map fun i => wb.getD i false)).toNat : ZMod 2) := by
  rcases hg with ⟨hop, hlen⟩ | hop | ⟨hop, hlen⟩
  · obtain ⟨i, j, hij⟩ := List.length_eq_two.mp hlen
    have hnl : isNL g = true := by
      rcases hop with h | h <;> simp [isNL, h]
    have hb := hβ hnl
    simp only [qform, rd, hij, List.map_cons, List.map_nil, List.headD_cons] at hb
    rw [hA i] at hb
    have hi := hA i
    have hj := hA j
    rcases hop with h | h
    · simp only [stepF, rd, hij, h, List.map_cons, List.map_nil, stepOp, GateOp.eval]
      cases hwi : wb.getD i false <;> cases β <;> simp_all [av_zero]
    · simp only [stepF, rd, hij, h, List.map_cons, List.map_nil, stepOp, GateOp.eval]
      cases hwi : wb.getD i false <;> cases β <;> simp_all [av_one]
  · simp only [stepF, rd, hop, stepOp, GateOp.eval]
    rw [av_add, av_one, av_list_sum, mod_cast2, count_cast, List.map_map, List.map_map]
    congr 2
    apply List.map_congr_left
    intro i _
    exact hA i
  · obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hlen
    simp only [stepF, rd, hop, hi, stepOp, GateOp.eval, List.map_cons, List.map_nil,
      List.headD_cons]
    rw [av_add, av_one, hA i]
    cases wb.getD i false <;> decide

lemma init_agree [Fintype V] [DecidableEq V] (n : ℕ) (order : Fin n → V) (y : V → ZMod 2) :
    Agree ([0, ((0 : V → ZMod 2), (1 : ZMod 2))] ++
      List.ofFn (fun i : Fin n => ((Pi.single (order i) (1 : ZMod 2) : V → ZMod 2), (0 : ZMod 2))))
      ([false, true] ++ List.ofFn (fun i : Fin n => decide (y (order i) = 1))) y := by
  refine ⟨by simp, fun i => ?_⟩
  have hz : ∀ c : ZMod 2, c = ((decide (c = 1)).toNat : ZMod 2) := by decide
  rcases i with _ | _ | k
  · simp [av_zero]
  · simp [av_one]
  · simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      List.getElem?_ofFn]
    by_cases hk : k < n
    · simp only [hk, dite_true, Option.getD_some]
      rw [← hz]
      simp [av, Pi.single_apply]
    · simp [hk, av_zero]

def concreteStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def firstBit (g : Gate) (w : List Bool) : Bool :=
  (g.inputs.map fun i => w.getD i false).headD false

def concreteTrace : List Gate → List Bool → List Bool
  | [], _ => []
  | g :: gs, w =>
    let trace := concreteTrace gs (concreteStep w g)
    if isNL g then firstBit g w :: trace else trace

def specialize : List Gate → List (Af V) → List Bool → List (Af V) × List (Af V × Bool)
  | [], w, _ => (w, [])
  | g :: gs, w, bs =>
    if isNL g then
      let bit := bs.headD false
      let part := specialize gs (w ++ [stepF g w bit]) (bs.drop 1)
      (part.1, (qform g w, bit) :: part.2)
    else specialize gs (w ++ [stepF g w false]) bs

def fits [Fintype V] (x : V → ZMod 2) (qs : List (Af V × Bool)) : Prop :=
  ∀ q ∈ qs, av q.1 x = (q.2.toNat : ZMod 2)

theorem traceLength (gs : List Gate) (w : List Bool) : (concreteTrace gs w).length = nl gs := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    by_cases read : isNL g = true <;> simp [concreteTrace, nl, read, ih]

theorem specializationLength (gs : List Gate) (w : List (Af V)) (bs : List Bool) :
    (specialize gs w bs).2.length = nl gs := by
  induction gs generalizing w bs with
  | nil => rfl
  | cons g gs ih =>
    by_cases read : isNL g = true <;> simp [specialize, nl, read, ih]

private theorem qformAgree [Fintype V] (g : Gate) {w : List (Af V)} {wb : List Bool}
    {x : V → ZMod 2} (agree : Agree w wb x) : av (qform g w) x = (firstBit g wb).toNat := by
  cases h : g.inputs with
  | nil => simp [qform, rd, firstBit, h, av_zero]
  | cons i rest => simpa [qform, rd, firstBit, h] using agree.2 i

/-- A specialization fits exactly those inputs with the given concrete
nonlinear trace. On that set its affine wires evaluate to the real wires. -/
theorem specializationCorrect [Fintype V] (x : V → ZMod 2) (gs : List Gate)
    (w : List (Af V)) (wb bs : List Bool) (shape : ∀ g ∈ gs, Shape g)
    (agree : Agree w wb x) (length : bs.length = nl gs) :
    (fits x (specialize gs w bs).2 ↔ concreteTrace gs wb = bs) ∧
      (fits x (specialize gs w bs).2 → Agree (specialize gs w bs).1 (gs.foldl concreteStep wb) x) := by
  induction gs generalizing w wb bs with
  | nil =>
    have empty : bs = [] := List.length_eq_zero_iff.mp length
    subst bs
    simpa [specialize, fits, concreteTrace] using agree
  | cons g gs ih =>
    have gate := shape g (by simp)
    have tail : ∀ g ∈ gs, Shape g := fun h mem => shape h (List.mem_cons_of_mem _ mem)
    by_cases read : isNL g = true
    · have more : nl (g :: gs) = nl gs + 1 := by simp [nl, read]
      cases bs with
      | nil => simp [more] at length
      | cons b bs =>
        have lenTail : bs.length = nl gs := by simpa [more] using length
        let w' := w ++ [stepF g w b]
        let wb' := concreteStep wb g
        have inputEq : av (qform g w) x = (b.toNat : ZMod 2) ↔ firstBit g wb = b := by
          rw [qformAgree g agree]
          cases firstBit g wb <;> cases b <;> decide
        have next (value : firstBit g wb = b) : Agree w' wb' x := by
          apply agree_append agree
          apply step_ok x g gate w wb agree.2 b
          intro _
          rw [(inputEq.mpr value)]
          cases b <;> decide
        simp only [specialize, read, ite_true, List.headD_cons, List.drop_one, List.tail_cons,
          fits, List.forall_mem_cons, concreteTrace, List.cons.injEq, List.foldl_cons]
        change ((av (qform g w) x = (b.toNat : ZMod 2) ∧ fits x (specialize gs w' bs).2) ↔
            firstBit g wb = b ∧ concreteTrace gs wb' = bs) ∧
          ((av (qform g w) x = (b.toNat : ZMod 2) ∧ fits x (specialize gs w' bs).2) →
            Agree (specialize gs w' bs).1 (gs.foldl concreteStep wb') x)
        rw [inputEq]
        refine ⟨?_, ?_⟩
        · exact and_congr_right (fun value => (ih w' wb' bs tail (next value) lenTail).1)
        · rintro ⟨value, rest⟩
          exact (ih w' wb' bs tail (next value) lenTail).2 rest
    · have lenTail : bs.length = nl gs := by simpa [nl, read] using length
      have next : Agree (w ++ [stepF g w false]) (concreteStep wb g) x :=
        agree_append agree (step_ok x g gate w wb agree.2 false (fun h => (read h).elim))
      simpa [specialize, concreteTrace, read] using ih _ _ bs tail next lenTail

noncomputable def linearPart [Fintype V] (f : Af V) : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ v, f.1 v • LinearMap.proj v

private theorem linearApply [Fintype V] (f : Af V) (x : V → ZMod 2) :
    linearPart f x = ∑ v, f.1 v * x v := by
  simp [linearPart, LinearMap.sum_apply]

private theorem diffAffine [Fintype V] (f : Af V) (x y : V → ZMod 2) :
    av f x - av f y = linearPart f (x-y) := by
  have add := av_vadd f y (x-y)
  have split : y + (x-y) = x := by abel
  rw [split] at add
  rw [linearApply]
  exact sub_eq_iff_eq_add.mpr (add.trans (add_comm _ _))

noncomputable def constraintMap [Fintype V] (qs : List (Af V × Bool)) :
    (V → ZMod 2) →ₗ[ZMod 2] (Fin qs.length → ZMod 2) :=
  LinearMap.pi fun i => linearPart (qs.get i).1

private theorem cosetOfFits [Fintype V] (qs : List (Af V × Bool)) {origin : V → ZMod 2}
    (atOrigin : fits origin qs) (x : V → ZMod 2) :
    fits x qs ↔ x - origin ∈ LinearMap.ker (constraintMap qs) := by
  rw [LinearMap.mem_ker, funext_iff]
  constructor
  · intro holds i
    change linearPart (qs.get i).1 (x-origin) = 0
    have here := List.get_mem qs i
    rw [← diffAffine, holds _ here, atOrigin _ here, sub_self]
  · intro holds q mem
    obtain ⟨i, eq⟩ := List.mem_iff_get.mp mem
    subst q
    have vanish : linearPart (qs.get i).1 (x-origin) = 0 := holds i
    rw [← diffAffine] at vanish
    exact (sub_eq_zero.mp vanish).trans (atOrigin _ (List.get_mem qs i))

private theorem rankConstraints [Fintype V] (qs : List (Af V × Bool)) :
    Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ LinearMap.ker (constraintMap qs)) ≤ qs.length := by
  have codim := (LinearMap.ker (constraintMap qs)).finrank_quotient_add_finrank
  have rankNull := (constraintMap qs).finrank_range_add_finrank_ker
  have rangeLe := Submodule.finrank_le (LinearMap.range (constraintMap qs))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at rangeLe
  omega

noncomputable def affineInputs [DecidableEq V] {n : ℕ} (order : Fin n → V) : List (Af V) :=
  [0, ((0 : V → ZMod 2), (1 : ZMod 2))] ++
    List.ofFn (fun i : Fin n => ((Pi.single (order i) (1 : ZMod 2) : V → ZMod 2), (0 : ZMod 2)))

def concreteInputs {n : ℕ} (order : Fin n → V) (x : V → ZMod 2) : List Bool :=
  [false,true] ++ List.ofFn (fun i : Fin n => decide (x (order i) = 1))

def message {n b : ℕ} (H : Circuit) (order : Fin n → V) (pick : Fin b → ℕ) (x : V → ZMod 2) :
    Fin b → ZMod 2 := fun j => ((H.wires (concreteInputs order x)).getD (pick j) false).toNat

/-- Split a circuit into affine cells by the first-input bits at its AND
and OR gates. Within a cell the selected output wires form an affine map. -/
theorem circuitPartition [Fintype V] [DecidableEq V] {n b : ℕ} (H : Circuit)
    (shape : ∀ g ∈ H.gates, Shape g) (order : Fin n → V) (pick : Fin b → ℕ) :
    ∃ (cells : Finset (Fin (nl H.gates) → Bool))
      (origin : (Fin (nl H.gates) → Bool) → V → ZMod 2)
      (U : (Fin (nl H.gates) → Bool) → Submodule (ZMod 2) (V → ZMod 2))
      (M : (Fin (nl H.gates) → Bool) → (V → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2)),
      (∀ i ∈ cells, Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U i) ≤ nl H.gates) ∧
      (∀ x, ∃! i : {j // j ∈ cells}, x - origin i.val ∈ U i.val) ∧
      ∀ i ∈ cells, ∀ x, x - origin i ∈ U i →
        message H order pick x = message H order pick (origin i) + M i (x - origin i) := by
  classical
  let J := Fin (nl H.gates) → Bool
  let run (i : J) := specialize H.gates (affineInputs order) (List.ofFn i)
  let cells := (Finset.univ : Finset J).filter fun i => ∃ x, fits x (run i).2
  have chooseOrigin (i : J) : ∃ origin, i ∈ cells → fits origin (run i).2 := by
    by_cases mem : i ∈ cells
    · obtain ⟨x, ok⟩ := (Finset.mem_filter.mp mem).2
      exact ⟨x, fun _ => ok⟩
    · exact ⟨0, fun bad => (mem bad).elim⟩
  choose origin atOrigin using chooseOrigin
  let U (i : J) := LinearMap.ker (constraintMap (run i).2)
  let form (i : J) (j : Fin b) := (run i).1.getD (pick j) 0
  let M (i : J) : (V → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    LinearMap.pi fun j => linearPart (form i j)
  have fitsOrigin (i : J) (hi : i ∈ cells) (x : V → ZMod 2) :
      fits x (run i).2 ↔ x - origin i ∈ U i := cosetOfFits _ (atOrigin i hi) x
  have runSound (i : J) (x : V → ZMod 2) :
      (fits x (run i).2 ↔ concreteTrace H.gates (concreteInputs order x) = List.ofFn i) ∧
        (fits x (run i).2 → Agree (run i).1 (H.wires (concreteInputs order x)) x) :=
    specializationCorrect x H.gates _ _ _ shape (init_agree n order x) List.length_ofFn
  refine ⟨cells, origin, U, M, ?_, ?_, ?_⟩
  · intro i _
    exact (rankConstraints (run i).2).trans_eq (specializationLength _ _ _)
  · intro x
    let trace := concreteTrace H.gates (concreteInputs order x)
    have len : trace.length = nl H.gates := traceLength _ _
    let i : J := fun k => trace.get (Fin.cast len.symm k)
    have traceEq : trace = List.ofFn i := by
      apply List.ext_getElem (len.trans (List.length_ofFn (f := i)).symm)
      intro k hk hki
      simp [i, List.getElem_ofFn]
    have inTrace (j : J) : fits x (run j).2 ↔ trace = List.ofFn j := (runSound j x).1
    have hi : i ∈ cells := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, (inTrace i).mpr traceEq⟩
    refine ⟨⟨i, hi⟩, (fitsOrigin i hi x).mp ((inTrace i).mpr traceEq), ?_⟩
    intro j hj
    exact Subtype.ext (List.ofFn_injective (((inTrace j.val).mp ((fitsOrigin j.val j.property x).mpr hj)).symm.trans traceEq))
  · intro i hi x hx
    have agreed := (runSound i x).2 ((fitsOrigin i hi x).mpr hx)
    have atBase := (runSound i (origin i)).2 (atOrigin i hi)
    funext j
    have lhs := agreed.2 (pick j)
    have rhs := atBase.2 (pick j)
    change av (form i j) x = message H order pick x j at lhs
    change av (form i j) (origin i) = message H order pick (origin i) j at rhs
    have relation := diffAffine (form i j) x (origin i)
    change message H order pick x j = message H order pick (origin i) j + linearPart (form i j) (x - origin i)
    rw [← lhs, ← rhs]
    exact sub_eq_iff_eq_add.mp relation |>.trans (add_comm _ _)

end ClauseSearchCircuitCells

namespace ClauseSearchAffineMass

open Finset

-- Adapted from the fiber mass proof and coordinate-basis bound in L-pcx-406.
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def unit (v : V) : V → ZMod 2 := fun u => if u = v then (1 : ZMod 2) else 0

def wt (x : V → ZMod 2) : ℕ := (univ.filter (fun v : V => x v ≠ 0)).card

noncomputable def len (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (s : Fin r → ZMod 2) : ℕ :=
  sInf {k : ℕ | ∃ x : V → ZMod 2, H x = s ∧ wt x = k}

lemma z2 (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert a h; decide

lemma add_self' {W : Type} (x : W → ZMod 2) : x + x = 0 := by
  funext v
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x v = a
  revert a; decide

omit [DecidableEq V] in
lemma len_le (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) {x : V → ZMod 2} {s : Fin r → ZMod 2}
    (hx : H x = s) : len H s ≤ wt x :=
  Nat.sInf_le ⟨x, hx, rfl⟩

omit [DecidableEq V] in
lemma len_spec (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (hH : Function.Surjective H)
    (s : Fin r → ZMod 2) : ∃ x, H x = s ∧ wt x = len H s := by
  obtain ⟨x, hx⟩ := hH s
  exact Nat.sInf_mem (s := {k : ℕ | ∃ x : V → ZMod 2, H x = s ∧ wt x = k}) ⟨_, x, hx, rfl⟩

lemma eq_sum_unit (w : V → ZMod 2) : w = ∑ v ∈ univ.filter (fun v : V => w v ≠ 0), unit v := by
  funext u
  simp only [Finset.sum_apply, unit, Finset.sum_ite_eq, mem_filter, mem_univ, true_and]
  by_cases h : w u = 0
  · simp [h]
  · simp [z2 _ h]

omit [Fintype V] in
lemma chain (R : ℝ) (hR : 0 ≤ R) (μ : (V → ZMod 2) → ℝ) (_hμ0 : ∀ x, 0 ≤ μ x)
    (hμ : ∀ x v, μ x ≤ R * μ (x + unit v)) (S : Finset V) :
    ∀ z, μ z ≤ R ^ S.card * μ (z + ∑ v ∈ S, unit v) := by
  induction S using Finset.induction_on with
  | empty => intro z; simp
  | insert a S ha ih =>
    intro z
    rw [Finset.sum_insert ha, card_insert_of_notMem ha]
    calc μ z ≤ R ^ S.card * μ (z + ∑ v ∈ S, unit v) := ih z
      _ ≤ R ^ S.card * (R * μ (z + ∑ v ∈ S, unit v + unit a)) :=
          mul_le_mul_of_nonneg_left (hμ _ _) (pow_nonneg hR _)
      _ = R ^ (S.card + 1) * μ (z + (unit a + ∑ v ∈ S, unit v)) := by
          rw [pow_succ, mul_assoc, add_comm (unit a), ← add_assoc]

lemma chain' (R : ℝ) (hR : 0 ≤ R) (μ : (V → ZMod 2) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ : ∀ x v, μ x ≤ R * μ (x + unit v)) (w z : V → ZMod 2) :
    μ z ≤ R ^ wt w * μ (z + w) := by
  have := chain R hR μ hμ0 hμ (univ.filter (fun v : V => w v ≠ 0)) z
  rwa [← eq_sum_unit w] at this

lemma translate {M : Type} [AddCommMonoid M] (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (y s xs : _) (hxs : H xs = s) (f : (V → ZMod 2) → M) :
    ∑ x ∈ univ.filter (fun x => H x = y), f (x + xs) = ∑ x ∈ univ.filter (fun x => H x + y = s), f x := by
  apply Finset.sum_nbij' (fun x => x + xs) (fun x => x + xs)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [map_add, hx, hxs, add_right_comm, add_self', zero_add]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have : H x = s + y := by rw [← hx, add_assoc, add_self', add_zero]
    rw [map_add, this, hxs, add_right_comm, add_self', zero_add]
  · intro x _; simp only [add_assoc, add_self', add_zero]
  · intro x _; simp only [add_assoc, add_self', add_zero]
  · intro x _; rfl

lemma part3 (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (hH : Function.Surjective H)
    (R : ℕ) (y : Fin r → ZMod 2) (μ : (V → ZMod 2) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ : ∀ x v, μ x ≤ (R : ℝ) * μ (x + unit v)) :
    (∑ x, μ x) ≤ ((∑ s : Fin r → ZMod 2, R ^ (len H s) : ℕ) : ℝ) *
      ∑ x ∈ univ.filter (fun x => H x = y), μ x := by
  rw [← Finset.sum_fiberwise univ (fun x => H x + y) μ]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s _
  obtain ⟨xs, hxs, hw⟩ := len_spec H hH s
  rw [← translate H y s xs hxs μ, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have := chain' (R : ℝ) (Nat.cast_nonneg R) μ hμ0 hμ xs (x + xs)
  rwa [add_assoc, add_self', add_zero, hw] at this

lemma sum_pow_wt (κ : Type) [Fintype κ] [DecidableEq κ] (R : ℕ) :
    ∑ T : κ → ZMod 2, R ^ (univ.filter (fun k => T k ≠ 0)).card = (R + 1) ^ Fintype.card κ := by
  have h1 : ∀ T : κ → ZMod 2, R ^ (univ.filter (fun k => T k ≠ 0)).card =
      ∏ k, (if T k ≠ 0 then R else 1) := by
    intro T
    rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
  simp_rw [h1]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : κ => (univ : Finset (ZMod 2))) (fun _ t => if t ≠ 0 then R else 1)]
  have h2 : ∑ t : ZMod 2, (if t ≠ 0 then R else 1) = R + 1 := by
    show ∑ t : Fin 2, (if t ≠ 0 then R else 1) = R + 1
    rw [Fin.sum_univ_two]; simp [add_comm]
  simp only [h2, prod_const, card_univ]

lemma x_sum_unit (x : V → ZMod 2) : x = ∑ v, x v • unit v := by
  funext u
  simp [Finset.sum_apply, unit]

lemma span_top (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (hH : Function.Surjective H) :
    Submodule.span (ZMod 2) (Set.range (fun v => H (unit v))) = ⊤ := by
  rw [eq_top_iff]
  intro s _
  obtain ⟨x, rfl⟩ := hH s
  rw [x_sum_unit x, map_sum]
  exact Submodule.sum_mem _ fun v _ => by
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

lemma basis_setup (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (hH : Function.Surjective H) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (a : κ → V) (b : Module.Basis κ (ZMod 2) (Fin r → ZMod 2)),
      Function.Injective a ∧ (∀ k, b k = H (unit (a k))) ∧ Fintype.card κ = r := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (ZMod 2) (fun v => H (unit v))
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (Set.range ((fun v => H (unit v)) ∘ a)) := by
    rw [hsp, span_top H hH]
  let b := Module.Basis.mk hli htop
  refine ⟨κ, inferInstance, inferInstance, a, b, ha, fun k => by simp [b], ?_⟩
  have := Module.finrank_eq_card_basis b
  simpa using this.symm

lemma len_basis_le (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (a : κ → V) (b : Module.Basis κ (ZMod 2) (Fin r → ZMod 2)) (_ha : Function.Injective a)
    (hb : ∀ k, b k = H (unit (a k))) (T : κ → ZMod 2) :
    len H (b.equivFun.symm T) ≤ (univ.filter (fun k => T k ≠ 0)).card := by
  let x : V → ZMod 2 := ∑ k, T k • unit (a k)
  have hx : H x = b.equivFun.symm T := by
    simp [x, map_sum, map_smul, Module.Basis.equivFun_symm_apply, hb]
  refine (len_le H hx).trans ?_
  unfold wt
  calc (univ.filter (fun v => x v ≠ 0)).card ≤ ((univ.filter (fun k => T k ≠ 0)).image a).card := by
        apply card_le_card
        intro v hv
        rw [mem_filter] at hv
        have hv2 := hv.2
        simp only [x, Finset.sum_apply, Pi.smul_apply, unit, smul_eq_mul, mul_ite, mul_one, mul_zero] at hv2
        obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv2
        rw [mem_image]
        refine ⟨k, ?_, ?_⟩
        · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
          intro h0; apply hk; simp [h0]
        · by_contra hne; apply hk; simp [Ne.symm hne]
    _ ≤ _ := card_image_le

private theorem weightBound (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (surj : Function.Surjective H) (R : ℕ) (ratio : 1 ≤ R) :
    (∑ s : Fin r → ZMod 2, R ^ len H s) ≤ (R+1)^r := by
  classical
  obtain ⟨κ, _, _, a, b, injective, basis, card⟩ := basis_setup H surj
  have left : (∑ s : Fin r → ZMod 2, R ^ len H s) = ∑ t : κ → ZMod 2, R ^ len H (b.equivFun.symm t) :=
    (Equiv.sum_comp b.equivFun.symm.toEquiv (fun s => R ^ len H s)).symm
  have right : (R+1)^r = ∑ t : κ → ZMod 2, R^(univ.filter (fun k => t k ≠ 0)).card := by
    rw [sum_pow_wt, card]
  rw [left, right]
  exact Finset.sum_le_sum fun t _ => Nat.pow_le_pow_right ratio (len_basis_le H a b injective basis t)

noncomputable def coset (U : Submodule (ZMod 2) (V → ZMod 2)) (origin : V → ZMod 2) :
    Finset (V → ZMod 2) := by
  classical
  exact univ.filter (fun x => x-origin ∈ U)

/-- A translated submodule of codimension r has at least (R+1)^(-r)
of the mass of any smooth source on the Boolean cube. -/
theorem cosetMass (U : Submodule (ZMod 2) (V → ZMod 2)) (origin : V → ZMod 2)
    (R : ℕ) (ratio : 1 ≤ R) (μ : (V → ZMod 2) → ℝ) (nonnegative : ∀ x, 0 ≤ μ x)
    (smooth : ∀ x v, μ x ≤ (R : ℝ) * μ (x + unit v)) :
    (∑ x, μ x) ≤ ((R : ℝ)+1)^Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) *
      ∑ x ∈ coset U origin, μ x := by
  classical
  let B := Module.finBasis (ZMod 2) ((V → ZMod 2) ⧸ U)
  let H := B.equivFun.toLinearMap.comp U.mkQ
  have surj : Function.Surjective H := B.equivFun.surjective.comp U.mkQ_surjective
  have eqFiber : univ.filter (fun x => H x = H origin) = coset U origin := by
    ext x
    simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and]
    have quotient : U.mkQ x = U.mkQ origin ↔ x-origin ∈ U := by
      rw [← sub_eq_zero, ← map_sub]
      exact Submodule.Quotient.mk_eq_zero U
    exact B.equivFun.injective.eq_iff.trans quotient
  have capped := weightBound H surj R ratio
  have factor : ((∑ s, R^len H s : ℕ) : ℝ) ≤ ((R : ℝ)+1)^Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) := by
    exact_mod_cast capped
  have mass := part3 H surj R (H origin) μ nonnegative smooth
  rw [eqFiber] at mass
  exact mass.trans (mul_le_mul_of_nonneg_right factor (Finset.sum_nonneg (fun x _ => nonnegative x)))

def asBools (z : V → ZMod 2) : V → Bool := fun v => decide (z v = 1)

def asField (x : V → Bool) : V → ZMod 2 := fun v => (x v).toNat

def boolEquiv : (V → ZMod 2) ≃ (V → Bool) where
  toFun := asBools
  invFun := asField
  left_inv z := funext fun v => by
    change ((decide (z v=1)).toNat : ZMod 2) = z v
    generalize z v = a
    revert a
    decide
  right_inv x := funext fun v => by
    change decide (((x v).toNat : ZMod 2) = 1) = x v
    generalize x v = b
    revert b
    decide

omit [Fintype V] in
private theorem translateFlip (z : V → ZMod 2) (v : V) :
    asBools (z + unit v) = Function.update (asBools z) v (!(asBools z v)) := by
  funext w
  by_cases eq : w = v
  · subst w
    simp only [asBools, unit, Pi.add_apply, ite_true, Function.update_self]
    generalize z v = a
    revert a
    decide
  · simp [asBools, unit, eq, Function.update_of_ne]

/-- If an entire affine coset is bad, its codimension bounds the accuracy
exponent on every source with the stipulated neighboring mass ratios. -/
theorem accuracyLeCodimension (U : Submodule (ZMod 2) (V → ZMod 2)) (origin : V → ZMod 2)
    (R h : ℕ) (ratio : 1 ≤ R) (μ : (V → Bool) → ℝ) (nonnegative : ∀ x, 0 ≤ μ x)
    (positive : 0 < ∑ x, μ x) (smooth : ∀ x v, μ x ≤ (R : ℝ) * μ (Function.update x v (!(x v))))
    (bad : Finset (V → Bool)) (includes : ∀ x, x-origin ∈ U → asBools x ∈ bad)
    (accurate : (2 : ℝ)^h * (∑ x ∈ bad, μ x) ≤ ∑ x, μ x) :
    h ≤ Nat.clog 2 (R+1) * Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) := by
  classical
  let region := coset U origin
  let codim := Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U)
  have mass := cosetMass U origin R ratio (μ ∘ asBools) (fun x => nonnegative (asBools x)) (by
    intro x v
    simpa only [Function.comp_apply, translateFlip] using smooth (asBools x) v)
  change (∑ x, μ (boolEquiv x)) ≤ ((R : ℝ)+1)^codim * (∑ x ∈ region, μ (asBools x)) at mass
  rw [Equiv.sum_comp boolEquiv μ] at mass
  have subset : region.image asBools ⊆ bad := by
    rintro _ mem
    obtain ⟨x, here, rfl⟩ := Finset.mem_image.mp mem
    exact includes x (by simpa [region, coset] using here)
  have compares : (∑ x ∈ region, μ (asBools x)) ≤ ∑ x ∈ bad, μ x := by
    have more := Finset.sum_le_sum_of_subset_of_nonneg (f := μ) subset (fun x _ _ => nonnegative x)
    have injective : Function.Injective (asBools : (V → ZMod 2) → (V → Bool)) := boolEquiv.injective
    rwa [Finset.sum_image (fun _ _ _ _ eq => injective eq)] at more
  have bound : (∑ x, μ x) ≤ ((R : ℝ)+1)^codim * (∑ x ∈ bad, μ x) :=
    mass.trans (mul_le_mul_of_nonneg_left compares (by positivity))
  have massPositive : 0 < ∑ x ∈ bad, μ x := by
    by_contra! nonpos
    exact (not_le_of_gt positive) (bound.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) nonpos))
  have exp : (2 : ℝ)^h ≤ ((R : ℝ)+1)^codim :=
    le_of_mul_le_mul_right (accurate.trans bound) massPositive
  have factor : ((R : ℝ)+1) ≤ (2 : ℝ)^Nat.clog 2 (R+1) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (R+1)
  have lifted : (2 : ℝ)^h ≤ (2 : ℝ)^(Nat.clog 2 (R+1) * codim) := by
    rw [pow_mul]
    exact exp.trans (pow_le_pow_left₀ (by positivity) factor _)
  exact (pow_le_pow_iff_right₀ (by norm_num : 1 < (2 : ℝ))).mp lifted

end ClauseSearchAffineMass

namespace ClauseSearchLower

open PEqualNP.CircuitLowerBounds PEqualNP.ProofComplexity
open ClauseSearchCircuitCells ClauseSearchAffineMass

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def flat {b : ℕ} (S : Finset (Fin b → ZMod 2)) : ℕ :=
  sSup {d : ℕ | ∃ (U : Submodule (ZMod 2) (Fin b → ZMod 2)) (y : Fin b → ZMod 2),
    Module.finrank (ZMod 2) U = d ∧ ∀ u ∈ U, y + u ∈ S}

omit [Fintype V] [DecidableEq V] in
private theorem codeRank {b : ℕ} (S : Finset (Fin b → ZMod 2))
    (U : Submodule (ZMod 2) (V → ZMod 2)) (M : (V → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2))
    (y : Fin b → ZMod 2) (valid : ∀ u ∈ U, y + M u ∈ S) :
    Module.finrank (ZMod 2) (LinearMap.range (M.comp U.subtype)) ≤ flat S := by
  have bdd : BddAbove {d : ℕ | ∃ (W : Submodule (ZMod 2) (Fin b → ZMod 2)) (a : Fin b → ZMod 2),
      Module.finrank (ZMod 2) W = d ∧ ∀ u ∈ W, a + u ∈ S} := by
    refine ⟨b, ?_⟩
    rintro d ⟨W, _, rfl, _⟩
    simpa using Submodule.finrank_le W
  apply le_csSup bdd
  refine ⟨LinearMap.range (M.comp U.subtype), y, rfl, ?_⟩
  intro u hu
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hu
  exact valid v.val v.property

/-- The combined nonlinear, message-flat, and maximum-list budget controls
the accuracy exponent whenever the underlying CNF has the specified PC
degree lower bound. -/
theorem accuracyLeNonlinearBudget {n b : ℕ} (F : Set (Clause V)) (H : Circuit)
    (shape : ∀ g ∈ H.gates, Shape g) (order : Fin n → V) (pick : Fin b → ℕ) (T w : ℕ)
    (nonlinear : nl H.gates ≤ T) (S : Finset (Fin b → ZMod 2))
    (out : (Fin b → ZMod 2) → Finset (Clause V)) (cap : (Fin b → ZMod 2) → ℕ)
    (allowed : ∀ x, message H order pick x ∈ S)
    (lists : ∀ y ∈ S, (out y).card ≤ cap y ∧ ∀ cl ∈ out y, cl ∈ F ∧ cl.card ≤ w)
    (noRefutation : ¬ PCRefutable (cnfSystem F) (T + flat S + w * S.sup cap))
    (R h : ℕ) (ratio : 1 ≤ R) (μ : (V → Bool) → ℝ) (nonnegative : ∀ x, 0 ≤ μ x)
    (positive : 0 < ∑ x, μ x) (smooth : ∀ x v, μ x ≤ (R : ℝ) * μ (Function.update x v (!(x v))))
    (bad : Finset (V → Bool))
    (includes : ∀ x, (∀ cl ∈ out (message H order pick x), ClauseSat (asBools x) cl) → asBools x ∈ bad)
    (accurate : (2 : ℝ)^h * (∑ x ∈ bad, μ x) ≤ ∑ x, μ x) :
    h ≤ Nat.clog 2 (R+1) * (T + flat S + S.sup cap) := by
  classical
  obtain ⟨cells, origin, U, M, codim, partition, agrees⟩ := circuitPartition H shape order pick
  let offset i := message H order pick (origin i)
  let word i (x : V → ZMod 2) := offset i + M i (x-origin i)
  have rank (i) (hi : i ∈ cells) :
      Module.finrank (ZMod 2) (LinearMap.range ((M i).comp (U i).subtype)) ≤ flat S := by
    apply codeRank S (U i) (M i) (offset i)
    intro u hu
    have identity : origin i + u - origin i = u := by abel
    have fromCircuit := agrees i hi (origin i + u) (by rwa [identity])
    rw [identity] at fromCircuit
    rw [← fromCircuit]
    exact allowed _
  have codeAllowed i (hi : i ∈ cells) x (hx : x-origin i ∈ U i) : word i x ∈ S := by
    have eq : message H order pick x = word i x := agrees i hi x hx
    exact eq ▸ allowed x
  have width i (hi : i ∈ cells) x (hx : x-origin i ∈ U i) :
      ∀ cl ∈ out (word i x), cl ∈ F ∧ cl.card ≤ w := (lists _ (codeAllowed i hi x hx)).2
  have capacity i (hi : i ∈ cells) x (hx : x-origin i ∈ U i) : (out (word i x)).card ≤ S.sup cap :=
    (lists _ (codeAllowed i hi x hx)).1.trans (Finset.le_sup (codeAllowed i hi x hx))
  have fails : ¬ (∀ i ∈ cells, ∀ x, x-origin i ∈ U i →
      ∃ cl ∈ out (word i x), ¬ ClauseSat (asBools x) cl) := fun exactSearch =>
    noRefutation (ClauseSearchPC.refuteFromPiecewiseMessages F cells origin U offset M out
      T (flat S) w (S.sup cap) (fun i hi => (codim i hi).trans nonlinear) rank partition
        width capacity exactSearch)
  push Not at fails
  obtain ⟨i, hi, x, hx, sat⟩ := fails
  obtain ⟨W, dimension, staysBad⟩ :=
    ClauseSearchPC.cosetAroundFailure (origin i) x (U i) (M i) (out (word i x)) hx sat
  have allBad (z : V → ZMod 2) (hz : z-x ∈ W) : asBools z ∈ bad := by
    obtain ⟨inCell, wordSame, sat⟩ := staysBad z hz
    apply includes z
    rw [agrees i hi z inCell, wordSame]
    exact sat
  have estimate := accuracyLeCodimension W x R h ratio μ nonnegative positive smooth bad allBad accurate
  refine estimate.trans (Nat.mul_le_mul_left _ (dimension.trans ?_))
  exact Nat.add_le_add (Nat.add_le_add ((codim i hi).trans nonlinear) (rank i hi)) (capacity i hi x hx)

omit [Fintype V] [DecidableEq V] in
private theorem satisfiableSmallList (F : Set (Clause V)) (clauses : Finset (Clause V)) (w : ℕ)
    (width : ∀ cl ∈ clauses, cl ∈ F ∧ cl.card ≤ w)
    (noRefutation : ¬ PCRefutable (cnfSystem F) (w * clauses.card)) :
    ∃ x : V → Bool, ∀ cl ∈ clauses, ClauseSat x cl := by
  classical
  by_contra no
  have refuted := ClauseSearchPC.refuteFromIndicators F ({()} : Finset Unit)
    (fun _ => (1 : ClauseSearchPC.Poly V)) (fun _ => clauses) 0 w clauses.card
    (by simp) (fun _ _ => width) (fun _ _ => le_rfl) (by simp) (by
      intro _ _ x _
      have noInput : ¬ ∀ cl ∈ clauses, ClauseSat (asBools x) cl := fun yes => no ⟨_, yes⟩
      push Not at noInput
      obtain ⟨cl, mem, failed⟩ := noInput
      exact ⟨cl, mem, (ClauseSearchPC.clauseFalse cl x).mpr failed⟩)
  exact noRefutation (by simpa using refuted)

/-- Both list budgets give the lower half of the search tradeoff whenever
the CNF is known to have sufficiently high PC degree at small budgets. -/
theorem accuracyLeMinimumBudget {n b : ℕ} (F : Set (Clause V)) (H : Circuit)
    (shape : ∀ g ∈ H.gates, Shape g) (order : Fin n → V) (pick : Fin b → ℕ) (T w C size : ℕ)
    (widthPositive : 1 ≤ w) (constantPositive : 1 ≤ C) (nonlinear : nl H.gates ≤ T)
    (S : Finset (Fin b → ZMod 2)) (out : (Fin b → ZMod 2) → Finset (Clause V))
    (cap : (Fin b → ZMod 2) → ℕ) (allowed : ∀ x, message H order pick x ∈ S)
    (lists : ∀ y ∈ S, (out y).card ≤ cap y ∧ ∀ cl ∈ out y, cl ∈ F ∧ cl.card ≤ w)
    (degree : ∀ B, C*B < size → ¬ PCRefutable (cnfSystem F) (w*B))
    (R h : ℕ) (ratio : 1 ≤ R) (μ : (V → Bool) → ℝ) (nonnegative : ∀ x, 0 ≤ μ x)
    (positive : 0 < ∑ x, μ x) (smooth : ∀ x v, μ x ≤ (R : ℝ) * μ (Function.update x v (!(x v))))
    (bad : Finset (V → Bool))
    (includes : ∀ x, (∀ cl ∈ out (message H order pick (asField x)), ClauseSat x cl) → x ∈ bad)
    (accurate : (2 : ℝ)^h * (∑ x ∈ bad, μ x) ≤ ∑ x, μ x) :
    min (size * Nat.clog 2 (R+1)) h ≤ C * Nat.clog 2 (R+1) *
      min (∑ y ∈ S, cap y) (T + S.sup cap + flat S) := by
  classical
  let raw := ∑ y ∈ S, cap y
  let controlled := T + S.sup cap + flat S
  let B := min raw controlled
  let L := Nat.clog 2 (R+1)
  change min (size * L) h ≤ C * L * B
  by_cases large : size ≤ C * B
  · calc
      _ ≤ size * L := min_le_left _ _
      _ ≤ (C*B)*L := Nat.mul_le_mul_right _ large
      _ = _ := by ring
  have limited := degree B (Nat.lt_of_not_ge large)
  have hBudget : h ≤ L * B := by
    by_cases rawSmaller : raw ≤ controlled
    · have swap : B = raw := min_eq_left rawSmaller
      rw [swap] at limited ⊢
      let clauses := S.biUnion out
      have clauseWidth cl (mem : cl ∈ clauses) : cl ∈ F ∧ cl.card ≤ w := by
        obtain ⟨y, hy, hit⟩ := Finset.mem_biUnion.mp mem
        exact (lists y hy).2 cl hit
      have count : clauses.card ≤ raw := Finset.card_biUnion_le.trans
        (Finset.sum_le_sum (fun y hy => (lists y hy).1))
      have noList : ¬ PCRefutable (cnfSystem F) (w*clauses.card) := fun ref =>
        limited (ClauseSearchPC.Toolkit.pcDerivable_mono ref (Nat.mul_le_mul_left w count) subset_rfl)
      obtain ⟨x, sat⟩ := satisfiableSmallList F clauses w clauseWidth noList
      have allBad y (holds : ∀ cl ∈ clauses, ClauseSat y cl) : y ∈ bad :=
        includes y (fun cl mem => holds cl (Finset.mem_biUnion.mpr ⟨_, allowed (asField y), mem⟩))
      have consistent : SmoothClauseSearch.Smooth μ R := ⟨nonnegative, positive, smooth⟩
      exact (SmoothClauseSearch.accuracyLeUnion μ R h consistent clauses x sat bad allBad accurate).trans
        (Nat.mul_le_mul_left _ count)
    · have swap : B = controlled := min_eq_right (le_of_not_ge rawSmaller)
      rw [swap] at limited ⊢
      have degreeBound : T + flat S + w * S.sup cap ≤ w * controlled := calc
        _ ≤ w*(T+flat S) + w*S.sup cap := Nat.add_le_add_right
          (by simpa using Nat.mul_le_mul_right (T+flat S) widthPositive) _
        _ = _ := by dsimp [controlled]; ring
      have noControlled : ¬ PCRefutable (cnfSystem F) (T + flat S + w*S.sup cap) := fun ref =>
        limited (ClauseSearchPC.Toolkit.pcDerivable_mono ref degreeBound subset_rfl)
      have allBad z (holds : ∀ cl ∈ out (message H order pick z), ClauseSat (asBools z) cl) :
          asBools z ∈ bad := by
        apply includes
        have roundTrip : asField (asBools z) = z := boolEquiv.left_inv z
        rwa [roundTrip]
      have bound := accuracyLeNonlinearBudget F H shape order pick T w nonlinear S out cap allowed lists
        noControlled R h ratio μ nonnegative positive smooth bad allBad accurate
      exact bound.trans (by dsimp [controlled, L]; rw [add_right_comm T (flat S)])
  calc
    _ ≤ h := min_le_right _ _
    _ ≤ L*B := hBudget
    _ ≤ C*(L*B) := by simpa using Nat.mul_le_mul_right (L*B) constantPositive
    _ = _ := by ring

end ClauseSearchLower

#print axioms ClauseSearchLower.accuracyLeMinimumBudget
