import PEqualNP.Defs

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

#print axioms SmoothClauseSearch.accuracyLeUnion
#print axioms SmoothClauseSearch.rowTestingAccuracy

namespace ClauseSearchUpper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Expanders PEqualNP.ProofComplexity

/-- Divide a finite set among labeled lists with the specified capacities.
Each element has a chosen list in which it is present. -/
theorem assignLists {A Y : Type} [DecidableEq A] [DecidableEq Y]
    (work : Finset A) (codes : Finset Y) (cap : Y → ℕ)
    (enough : work.card ≤ ∑ y ∈ codes, cap y) :
    ∃ (assign : work → Y) (out : Y → Finset A),
      (∀ a : work, assign a ∈ codes ∧ a.val ∈ out (assign a)) ∧
      (∀ y, out y ⊆ work) ∧ ∀ y ∈ codes, (out y).card ≤ cap y := by
  classical
  let Slots := Σ y : codes, Fin (cap y.val)
  have slotCount : Fintype.card Slots = ∑ y ∈ codes, cap y := by
    rw [Fintype.card_sigma]
    simp [Finset.sum_attach]
  obtain ⟨inject⟩ : Nonempty (work ↪ Slots) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, slotCount]
    exact enough)
  let assign (a : work) : Y := (inject a).1.val
  let selected (y : Y) := (Finset.univ : Finset work).filter (fun a => assign a = y)
  let out (y : Y) := (selected y).image Subtype.val
  refine ⟨assign, out, ?_, ?_, ?_⟩
  · intro a
    exact ⟨(inject a).1.property, Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
  · intro y a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact x.property
  · intro y hy
    let label : codes := ⟨y, hy⟩
    let Fiber := {s : Slots // s.1 = label}
    let equiv : Fiber ≃ Fin (cap y) :=
      { toFun := fun s => Fin.cast (congrArg (fun a : codes => cap a.val) s.property) s.val.2
        invFun := fun i => ⟨⟨label, i⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨z, j⟩, eq⟩
          change z = label at eq
          subst z
          rfl
        right_inv := by intro j; rfl }
    let into (a : selected y) : Fiber :=
      ⟨inject a.val, Subtype.ext (Finset.mem_filter.mp a.property).2⟩
    have one : Function.Injective into := by
      intro a b eq
      exact Subtype.ext (inject.injective (congrArg Subtype.val eq))
    have count := Fintype.card_le_of_injective into one
    rw [Fintype.card_coe, Fintype.card_congr equiv, Fintype.card_fin] at count
    exact Finset.card_image_le.trans count

/-- Encoding a constant word by selecting the two constant input wires
uses no gates. -/
theorem constantMessage {n b : ℕ} (space : 2 ≤ n) (word : Fin b → ZMod 2) :
    ∃ (H : Circuit) (pick : Fin b → Fin (n + H.size)),
      H.gates = [] ∧ ReadsBack n H ∧
      ∀ (inputs : List Bool), inputs.getD 0 true = false → inputs.getD 1 false = true →
        ∀ j, (((H.wires inputs).getD (pick j).val false).toNat : ZMod 2) = word j := by
  let H : Circuit := ⟨[], 0⟩
  let pick (j : Fin b) : Fin (n + H.size) := ⟨if word j = 1 then 1 else 0, by
    change (if word j = 1 then 1 else 0) < n
    split_ifs <;> omega⟩
  refine ⟨H, pick, rfl, ?_, ?_⟩
  · intro j hj
    simp [H] at hj
  · intro inputs zero one j
    have zeroAt : inputs.getD 0 false = false := by
      cases inputs with
      | nil => simp
      | cons x xs => simpa using zero
    have bits : word j = 0 ∨ word j = 1 := by
      generalize word j = w
      revert w
      decide
    change ((inputs.getD (if word j = 1 then 1 else 0) false).toNat : ZMod 2) = word j
    rcases bits with h | h
    · rw [h, if_neg (by decide : (0 : ZMod 2) ≠ 1), zeroAt]
      rfl
    · rw [h, if_pos rfl, one]
      rfl

def pigeonClause {m n : ℕ} (G : BipGraph m n) (i : Fin m) : Clause (GEdge G) :=
  Finset.univ.filter (fun l => l.1.1.1 = i ∧ l.2 = true)

/-- Every assignment violates a functional graph pigeonhole clause when
there are more pigeons than holes. -/
theorem graphViolation {m n : ℕ} (G : BipGraph m n) (deficit : n < m)
    (x : GEdge G → Bool) : ∃ cl ∈ funGraphPHP G, ¬ ClauseSat x cl := by
  classical
  by_contra no
  push Not at no
  have each (i : Fin m) : ∃ e : GEdge G, e.val.1 = i ∧ x e = true := by
    have sat := no (pigeonClause G i) (Or.inl (Or.inl ⟨i, rfl⟩))
    obtain ⟨l, mem, hit⟩ := sat
    obtain ⟨own, polarity⟩ := (Finset.mem_filter.mp mem).2
    exact ⟨l.1, own, hit.trans polarity⟩
  choose edge on assigned using each
  have injection : Function.Injective (fun i => (edge i).val.2) := by
    intro i j equal
    by_contra different
    have distinct : (edge i).val.1 ≠ (edge j).val.1 := by simpa [on] using different
    have sat := no ({(edge i, false), (edge j, false)} : Clause (GEdge G))
      (Or.inl (Or.inr ⟨edge i, edge j, equal, distinct, rfl⟩))
    obtain ⟨l, hit, value⟩ := sat
    rcases Finset.mem_insert.mp hit with rfl | hit
    · simp [assigned] at value
    · obtain rfl := Finset.mem_singleton.mp hit
      simp [assigned] at value
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_fin] at count
  omega

noncomputable def graphClauses {m n : ℕ} (G : BipGraph m n) : Finset (Clause (GEdge G)) := by
  classical
  exact Finset.univ.filter fun cl => cl ∈ funGraphPHP G

theorem memGraphClauses {m n : ℕ} (G : BipGraph m n) (cl : Clause (GEdge G)) :
    cl ∈ graphClauses G ↔ cl ∈ funGraphPHP G := by
  classical
  simp [graphClauses]

private def holeEdge {m n : ℕ} (G : BipGraph m n) (j : Fin n) (i : rightNbrs G j) : GEdge G :=
  ⟨(i.val, j), (Finset.mem_filter.mp i.property).2⟩

private def pigeonEdge {m n : ℕ} (G : BipGraph m n) (i : Fin m) (j : G i) : GEdge G :=
  ⟨(i, j.val), j.property⟩

theorem graphClauseCount {m n d : ℕ} (G : BipGraph m n) (left : LeftDegLe G d) (right : RightDegLe G d) :
    (graphClauses G).card ≤ m + n*(d*d) + m*(d*d) := by
  classical
  let H := Σ j : Fin n, rightNbrs G j × rightNbrs G j
  let P := Σ i : Fin m, G i × G i
  let pos := Finset.univ.image (pigeonClause G)
  let holes := (Finset.univ : Finset H).image fun a =>
    ({(holeEdge G a.1 a.2.1, false), (holeEdge G a.1 a.2.2, false)} : Clause (GEdge G))
  let functions := (Finset.univ : Finset P).image fun a =>
    ({(pigeonEdge G a.1 a.2.1, false), (pigeonEdge G a.1 a.2.2, false)} : Clause (GEdge G))
  have covered : graphClauses G ⊆ (pos ∪ holes) ∪ functions := by
    intro cl mem
    rcases (memGraphClauses G cl).mp mem with base | f
    · rcases base with p | h
      · obtain ⟨i, rfl⟩ := p
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · obtain ⟨⟨⟨p, j⟩, e⟩, ⟨⟨q, k⟩, e'⟩, (same : j = k), _, rfl⟩ := h
        subst k
        have e₁ : p ∈ rightNbrs G j := by simp [rightNbrs, e]
        have e₂ : q ∈ rightNbrs G j := by simp [rightNbrs, e']
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨j, ⟨p, e₁⟩, ⟨q, e₂⟩⟩, Finset.mem_univ _, rfl⟩))
    · obtain ⟨⟨⟨p, j⟩, e⟩, ⟨⟨q, k⟩, e'⟩, (same : p = q), _, rfl⟩ := f
      subst q
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨p, ⟨j, e⟩, ⟨k, e'⟩⟩, Finset.mem_univ _, rfl⟩)
  have posBound : pos.card ≤ m := Finset.card_image_le.trans_eq (by simp)
  have holeCount : Fintype.card H ≤ n*(d*d) := by
    dsimp [H]
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _j : Fin n, d*d := by
        apply Finset.sum_le_sum
        intro j _
        simpa using Nat.mul_le_mul (right j) (right j)
      _ = _ := by simp
  have functionCount : Fintype.card P ≤ m*(d*d) := by
    dsimp [P]
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : Fin m, d*d := by
        apply Finset.sum_le_sum
        intro i _
        simpa using Nat.mul_le_mul (left i) (left i)
      _ = _ := by simp
  have holeBound : holes.card ≤ n*(d*d) := Finset.card_image_le.trans (by simpa using holeCount)
  have functionBound : functions.card ≤ m*(d*d) := Finset.card_image_le.trans (by simpa using functionCount)
  calc
    _ ≤ ((pos ∪ holes) ∪ functions).card := Finset.card_le_card covered
    _ ≤ (pos ∪ holes).card + functions.card := Finset.card_union_le _ _
    _ ≤ (pos.card + holes.card) + functions.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add posBound holeBound) functionBound

end ClauseSearchUpper

#print axioms ClauseSearchUpper.assignLists
#print axioms ClauseSearchUpper.constantMessage
#print axioms ClauseSearchUpper.graphViolation
#print axioms ClauseSearchUpper.graphClauseCount

namespace ClauseSearchProgram

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

-- The wire-index and append lemmas follow L-meta-29780.
def wiresOf (gs : List Gate) (inputs : List Bool) : List Bool :=
  (⟨gs, 0⟩ : Circuit).wires inputs

lemma wiresOf_len (gs : List Gate) (x : List Bool) :
    (wiresOf gs x).length = x.length + gs.length := by
  unfold wiresOf Circuit.wires
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

lemma wiresOf_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresOf (gs1 ++ gs2) x = wiresOf gs2 (wiresOf gs1 x) := by
  unfold wiresOf Circuit.wires
  exact List.foldl_append

lemma wiresOf_getD_lt (gs : List Gate) (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (wiresOf gs x).getD i false = x.getD i false := by
  unfold wiresOf Circuit.wires
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (x ++ [g.op.eval (g.inputs.map fun idx => x.getD idx false)]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [ih _ hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma wiresOf_append_getD_lt (gs1 gs2 : List Gate) (x : List Bool) {i : ℕ}
    (hi : i < x.length + gs1.length) :
    (wiresOf (gs1 ++ gs2) x).getD i false = (wiresOf gs1 x).getD i false := by
  rw [wiresOf_append, wiresOf_getD_lt gs2 (wiresOf gs1 x) (by rw [wiresOf_len]; exact hi)]

lemma wiresOf_snoc_last (gs : List Gate) (g : Gate) (x : List Bool) :
    (wiresOf (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (wiresOf gs x).getD i false) := by
  rw [wiresOf_append]
  set w := wiresOf gs x
  have hlen : w.length = x.length + gs.length := wiresOf_len gs x
  change (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).getD (x.length + gs.length) false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show x.length + gs.length - w.length = 0 by omega]
  rfl

lemma wiresOf_snoc_last_eq {n : ℕ} (gs : List Gate) (g : Gate) (x : List Bool) (hx : x.length = n) :
    (wiresOf (gs ++ [g]) x).getD (n + gs.length) false =
      g.op.eval (g.inputs.map fun i => (wiresOf gs x).getD i false) := by
  have h := wiresOf_snoc_last gs g x
  rw [hx] at h
  exact h

lemma readsBack_append {n : ℕ} {gs1 gs2 : List Gate}
    (h1 : ReadsBack n ⟨gs1, 0⟩)
    (h2 : ∀ j < gs2.length, ∀ i ∈ (gs2.getD j ⟨.or, []⟩).inputs, i < n + gs1.length + j) :
    ReadsBack n ⟨gs1 ++ gs2, 0⟩ := by
  intro j hj i hi
  simp only [gateAt] at hi
  simp only [List.length_append] at hj
  by_cases hlt : j < gs1.length
  · have hget : (gs1 ++ gs2).getD j ⟨.or, []⟩ = gs1.getD j ⟨.or, []⟩ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [hget] at hi
    exact h1 j hlt i hi
  · have hge : gs1.length ≤ j := by omega
    have hget : (gs1 ++ gs2).getD j ⟨.or, []⟩ = gs2.getD (j - gs1.length) ⟨.or, []⟩ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
    rw [hget] at hi
    have := h2 (j - gs1.length) (by omega) i hi
    omega

def gateValue (w : List Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map fun i => w.getD i false)

theorem readBeforeAppend (u v : List Bool) {i : ℕ} (earlier : i < u.length) :
    (u ++ v).getD i false = u.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left earlier]

private theorem independentSuffix (gs : List Gate) (w : List Bool)
    (back : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < w.length) :
    wiresOf gs w = w ++ gs.map (gateValue w) := by
  induction gs generalizing w with
  | nil => simp [wiresOf, Circuit.wires]
  | cons g gs ih =>
    let new := w ++ [gateValue w g]
    have valueUnchanged : ∀ t ∈ gs, gateValue new t = gateValue w t := by
      intro t mem
      unfold gateValue
      congr 1
      exact List.map_congr_left (fun i hit => readBeforeAppend w _ (back t (List.mem_cons_of_mem _ mem) i hit))
    have staysEarlier : ∀ t ∈ gs, ∀ i ∈ t.inputs, i < new.length := by
      intro t mem i hit
      exact (back t (List.mem_cons_of_mem _ mem) i hit).trans_le (by simp [new])
    change wiresOf gs new = w ++ (g :: gs).map (gateValue w)
    rw [ih new staysEarlier, List.map_congr_left valueUnchanged]
    simp [new, List.append_assoc]

private theorem binaryField (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z
  decide

private theorem modOfCount (l : List Bool) :
    (((GateOp.mod 2).eval l).toNat : ZMod 2) = 1 + (l.count true : ZMod 2) := by
  change ((decide (l.count true % 2 = 0)).toNat : ZMod 2) = 1 + (l.count true : ZMod 2)
  rw [← ZMod.natCast_mod (l.count true) 2]
  rcases Nat.mod_two_eq_zero_or_one (l.count true) with h | h <;> rw [h] <;> decide

def selectedWires {m : ℕ} (idx : List (Fin m)) (coeff : Fin m → ZMod 2) (wire : Fin m → ℕ) : List ℕ :=
  idx.filterMap (fun i => if coeff i = 1 then some (wire i) else none)

private theorem selectedCount {m : ℕ} (idx : List (Fin m)) (coeff : Fin m → ZMod 2)
    (wire : Fin m → ℕ) (w : List Bool) :
    ((((selectedWires idx coeff wire).map (fun i => w.getD i false)).count true : ℕ) : ZMod 2) =
      (idx.map (fun i => coeff i * ((w.getD (wire i) false).toNat : ZMod 2))).sum := by
  induction idx with
  | nil => simp [selectedWires]
  | cons i idx ih =>
    rcases binaryField (coeff i) with zero | one
    · simpa [selectedWires, zero] using ih
    · have selected : selectedWires (i::idx) coeff wire = wire i :: selectedWires idx coeff wire := by
        simp [selectedWires, one]
      rw [selected, List.map_cons, List.map_cons, List.sum_cons, one, one_mul]
      cases w.getD (wire i) false <;> simpa [Nat.cast_add, add_comm] using ih

theorem sumListOfFinset {ι A : Type} [AddCommMonoid A] (s : Finset ι) (f : ι → A) :
    (s.toList.map f).sum = ∑ i ∈ s, f i := by
  change ((s.toList.map f : List A) : Multiset A).sum = _
  rw [← Multiset.map_coe, Finset.coe_toList]
  rfl

noncomputable def affineGate {m : ℕ} (β : ZMod 2) (coeff : Fin m → ZMod 2) (wire : Fin m → ℕ) : Gate :=
  ⟨.mod 2, (if β = 1 then [] else [1]) ++ selectedWires (Finset.univ.toList) coeff wire⟩

private theorem affineGateCorrect {m : ℕ} (β : ZMod 2) (coeff : Fin m → ZMod 2)
    (wire : Fin m → ℕ) (w : List Bool) (one : w.getD 1 false = true) :
    ((gateValue w (affineGate β coeff wire)).toNat : ZMod 2) =
      β + ∑ i, coeff i * ((w.getD (wire i) false).toNat : ZMod 2) := by
  change (((GateOp.mod 2).eval (((if β = 1 then [] else [1]) ++
        selectedWires (Finset.univ.toList) coeff wire).map (fun i => w.getD i false))).toNat : ZMod 2) = _
  rw [modOfCount]
  have body := selectedCount (Finset.univ.toList : List (Fin m)) coeff wire w
  rw [sumListOfFinset] at body
  rcases binaryField β with zero | high
  · simp only [zero, show (0 : ZMod 2) ≠ 1 by decide, ite_false, List.singleton_append,
      List.map_cons, one, List.count_cons, beq_self_eq_true, ite_true, Nat.cast_add, Nat.cast_one, body, zero_add]
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    calc
      _ = (1+1) + ∑ i, coeff i * ((w.getD (wire i) false).toNat : ZMod 2) := by ac_rfl
      _ = _ := by rw [two, zero_add]
  · simp only [high, ite_true, List.nil_append, body]

/-- Append arbitrary affine output bits on a fixed bank of earlier wires.
The added gates all have operation MOD 2. -/
theorem appendAffineEncoder {n m b : ℕ} (space : 2 ≤ n) (gs : List Gate)
    (reads : ReadsBack n ⟨gs, 0⟩) (wire : Fin m → Fin (n + gs.length))
    (offset : Fin b → ZMod 2) (coeff : Fin b → Fin m → ZMod 2) :
    ∃ (tail : List Gate) (pick : Fin b → Fin (n + (gs ++ tail).length)),
      ReadsBack n ⟨gs ++ tail, 0⟩ ∧ (∀ g ∈ tail, g.op = .mod 2) ∧
      ∀ (inputs : List Bool), inputs.length = n → inputs.getD 1 false = true → ∀ j,
        (((wiresOf (gs ++ tail) inputs).getD (pick j).val false).toNat : ZMod 2) =
          offset j + ∑ i, coeff j i * (((wiresOf gs inputs).getD (wire i).val false).toNat : ZMod 2) := by
  let gate (j : Fin b) := affineGate (offset j) (coeff j) (fun i => (wire i).val)
  let tail := List.ofFn gate
  let pick (j : Fin b) : Fin (n + (gs ++ tail).length) := ⟨n + gs.length + j.val, by
    simp only [List.length_append, tail, List.length_ofFn]
    omega⟩
  have below : ∀ g ∈ tail, ∀ i ∈ g.inputs, i < n + gs.length := by
    intro g mem i arg
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
    change i ∈ (if offset j = 1 then [] else [1]) ++
      selectedWires (Finset.univ.toList) (coeff j) (fun i => (wire i).val) at arg
    rcases List.mem_append.mp arg with constant | variableArg
    · split_ifs at constant <;> simp_all
      omega
    · obtain ⟨k, _, selected⟩ := List.mem_filterMap.mp variableArg
      by_cases h : coeff j k = 1
      · have eq : (wire k).val = i := by simpa only [h, ite_true, Option.some.injEq] using selected
        rw [← eq]
        exact (wire k).isLt
      · simp [h] at selected
  refine ⟨tail, pick, readsBack_append reads ?_, ?_, ?_⟩
  · intro j hj i mem
    have inTail : tail.getD j ⟨.or, []⟩ ∈ tail := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
    exact (below _ inTail _ mem).trans_le (Nat.le_add_right _ _)
  · intro g mem
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp mem
    rfl
  · intro inputs len one j
    let w := wiresOf gs inputs
    have wlen : w.length = n+gs.length := by simp [w, wiresOf_len, len]
    have wone : w.getD 1 false = true := (wiresOf_getD_lt gs inputs (by omega)).trans one
    have evaluate := independentSuffix tail w (by rw [wlen]; exact below)
    have atOutput : (wiresOf (gs ++ tail) inputs).getD (pick j).val false = gateValue w (gate j) := by
      rw [wiresOf_append, evaluate]
      change (w ++ tail.map (gateValue w)).getD (n+gs.length+j.val) false = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [wlen, Nat.add_sub_cancel_left, List.getElem?_map, tail, List.getElem?_ofFn, j.isLt, dite_true,
        Option.map_some, Option.getD_some]
    rw [atOutput]
    exact affineGateCorrect _ _ _ w wone

end ClauseSearchProgram

#print axioms ClauseSearchProgram.appendAffineEncoder

namespace ClauseSearchScanner

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover ClauseSearchProgram

def Shape (g : Gate) : Prop :=
  ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2) ∨ g.op = .mod 2 ∨
  (g.op = .not ∧ g.inputs.length = 1)

def Legal (n : ℕ) (gs : List Gate) : Prop := ReadsBack n ⟨gs, 0⟩ ∧ ∀ g ∈ gs, Shape g

def nonlinear (g : Gate) : Bool :=
  match g.op with
  | .and => true
  | .or => true
  | _ => false

def cost (gs : List Gate) : ℕ := gs.countP nonlinear

theorem emptyLegal (n : ℕ) : Legal n [] := by
  constructor <;> simp [ReadsBack]

theorem legalSnoc {n : ℕ} {gs : List Gate} {g : Gate} (ok : Legal n gs)
    (reads : ∀ i ∈ g.inputs, i < n+gs.length) (shape : Shape g) : Legal n (gs ++ [g]) := by
  refine ⟨readsBack_append ok.1 ?_, ?_⟩
  · intro j hj i hi
    have zero : j = 0 := by simp at hj; omega
    subst j
    exact (reads i (by simpa using hi)).trans_le (Nat.le_add_right _ _)
  · intro g' mem
    rcases List.mem_append.mp mem with old | new
    · exact ok.2 _ old
    · have eq : g' = g := List.mem_singleton.mp new
      rwa [eq]

theorem prefixValue {gs hs : List Gate} (extend : gs <+: hs)
    (inputs : List Bool) {i : ℕ} (before : i < inputs.length + gs.length) :
    (wiresOf hs inputs).getD i false = (wiresOf gs inputs).getD i false := by
  obtain ⟨tail, rfl⟩ := extend
  exact wiresOf_append_getD_lt _ _ _ before

private def literalFalseGate {n : ℕ} (lit : Fin n × Bool) : Gate :=
  ⟨.mod 2, lit.1.val :: (if lit.2 then [] else [1])⟩

private theorem literalFalseValue {n : ℕ} (lit : Fin n × Bool) (w : List Bool)
    (one : w.getD 1 false = true) :
    gateValue w (literalFalseGate lit) = !(w.getD lit.1.val false == lit.2) := by
  rcases lit with ⟨i, sign⟩
  cases sign with
  | false =>
    change decide (([w.getD i.val false, w.getD 1 false]).count true % 2 = 0) = !(w.getD i.val false == false)
    rw [one]
    cases w.getD i.val false <;> decide
  | true =>
    change decide (([w.getD i.val false]).count true % 2 = 0) = !(w.getD i.val false == true)
    cases w.getD i.val false <;> decide

def testLiterals {n : ℕ} (lits : List (Fin n × Bool)) (inputs : List Bool) : Bool :=
  lits.all (fun l => !(inputs.getD l.1.val false == l.2))

def conjoin (n : ℕ) : List (Fin n × Bool) → List Gate → ℕ → List Gate × ℕ
  | [], gs, a => (gs, a)
  | l :: ls, gs, a =>
    let k := n + gs.length
    let gates := (gs ++ [literalFalseGate l]) ++ [⟨.and, [a, k]⟩]
    conjoin n ls gates (k+1)

/-- Conjoin comparisons with a literal list, using one AND per literal.
The incoming accumulator and all earlier wires are preserved. -/
theorem conjoinCorrect {n : ℕ} (space : 2 ≤ n) (lits : List (Fin n × Bool))
    (gs : List Gate) (a : ℕ) (ok : Legal n gs) (earlier : a < n+gs.length) :
    let run := conjoin n lits gs a
    gs <+: run.1 ∧ Legal n run.1 ∧ run.2 < n+run.1.length ∧
      cost run.1 = cost gs + lits.length ∧
      ∀ (inputs : List Bool), inputs.length = n → inputs.getD 1 false = true →
        (wiresOf run.1 inputs).getD run.2 false =
          ((wiresOf gs inputs).getD a false && testLiterals lits inputs) := by
  induction lits generalizing gs a with
  | nil => simp [conjoin, ok, earlier, testLiterals]
  | cons l ls ih =>
    let k := n+gs.length
    let gate := literalFalseGate l
    let middle := gs ++ [gate]
    let out := middle ++ [⟨.and,[a,k]⟩]
    have middleLen : n+middle.length = k+1 := by simp [middle, k, Nat.add_assoc]
    have outLen : n+out.length = k+2 := by simp [out, middle, k, Nat.add_assoc]
    have canGate : ∀ i ∈ gate.inputs, i < n+gs.length := by
      intro i mem
      change i ∈ l.1.val :: (if l.2 then [] else [1]) at mem
      rcases List.mem_cons.mp mem with h | h
      · rw [h]
        exact l.1.isLt.trans_le (Nat.le_add_right _ _)
      · split_ifs at h <;> simp_all <;> omega
    have midOk : Legal n middle := legalSnoc ok canGate (Or.inr (Or.inl rfl))
    have andReads : ∀ i ∈ ([a,k] : List ℕ), i < n+middle.length := by
      intro i mem
      rw [List.mem_cons, List.mem_singleton] at mem
      rw [middleLen]
      rcases mem with rfl | rfl <;> omega
    have outOk : Legal n out := legalSnoc midOk andReads (Or.inl ⟨Or.inl rfl, rfl⟩)
    have outEarlier : k+1 < n+out.length := by omega
    have outPref : gs <+: out := (List.prefix_append gs [gate]).trans (List.prefix_append middle _)
    obtain ⟨extend, nextOk, field, budget, output⟩ := ih out (k+1) outOk outEarlier
    refine ⟨outPref.trans extend, nextOk, field, ?_, ?_⟩
    · change cost (conjoin n ls out (k+1)).1 = _
      rw [budget]
      simp [cost, out, middle, gate, literalFalseGate, nonlinear]
      omega
    · intro inputs len one
      have atOld : (wiresOf middle inputs).getD a false = (wiresOf gs inputs).getD a false :=
        wiresOf_append_getD_lt gs [gate] inputs (by omega)
      have atOne : (wiresOf gs inputs).getD 1 false = true :=
        (wiresOf_getD_lt gs inputs (by omega)).trans one
      have atVar : (wiresOf gs inputs).getD l.1.val false = inputs.getD l.1.val false :=
        wiresOf_getD_lt gs inputs (by rw [len]; exact l.1.isLt)
      have atK : (wiresOf middle inputs).getD k false = !(inputs.getD l.1.val false == l.2) := by
        rw [wiresOf_snoc_last_eq gs gate inputs len]
        change gateValue (wiresOf gs inputs) (literalFalseGate l) = _
        rw [literalFalseValue _ _ atOne, atVar]
      have atNew : (wiresOf out inputs).getD (k+1) false =
          ((wiresOf gs inputs).getD a false && !(inputs.getD l.1.val false == l.2)) := by
        rw [← middleLen, wiresOf_snoc_last_eq middle _ inputs len]
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, id_eq, List.all_nil,
          Bool.and_true, atOld, atK]
      change (wiresOf (conjoin n ls out (k+1)).1 inputs).getD (conjoin n ls out (k+1)).2 false = _
      rw [output inputs len one, atNew]
      simp [testLiterals, Bool.and_assoc]

private theorem gateValueAnd (w : List Bool) (a b : ℕ) :
    gateValue w ⟨.and, [a,b]⟩ = (w.getD a false && w.getD b false) := by
  simp only [gateValue, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    id_eq, Bool.and_true]

private theorem gateValueNot (w : List Bool) (a : ℕ) :
    gateValue w ⟨.not, [a]⟩ = !w.getD a false := rfl

def decision (n : ℕ) (lits : List (Fin n × Bool)) (gs : List Gate) (active : ℕ) : List Gate × ℕ × ℕ :=
  let tested := conjoin n lits gs 1
  let k := n+tested.1.length
  let selected := tested.1 ++ [⟨.and, [active, tested.2]⟩]
  let negate := selected ++ [⟨.not, [tested.2]⟩]
  let next := negate ++ [⟨.and, [active, k+1]⟩]
  (next, k+2, k)

private theorem decisionCorrect {n : ℕ} (space : 2 ≤ n) (lits : List (Fin n × Bool))
    (gs : List Gate) (active : ℕ) (ok : Legal n gs) (earlier : active < n+gs.length) :
    let run := decision n lits gs active
    gs <+: run.1 ∧ Legal n run.1 ∧ run.2.1 < n+run.1.length ∧ run.2.2 < n+run.1.length ∧
      cost run.1 = cost gs + (lits.length+2) ∧
      ∀ (inputs : List Bool), inputs.length = n → inputs.getD 1 false = true →
        (wiresOf run.1 inputs).getD run.2.1 false =
          ((wiresOf gs inputs).getD active false && !testLiterals lits inputs) ∧
        (wiresOf run.1 inputs).getD run.2.2 false =
          ((wiresOf gs inputs).getD active false && testLiterals lits inputs) := by
  let tested := conjoin n lits gs 1
  obtain ⟨p, testedOk, valid, testedCost, testValue⟩ := conjoinCorrect space lits gs 1 ok (by omega)
  change gs <+: tested.1 at p
  change Legal n tested.1 at testedOk
  let k := n+tested.1.length
  let selected := tested.1 ++ [⟨.and, [active, tested.2]⟩]
  let negate := selected ++ [⟨.not,[tested.2]⟩]
  let next := negate ++ [⟨.and,[active,k+1]⟩]
  have prefixLen := p.length_le
  have activeEarly : active < k := by dsimp [k]; omega
  have testedEarly : tested.2 < k := valid
  have selectedLen : n+selected.length = k+1 := by simp [selected, k, Nat.add_assoc]
  have negateLen : n+negate.length = k+2 := by
    simp only [negate, List.length_append, List.length_singleton]
    omega
  have nextLen : n+next.length = k+3 := by
    simp only [next, List.length_append, List.length_singleton]
    omega
  have selectedOk : Legal n selected := legalSnoc testedOk (by
      intro i hi; simp at hi
      rcases hi with rfl | rfl <;> assumption) (Or.inl ⟨Or.inl rfl, rfl⟩)
  have negateOk : Legal n negate := legalSnoc selectedOk (by
      intro i hi; obtain rfl := List.mem_singleton.mp hi
      rw [selectedLen]; omega) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have nextOk : Legal n next := legalSnoc negateOk (by
      intro i hi; simp at hi
      rw [negateLen]; rcases hi with rfl | rfl <;> omega) (Or.inl ⟨Or.inl rfl, rfl⟩)
  have p₁ : tested.1 <+: selected := List.prefix_append _ _
  have p₂ : selected <+: negate := List.prefix_append _ _
  have p₃ : negate <+: next := List.prefix_append _ _
  change gs <+: next ∧ Legal n next ∧ k+2 < n+next.length ∧ k < n+next.length ∧ _
  refine ⟨p.trans (p₁.trans (p₂.trans p₃)), nextOk, by omega, by omega, ?_, ?_⟩
  · change cost next = cost gs + (lits.length+2)
    change cost tested.1 = cost gs + lits.length at testedCost
    have more : cost next = cost tested.1 + 2 := by
      simp only [cost, next, negate, selected, List.countP_append]
      rfl
    rw [more, testedCost, Nat.add_assoc]
  · intro inputs len one
    have kept : (wiresOf tested.1 inputs).getD active false = (wiresOf gs inputs).getD active false :=
      prefixValue p inputs (by omega)
    have kValue : (wiresOf tested.1 inputs).getD tested.2 false = testLiterals lits inputs := by
      have actual := testValue inputs len one
      have start : (wiresOf gs inputs).getD 1 false = true :=
        (wiresOf_getD_lt gs inputs (by omega)).trans one
      change (wiresOf tested.1 inputs).getD tested.2 false = _ at actual
      simpa only [start, Bool.true_and] using actual
    have selectedValue : (wiresOf selected inputs).getD k false =
        ((wiresOf gs inputs).getD active false && testLiterals lits inputs) := by
      rw [wiresOf_snoc_last_eq tested.1 _ inputs len]
      change gateValue (wiresOf tested.1 inputs) ⟨.and, [active,tested.2]⟩ = _
      rw [gateValueAnd, kept, kValue]
    have negatedValue : (wiresOf negate inputs).getD (k+1) false = !testLiterals lits inputs := by
      rw [← selectedLen, wiresOf_snoc_last_eq selected _ inputs len]
      change gateValue (wiresOf selected inputs) ⟨.not,[tested.2]⟩ = _
      rw [gateValueNot, prefixValue p₁ inputs (by omega), kValue]
    have readyValue : (wiresOf next inputs).getD (k+2) false =
        ((wiresOf gs inputs).getD active false && !testLiterals lits inputs) := by
      rw [← negateLen, wiresOf_snoc_last_eq negate _ inputs len]
      change gateValue (wiresOf negate inputs) ⟨.and, [active,k+1]⟩ = _
      rw [gateValueAnd, prefixValue (p.trans (p₁.trans p₂)) inputs (by omega), negatedValue]
    change (wiresOf next inputs).getD (k+2) false = _ ∧ (wiresOf next inputs).getD k false = _
    exact ⟨readyValue, (prefixValue (p₂.trans p₃) inputs (by omega)).trans selectedValue⟩

def firstFlags : Bool → List Bool → List Bool
  | _, [] => []
  | active, v :: vs => (active && v) :: firstFlags (active && !v) vs

def scan (n : ℕ) : List (List (Fin n × Bool)) → List Gate → ℕ → List Gate × List ℕ
  | [], gs, _ => (gs, [])
  | t :: ts, gs, active =>
    let block := decision n t gs active
    let after := scan n ts block.1 block.2.1
    (after.1, block.2.2 :: after.2)

/-- Scan the tests in order with one flag for the first failed test. -/
theorem scanCorrect {n : ℕ} (space : 2 ≤ n) (tests : List (List (Fin n × Bool)))
    (gs : List Gate) (active : ℕ) (ok : Legal n gs) (earlier : active < n+gs.length) :
    let run := scan n tests gs active
    gs <+: run.1 ∧ Legal n run.1 ∧ run.2.length = tests.length ∧
      (∀ a ∈ run.2, a < n+run.1.length) ∧
      cost run.1 = cost gs + (tests.map (fun t => t.length+2)).sum ∧
      ∀ (inputs : List Bool), inputs.length = n → inputs.getD 1 false = true →
        run.2.map (fun i => (wiresOf run.1 inputs).getD i false) =
          firstFlags ((wiresOf gs inputs).getD active false) (tests.map (fun t => testLiterals t inputs)) := by
  induction tests generalizing gs active with
  | nil => simp [scan, ok, firstFlags]
  | cons t ts ih =>
    let block := decision n t gs active
    let after := scan n ts block.1 block.2.1
    obtain ⟨old, blockOk, next, selected, blockCost, values⟩ := decisionCorrect space t gs active ok earlier
    obtain ⟨extend, tailOk, len, allEarlier, tailCost, evalTail⟩ := ih block.1 block.2.1 blockOk next
    have grows := extend.length_le
    have finalLen : (scan n (t::ts) gs active).2.length = (t::ts).length := by
      change after.2.length+1 = ts.length+1
      exact congrArg (·+1) len
    refine ⟨old.trans extend, tailOk, finalLen, ?_, ?_, ?_⟩
    · intro a ha
      change a ∈ block.2.2 :: after.2 at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · change block.2.2 < n+block.1.length at selected
        change block.1.length ≤ after.1.length at grows
        change block.2.2 < n+after.1.length
        omega
      · exact allEarlier _ ha
    · change cost after.1 = _
      rw [tailCost, blockCost]
      simp [Nat.add_assoc]
    · intro inputs size one
      change (block.2.2 :: after.2).map (fun i => (wiresOf after.1 inputs).getD i false) = _
      have before : block.2.2 < inputs.length+block.1.length := by simpa only [size] using selected
      have kept := prefixValue extend inputs before
      obtain ⟨bActive, bFlag⟩ := values inputs size one
      rw [List.map_cons, kept, bFlag, evalTail inputs size one, bActive]
      rfl

private theorem flagsOff (values : List Bool) (i : ℕ) :
    (firstFlags false values).getD i false = false := by
  induction values generalizing i with
  | nil => cases i <;> rfl
  | cons v vs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem firstFlagsCases (values : List Bool) :
    (∀ i < values.length, values.getD i false = false ∧ (firstFlags true values).getD i false = false) ∨
    ∃ k < values.length, values.getD k false = true ∧
      ∀ i < values.length, (firstFlags true values).getD i false = decide (i = k) := by
  induction values with
  | nil => exact Or.inl (fun i h => (Nat.not_lt_zero _ h).elim)
  | cons v vs ih =>
    cases v with
    | true =>
      refine Or.inr ⟨0, by simp, rfl, ?_⟩
      intro i _
      cases i with
      | zero => rfl
      | succ i =>
        change (firstFlags false vs).getD i false = decide (i+1 = 0)
        exact (flagsOff _ _).trans (by simp)
    | false =>
      rcases ih with no | ⟨k, hk, fail, flags⟩
      · refine Or.inl (fun i h => ?_)
        cases i with
        | zero => exact ⟨rfl, rfl⟩
        | succ i => exact no i (by simpa using h)
      · refine Or.inr ⟨k+1, by simpa using hk, fail, ?_⟩
        intro i h
        cases i with
        | zero => simp [firstFlags]
        | succ i => simpa [firstFlags] using flags i (by simpa using h)

end ClauseSearchScanner

#print axioms ClauseSearchScanner.scanCorrect

namespace ClauseSearchRealize

open PEqualNP.CircuitLowerBounds PEqualNP.ProofComplexity PEqualNP.MetaComplexity.NestedCover
open ClauseSearchProgram ClauseSearchScanner

variable {V : Type} [Fintype V] [DecidableEq V] {e b : ℕ}

def inputs (order : V ≃ Fin e) (x : V → Bool) : List Bool :=
  [false,true] ++ List.ofFn (fun i : Fin e => x (order.symm i))

omit [Fintype V] [DecidableEq V] in
theorem inputsLength (order : V ≃ Fin e) (x : V → Bool) : (inputs order x).length = 2+e := by
  rw [inputs, List.length_append, List.length_ofFn]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem inputsOne (order : V ≃ Fin e) (x : V → Bool) : (inputs order x).getD 1 false = true := rfl

def inputWire (order : V ≃ Fin e) (v : V) : Fin (2+e) := ⟨2+(order v).val, by
  have := (order v).isLt
  omega⟩

theorem inputValue (order : V ≃ Fin e) (x : V → Bool) (v : V) :
    (inputs order x).getD (inputWire order v).val false = x v := by
  change ([false,true] ++ List.ofFn (fun i : Fin e => x (order.symm i))).getD (2+(order v).val) false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  have sub : 2 + (order v).val - [false,true].length = (order v).val := by simp
  rw [sub]
  simp [(order v).isLt]

noncomputable def clauseTest (order : V ≃ Fin e) (cl : Clause V) : List (Fin (2+e) × Bool) :=
  cl.toList.map (fun l => (inputWire order l.1, l.2))

omit [Fintype V] [DecidableEq V] in
theorem clauseTestWidth (order : V ≃ Fin e) (cl : Clause V) : (clauseTest order cl).length = cl.card := by
  simp [clauseTest]

theorem clauseTestCorrect (order : V ≃ Fin e) (cl : Clause V) (x : V → Bool) :
    testLiterals (clauseTest order cl) (inputs order x) = true ↔ ¬ ClauseSat x cl := by
  have bit (l : Literal V) : (!( (inputs order x).getD (inputWire order l.1).val false == l.2)) = true ↔
      x l.1 ≠ l.2 := by
    rw [inputValue]
    cases x l.1 <;> cases l.2 <;> decide
  constructor
  · intro value sat
    obtain ⟨l, mem, eq⟩ := sat
    have hit : (inputWire order l.1, l.2) ∈ clauseTest order cl :=
      List.mem_map.mpr ⟨l, Finset.mem_toList.mpr mem, rfl⟩
    exact ((bit l).mp (List.all_eq_true.mp value _ hit)) eq
  · intro noSat
    apply List.all_eq_true.mpr
    intro p mem
    obtain ⟨l, member, rfl⟩ := List.mem_map.mp mem
    exact (bit l).mpr (fun eq => noSat ⟨l, Finset.mem_toList.mp member, eq⟩)

def code (order : V ≃ Fin e) (H : Circuit) (pick : Fin b → Fin (2+e+H.size)) (x : V → Bool) :
    Fin b → ZMod 2 := fun j => ((H.wires (inputs order x)).getD (pick j).val false).toNat

/-- A circuit and decoder which detect all violations of a given test set.
The decoder can return extra clauses from the ambient formula. -/
def Compiled (order : V ≃ Fin e) (F : Set (Clause V)) (work : Finset (Clause V))
    (S : Finset (Fin b → ZMod 2)) (cap : (Fin b → ZMod 2) → ℕ) (T : ℕ) : Prop :=
  ∃ (H : Circuit) (pick : Fin b → Fin (2+e+H.size)) (out : (Fin b → ZMod 2) → Finset (Clause V)),
    ReadsBack (2+e) H ∧ (∀ g ∈ H.gates, Shape g) ∧ cost H.gates ≤ T ∧
    (∀ y ∈ S, (out y).card ≤ cap y ∧ ∀ cl ∈ out y, cl ∈ F) ∧
    ∀ x, code order H pick x ∈ S ∧
      ((∀ cl ∈ out (code order H pick x), ClauseSat x cl) → ∀ cl ∈ work, ClauseSat x cl)

theorem compileConstant (order : V ≃ Fin e) (F : Set (Clause V)) (work : Finset (Clause V))
    (subset : ∀ cl ∈ work, cl ∈ F) (S : Finset (Fin b → ZMod 2)) (cap : (Fin b → ZMod 2) → ℕ)
    (nonempty : S.Nonempty) (room : work.card ≤ S.sup cap) (T : ℕ) : Compiled order F work S cap T := by
  classical
  obtain ⟨word, allowed, capacity⟩ := Finset.exists_mem_eq_sup S nonempty cap
  obtain ⟨H, pick, empty, reads, hw⟩ := ClauseSearchUpper.constantMessage (n := 2+e) (by omega) word
  let out (y : Fin b → ZMod 2) := if y = word then work else ∅
  have fixed (x : V → Bool) : code order H pick x = word :=
    funext (hw (inputs order x) (by simp [inputs]) (inputsOne order x))
  refine ⟨H, pick, out, reads, ?_, ?_, ?_, ?_⟩
  · simp [empty]
  · simp [empty, cost]
  · intro y hy
    by_cases eq : y = word
    · subst y
      simpa [out, ← capacity] using And.intro room subset
    · simp [out, eq]
  · intro x
    rw [fixed]
    exact ⟨allowed, by simp [out]⟩

private theorem parityFree (gs : List Gate) (only : ∀ g ∈ gs, g.op = .mod 2) : cost gs = 0 := by
  unfold cost
  rw [List.countP_eq_zero]
  intro g hg
  simp [nonlinear, only g hg]

def variablesUsed (work : Finset (Clause V)) : Finset V :=
  work.biUnion (fun cl => cl.image Prod.fst)

private theorem variablesBound (work : Finset (Clause V)) (w : ℕ)
    (width : ∀ cl ∈ work, cl.card ≤ w) : (variablesUsed work).card ≤ w*work.card := by
  unfold variablesUsed
  calc
    _ ≤ ∑ cl ∈ work, (cl.image Prod.fst).card := Finset.card_biUnion_le
    _ ≤ ∑ _cl ∈ work, w := Finset.sum_le_sum (fun cl hc => Finset.card_image_le.trans (width cl hc))
    _ = _ := by simp [Nat.mul_comm]

private theorem satReplays (work : Finset (Clause V)) {x z : V → Bool}
    (agree : ∀ v ∈ variablesUsed work, x v = z v) {cl : Clause V} (mem : cl ∈ work)
    (sat : ClauseSat x cl) : ClauseSat z cl := by
  obtain ⟨l, hl, val⟩ := sat
  have relevant : l.1 ∈ variablesUsed work := Finset.mem_biUnion.mpr ⟨cl, mem, Finset.mem_image_of_mem _ hl⟩
  exact ⟨l, hl, (agree l.1 relevant).symm.trans val⟩

/-- If the code set contains a sufficiently large affine subspace, encode
all used input bits there and let the decoder select one violated clause. -/
theorem compileAffine (order : V ≃ Fin e) (F : Set (Clause V)) (work : Finset (Clause V))
    (subset : ∀ cl ∈ work, cl ∈ F) (w : ℕ) (width : ∀ cl ∈ work, cl.card ≤ w)
    (S : Finset (Fin b → ZMod 2)) (cap : (Fin b → ZMod 2) → ℕ)
    (positive : ∀ y ∈ S, 1 ≤ cap y) (U : Submodule (ZMod 2) (Fin b → ZMod 2))
    (origin : Fin b → ZMod 2) (allowed : ∀ u ∈ U, origin + u ∈ S)
    (room : w*work.card ≤ Module.finrank (ZMod 2) U) (T : ℕ) : Compiled order F work S cap T := by
  classical
  let vars := variablesUsed work
  let basis := Module.finBasis (ZMod 2) U
  obtain ⟨index⟩ : Nonempty (vars ↪ Fin (Module.finrank (ZMod 2) U)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_coe, Fintype.card_fin]
      exact (variablesBound work w width).trans room)
  let packed (x : V → Bool) : U := ∑ v : vars, ((x v.val).toNat : ZMod 2) • basis (index v)
  let word (x : V → Bool) := origin + (packed x).val
  have sameBits (x z : V → Bool) (same : word x = word z) (v : vars) : x v.val = z v.val := by
    have samePack : packed x = packed z := Subtype.ext (add_left_cancel same)
    have unpack (x : V → Bool) : basis.coord (index v) (packed x) = ((x v.val).toNat : ZMod 2) := by
      rw [show packed x = ∑ q : vars, ((x q.val).toNat : ZMod 2) • basis (index q) from rfl, map_sum]
      rw [Finset.sum_eq_single v]
      · simp [Module.Basis.coord_apply]
      · intro j _ diff
        have ne : index v ≠ index j := fun same => diff (index.injective same).symm
        simp [Module.Basis.coord_apply, Finsupp.single_apply, ne]
      · intro h
        exact (h (Finset.mem_univ v)).elim
    have bits := congrArg (basis.coord (index v)) samePack
    rw [unpack x, unpack z] at bits
    have injectiveBit : ∀ a z : Bool, (a.toNat : ZMod 2) = (z.toNat : ZMod 2) → a = z := by decide
    exact injectiveBit _ _ bits
  let idx := Fintype.equivFin vars
  let raw (i : Fin (Fintype.card vars)) : Fin (2+e+([ ] : List Gate).length) := inputWire order (idx.symm i).val
  let coeff (j : Fin b) (i : Fin (Fintype.card vars)) := (basis (index (idx.symm i))).val j
  obtain ⟨tail, pick, reads, only, eval⟩ := appendAffineEncoder (n := 2+e) (by omega) [] (emptyLegal _).1 raw origin coeff
  let H : Circuit := ⟨[]++tail,0⟩
  have encode (x : V → Bool) : code order H pick x = word x := by
    funext j
    have h := eval (inputs order x) (inputsLength order x) (inputsOne order x) j
    change code order H pick x j = origin j + ∑ i, coeff j i *
      (((inputs order x).getD (inputWire order (idx.symm i).val).val false).toNat : ZMod 2) at h
    rw [h]
    simp_rw [inputValue]
    change origin j + ∑ i, coeff j i * ((x (idx.symm i).val).toNat : ZMod 2) = origin j + (packed x).val j
    congr 1
    have right : (packed x).val j = ∑ v : vars, (basis (index v)).val j * ((x v.val).toNat : ZMod 2) := by
      simp [packed, Finset.sum_apply, mul_comm]
    rw [right]
    exact Equiv.sum_comp idx.symm (fun v : vars => (basis (index v)).val j * ((x v.val).toNat : ZMod 2))
  let bad (y : Fin b → ZMod 2) := ∃ cl ∈ work, ∃ x, word x = y ∧ ¬ ClauseSat x cl
  let out (y : Fin b → ZMod 2) := if h : bad y then {Classical.choose h} else ∅
  refine ⟨H, pick, out, reads, ?_, ?_, ?_, ?_⟩
  · intro g hg
    exact Or.inr (Or.inl (only g hg))
  · change cost tail ≤ T
    rw [parityFree tail only]
    exact Nat.zero_le _
  · intro y hy
    by_cases h : bad y
    · have one := positive y hy
      have inside := subset _ (Classical.choose_spec h).1
      simp [out, h, one, inside]
    · simp [out, h]
  · intro x
    rw [encode]
    refine ⟨allowed (packed x).val (packed x).property, ?_⟩
    intro sat cl member
    by_contra missing
    have someBad : bad (word x) := ⟨cl, member, x, rfl, missing⟩
    obtain ⟨inside, z, sameCode, falsified⟩ := Classical.choose_spec someBad
    have chosen : Classical.choose someBad ∈ out (word x) := by simp [out, someBad]
    exact falsified (satReplays work (fun v hv => sameBits x z sameCode.symm ⟨v,hv⟩) inside (sat _ chosen))

private theorem mappedEntry {A B : Type} (items : List A) (f : A → B) (i : Fin items.length) (d : B) :
    (items.map f).getD i.val d = f (items.get i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
  rfl

/-- Use a linear number of nonlinear gates to find the first violated
test and encode the label of its output list. -/
theorem compileNonlinear (order : V ≃ Fin e) (F : Set (Clause V)) (work : Finset (Clause V))
    (subset : ∀ cl ∈ work, cl ∈ F) (w : ℕ) (width : ∀ cl ∈ work, cl.card ≤ w)
    (S : Finset (Fin b → ZMod 2)) (cap : (Fin b → ZMod 2) → ℕ)
    (nonempty : S.Nonempty) (totalRoom : work.card ≤ ∑ y ∈ S, cap y)
    (T : ℕ) (gateRoom : (w+2)*work.card ≤ T) : Compiled order F work S cap T := by
  classical
  obtain ⟨startWord, startOK⟩ := nonempty
  obtain ⟨assign, out, assigns, inside, budgets⟩ := ClauseSearchUpper.assignLists work S cap totalRoom
  let items := work.toList
  let tests := items.map (clauseTest order)
  let run := scan (2+e) tests [] 1
  obtain ⟨_, legal, listLength, earlier, counted, eval⟩ :=
    scanCorrect (n := 2+e) (by omega) tests [] 1 (emptyLegal _) (by change 1 < 2+e; omega)
  have count : run.2.length = items.length := by simpa only [tests, List.length_map] using listLength
  let get (i : Fin items.length) : work := ⟨items.get i, Finset.mem_toList.mp (List.get_mem items i)⟩
  let atFlag (i : Fin items.length) : Fin run.2.length := Fin.cast count.symm i
  let wire (i : Fin items.length) : Fin (2+e+run.1.length) :=
    ⟨run.2.get (atFlag i), earlier _ (List.get_mem _ (atFlag i))⟩
  let target (i : Fin items.length) := assign (get i)
  let coeff (j : Fin b) (i : Fin items.length) := target i j - startWord j
  obtain ⟨tail, pick, reads, only, hCode⟩ :=
    appendAffineEncoder (n := 2+e) (by omega) run.1 legal.1 wire startWord coeff
  let H : Circuit := ⟨run.1++tail, 0⟩
  let bits (x : V → Bool) := tests.map (fun t => testLiterals t (inputs order x))
  have size (x : V → Bool) : (bits x).length = items.length := by simp [bits, tests]
  have fails (x : V → Bool) (i : Fin items.length) :
      (bits x).getD i.val false = true ↔ ¬ ClauseSat x (get i).val := by
    have h : (bits x).getD i.val false = testLiterals (clauseTest order (items.get i)) (inputs order x) := by
      dsimp [bits, tests]
      rw [List.map_map]
      exact mappedEntry items _ i false
    rw [h]
    exact clauseTestCorrect order _ x
  have flag (x : V → Bool) (i : Fin items.length) :
      (wiresOf run.1 (inputs order x)).getD (wire i).val false = (firstFlags true (bits x)).getD i.val false := by
    have h := eval (inputs order x) (inputsLength order x) (inputsOne order x)
    change run.2.map (fun a => (wiresOf run.1 (inputs order x)).getD a false) = firstFlags true (bits x) at h
    have value := congrArg (fun l : List Bool => l.getD (atFlag i).val false) h
    rw [mappedEntry run.2 _ (atFlag i) false] at value
    exact value
  have expands (x : V → Bool) (j : Fin b) : code order H pick x j = startWord j +
      ∑ i : Fin items.length, coeff j i * (((firstFlags true (bits x)).getD i.val false).toNat : ZMod 2) := by
    have h := hCode (inputs order x) (inputsLength order x) (inputsOne order x) j
    change code order H pick x j = _ at h
    simpa only [flag x] using h
  refine ⟨H, pick, out, reads, ?_, ?_, ?_, ?_⟩
  · intro g mem
    rcases List.mem_append.mp mem with mid | extra
    · exact legal.2 _ mid
    · exact Or.inr (Or.inl (only _ extra))
  · change cost (run.1++tail) ≤ T
    have firstCost : cost (run.1++tail) = cost run.1 := by
      have zero := parityFree tail only
      unfold cost at *
      rw [List.countP_append, zero, Nat.add_zero]
    rw [firstCost]
    have amount : (tests.map (fun t => t.length+2)).sum = ∑ cl ∈ work, ((clauseTest order cl).length+2) := by
      simpa only [tests, items, List.map_map, Function.comp_def] using
        sumListOfFinset work (fun cl => (clauseTest order cl).length+2)
    have bound : cost run.1 ≤ (w+2)*work.card := calc
      _ = ∑ cl ∈ work, ((clauseTest order cl).length+2) := by simpa [cost, amount] using counted
      _ ≤ ∑ _cl ∈ work, (w+2) := Finset.sum_le_sum (fun cl mem => by
        rw [clauseTestWidth]; exact Nat.add_le_add_right (width cl mem) _)
      _ = _ := by simp [Nat.mul_comm]
    exact bound.trans gateRoom
  · intro y mem
    exact ⟨budgets y mem, fun cl hit => subset _ (inside y hit)⟩
  · intro x
    rcases firstFlagsCases (bits x) with none | ⟨k, hk, selected, others⟩
    · have word : code order H pick x = startWord := by
        funext j
        rw [expands]
        have off (i : Fin items.length) : (firstFlags true (bits x)).getD i.val false = false :=
          (none i.val (by rw [size]; exact i.isLt)).2
        simp only [off, Bool.toNat_false, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
      refine ⟨word.symm ▸ startOK, fun _ cl hc => ?_⟩
      by_contra h
      obtain ⟨i, eq⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hc : cl ∈ items)
      have no : ¬ ClauseSat x (get i).val := by
        change ¬ ClauseSat x (items.get i)
        rw [eq]
        exact h
      have hit := (fails x i).mpr no
      exact Bool.noConfusion ((none i.val (by rw [size]; exact i.isLt)).1.symm.trans hit)
    · let q : Fin items.length := ⟨k, by rwa [size] at hk⟩
      have word : code order H pick x = target q := by
        funext j
        rw [expands, Finset.sum_eq_single q]
        · rw [others k hk]
          simp only [decide_true, Bool.toNat_true, Nat.cast_one, mul_one, coeff]
          abel
        · intro i _ diff
          have ne : i.val ≠ k := fun equal => diff (Fin.ext equal)
          rw [others i.val (by rw [size]; exact i.isLt)]
          simp [ne]
        · intro miss
          exact (miss (Finset.mem_univ q)).elim
      have violated : ¬ ClauseSat x (get q).val := (fails x q).mp selected
      rw [word]
      exact ⟨(assigns (get q)).1, fun sat => (violated (sat _ (assigns (get q)).2)).elim⟩

end ClauseSearchRealize

#print axioms ClauseSearchRealize.compileConstant
#print axioms ClauseSearchRealize.compileAffine
#print axioms ClauseSearchRealize.compileNonlinear

namespace ClauseSearchBudget

open PEqualNP.ProofComplexity PEqualNP.Expanders PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover
open ClauseSearchUpper ClauseSearchScanner ClauseSearchRealize

noncomputable def flatSize {b : ℕ} (S : Finset (Fin b → ZMod 2)) : ℕ :=
  sSup {k : ℕ | ∃ (U : Submodule (ZMod 2) (Fin b → ZMod 2)) (y : Fin b → ZMod 2),
    Module.finrank (ZMod 2) U = k ∧ ∀ u ∈ U, y + u ∈ S}

theorem flatAttained {b : ℕ} (S : Finset (Fin b → ZMod 2)) (nonempty : S.Nonempty) :
    ∃ (U : Submodule (ZMod 2) (Fin b → ZMod 2)) (y : Fin b → ZMod 2),
      Module.finrank (ZMod 2) U = flatSize S ∧ ∀ u ∈ U, y + u ∈ S := by
  let D : Set ℕ := {k | ∃ (U : Submodule (ZMod 2) (Fin b → ZMod 2)) (y : Fin b → ZMod 2),
    Module.finrank (ZMod 2) U = k ∧ ∀ u ∈ U, y + u ∈ S}
  have bounded : BddAbove D := by
    refine ⟨b, ?_⟩
    rintro k ⟨U, _, rfl, _⟩
    simpa using Submodule.finrank_le U
  have inhabited : D.Nonempty := by
    obtain ⟨y, mem⟩ := nonempty
    refine ⟨0, ⊥, y, by simp, ?_⟩
    intro u zero
    have eq : u = 0 := zero
    simpa [eq] using mem
  exact Nat.sSup_mem inhabited bounded

theorem compileFromBudget {V : Type} [Fintype V] [DecidableEq V] {e b : ℕ}
    (order : V ≃ Fin e) (F : Set (Clause V)) (work : Finset (Clause V))
    (subset : ∀ cl ∈ work, cl ∈ F) (w : ℕ) (width : ∀ cl ∈ work, cl.card ≤ w)
    (S : Finset (Fin b → ZMod 2)) (cap : (Fin b → ZMod 2) → ℕ)
    (nonempty : S.Nonempty) (positive : ∀ y ∈ S, 1 ≤ cap y) (T : ℕ)
    (budget : 3*((w+2)*work.card) ≤ min (∑ y ∈ S, cap y) (T+S.sup cap+flatSize S)) :
    Compiled order F work S cap T := by
  let price := (w+2)*work.card
  have combined := (le_min_iff.mp budget).2
  have lePrice : work.card ≤ price := by
    simpa using (Nat.mul_le_mul_right work.card (by omega : 1 ≤ w+2))
  have affineLe : w*work.card ≤ price := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  by_cases listRoom : work.card ≤ S.sup cap
  · exact compileConstant order F work subset S cap nonempty listRoom T
  by_cases wordRoom : w*work.card ≤ flatSize S
  · obtain ⟨U, origin, dimension, allowed⟩ := flatAttained S nonempty
    exact compileAffine order F work subset w width S cap positive U origin allowed (by rwa [dimension]) T
  have enoughGates : price ≤ T := by
    change 3*price ≤ T+S.sup cap+flatSize S at combined
    omega
  have enoughLists : work.card ≤ ∑ y ∈ S, cap y := by
    have sumBound : 3*price ≤ ∑ y ∈ S, cap y := (le_min_iff.mp budget).1
    omega
  exact compileNonlinear order F work subset w width S cap nonempty enoughLists T enoughGates

noncomputable def satisfyingTests {V : Type} [Fintype V] [DecidableEq V]
    (work : Finset (Clause V)) : Finset (V → Bool) := by
  classical
  exact Finset.univ.filter fun x => ∀ cl ∈ work, ClauseSat x cl

theorem memSatisfyingTests {V : Type} [Fintype V] [DecidableEq V]
    (work : Finset (Clause V)) (x : V → Bool) :
    x ∈ satisfyingTests work ↔ ∀ cl ∈ work, ClauseSat x cl := by
  classical
  simp [satisfyingTests]

def rowVariables {m n : ℕ} (G : BipGraph m n) (i : Fin m) : Finset (GEdge G) :=
  Finset.univ.filter (fun e => e.val.1 = i)

private theorem rowWidth {m n d : ℕ} (G : BipGraph m n) (left : LeftDegLe G d) (i : Fin m) :
    (rowVariables G i).card ≤ d := by
  apply le_trans _ (left i)
  apply Finset.card_le_card_of_injOn (fun e : GEdge G => e.val.2)
  · intro e mem
    have own : e.val.1 = i := (Finset.mem_filter.mp mem).2
    exact own ▸ e.property
  · intro a ha b hb same
    have p : a.val.1 = i := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have q : b.val.1 = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    exact Subtype.ext (Prod.ext (p.trans q.symm) same)

private theorem rowDisjoint {m n : ℕ} (G : BipGraph m n) {i j : Fin m} (distinct : i ≠ j) :
    Disjoint (rowVariables G i) (rowVariables G j) :=
  Finset.disjoint_left.mpr (fun _ a b => distinct
    ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2))

private theorem rowSat {m n : ℕ} (G : BipGraph m n) (i : Fin m) (x : GEdge G → Bool)
    (sat : ClauseSat x (pigeonClause G i)) : ∃ z ∈ rowVariables G i, x z = true := by
  obtain ⟨l, hit, value⟩ := sat
  obtain ⟨row, positive⟩ := (Finset.mem_filter.mp hit).2
  exact ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, row⟩, value.trans positive⟩

/-- The test set is either all clauses or a bank of disjoint pigeon rows.
Its size is linear in the requested search budget, and its failure mass
already meets the target on all smooth sources. -/
theorem graphTestSet {n d C : ℕ} (G : BipGraph (n+1) n) (positive : 1 ≤ n)
    (left : LeftDegLe G d) (right : RightDegLe G d) (scale : d ≤ C) (R h : ℕ) (ratio : 1 ≤ R) :
    ∃ work : Finset (Clause (GEdge G)),
      (∀ cl ∈ work, cl ∈ funGraphPHP G) ∧
      work.card ≤ (2+3*(d*d)) * min n ((R+1)^C*h) ∧
      ∀ μ : (GEdge G → Bool) → ℝ, SmoothClauseSearch.Smooth μ R →
        (2:ℝ)^h * (∑ x ∈ satisfyingTests work, μ x) ≤ ∑ x, μ x := by
  classical
  let q := (R+1)^C*h
  by_cases exactSearch : n ≤ q
  · refine ⟨graphClauses G, fun cl mem => (memGraphClauses _ _).mp mem, ?_, ?_⟩
    · change (graphClauses G).card ≤ (2+3*(d*d)) * min n q
      rw [min_eq_left exactSearch]
      have small : n+1 ≤ 2*n := by omega
      calc
        _ ≤ n+1+n*(d*d)+(n+1)*(d*d) := graphClauseCount G left right
        _ ≤ 2*n+n*(d*d)+(2*n)*(d*d) :=
          Nat.add_le_add (Nat.add_le_add_right small _) (Nat.mul_le_mul_right _ small)
        _ = _ := by ring
    · intro μ smooth
      have empty : satisfyingTests (graphClauses G) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x mem
        obtain ⟨cl, hf, fail⟩ := graphViolation G (by omega) x
        exact fail ((memSatisfyingTests _ _).mp mem _ ((memGraphClauses _ _).mpr hf))
      rw [empty]
      simpa using smooth.2.1.le
  · have short : q ≤ n+1 := by omega
    let rowId : Fin q → Fin (n+1) := Fin.castLE short
    let work := Finset.univ.image (fun i : Fin q => pigeonClause G (rowId i))
    let rows := List.ofFn (fun i : Fin q => rowVariables G (rowId i))
    refine ⟨work, ?_, ?_, ?_⟩
    · intro cl mem
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp mem
      exact Or.inl (Or.inl ⟨rowId i, rfl⟩)
    · change work.card ≤ (2+3*(d*d)) * min n q
      rw [min_eq_right (by omega : q ≤ n)]
      have enough : work.card ≤ q := Finset.card_image_le.trans_eq (by simp)
      exact enough.trans (by simpa using Nat.mul_le_mul_right q (by omega : 1 ≤ 2+3*(d*d)))
    · intro μ smooth
      have disjoint : rows.Pairwise Disjoint := by
        apply List.pairwise_ofFn.mpr
        intro i j lt
        exact rowDisjoint G (fun same => (ne_of_lt lt) (Fin.ext (congrArg Fin.val same)))
      have widths (row : Finset (GEdge G)) (mem : row ∈ rows) : row.card ≤ d := by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
        exact rowWidth G left (rowId i)
      have enough : (R+1)^d*h ≤ rows.length := by
        rw [show rows.length = q from List.length_ofFn]
        exact Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by omega) scale)
      have smaller : satisfyingTests work ⊆ SmoothClauseSearch.hitsEveryRow rows := by
        intro x mem
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro row inc
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp inc
        exact rowSat G (rowId i) x ((memSatisfyingTests _ _).mp mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have mass := Finset.sum_le_sum_of_subset_of_nonneg (f := μ) smaller (fun x _ _ => smooth.1 x)
      exact (mul_le_mul_of_nonneg_left mass (by positivity)).trans
        (SmoothClauseSearch.rowTestingAccuracy μ R d h smooth rows disjoint widths enough)

end ClauseSearchBudget

#print axioms ClauseSearchBudget.compileFromBudget
#print axioms ClauseSearchBudget.graphTestSet
