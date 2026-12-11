import Mathlib

namespace ReversibleCodim

def majorityBit (a b c : Bool) : Bool := if a = b then a else c

def majorityWord {I : Type} (a b c : I → Bool) : I → Bool :=
  fun i => majorityBit (a i) (b i) (c i)

structure Lift (I P : Type) where
  input : I → Bool
  output : I → Bool
  left : P → Bool
  right : P → Bool

def Lift.phase {I P : Type} (x : Lift I P) : P → Bool := fun i => x.left i ^^ x.right i

def Lift.majority {I P : Type} (x y z : Lift I P) : Lift I P :=
  ⟨majorityWord x.input y.input z.input, majorityWord x.output y.output z.output,
    majorityWord x.left y.left z.left, majorityWord x.right y.right z.right⟩

private theorem pair_phase (a b c d e f : Bool) :
    (a ^^ b) = (c ^^ d) →
    (majorityBit a c e ^^ majorityBit b d f) = (if a = c then a ^^ b else e ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem Lift.majority_phase {I P : Type} (x y z : Lift I P) (same : x.phase = y.phase) :
    (x.majority y z).phase = fun i => if x.left i = y.left i then x.phase i else z.phase i :=
  funext fun i => pair_phase _ _ _ _ _ _ (congrFun same i)

/-- Starting with the first phase, two retractions replace it by the second
phase precisely at pairs on which the outer lifts differ and the inner lifts agree. -/
theorem Lift.twice_phase {I P : Type} (a b c d w : Lift I P)
    (outer : a.phase = b.phase) (inner : c.phase = d.phase) (start : w.phase = a.phase) :
    (a.majority b (c.majority d w)).phase = fun i =>
      if a.left i ≠ b.left i ∧ c.left i = d.left i then c.phase i else a.phase i := by
  rw [Lift.majority_phase _ _ _ outer, Lift.majority_phase _ _ _ inner, start]
  funext i
  by_cases ha : a.left i = b.left i <;> by_cases hc : c.left i = d.left i <;> simp [ha, hc]

private theorem twice_bit_ne (a b c d x y : Bool) :
    majorityBit a b (majorityBit c d x) ≠ majorityBit a b (majorityBit c d y) ↔
      a ≠ b ∧ c ≠ d ∧ x ≠ y := by
  by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [majorityBit, hab, hcd]

def differsExactlyAt {I : Type} (u v : I → Bool) (i : I) : Prop :=
  ∀ j, u j ≠ v j ↔ j = i

private theorem twice_word_eq {I : Type} (a b c d x y : I → Bool) (i : I)
    (one : differsExactlyAt x y i) :
    majorityWord a b (majorityWord c d x) = majorityWord a b (majorityWord c d y) ↔
      ¬ (a i ≠ b i ∧ c i ≠ d i) := by
  constructor
  · intro h hdiff
    exact (twice_bit_ne _ _ _ _ _ _).mpr ⟨hdiff.1, hdiff.2, (one i).mpr rfl⟩ (congrFun h i)
  · intro h
    funext j
    by_contra hd
    obtain ⟨hab, hcd, hxy⟩ := (twice_bit_ne _ _ _ _ _ _).mp hd
    have shape := (one j).mp hxy
    subst j
    exact h ⟨hab, hcd⟩

/-- At a promised reversible phase, double retraction keeps a datum on the
input side exactly when it keeps that datum on the output side. -/
theorem retained_coordinate_iff {I P : Type} (R : Set (Lift I P)) (Q : Set (P → Bool))
    (closed : ∀ x y z, x ∈ R → y ∈ R → z ∈ R → x.majority y z ∈ R)
    (reversible : ∀ x y, x ∈ R → y ∈ R → x.phase ∈ Q → x.phase = y.phase →
      (x.input = y.input ↔ x.output = y.output))
    (a b c d w z : Lift I P)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R) (hw : w ∈ R) (hz : z ∈ R)
    (outer : a.phase = b.phase) (inner : c.phase = d.phase)
    (startW : w.phase = a.phase) (startZ : z.phase = a.phase)
    (allowed : (fun i => if a.left i ≠ b.left i ∧ c.left i = d.left i then c.phase i else a.phase i) ∈ Q)
    (i j : I) (inputChanged : differsExactlyAt w.input z.input i)
    (outputChanged : differsExactlyAt w.output z.output j) :
    (a.input i ≠ b.input i ∧ c.input i ≠ d.input i) ↔
      (a.output j ≠ b.output j ∧ c.output j ≠ d.output j) := by
  let u := a.majority b (c.majority d w)
  let v := a.majority b (c.majority d z)
  have hu : u ∈ R := closed _ _ _ ha hb (closed _ _ _ hc hd hw)
  have hv : v ∈ R := closed _ _ _ ha hb (closed _ _ _ hc hd hz)
  have pu : u.phase ∈ Q := by rwa [Lift.twice_phase _ _ _ _ _ outer inner startW]
  have same : u.phase = v.phase := by
    rw [show u.phase = _ from Lift.twice_phase _ _ _ _ _ outer inner startW,
      show v.phase = _ from Lift.twice_phase _ _ _ _ _ outer inner startZ]
  have stateEq := twice_word_eq a.input b.input c.input d.input w.input z.input i inputChanged
  have outEq := twice_word_eq a.output b.output c.output d.output w.output z.output j outputChanged
  have link := stateEq.symm.trans ((reversible u v hu hv pu same).trans outEq)
  tauto

/-- Columns on a coordinate set on which every kernel vector vanishes are
linearly independent. -/
theorem kernel_coordinates_bound {F I V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (column : I → V) (s : Finset I)
    (kernel : ∀ g : I → F, (∑ i ∈ s, g i • column i) = 0 → ∀ i ∈ s, g i = 0) :
    s.card ≤ Module.finrank F V := by
  have h : LinearIndepOn F column s := linearIndepOn_finset_iff.mpr kernel
  simpa using h.fintype_card_le_finrank

private theorem singleton_escape_disjoint {P : Type} [DecidableEq P] (s t : Finset P)
    (singleton : s.card = 1) (escape : (s \ t).Nonempty) : Disjoint s t := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp singleton
  obtain ⟨y, hy⟩ := escape
  have hyx := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hy).1
  subst y
  simpa using (Finset.mem_sdiff.mp hy).2

/-- Two disjoint masks in either of two families cannot all escape each
other family's masks inside just three positions. -/
theorem four_positions_of_mutual_escape {P : Type} [DecidableEq P] (D E : Bool → Finset P)
    (disjointD : Disjoint (D false) (D true)) (disjointE : Disjoint (E false) (E true))
    (escapeD : ∀ i j, (D i \ E j).Nonempty) (escapeE : ∀ i j, (E i \ D j).Nonempty) :
    4 ≤ ((D false ∪ D true) ∪ (E false ∪ E true)).card := by
  by_contra! small
  have d0 : 0 < (D false).card := (Finset.card_pos.mpr ((escapeD false false).mono Finset.sdiff_subset))
  have d1 : 0 < (D true).card := (Finset.card_pos.mpr ((escapeD true false).mono Finset.sdiff_subset))
  have e0 : 0 < (E false).card := (Finset.card_pos.mpr ((escapeE false false).mono Finset.sdiff_subset))
  have e1 : 0 < (E true).card := (Finset.card_pos.mpr ((escapeE true false).mono Finset.sdiff_subset))
  have cardD := Finset.card_union_of_disjoint disjointD
  have cardE := Finset.card_union_of_disjoint disjointE
  have smallD := Finset.card_le_card (s := D false ∪ D true) (t := (D false ∪ D true) ∪ (E false ∪ E true))
    Finset.subset_union_left
  have oneD : ∃ i, (D i).card = 1 := by
    by_contra! h
    have h0 := h false
    have h1 := h true
    omega
  obtain ⟨i, di⟩ := oneD
  have diE : Disjoint (D i) (E false ∪ E true) :=
    Finset.disjoint_union_right.mpr ⟨singleton_escape_disjoint _ _ di (escapeD i false),
      singleton_escape_disjoint _ _ di (escapeD i true)⟩
  have dsub : D i ⊆ D false ∪ D true := by cases i <;> simp
  have hle := Finset.card_le_card (Finset.union_subset_union dsub (by rfl : E false ∪ E true ⊆ E false ∪ E true))
  have hcard := Finset.card_union_of_disjoint diE
  have oneE : ∀ j, (E j).card = 1 := by intro j; cases j <;> omega
  have allDisjoint : Disjoint (E false ∪ E true) (D false ∪ D true) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_union_right.mpr
        ⟨singleton_escape_disjoint _ _ (oneE false) (escapeE false false),
          singleton_escape_disjoint _ _ (oneE false) (escapeE false true)⟩,
      Finset.disjoint_union_right.mpr
        ⟨singleton_escape_disjoint _ _ (oneE true) (escapeE true false),
          singleton_escape_disjoint _ _ (oneE true) (escapeE true true)⟩⟩
  have finalCard := Finset.card_union_of_disjoint allDisjoint.symm
  omega

/-- A base lift and two single-bit changes at one phase. The raw pair masks
are disjoint when these lifts come from a signed-coordinate section. -/
structure SwapFrame (P : Type) (R : Set (Lift Bool P)) (swapped : Bool) where
  base : Lift Bool P
  toggle : Bool → Lift Bool P
  base_mem : base ∈ R
  toggle_mem : ∀ i, toggle i ∈ R
  samePhase : ∀ i, base.phase = (toggle i).phase
  inputDiff : ∀ i, differsExactlyAt base.input (toggle i).input i
  outputDiff : ∀ i, differsExactlyAt base.output (toggle i).output (i ^^ swapped)
  disjointMasks : ∀ i, ¬ (base.left i ≠ (toggle false).left i ∧ base.left i ≠ (toggle true).left i)

private theorem SwapFrame.escape {P : Type} {R : Set (Lift Bool P)} {Q : Set (P → Bool)} {v : Bool}
    (x : SwapFrame P R v) (y : SwapFrame P R (!v))
    (closed : ∀ a b c, a ∈ R → b ∈ R → c ∈ R → a.majority b c ∈ R)
    (reversible : ∀ a b, a ∈ R → b ∈ R → a.phase ∈ Q → a.phase = b.phase →
      (a.input = b.input ↔ a.output = b.output))
    (baseAllowed : x.base.phase ∈ Q) (i j : Bool) :
    ∃ l, x.base.left l ≠ (x.toggle i).left l ∧ y.base.left l = (y.toggle j).left l ∧
      x.base.phase l ≠ y.base.phase l := by
  by_contra missing
  have newPhase : (fun l => if x.base.left l ≠ (x.toggle i).left l ∧
      y.base.left l = (y.toggle j).left l then y.base.phase l else x.base.phase l) = x.base.phase := by
    funext l
    split_ifs with h
    · by_contra mismatch
      exact missing ⟨l, h.1, h.2, Ne.symm mismatch⟩
    · rfl
  have good := retained_coordinate_iff R Q closed reversible x.base (x.toggle i) y.base
    (y.toggle j) x.base (x.toggle i) x.base_mem (x.toggle_mem i) y.base_mem (y.toggle_mem j)
    x.base_mem (x.toggle_mem i) (x.samePhase i) (y.samePhase j) rfl (x.samePhase i).symm
    (newPhase.symm ▸ baseAllowed) i (i ^^ v) (x.inputDiff i) (x.outputDiff i)
  rw [x.inputDiff i i, y.inputDiff j i, x.outputDiff i (i ^^ v), y.outputDiff j (i ^^ v)] at good
  cases i <;> cases j <;> cases v <;> contradiction

/-- In a majority-closed reversible relation, a fixed-wire phase and a
swap phase differ at four or more raw phase positions. -/
theorem four_phase_differences_of_swap {P : Type} [Fintype P] [DecidableEq P]
    (R : Set (Lift Bool P)) (Q : Set (P → Bool))
    (closed : ∀ a b c, a ∈ R → b ∈ R → c ∈ R → a.majority b c ∈ R)
    (reversible : ∀ a b, a ∈ R → b ∈ R → a.phase ∈ Q → a.phase = b.phase →
      (a.input = b.input ↔ a.output = b.output))
    (x : SwapFrame P R false) (y : SwapFrame P R true)
    (hx : x.base.phase ∈ Q) (hy : y.base.phase ∈ Q) :
    4 ≤ (Finset.univ.filter fun l => x.base.phase l ≠ y.base.phase l).card := by
  let positions := Finset.univ.filter fun l => x.base.phase l ≠ y.base.phase l
  let D (i : Bool) := positions.filter fun l => x.base.left l ≠ (x.toggle i).left l
  let E (i : Bool) := positions.filter fun l => y.base.left l ≠ (y.toggle i).left l
  have disjD : Disjoint (D false) (D true) := Finset.disjoint_left.mpr fun l a b =>
    x.disjointMasks l ⟨(Finset.mem_filter.mp a).2, (Finset.mem_filter.mp b).2⟩
  have disjE : Disjoint (E false) (E true) := Finset.disjoint_left.mpr fun l a b =>
    y.disjointMasks l ⟨(Finset.mem_filter.mp a).2, (Finset.mem_filter.mp b).2⟩
  have escD : ∀ i j, (D i \ E j).Nonempty := by
    intro i j
    obtain ⟨l, dl, el, phases⟩ := x.escape y closed reversible hx i j
    exact ⟨l, by simp [D, E, positions, dl, el, phases]⟩
  have escE : ∀ i j, (E i \ D j).Nonempty := by
    intro i j
    obtain ⟨l, el, dl, phases⟩ := y.escape x closed reversible hy i j
    exact ⟨l, by simp [D, E, positions, dl, el, phases.symm]⟩
  have incl : (D false ∪ D true) ∪ (E false ∪ E true) ⊆ positions := by
    exact Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  exact (four_positions_of_mutual_escape D E disjD disjE escD escE).trans (Finset.card_le_card incl)

/-- If a two-CNF lift relation realizes every pair restriction of every
candidate word, its clauses allow the whole Boolean cube. -/
theorem full_cube_of_pair_patterns {I : Type} (R : Set (I → Bool))
    (clauses : Set ((I × Bool) × (I × Bool)))
    (definedBy : ∀ w, w ∈ R ↔ ∀ c ∈ clauses,
      w c.1.1 ≠ c.1.2 ∨ w c.2.1 ≠ c.2.2)
    (localLift : ∀ (w : I → Bool) i j,
      ∃ z ∈ R, z i = w i ∧ z j = w j) : ∀ w, w ∈ R := by
  intro w
  apply (definedBy w).mpr
  intro c hc
  obtain ⟨z, hz, h₁, h₂⟩ := localLift w c.1.1 c.2.1
  simpa only [h₁, h₂] using (definedBy z).mp hz c hc

end ReversibleCodim


namespace ReversibleCodim

theorem four_phase_differences_closed :
∀ (n : ℕ),
  let L := (Bool → Bool) × (Bool → Bool) × (Fin n → Bool) × (Fin n → Bool)
  let phase := fun (w : L) j => w.2.2.1 j ^^ w.2.2.2 j
  let maj := fun {ι : Type} (a b c : ι → Bool) j => if a j = b j then a j else c j
  let liftMaj := fun (a b c : L) =>
    (maj a.1 b.1 c.1, maj a.2.1 b.2.1 c.2.1,
      maj a.2.2.1 b.2.2.1 c.2.2.1, maj a.2.2.2 b.2.2.2 c.2.2.2)
  let frame := fun (R : L → Prop) (s : Bool) (a : L) (b : Bool → L) =>
    R a ∧ (∀ i, R (b i)) ∧ (∀ i, phase a = phase (b i)) ∧
    (∀ i j, a.1 j ≠ (b i).1 j ↔ j = i) ∧
    (∀ i j, a.2.1 j ≠ (b i).2.1 j ↔ j = (i ^^ s)) ∧
    (∀ l, ¬ (a.2.2.1 l ≠ (b false).2.2.1 l ∧ a.2.2.1 l ≠ (b true).2.2.1 l))
  ∀ (R : L → Prop) (Q : (Fin n → Bool) → Prop) (a b : L) (A B : Bool → L),
    (∀ x y z, R x → R y → R z → R (liftMaj x y z)) →
    (∀ x y, R x → R y → Q (phase x) → phase x = phase y →
      (x.1 = y.1 ↔ x.2.1 = y.2.1)) →
    frame R false a A → frame R true b B →
    Q (phase a) → Q (phase b) →
    4 ≤ (Finset.univ.filter fun j => phase a j ≠ phase b j).card := by
  intro n
  dsimp only
  intro R Q a b A B closed reversible fa fb ha hb
  let pack (w : (Bool → Bool) × (Bool → Bool) × (Fin n → Bool) × (Fin n → Bool)) :
      Lift Bool (Fin n) := ⟨w.1, w.2.1, w.2.2.1, w.2.2.2⟩
  let unpack (w : Lift Bool (Fin n)) := (w.input, w.output, w.left, w.right)
  let R' : Set (Lift Bool (Fin n)) := {w | R (unpack w)}
  let Q' : Set (Fin n → Bool) := {w | Q w}
  let f : SwapFrame (Fin n) R' false :=
    ⟨pack a, fun i => pack (A i), fa.1, fa.2.1, fa.2.2.1,
      fa.2.2.2.1, fa.2.2.2.2.1, fa.2.2.2.2.2⟩
  let g : SwapFrame (Fin n) R' true :=
    ⟨pack b, fun i => pack (B i), fb.1, fb.2.1, fb.2.2.1,
      fb.2.2.2.1, fb.2.2.2.2.1, fb.2.2.2.2.2⟩
  exact four_phase_differences_of_swap R' Q'
    (fun x y z => closed (unpack x) (unpack y) (unpack z))
    (fun x y => reversible (unpack x) (unpack y)) f g ha hb

end ReversibleCodim
