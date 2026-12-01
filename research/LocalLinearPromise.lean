import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.LocalLinearPromise

abbrev Word (n : ℕ) := Fin n → Bool

variable {k m : ℕ}

/-- Parity of the information coordinates in a row. The row may be empty and
repeated coordinates contribute with their multiplicity. -/
def rowParity (x : Word k) (row : List (Fin k)) : Bool :=
  row.foldl (fun current coordinate => current ^^ x coordinate) false

/-- Initial bit followed by all successive prefix parities. -/
def traceFrom (x : Word k) : (row : List (Fin k)) → Bool → Word (row.length + 1)
  | [], initial => fun _ => initial
  | coordinate :: rest, initial =>
    Fin.cases initial (traceFrom x rest (initial ^^ x coordinate))

@[simp] theorem traceFrom_start (x : Word k) (row : List (Fin k)) (initial : Bool) :
    traceFrom x row initial 0 = initial := by
  cases row <;> rfl

theorem traceFrom_step (x : Word k) (row : List (Fin k)) (initial : Bool)
    (i : Fin row.length) :
    traceFrom x row initial i.succ = (traceFrom x row initial i.castSucc ^^ x row[i.val]) := by
  induction row generalizing initial with
  | nil => exact i.elim0
  | cons coordinate rest ih =>
    refine Fin.cases (motive := fun j => traceFrom x (coordinate :: rest) initial j.succ =
      (traceFrom x (coordinate :: rest) initial j.castSucc ^^ x (coordinate :: rest)[j.val])) ?_ ?_ i
    · change traceFrom x rest (initial ^^ x coordinate) 0 = (initial ^^ x coordinate)
      exact traceFrom_start x rest _
    · intro j
      exact ih (initial ^^ x coordinate) j

theorem traceFrom_finish (x : Word k) (row : List (Fin k)) (initial : Bool) :
    traceFrom x row initial (Fin.last row.length) =
      row.foldl (fun current coordinate => current ^^ x coordinate) initial := by
  induction row generalizing initial with
  | nil => rfl
  | cons coordinate rest ih => exact ih (initial ^^ x coordinate)

/-- The initial, transition, and output tests use one, three, and two bits,
respectively. The list of indices is fixed in advance. -/
structure Checks (x : Word k) (row : List (Fin k)) (output : Bool)
    (trace : Word (row.length + 1)) : Prop where
  start : trace 0 = false
  step : ∀ i : Fin row.length, trace i.succ = (trace i.castSucc ^^ x row[i.val])
  finish : trace (Fin.last row.length) = output

theorem eq_traceFrom_of_checks (x : Word k) (row : List (Fin k)) (output : Bool)
    {trace : Word (row.length + 1)} (valid : Checks x row output trace) :
    trace = traceFrom x row false := by
  funext i
  induction i using Fin.induction with
  | zero => exact valid.start.trans (traceFrom_start x row false).symm
  | succ i ih => rw [valid.step i, traceFrom_step, ih]

theorem checks_traceFrom (x : Word k) (row : List (Fin k)) :
    Checks x row (rowParity x row) (traceFrom x row false) :=
  ⟨traceFrom_start x row false, traceFrom_step x row false, traceFrom_finish x row false⟩

theorem rowParity_eq_of_checks (x : Word k) (row : List (Fin k)) (output : Bool)
    {trace : Word (row.length + 1)} (valid : Checks x row output trace) :
    output = rowParity x row := by
  have eq := eq_traceFrom_of_checks x row output valid
  rw [← valid.finish, eq]
  exact traceFrom_finish x row false

theorem output_eq_iff_existsUnique_trace (x : Word k) (row : List (Fin k)) (output : Bool) :
    output = rowParity x row ↔ ∃! trace : Word (row.length + 1), Checks x row output trace := by
  constructor
  · rintro rfl
    exact ⟨traceFrom x row false, checks_traceFrom x row,
      fun _ valid => eq_traceFrom_of_checks x row _ valid⟩
  · rintro ⟨trace, valid, _⟩
    exact rowParity_eq_of_checks x row output valid

abbrev Traces (rows : Fin m → List (Fin k)) := (j : Fin m) → Word ((rows j).length + 1)

/-- A system of linear output requirements has exactly one family of local
prefix traces precisely when every supplied output bit is correct. -/
theorem outputs_eq_iff_existsUnique_traces (x : Word k) (rows : Fin m → List (Fin k))
    (output : Word m) :
    (∀ j, output j = rowParity x (rows j)) ↔
      ∃! trace : Traces rows, ∀ j, Checks x (rows j) (output j) (trace j) := by
  constructor
  · intro correct
    refine ⟨fun j => traceFrom x (rows j) false, ?_, ?_⟩
    · intro j
      rw [correct j]
      exact checks_traceFrom x (rows j)
    · intro trace valid
      funext j
      exact eq_traceFrom_of_checks x (rows j) (output j) (valid j)
  · rintro ⟨trace, valid, _⟩ j
    exact rowParity_eq_of_checks x (rows j) (output j) (valid j)

namespace Flow

abbrev Vec (I : Type*) := I → ZMod 2

variable {E V I : Type*} [Fintype E] [Fintype V] [DecidableEq V]

def pairing {J : Type*} [Fintype J] (coefficient value : Vec J) : ZMod 2 :=
  ∑ j, coefficient j * value j

/-- Each edge contributes its bit at each endpoint. Loops contribute twice. -/
def incidence (source target : E → V) (flow : Vec E) : Vec V :=
  fun v => ∑ e, ((if source e = v then 1 else 0) + (if target e = v then 1 else 0)) * flow e

def boundary (source target : E → V) (side : Vec V) : Vec E :=
  fun e => side (source e) + side (target e)

/-- Summing flow over the boundary of a side equals summing its vertex charges. -/
theorem pairing_boundary (source target : E → V) (side : Vec V) (flow : Vec E) :
    pairing (boundary source target side) flow = pairing side (incidence source target flow) := by
  unfold pairing incidence boundary
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [mul_add, add_mul, Finset.sum_add_distrib]

def incidenceMap (source target : E → V) : Vec E →ₗ[ZMod 2] Vec V where
  toFun := incidence source target
  map_add' f g := by
    funext v
    simp [incidence, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext v
    simp [incidence, Finset.mul_sum, mul_left_comm]

def pairingMap (weight : Vec E) : Module.Dual (ZMod 2) (Vec E) where
  toFun := pairing weight
  map_add' f g := by simp [pairing, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [pairing, Finset.mul_sum, mul_left_comm]

private theorem functional_eq_pairing {J : Type*} [Fintype J] [DecidableEq J]
    (f : Module.Dual (ZMod 2) (Vec J)) (z : Vec J) :
    f z = pairing (fun j => f (Pi.single j 1)) z := by
  have basis : (∑ j, z j • Pi.single j (1 : ZMod 2)) = z := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← basis]
  simp [pairing, mul_comm]

/-- The checks vanishing on every circulation are exactly the cut vectors.
The graph is given directly by its endpoint maps. -/
theorem exists_boundary_of_vanishing (source target : E → V) (weight : Vec E)
    (vanishes : ∀ f, incidence source target f = 0 → pairing weight f = 0) :
    ∃ side : Vec V, boundary source target side = weight := by
  classical
  let A := incidenceMap source target
  have annihilates : pairingMap weight ∈ (LinearMap.ker A).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro f inKer
    exact vanishes f (LinearMap.mem_ker.mp inKer)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at annihilates
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp annihilates
  let side : Vec V := fun v => f (Pi.single v 1)
  have evaluate (p : Vec E) : pairing (boundary source target side) p = pairing weight p := by
    rw [pairing_boundary, ← functional_eq_pairing]
    exact DFunLike.congr_fun hf p
  refine ⟨side, funext fun e => ?_⟩
  simpa [pairing, Pi.single_apply, mul_ite, eq_comm] using evaluate (Pi.single e 1)

def hammingWeight {J : Type*} [Fintype J] (x : Vec J) : ℕ :=
  (Finset.univ.filter fun j => x j ≠ 0).card

def opposite (side : Vec V) : Vec V := fun v => 1 + side v

private theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

def Joined (source target : E → V) (u v : V) : Prop :=
  ∃ edge, source edge = u ∧ target edge = v

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem constant_of_boundary_zero (source target : E → V)
    (connected : ∀ u v, Relation.EqvGen (Joined source target) u v)
    (side : Vec V) (zero : boundary source target side = 0) : ∃ value, ∀ v, side v = value := by
  have across (u v : V) (path : Relation.EqvGen (Joined source target) u v) : side u = side v := by
    induction path with
    | rel u v edge =>
      obtain ⟨e, hu, hv⟩ := edge
      have blank : side u + side v = 0 := by
        simpa [boundary, hu, hv] using congrFun zero e
      rcases bit_cases (side u) with a | a <;> rcases bit_cases (side v) with b | b <;>
        simp_all
    | refl _ => rfl
    | symm _ _ _ agree => exact agree.symm
    | trans _ _ _ _ _ first later => exact first.trans later
  rcases isEmpty_or_nonempty V with empty | nonempty
  · exact ⟨0, fun v => (empty.false v).elim⟩
  · obtain ⟨root⟩ := nonempty
    exact ⟨side root, fun v => across v root (connected v root)⟩

/-- The possible charge vectors of a connected graph are the even words. -/
theorem exists_incidence_iff_even (source target : E → V)
    (connected : ∀ u v, Relation.EqvGen (Joined source target) u v) (charge : Vec V) :
    (∃ flow, incidence source target flow = charge) ↔ ∑ v, charge v = 0 := by
  constructor
  · rintro ⟨flow, charges⟩
    have allVertices : boundary source target (fun _ => 1) = 0 := by
      funext e
      change (1 : ZMod 2) + 1 = 0
      decide
    have total := pairing_boundary source target (fun _ => 1) flow
    simpa [allVertices, charges, pairing] using total.symm
  · intro total
    by_contra absent
    let A := incidenceMap source target
    have outside : charge ∉ LinearMap.range A := fun ⟨flow, hf⟩ => absent ⟨flow, hf⟩
    obtain ⟨f, different, vanishes⟩ := Submodule.exists_le_ker_of_notMem outside
    let side : Vec V := fun v => f (Pi.single v 1)
    have certificate (flow : Vec E) : pairing (boundary source target side) flow = 0 := by
      rw [pairing_boundary, ← functional_eq_pairing]
      exact LinearMap.mem_ker.mp (vanishes ⟨flow, rfl⟩)
    have zeroCut : boundary source target side = 0 := by
      funext e
      classical
      simpa [pairing, Pi.single_apply, mul_ite, eq_comm] using certificate (Pi.single e 1)
    obtain ⟨value, constant⟩ := constant_of_boundary_zero source target connected side zeroCut
    have evaluation : f charge = 0 := by
      rw [functional_eq_pairing]
      change pairing side charge = 0
      simp only [pairing, constant]
      rw [← Finset.mul_sum, total, mul_zero]
    exact different evaluation

omit [Fintype E] [Fintype V] [DecidableEq V] in
@[simp] theorem boundary_opposite (source target : E → V) (side : Vec V) :
    boundary source target (opposite side) = boundary source target side := by
  funext e
  change (1 + side (source e)) + (1 + side (target e)) = side (source e) + side (target e)
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    _ = (1 + 1) + (side (source e) + side (target e)) := by abel
    _ = _ := by rw [two, zero_add]

omit [DecidableEq V] in
theorem hammingWeight_opposite (side : Vec V) :
    hammingWeight side + hammingWeight (opposite side) = Fintype.card V := by
  unfold hammingWeight
  have oppositeSupport : (Finset.univ.filter fun v => opposite side v ≠ 0) =
      (Finset.univ.filter fun v => ¬ side v ≠ 0) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (1 + side v ≠ 0) ↔ ¬ side v ≠ 0
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    rcases bit_cases (side v) with zero | one
    · simp [zero]
    · simp [one, two]
  rw [oppositeSupport, Finset.card_filter_add_card_filter_not, Finset.card_univ]

omit [Fintype E] [DecidableEq V] in
theorem exists_small_side (source target : E → V) (side : Vec V) :
    ∃ small : Vec V, boundary source target small = boundary source target side ∧
      2 * hammingWeight small ≤ Fintype.card V := by
  by_cases small : 2 * hammingWeight side ≤ Fintype.card V
  · exact ⟨side, rfl, small⟩
  · refine ⟨opposite side, boundary_opposite source target side, ?_⟩
    have complement := hammingWeight_opposite side
    omega

variable [Fintype I] [DecidableEq I]

def liftCoefficients (coordinate : V → I) (side : Vec V) : Vec I :=
  fun i => ∑ v, if coordinate v = i then side v else 0

omit [DecidableEq V] in
theorem pairing_liftCoefficients (coordinate : V → I) (side : Vec V) (x : Vec I) :
    pairing (liftCoefficients coordinate side) x = pairing side (x ∘ coordinate) := by
  unfold pairing liftCoefficients
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp [ite_mul, Function.comp_apply]

omit [DecidableEq V] in
theorem hammingWeight_liftCoefficients_le (coordinate : V → I) (side : Vec V) :
    hammingWeight (liftCoefficients coordinate side) ≤ hammingWeight side := by
  unfold hammingWeight
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := coordinate))
  intro i hi
  by_contra absent
  apply (Finset.mem_filter.mp hi).2
  apply Finset.sum_eq_zero
  intro v _
  split
  · rename_i hits
    by_contra nonzero
    exact absent (Finset.mem_image.mpr ⟨v, by simp [nonzero], hits⟩)
  · rfl

/-- If a graph has edge expansion at least `1 / expansionLoss`, one row of a
dual test can be transferred to the original coordinates at that weight loss.
The vanishing hypothesis holds for a dual test on an extension with a full
cycle space over every fixed assignment of raw coordinates. -/
theorem exists_rawCoefficients (source target : E → V) (coordinate : V → I)
    (weight : Vec E) (expansionLoss : ℕ)
    (expands : ∀ side, 2 * hammingWeight side ≤ Fintype.card V →
      hammingWeight side ≤ expansionLoss * hammingWeight (boundary source target side))
    (vanishes : ∀ f, incidence source target f = 0 → pairing weight f = 0) :
    ∃ rawWeight : Vec I, hammingWeight rawWeight ≤ expansionLoss * hammingWeight weight ∧
      ∀ x flow, incidence source target flow = x ∘ coordinate →
        pairing weight flow = pairing rawWeight x := by
  obtain ⟨side, identifies⟩ := exists_boundary_of_vanishing source target weight vanishes
  obtain ⟨small, sameCut, smallEnough⟩ := exists_small_side source target side
  rw [identifies] at sameCut
  refine ⟨liftCoefficients coordinate small, ?_, ?_⟩
  · have bound := expands small smallEnough
    rw [sameCut] at bound
    exact (hammingWeight_liftCoefficients_le coordinate small).trans bound
  · intro x flow charges
    rw [← sameCut, pairing_boundary, pairing_liftCoefficients, charges]

theorem hammingWeight_add_le (a b : Vec I) :
    hammingWeight (a + b) ≤ hammingWeight a + hammingWeight b := by
  unfold hammingWeight
  refine (Finset.card_le_card (t := (Finset.univ.filter fun i => a i ≠ 0) ∪
    (Finset.univ.filter fun i => b i ≠ 0)) ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
  contrapose! hi
  simp [hi.1, hi.2]

theorem hammingWeight_sum_le {R : Type*} (indices : Finset R) (coefficient : R → Vec I) :
    hammingWeight (∑ r ∈ indices, coefficient r) ≤ ∑ r ∈ indices, hammingWeight (coefficient r) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [hammingWeight]
  | @insert r indices fresh ih =>
    simp only [Finset.sum_insert fresh]
    exact (hammingWeight_add_le _ _).trans (Nat.add_le_add_left ih _)

omit [DecidableEq I] in
theorem pairing_add (a b x : Vec I) : pairing (a + b) x = pairing a x + pairing b x := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

omit [DecidableEq I] in
theorem pairing_sum {R : Type*} [Fintype R] (coefficient : R → Vec I) (x : Vec I) :
    pairing (∑ r, coefficient r) x = ∑ r, pairing (coefficient r) x := by
  simp only [pairing, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Independent row gadgets can be eliminated from a dual test while preserving
its value and increasing its weight by at most the common expansion loss. -/
theorem exists_rawCoefficients_rows {R : Type*} [Fintype R] (Vertex Edge : R → Type*)
    [∀ r, Fintype (Vertex r)] [∀ r, Fintype (Edge r)] [∀ r, DecidableEq (Vertex r)]
    (source target : (r : R) → Edge r → Vertex r) (coordinate : (r : R) → Vertex r → I)
    (raw : Vec I) (weight : (r : R) → Vec (Edge r)) (expansionLoss : ℕ)
    (expands : ∀ r side, 2 * hammingWeight side ≤ Fintype.card (Vertex r) →
      hammingWeight side ≤ expansionLoss * hammingWeight (boundary (source r) (target r) side))
    (vanishes : ∀ r f, incidence (source r) (target r) f = 0 → pairing (weight r) f = 0) :
    ∃ rawWeight : Vec I,
      hammingWeight rawWeight ≤ hammingWeight raw + expansionLoss * ∑ r, hammingWeight (weight r) ∧
      ∀ (x : Vec I) (flow : (r : R) → Vec (Edge r)),
        (∀ r, incidence (source r) (target r) (flow r) = x ∘ coordinate r) →
        pairing raw x + ∑ r, pairing (weight r) (flow r) = pairing rawWeight x := by
  have each r := exists_rawCoefficients (source r) (target r) (coordinate r)
    (weight r) expansionLoss (expands r) (vanishes r)
  choose coefficient size valid using each
  refine ⟨raw + ∑ r, coefficient r, ?_, ?_⟩
  · apply (hammingWeight_add_le _ _).trans
    apply Nat.add_le_add_left
    apply (hammingWeight_sum_le Finset.univ coefficient).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => size r
  · intro x flow charges
    rw [pairing_add, pairing_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ => valid r x (flow r) (charges r)

/-- If an extended linear test represents a raw coset bit on every consistent
flow, it in particular vanishes on each row's cycle space. -/
theorem exists_rawCoefficients_of_represents {R : Type*} [Fintype R] (Vertex Edge : R → Type*)
    [∀ r, Fintype (Vertex r)] [∀ r, Fintype (Edge r)] [∀ r, DecidableEq (Vertex r)]
    (source target : (r : R) → Edge r → Vertex r) (coordinate : (r : R) → Vertex r → I)
    (raw : Vec I) (weight : (r : R) → Vec (Edge r)) (expansionLoss : ℕ)
    (expands : ∀ r side, 2 * hammingWeight side ≤ Fintype.card (Vertex r) →
      hammingWeight side ≤ expansionLoss * hammingWeight (boundary (source r) (target r) side))
    (cosetBit : Vec I → ZMod 2) (atZero : cosetBit 0 = 0)
    (represents : ∀ (x : Vec I) (flow : (r : R) → Vec (Edge r)),
      (∀ r, incidence (source r) (target r) (flow r) = x ∘ coordinate r) →
      pairing raw x + ∑ r, pairing (weight r) (flow r) = cosetBit x) :
    ∃ rawWeight : Vec I,
      hammingWeight rawWeight ≤ hammingWeight raw + expansionLoss * ∑ r, hammingWeight (weight r) ∧
      ∀ (x : Vec I), (∃ flow : (r : R) → Vec (Edge r),
        ∀ r, incidence (source r) (target r) (flow r) = x ∘ coordinate r) →
        pairing rawWeight x = cosetBit x := by
  classical
  have vanishes (r : R) (flow : Vec (Edge r))
      (zero : incidence (source r) (target r) flow = 0) : pairing (weight r) flow = 0 := by
    let isolated (j : R) : Vec (Edge j) := if same : j = r then same.symm ▸ flow else 0
    have selected : isolated r = flow := by simp [isolated]
    have ignored (j : R) (other : j ≠ r) : isolated j = 0 := by simp [isolated, other]
    have valid (j : R) : incidence (source j) (target j) (isolated j) = (0 : Vec I) ∘ coordinate j := by
      change incidence (source j) (target j) (isolated j) = 0
      by_cases same : j = r
      · subst j
        rwa [selected]
      · rw [ignored _ same]
        exact (incidenceMap (source j) (target j)).map_zero
    have term : (∑ j, pairing (weight j) (isolated j)) = pairing (weight r) flow := by
      rw [Finset.sum_eq_single r]
      · rw [selected]
      · intro j _ other
        simp [ignored j other, pairing]
      · simp
    have test := represents 0 isolated valid
    rw [atZero, term] at test
    simpa [pairing] using test
  obtain ⟨rawWeight, bound, agrees⟩ := exists_rawCoefficients_rows Vertex Edge source target
    coordinate raw weight expansionLoss expands vanishes
  refine ⟨rawWeight, bound, ?_⟩
  rintro x ⟨flow, valid⟩
  exact (agrees x flow valid).symm.trans (represents x flow valid)

end Flow

end PEqualNP.ResolutionCover.SliceComparator.LocalLinearPromise
