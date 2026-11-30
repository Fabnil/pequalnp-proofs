import MaxAffinePaths
import BooleanCliqueProbe

namespace PEqualNP.ResolutionCover.ExplicitReal.MaxAffineInputRails

open RationalSimulation (DescriptionBound)
open BoundedComplement (sum_prefix_step sum_suffix_step sum_erase_eq_prefix_add_suffix)
open scoped BigOperators

def budget (n : ℕ) : ℕ := 11*n+3

structure Rails (V : Type) [Fintype V] (k : ℕ) where
  s : ℕ
  C : Circuit V s
  pos : V → Fin s
  neg : V → Fin s
  zero : Fin s
  one : Fin s
  shape : BinaryMaxAffine C
  description : DescriptionBound C (budget (Fintype.card V))
  parameters_small : ∀ a ∈ C.parameters, a.den = 1 ∧ a.num.natAbs ≤ k+2
  unit_coefficients : ∀ (g : Fin s) (a : ℚ) (terms : List (Fin g.val × Weight)),
    C.gates g = .affine a terms → ∀ term ∈ terms, term.2.val = 1
  eval_pos : ∀ w v, eval C w (pos v) = w v-1
  eval_neg : ∀ w, (∑ v, w v) = (k:ℝ) → ∀ v, eval C w (neg v) = 2-w v
  eval_zero : ∀ w, eval C w zero = 0
  eval_one : ∀ w, eval C w one = 1

private abbrev lastWidth (n : ℕ) := 1+(n+n)
private abbrev rightWidth (n : ℕ) := (n+1)+lastWidth n
private abbrev leftWidth (n : ℕ) := (n+1)+rightWidth n
private abbrev width (n : ℕ) := n+leftWidth n

private abbrev leftIndex (n j : ℕ) := n+j
private abbrev rightIndex (n j : ℕ) := n+(n+1+j)
private abbrev lastIndex (n j : ℕ) := n+(n+1+(n+1+j))

private abbrev rawLoc {n : ℕ} (i : Fin n) : Fin (width n) := i.castAdd (leftWidth n)
private abbrev leftLoc {n : ℕ} (i : Fin (n+1)) : Fin (width n) :=
  Fin.natAdd n (i.castAdd (rightWidth n))
private abbrev rightLoc {n : ℕ} (i : Fin (n+1)) : Fin (width n) :=
  Fin.natAdd n (Fin.natAdd (n+1) (i.castAdd (lastWidth n)))
private abbrev lastLoc {n : ℕ} (i : Fin (lastWidth n)) : Fin (width n) :=
  Fin.natAdd n (Fin.natAdd (n+1) (Fin.natAdd (n+1) i))

private abbrev zeroLoc (n : ℕ) : Fin (width n) := leftLoc (0 : Fin (n+1))
private abbrev oneLoc (n : ℕ) : Fin (width n) := lastLoc ((0 : Fin 1).castAdd (n+n))
private abbrev posLoc {n : ℕ} (i : Fin n) : Fin (width n) := lastLoc (Fin.natAdd 1 (i.castAdd n))
private abbrev negLoc {n : ℕ} (i : Fin n) : Fin (width n) := lastLoc (Fin.natAdd 1 (Fin.natAdd n i))

variable {V : Type} {n : ℕ}

private def leftGate (n : ℕ) (j : Fin (n+1)) : Gate V (leftIndex n j.val) :=
  if h : j.val = 0 then .affine 0 []
  else .affine 0
    [(⟨leftIndex n (j.val-1), by dsimp [leftIndex]; omega⟩, unitWeight),
      (⟨j.val-1, by dsimp [leftIndex]; omega⟩, unitWeight)]

private def rightGate (n : ℕ) (j : Fin (n+1)) : Gate V (rightIndex n j.val) :=
  if h : j.val = 0 then .affine 0 []
  else .affine 0
    [(⟨rightIndex n (j.val-1), by dsimp [rightIndex]; omega⟩, unitWeight),
      (⟨n-j.val, by dsimp [rightIndex]; omega⟩, unitWeight)]

private def bias (k : ℕ) : ℚ := ((2-(k:ℤ):ℤ):ℚ)

private theorem bias_real (k : ℕ) : (bias k : ℝ) = 2-(k:ℝ) := by norm_num [bias]

private def oneGate (n : ℕ) (j : Fin 1) : Gate V (lastIndex n j.val) := .affine 1 []

private def posGate (n : ℕ) (i : Fin n) : Gate V (lastIndex n (1+i.val)) :=
  .affine (-1) [(⟨i.val, by dsimp [lastIndex]; omega⟩, unitWeight)]

private def negGate (n k : ℕ) (i : Fin n) : Gate V (lastIndex n (1+(n+i.val))) :=
  .affine (bias k)
    [(⟨leftIndex n i.val, by dsimp [leftIndex, lastIndex]; omega⟩, unitWeight),
      (⟨rightIndex n (n-(i.val+1)), by dsimp [rightIndex, lastIndex]; omega⟩, unitWeight)]

private def circuit (inputAt : Fin n → V) (k : ℕ) : Circuit V (width n) where
  gates := Fin.addCases (motive := fun i => Gate V i.val) (fun i => .input (inputAt i))
    (Fin.addCases (motive := fun j => Gate V (leftIndex n j.val)) (leftGate n)
      (Fin.addCases (motive := fun j => Gate V (rightIndex n j.val)) (rightGate n)
        (Fin.addCases (motive := fun j => Gate V (lastIndex n j.val)) (oneGate n)
          (Fin.addCases (motive := fun j => Gate V (lastIndex n (1+j.val))) (posGate n) (negGate n k)))))
  output := zeroLoc n

variable (inputAt : Fin n → V) (k : ℕ)

private theorem gate_raw (i : Fin n) : (circuit inputAt k).gates (rawLoc i) = .input (inputAt i) := by
  simp only [circuit, rawLoc, Fin.addCases_left]

private theorem gate_left (i : Fin (n+1)) : (circuit inputAt k).gates (leftLoc i) = leftGate n i := by
  simp only [circuit, leftLoc, Fin.addCases_left, Fin.addCases_right]

private theorem gate_right (i : Fin (n+1)) : (circuit inputAt k).gates (rightLoc i) = rightGate n i := by
  simp only [circuit, rightLoc, Fin.addCases_left, Fin.addCases_right]

private theorem gate_one : (circuit inputAt k).gates (oneLoc n) = oneGate n 0 := by
  simp only [circuit, oneLoc, lastLoc, Fin.addCases_left, Fin.addCases_right]

private theorem gate_pos (i : Fin n) : (circuit inputAt k).gates (posLoc i) = posGate n i := by
  simp only [circuit, posLoc, lastLoc, Fin.addCases_left, Fin.addCases_right]

private theorem gate_neg (i : Fin n) : (circuit inputAt k).gates (negLoc i) = negGate n k i := by
  simp only [circuit, negLoc, lastLoc, Fin.addCases_right]

private theorem eval_raw (w : V → ℝ) (i : Fin n) :
    eval (circuit inputAt k) w (rawLoc i) = w (inputAt i) := by
  rw [eval, gate_raw]

private theorem eval_left (w : V → ℝ) (j : Fin (n+1)) :
    eval (circuit inputAt k) w (leftLoc j) = ∑ i : Fin n with i.val < j.val, w (inputAt i) := by
  induction j using Fin.induction with
  | zero => rw [eval, gate_left]; simp [leftGate]
  | succ i ih =>
    rw [eval, gate_left]
    simp only [leftGate, Fin.val_succ, Nat.succ_ne_zero]
    change ((0:ℚ):ℝ) + ((unitWeight.val:ℝ)*eval (circuit inputAt k) w (leftLoc i.castSucc) +
      ((unitWeight.val:ℝ)*eval (circuit inputAt k) w (rawLoc i)+0)) = _
    simp only [Rat.cast_zero, unitWeight, Rat.cast_one, one_mul, add_zero, zero_add, ih, eval_raw]
    exact (sum_prefix_step (fun u => w (inputAt u)) i).symm

private theorem eval_right (w : V → ℝ) (j : Fin (n+1)) :
    eval (circuit inputAt k) w (rightLoc j) = ∑ i : Fin n with n-j.val ≤ i.val, w (inputAt i) := by
  induction j using Fin.induction with
  | zero =>
    have empty : (Finset.univ : Finset (Fin n)).filter (fun i => n ≤ i.val) = ∅ := by
      ext i
      simp [Nat.not_le_of_lt i.isLt]
    rw [eval, gate_right]
    simp [rightGate, empty]
  | succ i ih =>
    let j : Fin n := ⟨n-(i.val+1), by have := i.isLt; omega⟩
    have prior : n-i.val = j.val+1 := by dsimp [j]; have := i.isLt; omega
    rw [eval, gate_right]
    simp only [rightGate, Fin.val_succ, Nat.succ_ne_zero]
    change ((0:ℚ):ℝ) + ((unitWeight.val:ℝ)*eval (circuit inputAt k) w (rightLoc i.castSucc) +
      ((unitWeight.val:ℝ)*eval (circuit inputAt k) w (rawLoc j)+0)) =
      ∑ a : Fin n with j.val ≤ a.val, w (inputAt a)
    simp only [Rat.cast_zero, unitWeight, Rat.cast_one, one_mul, add_zero, zero_add, ih, Fin.val_castSucc,
      prior, Nat.succ_le_iff, eval_raw]
    exact (sum_suffix_step (fun a => w (inputAt a)) j).symm

private theorem eval_posLoc (w : V → ℝ) (i : Fin n) :
    eval (circuit inputAt k) w (posLoc i) = w (inputAt i)-1 := by
  rw [eval, gate_pos, posGate]
  change ((-1:ℚ):ℝ) + ((unitWeight.val:ℝ)*eval (circuit inputAt k) w (rawLoc i)+0) = _
  simp only [Rat.cast_neg, Rat.cast_one, unitWeight, one_mul, add_zero, eval_raw]
  ring

private theorem eval_negLoc (w : V → ℝ) (total : (∑ j, w (inputAt j)) = (k:ℝ)) (i : Fin n) :
    eval (circuit inputAt k) w (negLoc i) = 2-w (inputAt i) := by
  let j : Fin (n+1) := ⟨n-(i.val+1), by omega⟩
  have later : n-j.val = i.val+1 := by dsimp [j]; have := i.isLt; omega
  rw [eval, gate_neg, negGate]
  change (bias k:ℝ) + ((unitWeight.val:ℝ)*eval (circuit inputAt k) w (leftLoc i.castSucc) +
    ((unitWeight.val:ℝ)*eval (circuit inputAt k) w (rightLoc j)+0)) = _
  simp only [bias_real, unitWeight, Rat.cast_one, one_mul, add_zero,
    eval_left, eval_right, Fin.val_castSucc, later, Nat.succ_le_iff]
  have erased := sum_erase_eq_prefix_add_suffix (fun j => w (inputAt j)) i
  have whole := Finset.sum_erase_add Finset.univ (fun j => w (inputAt j)) (Finset.mem_univ i)
  linarith only [erased, whole, total]

private theorem eval_zeroLoc (w : V → ℝ) : eval (circuit inputAt k) w (zeroLoc n) = 0 := by
  simp [zeroLoc, eval_left]

private theorem eval_oneLoc (w : V → ℝ) : eval (circuit inputAt k) w (oneLoc n) = 1 := by
  rw [eval, gate_one]
  simp [oneGate]

private theorem address_cases (P : Fin (width n) → Prop) (raw : ∀ i, P (rawLoc i))
    (left : ∀ i, P (leftLoc i)) (right : ∀ i, P (rightLoc i)) (one : P (oneLoc n))
    (pos : ∀ i, P (posLoc i)) (neg : ∀ i, P (negLoc i)) (g : Fin (width n)) : P g := by
  refine Fin.addCases (motive := P) raw ?_ g
  intro middle
  refine Fin.addCases (motive := fun j => P (Fin.natAdd n j)) left ?_ middle
  intro middle
  refine Fin.addCases (motive := fun j => P (Fin.natAdd n (Fin.natAdd (n+1) j))) right ?_ middle
  intro tail
  refine Fin.addCases (motive := fun j => P (lastLoc j)) ?_ ?_ tail
  · intro j
    have same : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact one
  · intro tail
    exact Fin.addCases (motive := fun j => P (lastLoc (Fin.natAdd 1 j))) pos neg tail

private theorem block_sum (f : Fin (width n) → ℕ) : (∑ g, f g) =
    (∑ i, f (rawLoc i)) + ((∑ j, f (leftLoc j)) + ((∑ j, f (rightLoc j)) +
      (f (oneLoc n) + ((∑ i, f (posLoc i)) + ∑ i, f (negLoc i))))) := by
  rw [Fin.sum_univ_add (a:=n) (b:=leftWidth n)]
  rw [Fin.sum_univ_add (a:=n+1) (b:=rightWidth n)]
  rw [Fin.sum_univ_add (a:=n+1) (b:=lastWidth n)]
  rw [Fin.sum_univ_add (a:=1) (b:=n+n)]
  rw [Fin.sum_univ_add (a:=n) (b:=n)]
  simp only [Fin.sum_univ_one]

private theorem read_count : (circuit inputAt k).readCount = 7*n := by
  have left : (∑ i : Fin (n+1), ((circuit inputAt k).gates (leftLoc i)).readCount) = 2*n := by
    rw [Fin.sum_univ_succ]
    simp [gate_left, leftGate, Gate.readCount, Nat.mul_comm]
  have right : (∑ i : Fin (n+1), ((circuit inputAt k).gates (rightLoc i)).readCount) = 2*n := by
    rw [Fin.sum_univ_succ]
    simp [gate_right, rightGate, Gate.readCount, Nat.mul_comm]
  unfold Circuit.readCount
  rw [block_sum, left, right]
  simp only [gate_raw, gate_one, oneGate, gate_pos, posGate, gate_neg, negGate,
    Gate.readCount, List.length_nil, List.length_cons, Finset.sum_const_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change 2*n + (2*n + (n*1+n*2)) = 7*n
  omega

private theorem parameter_count : (circuit inputAt k).parameters.length = budget n := by
  have left : (∑ i : Fin (n+1), ((circuit inputAt k).gates (leftLoc i)).parameters.length) = 3*n+1 := by
    rw [Fin.sum_univ_succ]
    simp [gate_left, leftGate, Gate.parameters, Nat.mul_comm, Nat.add_comm]
  have right : (∑ i : Fin (n+1), ((circuit inputAt k).gates (rightLoc i)).parameters.length) = 3*n+1 := by
    rw [Fin.sum_univ_succ]
    simp [gate_right, rightGate, Gate.parameters, Nat.mul_comm, Nat.add_comm]
  unfold Circuit.parameters
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def]
  rw [block_sum, left, right]
  simp only [gate_raw, gate_one, oneGate, gate_pos, posGate, gate_neg, negGate,
    Gate.parameters, List.map_cons, List.map_nil, List.length_nil, List.length_cons, Finset.sum_const_zero,
    zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (3*n+1) + ((3*n+1) + (1+(n*2+n*3))) = 11*n+3
  omega

private def SmallGate {j : ℕ} (k : ℕ) (g : Gate V j) : Prop :=
  g.IsBinaryMaxAffine ∧ (∀ a ∈ g.parameters, a.den=1 ∧ a.num.natAbs≤k+2) ∧
    ∀ (a : ℚ) (terms : List (Fin j × Weight)), g=.affine a terms → ∀ t ∈ terms, t.2.val=1

private theorem unit_parameter (k : ℕ) (a : ℚ) (small : a=0 ∨ a=1 ∨ a=-1) :
    a.den=1 ∧ a.num.natAbs≤k+2 := by
  rcases small with rfl | rfl | rfl <;> norm_num

private theorem bias_small (k : ℕ) : (bias k).den=1 ∧ (bias k).num.natAbs≤k+2 := by
  constructor
  · simp [bias]
  · rw [bias, Rat.num_intCast]
    simpa [sub_eq_add_neg, Nat.add_comm] using Int.natAbs_add_le 2 (-(k:ℤ))

private theorem small_affine {j : ℕ} (a : ℚ) (terms : List (Fin j × Weight))
    (arity : terms.length≤2) (small : a.den=1 ∧ a.num.natAbs≤k+2)
    (units : ∀ t ∈ terms, t.2.val=1) : SmallGate (V := V) k (.affine a terms) := by
  refine ⟨arity, ?_, ?_⟩
  · intro b listed
    change b ∈ a :: terms.map (fun t => t.2.val) at listed
    rcases List.mem_cons.mp listed with same | listed
    · rwa [same]
    · obtain ⟨t, member, rfl⟩ := List.mem_map.mp listed
      rw [units t member]
      exact unit_parameter k 1 (Or.inr (Or.inl rfl))
  · intro b refs same
    cases same
    exact units

private theorem gate_small (g : Fin (width n)) : SmallGate k ((circuit inputAt k).gates g) := by
  refine address_cases (fun g => SmallGate k ((circuit inputAt k).gates g)) ?_ ?_ ?_ ?_ ?_ ?_ g
  · intro i
    simp [gate_raw, SmallGate, Gate.IsBinaryMaxAffine, Gate.parameters]
  · intro j
    rw [gate_left, leftGate]
    split <;> apply small_affine k
    all_goals first | (exact unit_parameter k 0 (Or.inl rfl)) | simp [unitWeight]
  · intro j
    rw [gate_right, rightGate]
    split <;> apply small_affine k
    all_goals first | (exact unit_parameter k 0 (Or.inl rfl)) | simp [unitWeight]
  · rw [gate_one, oneGate]
    exact small_affine k 1 [] (by simp) (unit_parameter k 1 (Or.inr (Or.inl rfl))) (by simp)
  · intro j
    rw [gate_pos, posGate]
    apply small_affine k
    · simp
    · exact unit_parameter k (-1) (Or.inr (Or.inr rfl))
    · simp [unitWeight]
  · intro j
    rw [gate_neg, negGate]
    exact small_affine k _ _ (by simp) (bias_small k) (by simp [unitWeight])

private theorem small_parameters (a : ℚ) (listed : a ∈ (circuit inputAt k).parameters) :
    a.den=1 ∧ a.num.natAbs≤k+2 := by
  unfold Circuit.parameters at listed
  obtain ⟨params, block, member⟩ := List.mem_flatten.mp listed
  obtain ⟨g,rfl⟩ := List.mem_ofFn.mp block
  exact (gate_small inputAt k g).2.1 a member

private theorem description_rails (kBound : k ≤ 2*n) : DescriptionBound (circuit inputAt k) (budget n) := by
  constructor
  · dsimp [width, leftWidth, rightWidth, lastWidth, budget]
    omega
  · rw [read_count, budget]
    omega
  · have each : (circuit inputAt k).parameters.map (fun a => a.den.log2+1) =
        (circuit inputAt k).parameters.map (fun _ => 1) := by
      apply List.map_congr_left
      intro a listed
      rw [(small_parameters inputAt k a listed).1]
      decide
    rw [each, List.map_const', List.sum_replicate_nat, Nat.mul_one, parameter_count]
  · intro a listed
    exact (small_parameters inputAt k a listed).2.trans
      ((show k+2≤budget n by dsimp [budget]; omega).trans (Nat.le_of_lt Nat.lt_two_pow_self))

/-- Two scans give complementary input rails on every real vector of the prescribed total. -/
noncomputable def build (V : Type) [Fintype V] (k : ℕ) (kBound : k ≤ 2*Fintype.card V) : Rails V k := by
  let e := Fintype.equivFin V
  let inputAt := e.symm
  refine {
    s := width (Fintype.card V)
    C := circuit inputAt k
    pos := fun v => posLoc (e v)
    neg := fun v => negLoc (e v)
    zero := zeroLoc (Fintype.card V)
    one := oneLoc (Fintype.card V)
    shape := fun g => (gate_small inputAt k g).1
    description := description_rails inputAt k kBound
    parameters_small := small_parameters inputAt k
    unit_coefficients := fun g => (gate_small inputAt k g).2.2
    eval_pos := ?_
    eval_neg := ?_
    eval_zero := eval_zeroLoc inputAt k
    eval_one := eval_oneLoc inputAt k
  }
  · intro w v
    rw [eval_posLoc]
    exact congrArg (fun u => w u-1) (e.symm_apply_apply v)
  · intro w total v
    have full : (∑ i, w (inputAt i)) = ∑ u, w u :=
      Fintype.sum_equiv inputAt _ _ (fun _ => rfl)
    rw [eval_negLoc inputAt k w (full.trans total)]
    exact congrArg (fun u => 2-w u) (e.symm_apply_apply v)

theorem build_size (V : Type) [Fintype V] (k : ℕ) (kBound : k ≤ 2*Fintype.card V) :
    (build V k kBound).s = 5*Fintype.card V+3 := by
  change width (Fintype.card V) = _
  dsimp [width, leftWidth, rightWidth, lastWidth]
  omega

end PEqualNP.ResolutionCover.ExplicitReal.MaxAffineInputRails
