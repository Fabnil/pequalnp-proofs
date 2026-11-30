import OptimizerSum

namespace PEqualNP.ResolutionCover.ExplicitReal.GlobalSumNegation

open RationalSimulation (DescriptionBound)
open BoundedComplement (sum_prefix_step sum_suffix_step sum_erase_eq_prefix_add_suffix)
open scoped BigOperators

def prefixBudget (n : ℕ) : ℕ := 10*n+4

structure Prefix (V : Type) [Fintype V] where
  s : ℕ
  C : Circuit V s
  pos : V → Fin s
  neg : V → Fin s
  zero : Fin s
  minusOne : Fin s
  total : Fin s
  inv : Fin s
  description : DescriptionBound C (prefixBudget (Fintype.card V))
  unique_not : C.notGates = {inv}
  total_lt_inv : total < inv
  inv_gate : C.gates inv = .neg (ref inv total total_lt_inv)
  eval_pos : ∀ w v, eval C w (pos v) = w v
  eval_neg : ∀ w v, eval C w (neg v) = -w v
  eval_zero : ∀ w, eval C w zero = 0
  eval_minusOne : ∀ w, eval C w minusOne = -1
  eval_total : ∀ w, eval C w total = ∑ v, w v
  eval_inv : ∀ w, eval C w inv = 1 - ∑ v, w v

private abbrev lastWidth (n : ℕ) := 1+(1+n)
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
private abbrev totalLoc (n : ℕ) : Fin (width n) := leftLoc (Fin.last n)
private abbrev invLoc (n : ℕ) : Fin (width n) := lastLoc ((0 : Fin 1).castAdd (1+n))
private abbrev minusOneLoc (n : ℕ) : Fin (width n) := lastLoc (Fin.natAdd 1 ((0 : Fin 1).castAdd n))
private abbrev negativeLoc {n : ℕ} (i : Fin n) : Fin (width n) := lastLoc (Fin.natAdd 1 (Fin.natAdd 1 i))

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

private def invGate (n : ℕ) (j : Fin 1) : Gate V (lastIndex n j.val) :=
  .neg ⟨n+n, by dsimp [lastIndex]; omega⟩

private def minusOneGate (n : ℕ) (j : Fin 1) : Gate V (lastIndex n (1+j.val)) := .affine (-1) []

private def negativeGate (n : ℕ) (i : Fin n) : Gate V (lastIndex n (1+(1+i.val))) :=
  .affine (-1)
    [(⟨lastIndex n 0, by dsimp [lastIndex]; omega⟩, unitWeight),
      (⟨leftIndex n i.val, by have := i.isLt; dsimp [leftIndex, lastIndex]; omega⟩, unitWeight),
      (⟨rightIndex n (n-(i.val+1)), by dsimp [rightIndex, lastIndex]; omega⟩, unitWeight)]

private def circuit (inputAt : Fin n → V) : Circuit V (width n) where
  gates := Fin.addCases (motive := fun i => Gate V i.val) (fun i => .input (inputAt i))
    (Fin.addCases (motive := fun j => Gate V (leftIndex n j.val)) (leftGate n)
      (Fin.addCases (motive := fun j => Gate V (rightIndex n j.val)) (rightGate n)
        (Fin.addCases (motive := fun j => Gate V (lastIndex n j.val)) (invGate n)
          (Fin.addCases (motive := fun j => Gate V (lastIndex n (1+j.val)))
            (minusOneGate n) (negativeGate n)))))
  output := totalLoc n

variable (inputAt : Fin n → V)

private theorem gate_raw (i : Fin n) : (circuit inputAt).gates (rawLoc i) = .input (inputAt i) := by
  simp only [circuit, rawLoc, Fin.addCases_left]

private theorem gate_left (i : Fin (n+1)) : (circuit inputAt).gates (leftLoc i) = leftGate n i := by
  simp only [circuit, leftLoc, Fin.addCases_left, Fin.addCases_right]

private theorem gate_right (i : Fin (n+1)) : (circuit inputAt).gates (rightLoc i) = rightGate n i := by
  simp only [circuit, rightLoc, Fin.addCases_left, Fin.addCases_right]

private theorem gate_inv : (circuit inputAt).gates (invLoc n) = invGate n 0 := by
  simp only [circuit, invLoc, lastLoc, Fin.addCases_left, Fin.addCases_right]

private theorem gate_minusOne : (circuit inputAt).gates (minusOneLoc n) = minusOneGate n 0 := by
  simp only [circuit, minusOneLoc, lastLoc, Fin.addCases_left, Fin.addCases_right]

private theorem gate_negative (i : Fin n) : (circuit inputAt).gates (negativeLoc i) = negativeGate n i := by
  simp only [circuit, negativeLoc, lastLoc, Fin.addCases_right]

private theorem total_earlier (n : ℕ) : totalLoc n < invLoc n := by
  change n+n < n+(n+1+(n+1+0))
  omega

private theorem gate_inv_eq :
    (circuit inputAt).gates (invLoc n) = .neg (ref (invLoc n) (totalLoc n) (total_earlier n)) :=
  gate_inv inputAt

private theorem eval_raw (w : V → ℝ) (i : Fin n) : eval (circuit inputAt) w (rawLoc i) = w (inputAt i) := by
  rw [eval, gate_raw]

private theorem eval_left (w : V → ℝ) (j : Fin (n+1)) :
    eval (circuit inputAt) w (leftLoc j) = ∑ i : Fin n with i.val < j.val, w (inputAt i) := by
  induction j using Fin.induction with
  | zero => rw [eval, gate_left]; simp [leftGate]
  | succ i ih =>
    rw [eval, gate_left]
    simp only [leftGate, Fin.val_succ, Nat.succ_ne_zero]
    change ((0:ℚ):ℝ) + ((unitWeight.val:ℝ)*eval (circuit inputAt) w (leftLoc i.castSucc) +
      ((unitWeight.val:ℝ)*eval (circuit inputAt) w (rawLoc i)+0)) = _
    simp only [Rat.cast_zero, unitWeight, Rat.cast_one, one_mul, add_zero, zero_add, ih, eval_raw]
    exact (sum_prefix_step (fun k => w (inputAt k)) i).symm

private theorem eval_right (w : V → ℝ) (j : Fin (n+1)) :
    eval (circuit inputAt) w (rightLoc j) = ∑ i : Fin n with n-j.val ≤ i.val, w (inputAt i) := by
  induction j using Fin.induction with
  | zero =>
    have empty : (Finset.univ : Finset (Fin n)).filter (fun i => n ≤ i.val) = ∅ := by
      ext i
      simp [Nat.not_le_of_lt i.isLt]
    rw [eval, gate_right]
    simp [rightGate, empty]
  | succ i ih =>
    let k : Fin n := ⟨n-(i.val+1), by have := i.isLt; omega⟩
    have prior : n-i.val = k.val+1 := by dsimp [k]; have := i.isLt; omega
    rw [eval, gate_right]
    simp only [rightGate, Fin.val_succ, Nat.succ_ne_zero]
    change ((0:ℚ):ℝ) + ((unitWeight.val:ℝ)*eval (circuit inputAt) w (rightLoc i.castSucc) +
      ((unitWeight.val:ℝ)*eval (circuit inputAt) w (rawLoc k)+0)) =
      ∑ a : Fin n with k.val ≤ a.val, w (inputAt a)
    simp only [Rat.cast_zero, unitWeight, Rat.cast_one, one_mul, add_zero, zero_add, ih, Fin.val_castSucc,
      prior, Nat.succ_le_iff, eval_raw]
    exact (sum_suffix_step (fun a => w (inputAt a)) k).symm

private theorem eval_zeroLoc (w : V → ℝ) : eval (circuit inputAt) w (zeroLoc n) = 0 := by
  simp [zeroLoc, eval_left]

private theorem eval_minusOneLoc (w : V → ℝ) : eval (circuit inputAt) w (minusOneLoc n) = -1 := by
  rw [eval, gate_minusOne]
  simp [minusOneGate]

private theorem eval_totalLoc (w : V → ℝ) : eval (circuit inputAt) w (totalLoc n) = ∑ i, w (inputAt i) := by
  simp only [totalLoc, eval_left, Fin.val_last]
  rw [Finset.filter_true_of_mem]
  intro i _
  exact i.isLt

private theorem eval_invLoc (w : V → ℝ) : eval (circuit inputAt) w (invLoc n) = 1 - ∑ i, w (inputAt i) := by
  rw [eval, gate_inv_eq]
  change 1 - eval (circuit inputAt) w (child (invLoc n) (ref (invLoc n) (totalLoc n) _)) = _
  rw [child_ref, eval_totalLoc]

private theorem eval_negativeLoc (w : V → ℝ) (i : Fin n) :
    eval (circuit inputAt) w (negativeLoc i) = -w (inputAt i) := by
  let j : Fin (n+1) := ⟨n-(i.val+1), by omega⟩
  have later : n-j.val = i.val+1 := by dsimp [j]; have := i.isLt; omega
  rw [eval, gate_negative]
  change ((-1:ℚ):ℝ) + ((unitWeight.val:ℝ)*eval (circuit inputAt) w (invLoc n) +
    ((unitWeight.val:ℝ)*eval (circuit inputAt) w (leftLoc i.castSucc) +
      ((unitWeight.val:ℝ)*eval (circuit inputAt) w (rightLoc j)+0))) = _
  simp only [Rat.cast_neg, Rat.cast_one, unitWeight, one_mul, add_zero, eval_invLoc,
    eval_left, eval_right, Fin.val_castSucc, later, Nat.succ_le_iff]
  have erased := sum_erase_eq_prefix_add_suffix (fun k => w (inputAt k)) i
  have whole := Finset.sum_erase_add Finset.univ (fun k => w (inputAt k)) (Finset.mem_univ i)
  linarith only [erased, whole]

private theorem address_cases (P : Fin (width n) → Prop) (raw : ∀ i, P (rawLoc i))
    (left : ∀ i, P (leftLoc i)) (right : ∀ i, P (rightLoc i)) (inv : P (invLoc n))
    (constant : P (minusOneLoc n)) (negative : ∀ i, P (negativeLoc i)) (g : Fin (width n)) : P g := by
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
    exact inv
  · intro last
    refine Fin.addCases (motive := fun j => P (lastLoc (Fin.natAdd 1 j))) ?_ negative last
    intro j
    have same : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact constant

private theorem unique_not (inputAt : Fin n → V) : (circuit inputAt).notGates = {invLoc n} := by
  ext g
  rw [Circuit.mem_notGates, Finset.mem_singleton]
  refine address_cases (fun j => ((circuit inputAt).gates j).isNot = true ↔ j = invLoc n)
    ?_ ?_ ?_ ?_ ?_ ?_ g
  · intro i
    have off : rawLoc i ≠ invLoc n := by
      intro same
      have h := congrArg Fin.val same
      change i.val = lastIndex n 0 at h
      have := i.isLt
      dsimp [lastIndex] at h
      omega
    simp [gate_raw, Gate.isNot, off]
  · intro i
    have off : leftLoc i ≠ invLoc n := by
      intro same
      have h := congrArg Fin.val same
      change leftIndex n i.val = lastIndex n 0 at h
      have := i.isLt
      dsimp [leftIndex, lastIndex] at h
      omega
    rw [gate_left, leftGate]
    split <;> simp [Gate.isNot, off]
  · intro i
    have off : rightLoc i ≠ invLoc n := by
      intro same
      have h := congrArg Fin.val same
      change rightIndex n i.val = lastIndex n 0 at h
      have := i.isLt
      dsimp [rightIndex, lastIndex] at h
      omega
    rw [gate_right, rightGate]
    split <;> simp [Gate.isNot, off]
  · simp [gate_inv, invGate, Gate.isNot]
  · have off : minusOneLoc n ≠ invLoc n := by
      intro same
      have h := congrArg Fin.val same
      change lastIndex n (1+0) = lastIndex n 0 at h
      dsimp [lastIndex] at h
      omega
    simp [gate_minusOne, minusOneGate, Gate.isNot, off]
  · intro i
    have off : negativeLoc i ≠ invLoc n := by
      intro same
      have h := congrArg Fin.val same
      change lastIndex n (1+(1+i.val)) = lastIndex n 0 at h
      dsimp [lastIndex] at h
      omega
    simp [gate_negative, negativeGate, Gate.isNot, off]

private theorem block_sum (f : Fin (width n) → ℕ) : (∑ g, f g) =
    (∑ i, f (rawLoc i)) + ((∑ j, f (leftLoc j)) + ((∑ j, f (rightLoc j)) +
      (f (invLoc n) + (f (minusOneLoc n) + ∑ i, f (negativeLoc i))))) := by
  rw [Fin.sum_univ_add (a:=n) (b:=leftWidth n)]
  rw [Fin.sum_univ_add (a:=n+1) (b:=rightWidth n)]
  rw [Fin.sum_univ_add (a:=n+1) (b:=lastWidth n)]
  rw [Fin.sum_univ_add (a:=1) (b:=1+n)]
  rw [Fin.sum_univ_add (a:=1) (b:=n)]
  simp only [Fin.sum_univ_one]

private theorem read_count : (circuit inputAt).readCount = 7*n+1 := by
  have left : (∑ i : Fin (n+1), ((circuit inputAt).gates (leftLoc i)).readCount) = 2*n := by
    rw [Fin.sum_univ_succ]
    simp [gate_left, leftGate, Gate.readCount, Nat.mul_comm]
  have right : (∑ i : Fin (n+1), ((circuit inputAt).gates (rightLoc i)).readCount) = 2*n := by
    rw [Fin.sum_univ_succ]
    simp [gate_right, rightGate, Gate.readCount, Nat.mul_comm]
  unfold Circuit.readCount
  rw [block_sum, left, right]
  simp only [gate_raw, gate_inv, invGate, gate_minusOne, minusOneGate, gate_negative, negativeGate,
    Gate.readCount, List.length_nil, List.length_cons, Finset.sum_const_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change 2*n + (2*n + (1 + n*3)) = 7*n+1
  omega

private theorem parameter_count : (circuit inputAt).parameters.length = 10*n+3 := by
  have left : (∑ i : Fin (n+1), ((circuit inputAt).gates (leftLoc i)).parameters.length) = 3*n+1 := by
    rw [Fin.sum_univ_succ]
    simp [gate_left, leftGate, Gate.parameters, Nat.mul_comm, Nat.add_comm]
  have right : (∑ i : Fin (n+1), ((circuit inputAt).gates (rightLoc i)).parameters.length) = 3*n+1 := by
    rw [Fin.sum_univ_succ]
    simp [gate_right, rightGate, Gate.parameters, Nat.mul_comm, Nat.add_comm]
  unfold Circuit.parameters
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def]
  rw [block_sum, left, right]
  simp only [gate_raw, gate_inv, invGate, gate_minusOne, minusOneGate, gate_negative, negativeGate,
    Gate.parameters, List.map_cons, List.map_nil, List.length_nil, List.length_cons, Finset.sum_const_zero,
    zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (3*n+1) + ((3*n+1) + (1 + n*4)) = 10*n+3
  omega

private theorem small_parameters (a : ℚ) (listed : a ∈ (circuit inputAt).parameters) :
    a.den = 1 ∧ a.num.natAbs ≤ 1 := by
  have gateParams (g : Fin (width n)) (a : ℚ) (member : a ∈ ((circuit inputAt).gates g).parameters) :
      a = 0 ∨ a = 1 ∨ a = -1 := by
    refine address_cases (fun j => a ∈ ((circuit inputAt).gates j).parameters → _) ?_ ?_ ?_ ?_ ?_ ?_ g member
    · intro i
      simp [gate_raw, Gate.parameters]
    · intro i
      rw [gate_left, leftGate]
      split <;> simp [Gate.parameters, unitWeight] <;> tauto
    · intro i
      rw [gate_right, rightGate]
      split <;> simp [Gate.parameters, unitWeight] <;> tauto
    · simp [gate_inv, invGate, Gate.parameters]
    · simp [gate_minusOne, minusOneGate, Gate.parameters]
      tauto
    · intro i
      simp [gate_negative, negativeGate, Gate.parameters, unitWeight]
      tauto
  unfold Circuit.parameters at listed
  obtain ⟨params, block, member⟩ := List.mem_flatten.mp listed
  obtain ⟨g,rfl⟩ := List.mem_ofFn.mp block
  rcases gateParams g a member with rfl | rfl | rfl <;> decide

private theorem description_prefix : DescriptionBound (circuit inputAt) (prefixBudget n) := by
  constructor
  · dsimp [width, leftWidth, rightWidth, lastWidth, prefixBudget]
    omega
  · rw [read_count, prefixBudget]
    omega
  · have bits : (circuit inputAt).parameters.map (fun a => a.den.log2+1) =
        (circuit inputAt).parameters.map (fun _ => 1) := by
      apply List.map_congr_left
      intro a ha
      rw [(small_parameters inputAt a ha).1]
      decide
    rw [bits, List.map_const', List.sum_replicate_nat, Nat.mul_one, parameter_count, prefixBudget]
    omega
  · intro a ha
    exact (small_parameters inputAt a ha).2.trans (Nat.one_le_two_pow)

/-- A shared prefix for reading both signs of every real input from one complement of the total. -/
noncomputable def build (V : Type) [Fintype V] : Prefix V := by
  let e := Fintype.equivFin V
  let inputAt := e.symm
  have full (w : V → ℝ) : (∑ i, w (inputAt i)) = ∑ v, w v :=
    Fintype.sum_equiv inputAt _ _ (fun _ => rfl)
  refine {
    s := width (Fintype.card V)
    C := circuit inputAt
    pos := fun v => rawLoc (e v)
    neg := fun v => negativeLoc (e v)
    zero := zeroLoc (Fintype.card V)
    minusOne := minusOneLoc (Fintype.card V)
    total := totalLoc (Fintype.card V)
    inv := invLoc (Fintype.card V)
    description := description_prefix inputAt
    unique_not := unique_not inputAt
    total_lt_inv := total_earlier _
    inv_gate := gate_inv_eq inputAt
    eval_pos := ?_
    eval_neg := ?_
    eval_zero := eval_zeroLoc inputAt
    eval_minusOne := eval_minusOneLoc inputAt
    eval_total := fun w => (eval_totalLoc inputAt w).trans (full w)
    eval_inv := fun w => (eval_invLoc inputAt w).trans (congrArg (fun a => 1-a) (full w))
  }
  · intro w v
    rw [eval_raw]
    exact congrArg w (e.symm_apply_apply v)
  · intro w v
    rw [eval_negativeLoc]
    exact congrArg (fun u => -w u) (e.symm_apply_apply v)

theorem build_size (V : Type) [Fintype V] : (build V).s = 4 * Fintype.card V + 4 := by
  change width (Fintype.card V) = _
  dsimp [width, leftWidth, rightWidth, lastWidth]
  omega

end PEqualNP.ResolutionCover.ExplicitReal.GlobalSumNegation
