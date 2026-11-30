import DiagonalScaleMatchingLowerBound
import Mathlib.Combinatorics.Colex

/-!
# A countably valued complement for weighted perfect 3DM

Geometric rounding retains a relative guarantee at arbitrarily small
positive weights. Disjoint binary positions encode the rounded levels.
A single real complement makes the code pairs an antichain, so a binary
nondecreasing gate recovers the optimum on the rounded input.
-/

set_option maxHeartbeats 1600000

namespace PEqualNP.ResolutionCover.CountableComplement

open scoped BigOperators

private theorem level_exists (base : ℝ) (baseLt : base < 1) {x : ℝ} (positive : 0 < x) :
    ∃ k : ℕ, base^k ≤ x :=
  (exists_pow_lt_of_lt_one positive baseLt).imp (fun _ small => small.le)

/-- Least geometric level at or below the input. -/
noncomputable def level (base : ℝ) (baseLt : base < 1) (x : ℝ) : ℕ := by
  classical
  exact if positive : 0 < x then Nat.find (level_exists base baseLt positive) else 0

theorem pow_level_le (base : ℝ) (baseLt : base < 1) {x : ℝ} (positive : 0 < x) :
    base^level base baseLt x ≤ x := by
  classical
  simpa only [level, dite_eq_left positive] using Nat.find_spec (level_exists base baseLt positive)

private theorem level_antitone (base : ℝ) (baseLt : base < 1) {x y : ℝ}
    (positive : 0 < x) (ordered : x ≤ y) : level base baseLt y ≤ level base baseLt x := by
  classical
  have ypos := positive.trans_le ordered
  simpa only [level, dite_eq_left ypos] using
    (Nat.find_min' (level_exists base baseLt ypos) ((pow_level_le base baseLt positive).trans ordered))

theorem mul_le_pow_level (base : ℝ) (basePos : 0 < base) (baseLt : base < 1) {x : ℝ}
    (positive : 0 < x) (upper : x ≤ 1) : base*x ≤ base^level base baseLt x := by
  classical
  cases atLevel : level base baseLt x with
  | zero =>
    rw [pow_zero]
    exact (mul_le_mul_of_nonneg_right baseLt.le positive.le).trans (by simpa using upper)
  | succ k =>
    have earlier : k < Nat.find (level_exists base baseLt positive) := by
      have same : Nat.find (level_exists base baseLt positive) = k+1 := by
        simpa only [level, dite_eq_left positive] using atLevel
      rw [same]
      exact Nat.lt_succ_self _
    have prior : x < base^k := lt_of_not_ge (Nat.find_min (level_exists base baseLt positive) earlier)
    rw [pow_succ, mul_comm (base^k) base]
    exact mul_le_mul_of_nonneg_left prior.le basePos.le

theorem level_at_power (base : ℝ) (basePos : 0 < base) (baseLt : base < 1) (k : ℕ) :
    level base baseLt (base^k) = k := by
  classical
  have positive : 0 < base^k := pow_pos basePos _
  apply le_antisymm
  · simpa only [level, dite_eq_left positive] using
      (Nat.find_min' (level_exists base baseLt positive) (show base^k ≤ base^k from le_rfl))
  · exact (pow_le_pow_iff_right_of_lt_one₀ basePos baseLt).mp (pow_level_le base baseLt positive)

variable {n : ℕ}

private def position (i : Fin n) (k : ℕ) : ℕ := n*k+i.val

private theorem positions_unique {i j : Fin n} {a b : ℕ}
    (same : position i a = position j b) : i = j ∧ a = b := by
  have atIndex (i : Fin n) (a : ℕ) : position i a % n = i.val := by
    simp [position, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
  have indexEq := congrArg (fun z : ℕ => z % n) same
  rw [atIndex, atIndex] at indexEq
  obtain rfl := Fin.ext indexEq
  refine ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt i.isLt) ?_⟩
  exact Nat.add_right_cancel same

private noncomputable def digit (i : Fin n) (k : ℕ) : ℝ :=
  ((1/2 : ℝ)^(position i k+1))/((n : ℝ)+1)

private theorem digit_pos (i : Fin n) (k : ℕ) : 0 < digit i k := by
  unfold digit
  positivity

private theorem digit_le (i : Fin n) (k : ℕ) : digit i k ≤ 1/((n : ℝ)+1) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [pow_zero] using
    (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1/2) (by norm_num)).antitone
      (Nat.zero_le (position i k+1))

private noncomputable def encode (base : ℝ) (baseLt : base < 1) (i : Fin n) (x : ℝ) : ℝ :=
  if 0 < x then digit i (level base baseLt x) else 0

private theorem encode_mono (base : ℝ) (baseLt : base < 1) (i : Fin n) :
    Monotone (encode base baseLt i) := by
  intro x y le
  by_cases positive : 0 < x
  · rw [encode, encode, ite_eq_left positive, ite_eq_left (positive.trans_le le)]
    have earlier := level_antitone base baseLt positive le
    have place := Nat.add_le_add_right (Nat.mul_le_mul_left n earlier) (i.val+1)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1/2) (by norm_num)).antitone
    simpa only [position, Nat.add_assoc] using place
  · rw [encode, ite_eq_right positive]
    by_cases ypos : 0 < y
    · rw [encode, ite_eq_left ypos]
      exact (digit_pos _ _).le
    · simp only [encode, ite_eq_right ypos, le_refl]

private noncomputable def packedLevels (a : Fin n → ℕ) : ℝ := ∑ i, digit i (a i)

private theorem scaled_digit (i : Fin n) (k K : ℕ) (upper : position i k ≤ K) :
    (((n : ℝ)+1)*(2:ℝ)^(K+1))*digit i k = (2:ℝ)^(K-position i k) := by
  have denominator : (n : ℝ)+1 ≠ 0 := by positivity
  have power : (2:ℝ)^(position i k+1) ≠ 0 := by positivity
  have splitPow : K+1 = K-position i k+(position i k+1) := by omega
  rw [digit, one_div, inv_pow]
  calc
    _ = (2:ℝ)^(K+1) / (2:ℝ)^(position i k+1) := by field_simp
    _ = _ := by rw [div_eq_iff power, ← pow_add, ← splitPow]

private theorem packedLevels_injective (n : ℕ) : Function.Injective (@packedLevels n) := by
  classical
  intro a b same
  let K := ∑ i, (position i (a i)+position i (b i))
  have atMost (i : Fin n) : position i (a i) ≤ K ∧ position i (b i) ≤ K := by
    have row : position i (a i)+position i (b i) ≤ K :=
      Finset.single_le_sum (f := fun j : Fin n => position j (a j)+position j (b j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have powerSums : (∑ i, 2^(K-position i (a i))) = ∑ i, 2^(K-position i (b i)) := by
    have scaled := congrArg (fun z : ℝ => (((n : ℝ)+1)*(2:ℝ)^(K+1))*z) same
    simp only [packedLevels, Finset.mul_sum, scaled_digit _ _ _ (atMost _).1,
      scaled_digit _ _ _ (atMost _).2] at scaled
    exact_mod_cast scaled
  let support (t : Fin n → ℕ) := Finset.univ.image (fun i => K-position i (t i))
  have supportSum (t : Fin n → ℕ) (upper : ∀ i, position i (t i) ≤ K) :
      Finset.equivBitIndices.symm (support t) = ∑ i, 2^(K-position i (t i)) := by
    change (∑ k ∈ support t, 2^k) = _
    unfold support
    apply Finset.sum_image
    intro i _ j _ eq
    change K-position i (t i) = K-position j (t j) at eq
    exact (positions_unique (show position i (t i) = position j (t j) by
      have hi := upper i
      have hj := upper j
      omega)).1
  have sameSupport : support a = support b := Finset.equivBitIndices.symm.injective (by
    rw [supportSum a (fun i => (atMost i).1), supportSum b (fun i => (atMost i).2)]
    exact powerSums)
  funext i
  have present : K-position i (a i) ∈ support a := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [sameSupport] at present
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp present
  have sameExp : position i (a i) = position j (b j) := by
    have hi := (atMost i).1
    have hj := (atMost j).2
    omega
  obtain ⟨rfl,levels⟩ := positions_unique sameExp
  exact levels

private noncomputable def codePoint (a : Fin n → ℕ) : ℝ × ℝ := (packedLevels a, 1-packedLevels a)

private theorem codePoint_le {a b : Fin n → ℕ} (ordered : codePoint a ≤ codePoint b) : a = b := by
  have first : packedLevels a ≤ packedLevels b := ordered.1
  have second : 1-packedLevels a ≤ 1-packedLevels b := ordered.2
  apply packedLevels_injective n
  exact le_antisymm first (by linarith only [second])

private def candidates (F : (Fin n → ℕ) → ℝ) (lower : ℝ) (p : ℝ × ℝ) : Set ℝ :=
  insert lower (F '' {a | codePoint a ≤ p})

private noncomputable def decode (F : (Fin n → ℕ) → ℝ) (lower : ℝ) (p : ℝ × ℝ) : ℝ :=
  sSup (candidates F lower p)

private theorem candidates_nonempty (F : (Fin n → ℕ) → ℝ) (lower : ℝ) (p : ℝ × ℝ) :
    (candidates F lower p).Nonempty := ⟨lower,Set.mem_insert _ _⟩

private theorem candidates_bdd (F : (Fin n → ℕ) → ℝ) (lower upper : ℝ)
    (bound : ∀ a, F a ≤ upper) (p : ℝ × ℝ) : BddAbove (candidates F lower p) := by
  refine ⟨max lower upper, ?_⟩
  rintro v (eq | ⟨a,_,rfl⟩)
  · exact eq ▸ le_max_left _ _
  · exact (bound a).trans (le_max_right _ _)

private theorem decode_mono (F : (Fin n → ℕ) → ℝ) (lower upper : ℝ)
    (bound : ∀ a, F a ≤ upper) : Monotone (decode F lower) := by
  intro p q ordered
  apply csSup_le_csSup (candidates_bdd F lower upper bound q) (candidates_nonempty F lower p)
  rintro v (eq | ⟨a,ha,eq⟩)
  · exact Or.inl eq
  · exact Or.inr ⟨a, ha.trans ordered, eq⟩

private theorem decode_codePoint (F : (Fin n → ℕ) → ℝ) (lower upper : ℝ)
    (below : ∀ a, lower ≤ F a) (above : ∀ a, F a ≤ upper) (a : Fin n → ℕ) :
    decode F lower (codePoint a) = F a := by
  apply le_antisymm
  · apply csSup_le (candidates_nonempty F lower (codePoint a))
    rintro v (eq | ⟨b,hb,rfl⟩)
    · exact eq ▸ below a
    · rw [codePoint_le hb]
  · exact le_csSup (candidates_bdd F lower upper above (codePoint a))
      (Or.inr ⟨a, by simp, rfl⟩)

open InternalNot (Gate Circuit eval child)

variable {V : Type}

private def rawWire (i : Fin n) : Fin (n+n+3) := (i.castAdd n).castAdd 3

private def encodingWire (i : Fin n) : Fin (n+n+3) := (Fin.natAdd n i).castAdd 3

private def complementWire (n : ℕ) : Fin (n+n+3) := Fin.natAdd (n+n) (1 : Fin 3)

private def sumWeights (n : ℕ) : Fin (n+n) → ℝ :=
  Fin.addCases (fun _ : Fin n => 0) (fun _ : Fin n => 1)

private theorem sumWeights_nonneg (n : ℕ) (i : Fin (n+n)) : 0 ≤ sumWeights n i := by
  refine Fin.addCases (motive := fun j => 0 ≤ sumWeights n j) ?_ ?_ i <;>
    intro j <;> simp only [sumWeights, Fin.addCases_left, Fin.addCases_right, le_refl, zero_le_one]

private noncomputable def encodeInCircuit (base : ℝ) (baseLt : base < 1) (i : Fin n) :
    Gate V (n+i.val) :=
  let raw : Fin (n+i.val) := ⟨i.val, by have hn := i.isLt; omega⟩
  .mono (.nonlinear (fun p => encode base baseLt i p.1)
    (fun _ _ le => encode_mono base baseLt i le.1) raw raw)

private noncomputable def lastGates (D : ℝ × ℝ → ℝ) (monotone : Monotone D) (i : Fin 3) :
    Gate V (n+n+i.val) :=
  match i with
  | ⟨0,_⟩ => .mono (.affine 0 (sumWeights n) (sumWeights_nonneg n))
  | ⟨1,_⟩ => .neg (Fin.last (n+n))
  | ⟨2,_⟩ => .mono (.nonlinear D monotone (Fin.last (n+n)).castSucc (Fin.last (n+n+1)))
  | ⟨i+3,h⟩ => False.elim (by omega)

private noncomputable def levelCircuit (inputAt : Fin n → V) (base : ℝ) (baseLt : base < 1)
    (D : ℝ × ℝ → ℝ) (monotone : Monotone D) : Circuit V (n+n+3) where
  gates := Fin.addCases (motive := fun g => Gate V g.val)
    (Fin.addCases (motive := fun g => Gate V g.val) (fun i => .mono (.input (inputAt i)))
      (fun i => encodeInCircuit base baseLt i))
    (lastGates D monotone)
  output := Fin.natAdd (n+n) (2 : Fin 3)

section CircuitEvaluation

variable (inputAt : Fin n → V) (base : ℝ) (baseLt : base < 1)
  (D : ℝ × ℝ → ℝ) (monotone : Monotone D)

local notation "C" => levelCircuit inputAt base baseLt D monotone

private theorem gate_raw (i : Fin n) : (C).gates (rawWire i) = .mono (.input (inputAt i)) := by
  simp only [levelCircuit, rawWire, Fin.addCases_left]

private theorem gate_encoding (i : Fin n) : (C).gates (encodingWire i) = encodeInCircuit base baseLt i := by
  simp only [levelCircuit, encodingWire, Fin.addCases_left, Fin.addCases_right]

private theorem gate_last (i : Fin 3) : (C).gates (Fin.natAdd (n+n) i) = lastGates D monotone i := by
  simp only [levelCircuit, Fin.addCases_right]

private theorem notGates_eq : (C).notGates = {complementWire n} := by
  ext g
  refine Fin.addCases (motive := fun g => g ∈ (C).notGates ↔ g ∈ ({complementWire n} : Finset _)) ?_ ?_ g
  · intro firstBlock
    refine Fin.addCases (motive := fun i => i.castAdd 3 ∈ (C).notGates ↔
      i.castAdd 3 ∈ ({complementWire n} : Finset _)) ?_ ?_ firstBlock
    · intro i
      change rawWire i ∈ (C).notGates ↔ rawWire i ∈ ({complementWire n} : Finset _)
      have different : rawWire i ≠ complementWire n := by
        intro eq
        have value := congrArg Fin.val eq
        change i.val = n+n+1 at value
        have before := i.isLt
        omega
      simp only [Circuit.mem_notGates, Circuit.isNot, gate_raw, Bool.false_eq_true, Finset.mem_singleton, different]
    · intro i
      change encodingWire i ∈ (C).notGates ↔ encodingWire i ∈ ({complementWire n} : Finset _)
      have different : encodingWire i ≠ complementWire n := by
        intro eq
        have value := congrArg Fin.val eq
        change n+i.val = n+n+1 at value
        have before := i.isLt
        omega
      simp only [Circuit.mem_notGates, Circuit.isNot, gate_encoding, encodeInCircuit, Bool.false_eq_true,
        Finset.mem_singleton, different]
  · intro i
    fin_cases i <;> simp [Circuit.isNot, gate_last, lastGates, complementWire, Fin.ext_iff]

private theorem nonlinearGates_le : (C).nonlinearGates.card ≤ n+1 := by
  let encoded := Finset.univ.image (encodingWire : Fin n → Fin (n+n+3))
  have inside : (C).nonlinearGates ⊆ insert (C).output encoded := by
    intro g
    refine Fin.addCases (motive := fun g => g ∈ (C).nonlinearGates → g ∈ insert (C).output encoded) ?_ ?_ g
    · intro firstBlock
      refine Fin.addCases (motive := fun i => i.castAdd 3 ∈ (C).nonlinearGates →
        i.castAdd 3 ∈ insert (C).output encoded) ?_ ?_ firstBlock
      · intro i h
        change rawWire i ∈ (C).nonlinearGates at h
        simp [Circuit.isNonlinear, gate_raw] at h
      · intro i _
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · intro i
      fin_cases i <;> simp [Circuit.isNonlinear, lastGates, levelCircuit]
  exact (Finset.card_le_card inside).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1))

private theorem eval_raw (w : V → ℝ) (i : Fin n) : eval C w (rawWire i) = w (inputAt i) := by
  rw [eval, gate_raw]

private theorem eval_encoding (w : V → ℝ) (i : Fin n) :
    eval C w (encodingWire i) = encode base baseLt i (w (inputAt i)) := by
  rw [eval, gate_encoding]
  change encode base baseLt i (eval C w (rawWire i)) = _
  rw [eval_raw]

private theorem eval_packed (w : V → ℝ) :
    eval C w (Fin.natAdd (n+n) (0 : Fin 3)) = ∑ i, encode base baseLt i (w (inputAt i)) := by
  rw [eval, gate_last]
  change 0+(∑ i : Fin (n+n), sumWeights n i *
    eval C w (child (Fin.natAdd (n+n) (0 : Fin 3)) i)) = _
  rw [zero_add, Fin.sum_univ_add]
  simp only [sumWeights, Fin.addCases_left, Fin.addCases_right, zero_mul, one_mul, Finset.sum_const_zero, zero_add]
  change (∑ i : Fin n, eval C w (encodingWire i)) = _
  simp only [eval_encoding]

private theorem eval_complement (w : V → ℝ) :
    eval C w (complementWire n) = 1-(∑ i, encode base baseLt i (w (inputAt i))) := by
  rw [complementWire, eval, gate_last]
  change 1-eval C w (Fin.natAdd (n+n) (0 : Fin 3)) = _
  rw [eval_packed]

private theorem eval_table (w : V → ℝ) (positive : ∀ v, 0 < w v) :
    eval C w (C).output = D (codePoint (fun i => level base baseLt (w (inputAt i)))) := by
  change eval C w (Fin.natAdd (n+n) (2 : Fin 3)) = _
  rw [eval, gate_last]
  change D (eval C w (Fin.natAdd (n+n) (0 : Fin 3)), eval C w (complementWire n)) = _
  rw [eval_packed, eval_complement]
  simp only [codePoint, packedLevels, encode, ite_eq_left (positive _)]

private theorem complement_countable : (Set.range (fun w : V → ℝ => eval C w (complementWire n))).Countable := by
  let alphabet (a : Fin n → Option ℕ) : ℝ := 1-(∑ i, (a i).elim 0 (digit i))
  apply (Set.countable_range alphabet).mono
  rintro _ ⟨w,rfl⟩
  refine ⟨fun i => if 0 < w (inputAt i) then some (level base baseLt (w (inputAt i))) else none, ?_⟩
  change _ = eval C w (complementWire n)
  rw [eval_complement]
  apply congrArg (fun z : ℝ => 1-z)
  apply Finset.sum_congr rfl
  intro i _
  by_cases positive : 0 < w (inputAt i) <;> simp [encode, positive]

private theorem complement_in_unit (w : V → ℝ) : eval C w (complementWire n) ∈ Set.Icc (0:ℝ) 1 := by
  have coord (i : Fin n) :
      0 ≤ encode base baseLt i (w (inputAt i)) ∧
        encode base baseLt i (w (inputAt i)) ≤ 1/((n:ℝ)+1) := by
    by_cases positive : 0 < w (inputAt i)
    · simp only [encode, ite_eq_left positive]
      exact ⟨(digit_pos _ _).le, digit_le _ _⟩
    · simp only [encode, ite_eq_right positive, le_refl, true_and]
      positivity
  have nonneg : 0 ≤ ∑ i, encode base baseLt i (w (inputAt i)) := Finset.sum_nonneg (fun i _ => (coord i).1)
  have cap : (∑ i, encode base baseLt i (w (inputAt i))) ≤ 1 := by
    calc
      _ ≤ ∑ _ : Fin n, 1/((n:ℝ)+1) := Finset.sum_le_sum (fun i _ => (coord i).2)
      _ = (n:ℝ)/((n:ℝ)+1) := by simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [eval_complement]
  exact ⟨by linarith, by linarith⟩

private theorem complement_infinite_on_diagonal (nPos : 0 < n) (basePos : 0 < base) :
    (Set.range (fun k : ℕ => eval C (fun _ => base^k) (complementWire n))).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b same
  change eval C (fun _ => base^a) (complementWire n) = eval C (fun _ => base^b) (complementWire n) at same
  rw [eval_complement, eval_complement] at same
  have packed : packedLevels (fun _ : Fin n => a) = packedLevels (fun _ : Fin n => b) := by
    simp only [encode, ite_eq_left (pow_pos basePos _), level_at_power base basePos baseLt] at same
    simpa only [packedLevels] using (sub_right_injective same)
  exact congrFun (packedLevels_injective n packed) ⟨0,nPos⟩

end CircuitEvaluation

/-- One countably valued complement suffices to read any bounded table on
the geometric level vectors. Its value is always in the unit interval. -/
theorem bounded_geometric_table (inputAt : Fin n → V) (base : ℝ) (basePos : 0 < base)
    (baseLt : base < 1) (F : (Fin n → ℕ) → ℝ) (lower upper : ℝ)
    (below : ∀ a, lower ≤ F a) (above : ∀ a, F a ≤ upper) :
    ∃ (C : Circuit V (n+n+3)) (g : Fin (n+n+3)),
      C.notGates = {g} ∧ C.nonlinearGates.card ≤ n+1 ∧
      (Set.range (fun w : V → ℝ => eval C w g)).Countable ∧
      (∀ w, eval C w g ∈ Set.Icc (0:ℝ) 1) ∧
      (0 < n → (Set.range (fun k : ℕ => eval C (fun _ => base^k) g)).Infinite) ∧
      ∀ w : V → ℝ, (∀ v, 0 < w v) → eval C w C.output = F (fun i => level base baseLt (w (inputAt i))) := by
  let D := decode F lower
  let monotone := decode_mono F lower upper above
  refine ⟨levelCircuit inputAt base baseLt D monotone, complementWire n,
    notGates_eq inputAt base baseLt D monotone, nonlinearGates_le inputAt base baseLt D monotone,
    complement_countable inputAt base baseLt D monotone, complement_in_unit inputAt base baseLt D monotone,
    fun nPos => complement_infinite_on_diagonal inputAt base baseLt D monotone nPos basePos, ?_⟩
  intro w positive
  rw [eval_table inputAt base baseLt D monotone w positive]
  exact decode_codePoint F lower upper below above _

end PEqualNP.ResolutionCover.CountableComplement

namespace PEqualNP.ResolutionCover.CountableComplement

open scoped BigOperators
open InternalNot (Circuit eval)
open BinaryWeights (PositiveUnitWeights)
open Polytope (point weightedScore)

variable {V : Type} [Fintype V]

omit [Fintype V] in
private theorem point_nonneg (b : V → Bool) (i : V) : 0 ≤ point b i := by
  cases atBit : b i <;> simp [point, atBit]

private theorem score_nonneg (w : V → ℝ) (nonneg : ∀ i, 0 ≤ w i) (b : V → Bool) :
    0 ≤ weightedScore w (point b) :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (nonneg i) (point_nonneg b i))

private theorem score_le_card (w : V → ℝ) (upper : ∀ i, w i ≤ 1) (b : V → Bool) :
    weightedScore w (point b) ≤ (Fintype.card V : ℝ) := by
  calc
    _ ≤ ∑ _ : V, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      cases atBit : b i <;> simp [point, atBit, upper i]
    _ = _ := by simp

private noncomputable def rounded (base : ℝ) (baseLt : base < 1) (w : V → ℝ) : V → ℝ :=
  fun i => base^level base baseLt (w i)

private theorem rounded_score_bounds (base : ℝ) (basePos : 0 < base) (baseLt : base < 1) (w : V → ℝ)
    (unit : PositiveUnitWeights w) (b : V → Bool) :
    base*weightedScore w (point b) ≤ weightedScore (rounded base baseLt w) (point b) ∧
    weightedScore (rounded base baseLt w) (point b) ≤ weightedScore w (point b) := by
  constructor
  · simp only [weightedScore, Finset.mul_sum, ← mul_assoc]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (mul_le_pow_level base basePos baseLt (unit i).1 (unit i).2)
      (point_nonneg b i)
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (pow_level_le base baseLt (unit i).1) (point_nonneg b i)

/-- Maximizing over a fixed nonempty family of zero-one witnesses admits
any constant relative accuracy with one countably valued real complement. -/
theorem weighted_family_countable_complement (A : Finset (V → Bool)) (possible : A.Nonempty)
    (base : ℝ) (basePos : 0 < base) (baseLt : base < 1) :
    let n := Fintype.card V
    ∃ (C : Circuit V (n+n+3)) (g : Fin (n+n+3)),
      C.notGates = {g} ∧ C.nonlinearGates.card ≤ n+1 ∧
      (Set.range (fun w : V → ℝ => eval C w g)).Countable ∧
      (∀ w, eval C w g ∈ Set.Icc (0:ℝ) 1) ∧
      (0 < n → (Set.range (fun k : ℕ => eval C (fun _ => base^k) g)).Infinite) ∧
      ∀ w, PositiveUnitWeights w →
        (∀ b ∈ A, base*weightedScore w (point b) ≤ eval C w C.output) ∧
        ∃ b ∈ A, eval C w C.output ≤ weightedScore w (point b) := by
  let index := Fintype.equivFin V
  let input (a : Fin (Fintype.card V) → ℕ) (i : V) := base^a (index i)
  let score (a : Fin (Fintype.card V) → ℕ) := A.sup' possible (fun b => weightedScore (input a) (point b))
  have lowBound (a : Fin (Fintype.card V) → ℕ) : 0 ≤ score a := by
    obtain ⟨b, present⟩ := possible
    exact (score_nonneg (input a) (fun i => (pow_pos basePos _).le) b).trans
      (Finset.le_sup' (fun b => weightedScore (input a) (point b)) present)
  have highBound (a : Fin (Fintype.card V) → ℕ) : score a ≤ (Fintype.card V : ℝ) := by
    apply Finset.sup'_le possible
    intro b _
    apply score_le_card (input a) _ b
    intro i
    simpa only [input, pow_zero] using (pow_right_strictAnti₀ basePos baseLt).antitone
      (Nat.zero_le (a (index i)))
  obtain ⟨C,g,sole,few,countable,unit,infinite,same⟩ :=
    bounded_geometric_table index.symm base basePos baseLt score 0 (Fintype.card V) lowBound highBound
  refine ⟨C,g,sole,few,countable,unit,infinite,?_⟩
  intro w legal
  have weights : input (fun i => level base baseLt (w (index.symm i))) = rounded base baseLt w := by
    funext v
    simp [input, rounded]
  have output : eval C w C.output = A.sup' possible (fun b => weightedScore (rounded base baseLt w) (point b)) := by
    rw [same w (fun v => (legal v).1)]
    dsimp only [score]
    rw [weights]
  rw [output]
  constructor
  · intro b inside
    exact (rounded_score_bounds base basePos baseLt w legal b).1.trans
      (Finset.le_sup' (fun b => weightedScore (rounded base baseLt w) (point b)) inside)
  · obtain ⟨b,inside,value⟩ := Finset.exists_mem_eq_sup' possible
      (fun b => weightedScore (rounded base baseLt w) (point b))
    exact ⟨b,inside,value.le.trans (rounded_score_bounds base basePos baseLt w legal b).2⟩

open PerfectCover (Triple perfectCNF)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open BinaryWeights (RelativeApproximatesOn)

theorem perfect3dm_countable_complement (B : Finset Triple) (possible : Satisfiable (perfectCNF B))
    (η : ℝ) (etaPos : 0 < η) (etaLt : η < 1) :
    let T := B.card
    ∃ (s : ℕ) (C : Circuit ↥B s) (g : Fin s),
      C.notGates = {g} ∧ C.nonlinearGates.card ≤ T+1 ∧
      (Set.range (fun w : ↥B → ℝ => eval C w g)).Countable ∧
      (∀ w, eval C w g ∈ Set.Icc (0:ℝ) 1) ∧
      (0 < T → (Set.range (fun k : ℕ => eval C (fun _ => (1-η)^k) g)).Infinite) ∧
      RelativeApproximatesOn B PositiveUnitWeights (fun w => eval C w C.output) η := by
  classical
  let A := Finset.univ.filter (fun b : ↥B → Bool => Satisfies b (perfectCNF B))
  have iffMem (b : ↥B → Bool) : b ∈ A ↔ Satisfies b (perfectCNF B) := by simp [A]
  have present : A.Nonempty := by
    obtain ⟨b,valid⟩ := possible
    exact ⟨b,(iffMem b).mpr valid⟩
  have basePos : 0 < 1-η := sub_pos.mpr etaLt
  have baseLt : 1-η < 1 := by linarith only [etaPos]
  obtain ⟨C,g,sole,few,countable,unit,infinite,approx⟩ :=
    weighted_family_countable_complement A present (1-η) basePos baseLt
  have card : Fintype.card ↥B = B.card := Fintype.card_of_finset' B (fun _ => Iff.rfl)
  refine ⟨_,C,g,sole,?_,countable,unit,?_,?_⟩
  · simpa only [card] using few
  · intro TPos
    apply infinite
    rw [card]
    exact TPos
  · intro w legal
    obtain ⟨below,b,member,above⟩ := approx w legal
    refine ⟨fun a valid => below a ((iffMem a).mpr valid), b, (iffMem b).mp member, above.trans ?_⟩
    have positive : 0 ≤ weightedScore w (point b) := score_nonneg w (fun i => (legal i).1.le) b
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith only [etaPos] : (1:ℝ) ≤ 1+η) positive

end PEqualNP.ResolutionCover.CountableComplement

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open BinaryWeights (PositiveUnitDiagonal PositiveUnitWeights RelativeApproximatesOn)

variable {c : ℕ}

/-- The same boards exhibit the separation between any finite ranges on
the diagonal and one countably infinite real complement. -/
theorem finite_countable_complement_separation (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (few : collisionPairCount N ≤ 64*c) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ B : Finset Triple,
      4*c*m+2*c+u ≤ B.card ∧ B.card ≤ 294*2^h*(22*c*m+6*c+8*u) ∧
      NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      (∀ (s : ℕ) (C : InternalNot.Circuit ↥B s),
        C.FiniteNotRangeOn PositiveUnitDiagonal →
        RelativeApproximatesOn B PositiveUnitWeights (fun w => InternalNot.eval C w C.output) (1/200) →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) ∧
      ∃ (s : ℕ) (C : InternalNot.Circuit ↥B s) (g : Fin s),
        C.notGates = {g} ∧ C.nonlinearGates.card ≤ B.card+1 ∧
        (Set.range (fun w : ↥B → ℝ => InternalNot.eval C w g)).Countable ∧
        (Set.range (fun k : ℕ => InternalNot.eval C (fun _ => (1-(1/200 : ℝ))^k) g)).Infinite ∧
        RelativeApproximatesOn B PositiveUnitWeights (fun w => InternalNot.eval C w C.output) (1/200) := by
  obtain ⟨B,_,small,large,girth,degree,sat,_,_,_,_,finiteLower⟩ :=
    diagonal_scale_family N m h L cPos mPos hTwo few lower
  have cardPos : 0 < B.card := by
    have positive := Nat.mul_pos (by decide : 0 < 2) cPos
    omega
  obtain ⟨s,C,g,sole,linear,countable,_,infinite,approx⟩ :=
    CountableComplement.perfect3dm_countable_complement B sat (1/200) (by norm_num) (by norm_num)
  exact ⟨B,small,large,girth,degree,sat,finiteLower,s,C,g,sole,linear,countable,infinite cardPos,approx⟩

end PEqualNP.SparsePartite.Collision
