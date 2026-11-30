import DiagonalScaleMatchingLowerBound

/-!
# Finite-range complements for weighted matching and finite tables

For n inputs quantized to the levels 0 through K, the complement acts only on
the sum of the level indices. Its alphabet has at most n*K+1 elements. The
positive affine gates recover the complement of an injective positional code
from the same signal. Every pair consisting of the code and its complement
belongs to an antichain, so a nondecreasing binary gate can read any table.

Two serial complements can split the rank into quotient and remainder.
Their alphabet sizes are sufficient when their product is at least n*K+1.

Specializing to geometric rounding lets two such gates approximate the least
and greatest weight of a perfect 3DM on the same fixed board. This is a gate
count with arbitrary nondecreasing real gates. Their descriptions may store
the entire table of rounded weight vectors.
-/

namespace PEqualNP.ResolutionCover.BoundedComplement

open InternalNot (Circuit Gate child eval)
open scoped BigOperators

variable {V : Type} {n K p : ℕ}

private def radix (K : ℕ) : ℕ := K+2

private def natCode (x : Fin n → Fin (K+1)) : ℕ :=
  ∑ i, radix K ^ i.val * (x i).val

private theorem natCode_succ (x : Fin (n+1) → Fin (K+1)) :
    natCode x = (x 0).val + radix K * natCode (fun i : Fin n => x i.succ) := by
  simp only [natCode, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  apply congrArg (fun z : ℕ => (x 0).val + z)
  exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)

private theorem natCode_injective (n K : ℕ) : Function.Injective (@natCode n K) := by
  induction n with
  | zero =>
    intro x y _
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    intro x y same
    rw [natCode_succ x, natCode_succ y] at same
    have ltRadix (d : Fin (K+1)) : d.val < radix K := by
      have := d.isLt
      unfold radix
      omega
    have digitMod (d : Fin (K+1)) (a : ℕ) : (d.val + radix K*a) % radix K = d.val := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod, add_zero]
      simp only [Nat.mod_eq_of_lt (ltRadix d)]
    have firstNat : (x 0).val = (y 0).val := by
      simpa only [digitMod] using congrArg (fun a => a % radix K) same
    rw [firstNat] at same
    have restNat := Nat.add_left_cancel same
    have radixPos : 0 < radix K := by unfold radix; omega
    have rest := ih (Nat.eq_of_mul_eq_mul_left radixPos restNat)
    exact funext (Fin.cases (Fin.ext firstNat) (fun i => congrFun rest i))

private noncomputable def scale (n K : ℕ) : ℝ := 1/((n*K+1 : ℕ):ℝ)

private theorem scale_pos (n K : ℕ) : 0 < scale n K := by
  unfold scale
  positivity

private noncomputable def codeWeight (K : ℕ) (i : Fin n) : ℝ :=
  scale n K * ((radix K:ℝ)^i.val/(radix K:ℝ)^n)

private theorem radix_ge (K : ℕ) : (1:ℝ) ≤ (radix K:ℝ) := by
  exact_mod_cast (show 1 ≤ radix K by unfold radix; omega)

private theorem codeWeight_nonneg (K : ℕ) (i : Fin n) : 0 ≤ codeWeight K i := by
  unfold codeWeight
  exact mul_nonneg (scale_pos n K).le (div_nonneg (by positivity) (by positivity))

private theorem codeWeight_le (K : ℕ) (i : Fin n) : codeWeight K i ≤ scale n K := by
  have prev : 0 < (radix K:ℝ)^n := pow_pos (zero_lt_one.trans_le (radix_ge K)) _
  have ratio : (radix K:ℝ)^i.val / (radix K:ℝ)^n ≤ 1 :=
    (div_le_one prev).mpr (pow_le_pow_right₀ (radix_ge K) i.isLt.le)
  simpa only [codeWeight, mul_one] using mul_le_mul_of_nonneg_left ratio (scale_pos n K).le

private noncomputable def realCode (x : Fin n → Fin (K+1)) : ℝ :=
  scale n K * ((natCode x:ℝ)/(radix K:ℝ)^n)

private theorem weightedCode (x : Fin n → Fin (K+1)) :
    (∑ i, codeWeight K i * ((x i).val:ℝ)) = realCode x := by
  simp only [realCode, natCode, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
    codeWeight, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem realCode_injective (n K : ℕ) : Function.Injective (@realCode n K) := by
  intro x y same
  unfold realCode at same
  have divEq := mul_left_cancel₀ (ne_of_gt (scale_pos n K)) same
  have cross := congrArg (fun z : ℝ => z*(radix K:ℝ)^n) divEq
  have denom : (radix K:ℝ)^n ≠ 0 := (pow_pos (zero_lt_one.trans_le (radix_ge K)) n).ne'
  simp only [div_mul_cancel₀ _ denom] at cross
  exact natCode_injective n K (by exact_mod_cast cross)

private noncomputable def codePoint (x : Fin n → Fin (K+1)) : ℝ × ℝ :=
  (realCode x, 1-realCode x)

private theorem codePoint_le_eq {x y : Fin n → Fin (K+1)} (le : codePoint x ≤ codePoint y) :
    x = y := by
  have forward : realCode x ≤ realCode y := le.1
  have backward : 1-realCode x ≤ 1-realCode y := le.2
  exact realCode_injective n K (le_antisymm forward (by linarith only [backward]))

private noncomputable def decoderFloor (F : (Fin n → Fin (K+1)) → ℝ) : ℝ := by
  classical
  exact (Finset.univ.image F).min' ⟨F (fun _ => 0), Finset.mem_image_of_mem F (Finset.mem_univ _)⟩

private noncomputable def candidates (F : (Fin n → Fin (K+1)) → ℝ) (z : ℝ × ℝ) : Finset ℝ := by
  classical
  exact insert (decoderFloor F) ((Finset.univ.filter (fun x => codePoint x ≤ z)).image F)

private theorem mem_candidates (F : (Fin n → Fin (K+1)) → ℝ) (z : ℝ × ℝ) (a : ℝ) :
    a ∈ candidates F z ↔ a = decoderFloor F ∨ ∃ x, codePoint x ≤ z ∧ F x = a := by
  classical
  simp only [candidates, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def decoder (F : (Fin n → Fin (K+1)) → ℝ) (z : ℝ × ℝ) : ℝ :=
  (candidates F z).max' ⟨decoderFloor F, (mem_candidates F z _).mpr (Or.inl rfl)⟩

private theorem decoder_mono (F : (Fin n → Fin (K+1)) → ℝ) : Monotone (decoder F) := by
  intro a b growth
  apply Finset.le_max'
  rcases (mem_candidates F a _).mp (Finset.max'_mem _ _) with atFloor | ⟨x, below, value⟩
  · exact (mem_candidates F b _).mpr (Or.inl atFloor)
  · exact (mem_candidates F b _).mpr (Or.inr ⟨x, below.trans growth, value⟩)

private theorem decoder_at_code (F : (Fin n → Fin (K+1)) → ℝ) (x : Fin n → Fin (K+1)) :
    decoder F (codePoint x) = F x := by
  classical
  apply le_antisymm
  · apply Finset.max'_le
    intro a member
    rcases (mem_candidates F (codePoint x) a).mp member with eq | ⟨y, below, eq⟩
    · rw [eq]
      exact Finset.min'_le _ (F x) (Finset.mem_image_of_mem F (Finset.mem_univ x))
    · rw [← eq, codePoint_le_eq below]
  · exact Finset.le_max' _ _ ((mem_candidates F (codePoint x) _).mpr (Or.inr ⟨x,le_rfl,rfl⟩))

private def rawWire (i : Fin n) : Fin (n+n+(4+p)) := (i.castAdd n).castAdd (4+p)

private def digitWire (i : Fin n) : Fin (n+n+(4+p)) := (Fin.natAdd n i).castAdd (4+p)

private def affineWire (n : ℕ) (i : Fin 4) : Fin (n+n+(4+p)) :=
  Fin.natAdd (n+n) (i.castAdd p)

private def outputWire (n : ℕ) (j : Fin p) : Fin (n+n+(4+p)) :=
  Fin.natAdd (n+n) (Fin.natAdd 4 j)

private def inputWeights (a : Fin n → ℝ) : Fin (n+n) → ℝ :=
  Fin.addCases (fun _ : Fin n => 0) a

private theorem inputWeights_nonneg (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∀ i, 0 ≤ inputWeights a i :=
  Fin.addCases (motive := fun i => 0 ≤ inputWeights a i)
    (fun i => by simp only [inputWeights, Fin.addCases_left, le_refl])
    (fun i => by simpa only [inputWeights, Fin.addCases_right] using ha i)

private noncomputable def countWeights (n K : ℕ) : Fin (n+n+1) → ℝ :=
  Fin.lastCases 0 (inputWeights (fun _ : Fin n => scale n K))

private theorem countWeights_nonneg (n K : ℕ) (i : Fin (n+n+1)) : 0 ≤ countWeights n K i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [countWeights]
  · simpa only [countWeights, Fin.lastCases_castSucc] using
      inputWeights_nonneg _ (fun _ => (scale_pos n K).le) j

private noncomputable def backWeights (n K : ℕ) : Fin (n+n+3) → ℝ :=
  Fin.lastCases 1 (Fin.lastCases 0 (Fin.lastCases 0
    (inputWeights (fun i : Fin n => scale n K - codeWeight K i))))

private theorem backWeights_nonneg (n K : ℕ) (i : Fin (n+n+3)) : 0 ≤ backWeights n K i := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [backWeights]
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · simp [backWeights]
    · refine Fin.lastCases ?_ (fun a => ?_) a
      · simp [backWeights]
      · simpa only [backWeights, Fin.lastCases_castSucc] using
          inputWeights_nonneg _ (fun i => sub_nonneg.mpr (codeWeight_le K i)) a

private noncomputable def digitGate (Q : Fin n → ℝ → Fin (K+1))
    (mono : ∀ i, Monotone (Q i)) (i : Fin n) : Gate V (n+i.val) :=
  let raw : Fin (n+i.val) := ⟨i.val, by have hi := i.isLt; omega⟩
  .mono (.nonlinear (fun z => ((Q i z.1).val:ℝ))
    (fun a b growth => by
      change ((Q i a.1).val:ℝ) ≤ ((Q i b.1).val:ℝ)
      exact_mod_cast (show (Q i a.1).val ≤ (Q i b.1).val from mono i growth.1)) raw raw)

private noncomputable def codeGate (n K : ℕ) (i : Fin 4) : Gate V (n+n+i.val) :=
  match i with
  | ⟨0,_⟩ => .mono (.affine 0 (inputWeights (codeWeight K))
      (inputWeights_nonneg _ (codeWeight_nonneg K)))
  | ⟨1,_⟩ => .mono (.affine 0 (countWeights n K) (countWeights_nonneg n K))
  | ⟨2,_⟩ => .neg (Fin.last (n+n+1))
  | ⟨3,_⟩ => .mono (.affine 0 (backWeights n K) (backWeights_nonneg n K))
  | ⟨i+4,h⟩ => False.elim (by omega)

private noncomputable def readingGate (F : (Fin n → Fin (K+1)) → ℝ) (j : Fin p) :
    Gate V (n+n+(Fin.natAdd 4 j).val) :=
  .mono (.nonlinear (decoder F) (decoder_mono F)
    ⟨n+n, by change n+n < n+n+(4+j.val); omega⟩
    ⟨n+n+3, by change n+n+3 < n+n+(4+j.val); omega⟩)

private noncomputable def tableCircuit (inputAt : Fin n → V) (Q : Fin n → ℝ → Fin (K+1))
    (mono : ∀ i, Monotone (Q i)) (F : Fin p → (Fin n → Fin (K+1)) → ℝ) :
    Circuit V (n+n+(4+p)) where
  gates := Fin.addCases (motive := fun g => Gate V g.val)
    (Fin.addCases (motive := fun g => Gate V g.val)
      (fun i => .mono (.input (inputAt i))) (fun i => digitGate Q mono i))
    (Fin.addCases (motive := fun g => Gate V (n+n+g.val))
      (codeGate n K) (fun j => readingGate (F j) j))
  output := affineWire n 0

section Evaluation

variable (inputAt : Fin n → V) (Q : Fin n → ℝ → Fin (K+1))
  (mono : ∀ i, Monotone (Q i)) (F : Fin p → (Fin n → Fin (K+1)) → ℝ)

local notation "C" => tableCircuit inputAt Q mono F

private theorem gate_raw (i : Fin n) : (C).gates (rawWire i) = .mono (.input (inputAt i)) := by
  simp only [tableCircuit, rawWire, Fin.addCases_left]

private theorem gate_digit (i : Fin n) : (C).gates (digitWire i) = digitGate Q mono i := by
  simp only [tableCircuit, digitWire, Fin.addCases_left, Fin.addCases_right]

private theorem gate_affine (i : Fin 4) : (C).gates (affineWire n i) = codeGate n K i := by
  simp only [tableCircuit, affineWire, Fin.addCases_left, Fin.addCases_right]

private theorem gate_reading (j : Fin p) : (C).gates (outputWire n j) = readingGate (F j) j := by
  simp only [tableCircuit, outputWire, Fin.addCases_right]

private theorem notGates_eq : (C).notGates = {affineWire n 2} := by
  ext g
  refine Fin.addCases (motive := fun g => g ∈ (C).notGates ↔ g ∈ ({affineWire n 2} : Finset _)) ?_ ?_ g
  · intro first
    refine Fin.addCases (motive := fun i => i.castAdd (4+p) ∈ (C).notGates ↔
      i.castAdd (4+p) ∈ ({affineWire n 2} : Finset _)) ?_ ?_ first
    · intro i
      change rawWire i ∈ (C).notGates ↔ rawWire i ∈ ({affineWire n 2} : Finset _)
      have different : rawWire i ≠ (affineWire n 2 : Fin (n+n+(4+p))) := by
        intro eq
        have position := congrArg Fin.val eq
        change i.val = n+n+2 at position
        have := i.isLt
        omega
      simp [Circuit.isNot, gate_raw, different]
    · intro i
      change digitWire i ∈ (C).notGates ↔ digitWire i ∈ ({affineWire n 2} : Finset _)
      have different : digitWire i ≠ (affineWire n 2 : Fin (n+n+(4+p))) := by
        intro eq
        have position := congrArg Fin.val eq
        change n+i.val = n+n+2 at position
        have := i.isLt
        omega
      simp [Circuit.isNot, gate_digit, digitGate, different]
  · intro last
    refine Fin.addCases (motive := fun i => Fin.natAdd (n+n) i ∈ (C).notGates ↔
      Fin.natAdd (n+n) i ∈ ({affineWire n 2} : Finset _)) ?_ ?_ last
    · intro i
      change affineWire n i ∈ (C).notGates ↔ affineWire n i ∈ ({affineWire n 2} : Finset _)
      fin_cases i <;> rw [Circuit.mem_notGates, Circuit.isNot, gate_affine] <;>
        simp [codeGate, affineWire, Fin.ext_iff]
    · intro j
      change outputWire n j ∈ (C).notGates ↔ outputWire n j ∈ ({affineWire n 2} : Finset _)
      have different : outputWire n j ≠ affineWire n 2 := by
        intro eq
        have position := congrArg Fin.val eq
        change n+n+(4+j.val) = n+n+2 at position
        omega
      simp [Circuit.isNot, gate_reading, readingGate, different]

private theorem nonlinearGates_le : (C).nonlinearGates.card ≤ n+p := by
  let encoded := Finset.univ.image (digitWire : Fin n → Fin (n+n+(4+p)))
  let outputs := Finset.univ.image (outputWire n : Fin p → Fin (n+n+(4+p)))
  have inside : (C).nonlinearGates ⊆ encoded ∪ outputs := by
    intro g
    refine Fin.addCases (motive := fun g => g ∈ (C).nonlinearGates → g ∈ encoded ∪ outputs) ?_ ?_ g
    · intro first
      refine Fin.addCases (motive := fun i => i.castAdd (4+p) ∈ (C).nonlinearGates →
        i.castAdd (4+p) ∈ encoded ∪ outputs) ?_ ?_ first
      · intro i h
        change rawWire i ∈ (C).nonlinearGates at h
        simp [Circuit.isNonlinear, gate_raw] at h
      · intro i _
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · intro last
      refine Fin.addCases (motive := fun i => Fin.natAdd (n+n) i ∈ (C).nonlinearGates →
        Fin.natAdd (n+n) i ∈ encoded ∪ outputs) ?_ ?_ last
      · intro i h
        change affineWire n i ∈ (C).nonlinearGates at h
        fin_cases i <;> simp [Circuit.isNonlinear, gate_affine, codeGate] at h
      · intro j _
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  refine (Finset.card_le_card inside).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact Finset.card_image_le.trans (by simp)
  · exact Finset.card_image_le.trans (by simp)

private theorem eval_raw (w : V → ℝ) (i : Fin n) : eval C w (rawWire i) = w (inputAt i) := by
  rw [eval, gate_raw]

private theorem eval_digit (w : V → ℝ) (i : Fin n) :
    eval C w (digitWire i) = ((Q i (w (inputAt i))).val:ℝ) := by
  rw [eval, gate_digit]
  change ((Q i (eval C w (rawWire i))).val:ℝ) = _
  rw [eval_raw]

private theorem sum_digits (w : V → ℝ) (a : Fin n → ℝ) :
    (∑ i : Fin (n+n), inputWeights a i * eval C w (i.castAdd (4+p))) =
      ∑ i, a i * ((Q i (w (inputAt i))).val:ℝ) := by
  rw [Fin.sum_univ_add]
  simp only [inputWeights, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]
  change (∑ i : Fin n, a i * eval C w (digitWire i)) = _
  simp only [eval_digit]

private theorem eval_packed (w : V → ℝ) :
    eval C w (affineWire n 0) = realCode (fun i => Q i (w (inputAt i))) := by
  rw [eval, gate_affine]
  change 0+(∑ i : Fin (n+n), inputWeights (codeWeight K) i * eval C w (i.castAdd (4+p))) = _
  rw [zero_add, sum_digits, weightedCode]

private theorem eval_count (w : V → ℝ) :
    eval C w (affineWire n 1) = scale n K * ∑ i, ((Q i (w (inputAt i))).val:ℝ) := by
  rw [eval, gate_affine]
  change 0+(∑ i : Fin (n+n+1), countWeights n K i * eval C w (child (affineWire n 1) i)) = _
  rw [zero_add, Fin.sum_univ_castSucc]
  simp only [countWeights, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero]
  change (∑ i : Fin (n+n), inputWeights (fun _ : Fin n => scale n K) i *
    eval C w (i.castAdd (4+p))) = _
  rw [sum_digits, Finset.mul_sum]

private theorem eval_complement (w : V → ℝ) :
    eval C w (affineWire n 2) = 1-scale n K * ∑ i, ((Q i (w (inputAt i))).val:ℝ) := by
  rw [eval, gate_affine]
  change 1-eval C w (affineWire n 1) = _
  rw [eval_count]

private theorem eval_back (w : V → ℝ) :
    eval C w (affineWire n 3) = 1-realCode (fun i => Q i (w (inputAt i))) := by
  rw [eval, gate_affine]
  change 0+(∑ i : Fin (n+n+3), backWeights n K i * eval C w (child (affineWire n 3) i)) = _
  rw [zero_add, Fin.sum_univ_castSucc]
  simp only [backWeights, Fin.lastCases_castSucc, Fin.lastCases_last, one_mul]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero]
  change (∑ i : Fin (n+n), inputWeights (fun i => scale n K-codeWeight K i) i *
    eval C w (i.castAdd (4+p))) + eval C w (affineWire n 2) = _
  rw [sum_digits, eval_complement, ← weightedCode]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem eval_output (w : V → ℝ) (j : Fin p) :
    eval C w (outputWire n j) = F j (fun i => Q i (w (inputAt i))) := by
  rw [eval, gate_reading]
  change decoder (F j) (eval C w (affineWire n 0), eval C w (affineWire n 3)) = _
  rw [eval_packed, eval_back]
  exact decoder_at_code (F j) _

private theorem alphabet (w : V → ℝ) :
    ∃ d : Fin (n*K+1), eval C w (affineWire n 2) = 1-scale n K * (d.val:ℝ) := by
  let level (i : Fin n) := (Q i (w (inputAt i))).val
  have cap : (∑ i, level i) ≤ n*K := by
    calc
      _ ≤ ∑ _ : Fin n, K := Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (Q i _).isLt)
      _ = _ := by simp
  refine ⟨⟨∑ i, level i, Nat.lt_succ_of_le cap⟩, ?_⟩
  rw [eval_complement]
  simp only [Nat.cast_sum, level]

end Evaluation

/-- An arbitrary collection of tables on a grid of n monotone finite-valued inputs
uses n quantizers, one decoder per output, and a single common real complement. -/
theorem finite_grid_tables (inputAt : Fin n → V) (Q : Fin n → ℝ → Fin (K+1))
    (mono : ∀ i, Monotone (Q i)) (F : Fin p → (Fin n → Fin (K+1)) → ℝ) :
    ∃ (C : Circuit V (n+n+(4+p))) (g : Fin (n+n+(4+p))) (out : Fin p → Fin (n+n+(4+p)))
      (A : Finset ℝ),
      C.notGates = {g} ∧ C.nonlinearGates.card ≤ n+p ∧ A.card ≤ n*K+1 ∧
      (∀ w : V → ℝ, eval C w g ∈ A ∧ eval C w g ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ (w : V → ℝ) j, eval C w (out j) = F j (fun i => Q i (w (inputAt i))) := by
  classical
  let values (d : Fin (n*K+1)) := 1-scale n K * (d.val:ℝ)
  refine ⟨tableCircuit inputAt Q mono F, affineWire n 2, outputWire n,
    Finset.univ.image values, notGates_eq inputAt Q mono F, nonlinearGates_le inputAt Q mono F,
    Finset.card_image_le.trans (by simp), ?_, eval_output inputAt Q mono F⟩
  intro w
  obtain ⟨d, value⟩ := alphabet inputAt Q mono F w
  rw [value]
  have nonneg : 0 ≤ scale n K * (d.val:ℝ) := mul_nonneg (scale_pos n K).le (by positivity)
  have atMost : scale n K * (d.val:ℝ) ≤ 1 := by
    have numerator : (d.val:ℝ) ≤ ((n*K+1 : ℕ):ℝ) := by exact_mod_cast d.isLt.le
    rw [scale, one_div, inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr numerator
  exact ⟨Finset.mem_image_of_mem values (Finset.mem_univ d), ⟨sub_nonneg.mpr atMost, by linarith⟩⟩



/-- Normalize the integer quotient by the number of possible upper digits. -/
noncomputable def upperDigit (a b : ℕ) (x : ℝ) : ℝ :=
  ((⌊x / (b : ℝ)⌋ : ℤ) : ℝ) / (a : ℝ)

theorem upperDigit_mono (a b : ℕ) (aPos : 0 < a) (bPos : 0 < b) :
    Monotone (upperDigit a b) := by
  intro x y ordered
  have realA : 0 < (a : ℝ) := by exact_mod_cast aPos
  have realB : 0 < (b : ℝ) := by exact_mod_cast bPos
  have floorOrder : ⌊x / (b : ℝ)⌋ ≤ ⌊y / (b : ℝ)⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right ordered realB.le)
  have castOrder : ((⌊x / (b : ℝ)⌋ : ℤ) : ℝ) ≤ ((⌊y / (b : ℝ)⌋ : ℤ) : ℝ) := by
    exact_mod_cast floorOrder
  exact div_le_div_of_nonneg_right castOrder realA.le

/-- One complement of the upper digit supplies the affine input to the lower digit's complement. -/
theorem rank_digits (a b R : ℕ) (aPos : 0 < a) (bPos : 0 < b) (rankSmall : R < a*b) :
    upperDigit a b (R : ℝ) = ((R / b : ℕ) : ℝ) / (a : ℝ) ∧
      (R : ℝ) / (b : ℝ) + (a : ℝ)*(1 - upperDigit a b (R : ℝ)) - (a : ℝ) =
        ((R % b : ℕ) : ℝ) / (b : ℝ) ∧
      R / b < a ∧ R % b < b := by
  have upper : upperDigit a b (R : ℝ) = ((R / b : ℕ) : ℝ) / (a : ℝ) := by
    unfold upperDigit
    rw [Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv, Int.cast_natCast]
  have aNe : (a : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast aPos)
  have bNe : (b : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast bPos)
  have splitRank : (b : ℝ)*((R / b : ℕ) : ℝ) + ((R % b : ℕ) : ℝ) = (R : ℝ) := by
    exact_mod_cast Nat.div_add_mod R b
  have divRank : (R : ℝ) / (b : ℝ) = ((R / b : ℕ) : ℝ) + ((R % b : ℕ) : ℝ) / (b : ℝ) := by
    apply (div_eq_iff bNe).mpr
    rw [add_mul, div_mul_cancel₀ _ bNe]
    simpa only [mul_comm] using splitRank.symm
  have scaledUpper : (a : ℝ)*(((R / b : ℕ) : ℝ) / (a : ℝ)) = ((R / b : ℕ) : ℝ) := by
    rw [mul_comm, div_mul_cancel₀ _ aNe]
  refine ⟨upper, ?_, (Nat.div_lt_iff_lt_mul bPos).mpr rankSmall, Nat.mod_lt R bPos⟩
  rw [upper, divRank, mul_sub, mul_one, scaledUpper]
  ring

/-- A positive linear combination of the two outputs recovers the complement of the rank up to translation. -/
theorem rank_digits_decode (a b : ℕ) (x : ℝ) (bPos : 0 < b) :
    (a : ℝ)*(b : ℝ)*(1 - upperDigit a b x) +
      (b : ℝ)*(1 - (x / (b : ℝ) + (a : ℝ)*(1 - upperDigit a b x) - (a : ℝ))) =
        (a : ℝ)*(b : ℝ) + (b : ℝ) - x := by
  have bNe : (b : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast bPos)
  have scaled : (b : ℝ)*(x / (b : ℝ)) = x := by
    rw [mul_comm, div_mul_cancel₀ _ bNe]
  calc
    _ = (a : ℝ)*(b : ℝ) + (b : ℝ) - (b : ℝ)*(x / (b : ℝ)) := by ring
    _ = _ := by rw [scaled]


private def layeredRaw (i : Fin n) : Fin (n+n+(7+p)) := (i.castAdd n).castAdd (7+p)

private def layeredDigit (i : Fin n) : Fin (n+n+(7+p)) := (Fin.natAdd n i).castAdd (7+p)

private def layeredCore (n : ℕ) (i : Fin 7) : Fin (n+n+(7+p)) :=
  Fin.natAdd (n+n) (i.castAdd p)

private def layeredOut (n : ℕ) (j : Fin p) : Fin (n+n+(7+p)) :=
  Fin.natAdd (n+n) (Fin.natAdd 7 j)

private def rankWeights (n : ℕ) : Fin (n+n+1) → ℝ :=
  Fin.lastCases 0 (inputWeights (fun _ : Fin n => 1))

private theorem rankWeights_nonneg (n : ℕ) (i : Fin (n+n+1)) : 0 ≤ rankWeights n i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [rankWeights]
  · simpa only [rankWeights, Fin.lastCases_castSucc] using
      inputWeights_nonneg _ (fun _ => zero_le_one) j

private noncomputable def remainderWeights (n a b : ℕ) : Fin (n+n+4) → ℝ :=
  Fin.addCases (fun _ : Fin (n+n) => 0) ![0,1/(b:ℝ),0,(a:ℝ)]

private theorem remainderWeights_nonneg (n a b : ℕ) (i : Fin (n+n+4)) :
    0 ≤ remainderWeights n a b i := by
  refine Fin.addCases (motive := fun j => 0 ≤ remainderWeights n a b j) ?_ ?_ i
  · intro j
    simp only [remainderWeights, Fin.addCases_left, le_refl]
  · intro j
    fin_cases j <;> simp [remainderWeights, Fin.addCases_right]

private noncomputable def layeredBackWeights (n K a b : ℕ) : Fin (n+n+6) → ℝ :=
  Fin.addCases (inputWeights (fun i : Fin n => scale n K-codeWeight K i))
    ![0,0,0,scale n K*(a:ℝ)*b,0,scale n K*b]

private theorem layeredBackWeights_nonneg (n K a b : ℕ) (i : Fin (n+n+6)) :
    0 ≤ layeredBackWeights n K a b i := by
  refine Fin.addCases (motive := fun j => 0 ≤ layeredBackWeights n K a b j) ?_ ?_ i
  · intro j
    simpa only [layeredBackWeights, Fin.addCases_left] using
      inputWeights_nonneg _ (fun i => sub_nonneg.mpr (codeWeight_le K i)) j
  · intro j
    fin_cases j <;> simp [layeredBackWeights, Fin.addCases_right] <;> unfold scale <;> positivity

private noncomputable def layeredCoreGate (n K a b : ℕ) (aPos : 0 < a) (bPos : 0 < b)
    (i : Fin 7) : Gate V (n+n+i.val) :=
  match i with
  | ⟨0,_⟩ => .mono (.affine 0 (inputWeights (codeWeight K))
      (inputWeights_nonneg _ (codeWeight_nonneg K)))
  | ⟨1,_⟩ => .mono (.affine 0 (rankWeights n) (rankWeights_nonneg n))
  | ⟨2,_⟩ => .mono (.nonlinear (fun z => upperDigit a b z.1)
      (fun _ _ ordered => upperDigit_mono a b aPos bPos ordered.1)
      (Fin.last (n+n+1)) (Fin.last (n+n+1)))
  | ⟨3,_⟩ => .neg (Fin.last (n+n+2))
  | ⟨4,_⟩ => .mono (.affine (-(a:ℝ)) (remainderWeights n a b) (remainderWeights_nonneg n a b))
  | ⟨5,_⟩ => .neg (Fin.last (n+n+4))
  | ⟨6,_⟩ => .mono (.affine (1-scale n K*((a:ℝ)*b+b))
      (layeredBackWeights n K a b) (layeredBackWeights_nonneg n K a b))
  | ⟨j+7,impossible⟩ => False.elim (by omega)

private noncomputable def layeredReadGate (F : (Fin n → Fin (K+1)) → ℝ) (j : Fin p) :
    Gate V (n+n+(Fin.natAdd 7 j).val) :=
  .mono (.nonlinear (decoder F) (decoder_mono F)
    ⟨n+n, by change n+n < n+n+(7+j.val); omega⟩
    ⟨n+n+6, by change n+n+6 < n+n+(7+j.val); omega⟩)

private noncomputable def layeredGridCircuit (inputAt : Fin n → V) (Q : Fin n → ℝ → Fin (K+1))
    (mono : ∀ i, Monotone (Q i)) (F : Fin p → (Fin n → Fin (K+1)) → ℝ)
    (a b : ℕ) (aPos : 0 < a) (bPos : 0 < b) : Circuit V (n+n+(7+p)) where
  gates := Fin.addCases (motive := fun g => Gate V g.val)
    (Fin.addCases (motive := fun g => Gate V g.val)
      (fun i => .mono (.input (inputAt i))) (fun i => digitGate Q mono i))
    (Fin.addCases (motive := fun g => Gate V (n+n+g.val))
      (layeredCoreGate n K a b aPos bPos) (fun j => layeredReadGate (F j) j))
  output := layeredCore n 0

section LayeredGridEval

variable (inputAt : Fin n → V) (Q : Fin n → ℝ → Fin (K+1)) (mono : ∀ i, Monotone (Q i))
  (F : Fin p → (Fin n → Fin (K+1)) → ℝ) (a b : ℕ) (aPos : 0 < a) (bPos : 0 < b)

local notation "D" => layeredGridCircuit inputAt Q mono F a b aPos bPos

private theorem layered_gate_raw (i : Fin n) : (D).gates (layeredRaw i) = .mono (.input (inputAt i)) := by
  simp only [layeredGridCircuit, layeredRaw, Fin.addCases_left]

private theorem layered_gate_digit (i : Fin n) : (D).gates (layeredDigit i) = digitGate Q mono i := by
  simp only [layeredGridCircuit, layeredDigit, Fin.addCases_left, Fin.addCases_right]

private theorem layered_gate_core (i : Fin 7) :
    (D).gates (layeredCore n i) = layeredCoreGate n K a b aPos bPos i := by
  simp only [layeredGridCircuit, layeredCore, Fin.addCases_left, Fin.addCases_right]

private theorem layered_gate_read (j : Fin p) : (D).gates (layeredOut n j) = layeredReadGate (F j) j := by
  simp only [layeredGridCircuit, layeredOut, Fin.addCases_right]

private theorem layered_notGates : (D).notGates = {layeredCore n 3, layeredCore n 5} := by
  ext g
  let negs : Finset (Fin (n+n+(7+p))) := {layeredCore n 3,layeredCore n 5}
  change g ∈ (D).notGates ↔ g ∈ negs
  refine Fin.addCases (motive := fun g => g ∈ (D).notGates ↔ g ∈ negs) ?_ ?_ g
  · intro first
    have out (j : Fin (n+n)) (i : Fin 7) :
        j.castAdd (7+p) ≠ layeredCore n i := by
      intro eq
      have valEq := congrArg Fin.val eq
      change j.val = n+n+i.val at valEq
      have bound := j.isLt
      omega
    have no (j : Fin (n+n)) : j.castAdd (7+p) ∉ negs := by
      simp [negs,out]
    refine Fin.addCases (motive := fun j => j.castAdd (7+p) ∈ (D).notGates ↔
      j.castAdd (7+p) ∈ negs) ?_ ?_ first
    · intro i
      change layeredRaw i ∈ (D).notGates ↔ (i.castAdd n).castAdd (7+p) ∈ negs
      simp only [no, Circuit.mem_notGates, Circuit.isNot, layered_gate_raw, Bool.false_eq_true]
    · intro i
      change layeredDigit i ∈ (D).notGates ↔ (Fin.natAdd n i).castAdd (7+p) ∈ negs
      simp only [no, Circuit.mem_notGates, Circuit.isNot, layered_gate_digit, digitGate, Bool.false_eq_true]
  · intro last
    refine Fin.addCases (motive := fun j => Fin.natAdd (n+n) j ∈ (D).notGates ↔
      Fin.natAdd (n+n) j ∈ negs) ?_ ?_ last
    · intro i
      change layeredCore n i ∈ (D).notGates ↔ layeredCore n i ∈ negs
      fin_cases i <;> rw [Circuit.mem_notGates, Circuit.isNot, layered_gate_core] <;>
        simp [layeredCoreGate, negs, layeredCore, Fin.ext_iff]
    · intro j
      change layeredOut n j ∈ (D).notGates ↔ layeredOut n j ∈ negs
      have out (i : Fin 7) : layeredOut n j ≠ layeredCore n i := by
        intro eq
        have valEq := congrArg Fin.val eq
        change n+n+(7+j.val) = n+n+i.val at valEq
        have bound := i.isLt
        omega
      simp [Circuit.isNot, layered_gate_read, layeredReadGate, negs,out]

private theorem layered_nonlinearGates : (D).nonlinearGates.card ≤ n+p+1 := by
  let body := (Finset.univ.image (layeredDigit : Fin n → Fin (n+n+(7+p)))) ∪
    Finset.univ.image (layeredOut n : Fin p → Fin (n+n+(7+p)))
  have inside : (D).nonlinearGates ⊆ insert (layeredCore n 2) body := by
    intro g
    refine Fin.addCases (motive := fun g => g ∈ (D).nonlinearGates → g ∈ insert (layeredCore n 2) body) ?_ ?_ g
    · intro first
      refine Fin.addCases (motive := fun i => i.castAdd (7+p) ∈ (D).nonlinearGates →
        i.castAdd (7+p) ∈ insert (layeredCore n 2) body) ?_ ?_ first
      · intro i h
        change layeredRaw i ∈ (D).nonlinearGates at h
        simp [Circuit.isNonlinear, layered_gate_raw] at h
      · intro i _
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · intro last
      refine Fin.addCases (motive := fun i => Fin.natAdd (n+n) i ∈ (D).nonlinearGates →
        Fin.natAdd (n+n) i ∈ insert (layeredCore n 2) body) ?_ ?_ last
      · intro i h
        change layeredCore n i ∈ (D).nonlinearGates at h
        change layeredCore n i ∈ insert (layeredCore n 2) body
        fin_cases i <;> simp [Circuit.isNonlinear, layered_gate_core, layeredCoreGate] at h
        exact Finset.mem_insert_self _ _
      · intro j _
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have bodyCard : body.card ≤ n+p := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
  exact (Finset.card_le_card inside).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right bodyCard 1))

private theorem layered_eval_raw (w : V → ℝ) (i : Fin n) : eval D w (layeredRaw i) = w (inputAt i) := by
  rw [eval, layered_gate_raw]

private theorem layered_eval_digit (w : V → ℝ) (i : Fin n) :
    eval D w (layeredDigit i) = ((Q i (w (inputAt i))).val:ℝ) := by
  rw [eval, layered_gate_digit]
  change ((Q i (eval D w (layeredRaw i))).val:ℝ) = _
  rw [layered_eval_raw]

private theorem layered_sum_digits (w : V → ℝ) (weight : Fin n → ℝ) :
    (∑ i : Fin (n+n), inputWeights weight i * eval D w (i.castAdd (7+p))) =
      ∑ i, weight i * ((Q i (w (inputAt i))).val:ℝ) := by
  rw [Fin.sum_univ_add]
  simp only [inputWeights, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]
  change (∑ i : Fin n, weight i * eval D w (layeredDigit i)) = _
  simp only [layered_eval_digit]

private theorem layered_eval_packed (w : V → ℝ) :
    eval D w (layeredCore n 0) = realCode (fun i => Q i (w (inputAt i))) := by
  rw [eval, layered_gate_core]
  change 0+(∑ i : Fin (n+n), inputWeights (codeWeight K) i * eval D w (i.castAdd (7+p))) = _
  rw [zero_add, layered_sum_digits, weightedCode]

private def totalRank (w : V → ℝ) : ℕ := ∑ i, (Q i (w (inputAt i))).val

private theorem totalRank_le (w : V → ℝ) : totalRank inputAt Q w ≤ n*K := by
  calc
    _ ≤ ∑ _ : Fin n, K := Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (Q i _).isLt)
    _ = _ := by simp

private theorem layered_eval_rank (w : V → ℝ) :
    eval D w (layeredCore n 1) = (totalRank inputAt Q w:ℝ) := by
  rw [eval, layered_gate_core]
  change 0+(∑ i : Fin (n+n+1), rankWeights n i * eval D w (child (layeredCore n 1) i)) = _
  rw [zero_add, Fin.sum_univ_castSucc]
  simp only [rankWeights, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero]
  change (∑ i : Fin (n+n), inputWeights (fun _ : Fin n => 1) i *
    eval D w (i.castAdd (7+p))) = _
  rw [layered_sum_digits]
  simp [totalRank]

private theorem layered_eval_high (w : V → ℝ) :
    eval D w (layeredCore n 3) = 1-upperDigit a b (totalRank inputAt Q w:ℝ) := by
  rw [eval, layered_gate_core]
  change 1-eval D w (layeredCore n 2) = _
  have digitValue : eval D w (layeredCore n 2) = upperDigit a b (totalRank inputAt Q w:ℝ) := by
    rw [eval, layered_gate_core]
    change upperDigit a b (eval D w (layeredCore n 1)) = _
    rw [layered_eval_rank]
  rw [digitValue]

private theorem layered_eval_remainder (w : V → ℝ) :
    eval D w (layeredCore n 4) =
      (totalRank inputAt Q w:ℝ)/(b:ℝ)+(a:ℝ)*(1-upperDigit a b (totalRank inputAt Q w:ℝ))-(a:ℝ) := by
  rw [eval, layered_gate_core]
  change -(a:ℝ)+(∑ i : Fin (n+n+4), remainderWeights n a b i * eval D w (child (layeredCore n 4) i)) = _
  rw [Fin.sum_univ_add]
  simp only [remainderWeights, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Fin.sum_univ_four]
  change -(a:ℝ)+(0*eval D w (layeredCore n 0)+
    (1/(b:ℝ))*eval D w (layeredCore n 1)+0*eval D w (layeredCore n 2)+
    (a:ℝ)*eval D w (layeredCore n 3)) = _
  rw [layered_eval_rank, layered_eval_high]
  ring

private theorem layered_eval_low (w : V → ℝ) :
    eval D w (layeredCore n 5) =
      1-((totalRank inputAt Q w:ℝ)/(b:ℝ)+(a:ℝ)*(1-upperDigit a b (totalRank inputAt Q w:ℝ))-(a:ℝ)) := by
  rw [eval, layered_gate_core]
  change 1-eval D w (layeredCore n 4) = _
  rw [layered_eval_remainder]

private theorem layered_eval_back (w : V → ℝ) :
    eval D w (layeredCore n 6) = 1-realCode (fun i => Q i (w (inputAt i))) := by
  rw [eval, layered_gate_core]
  change 1-scale n K*((a:ℝ)*b+b)+
    (∑ i : Fin (n+n+6), layeredBackWeights n K a b i*eval D w (child (layeredCore n 6) i)) = _
  rw [Fin.sum_univ_add]
  simp only [layeredBackWeights, Fin.addCases_left, Fin.addCases_right]
  have tail (z : Fin 6 → ℝ) :
      (∑ i, (![0,0,0,scale n K*(a:ℝ)*b,0,scale n K*b] : Fin 6 → ℝ) i * z i) =
        scale n K*(a:ℝ)*b*z 3+scale n K*b*z 5 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_four]
    change 0*z 0+(0*z 1+(0*z 2+scale n K*(a:ℝ)*b*z 3+0*z 4+scale n K*b*z 5)) = _
    ring
  rw [tail]
  change 1-scale n K*((a:ℝ)*b+b)+
    ((∑ i : Fin (n+n), inputWeights (fun i => scale n K-codeWeight K i) i * eval D w (i.castAdd (7+p)))+
      (scale n K*(a:ℝ)*b*eval D w (layeredCore n 3)+scale n K*b*eval D w (layeredCore n 5))) = _
  rw [layered_sum_digits, layered_eval_high, layered_eval_low, ← weightedCode]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
  have decode := congrArg (fun z : ℝ => scale n K*z) (rank_digits_decode a b (totalRank inputAt Q w:ℝ) bPos)
  change scale n K*((a:ℝ)*b*(1-upperDigit a b (totalRank inputAt Q w:ℝ)) +
    (b:ℝ)*(1-((totalRank inputAt Q w:ℝ)/(b:ℝ)+(a:ℝ)*(1-upperDigit a b (totalRank inputAt Q w:ℝ))-(a:ℝ)))) =
      scale n K*((a:ℝ)*b+b-(totalRank inputAt Q w:ℝ)) at decode
  unfold totalRank at decode ⊢
  linear_combination decode

private theorem layered_eval_output (w : V → ℝ) (j : Fin p) :
    eval D w (layeredOut n j) = F j (fun i => Q i (w (inputAt i))) := by
  rw [eval, layered_gate_read]
  change decoder (F j) (eval D w (layeredCore n 0),eval D w (layeredCore n 6)) = _
  rw [layered_eval_packed, layered_eval_back]
  exact decoder_at_code (F j) _

private theorem wire_depth_zero_before_not {s : ℕ} (C : Circuit V s) (g : Fin s)
    (no : ∀ j ≤ g, j ∉ C.notGates) : InternalNot.wireNotDepth C g = 0 := by
  cases gate : C.gates g with
  | neg a => exact (no g le_rfl ((C.mem_notGates_iff g).mpr ⟨a,gate⟩)).elim
  | mono op =>
    have earlier (i : Fin g.val) (j : Fin s) (hj : j ≤ child g i) : j ∉ C.notGates :=
      no j (hj.trans (InternalNot.child_lt g i).le)
    rw [InternalNot.wireNotDepth, gate]
    cases op with
    | input i => rfl
    | affine z w nonneg =>
      refine Nat.eq_zero_of_le_zero (Finset.sup_le_iff.mpr ?_)
      intro i _
      rw [wire_depth_zero_before_not C (child g i) (earlier i)]
    | nonlinear f mono l q =>
      change max (InternalNot.wireNotDepth C (child g l))
        (InternalNot.wireNotDepth C (child g q)) = 0
      rw [wire_depth_zero_before_not C (child g l) (earlier l),
        wire_depth_zero_before_not C (child g q) (earlier q)]
      rfl
termination_by g.val
decreasing_by all_goals exact InternalNot.child_lt _ _

private theorem layered_depth_high : InternalNot.wireNotDepth D (layeredCore n 3) = 1 := by
  have prior : InternalNot.wireNotDepth D (layeredCore n 2) = 0 := by
    apply wire_depth_zero_before_not
    intro j before member
    rw [layered_notGates inputAt Q mono F a b aPos bPos, Finset.mem_insert, Finset.mem_singleton] at member
    change j.val ≤ n+n+2 at before
    rcases member with high | low
    · have high := congrArg Fin.val high
      change j.val = n+n+3 at high
      omega
    · have low := congrArg Fin.val low
      change j.val = n+n+5 at low
      omega
  have gate : (D).gates (layeredCore n 3) = .neg (Fin.last (n+n+2)) :=
    layered_gate_core inputAt Q mono F a b aPos bPos 3
  rw [InternalNot.wireNotDepth_neg _ _ _ gate]
  change InternalNot.wireNotDepth D (layeredCore n 2)+1 = 1
  rw [prior]

private theorem layered_depth_low : InternalNot.wireNotDepth D (layeredCore n 5) = 2 := by
  have gate : (D).gates (layeredCore n 5) = .neg (Fin.last (n+n+4)) :=
    layered_gate_core inputAt Q mono F a b aPos bPos 5
  have upper := InternalNot.wireNotDepth_le_notCount D (layeredCore n 5)
  have ne : (layeredCore n 3 : Fin (n+n+(7+p))) ≠ layeredCore n 5 := by
    intro eq
    have value := congrArg Fin.val eq
    change n+n+3 = n+n+5 at value
    omega
  rw [layered_notGates inputAt Q mono F a b aPos bPos, Finset.card_insert_of_notMem (by simpa using ne),
    Finset.card_singleton] at upper
  have low : 1 ≤ InternalNot.wireNotDepth D (layeredCore n 4) := by
    rw [InternalNot.wireNotDepth, layered_gate_core]
    change 1 ≤ (Finset.univ.filter (fun i : Fin (n+n+4) => 0 < remainderWeights n a b i)).sup
      (fun i => InternalNot.wireNotDepth D (child (layeredCore n 4) i))
    let high : Fin (n+n+4) := Fin.natAdd (n+n) (3 : Fin 4)
    have mem : high ∈ Finset.univ.filter (fun i => 0 < remainderWeights n a b i) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [high, remainderWeights, Fin.addCases_right]
      change 0 < (a:ℝ)
      exact_mod_cast aPos
    have enough := Finset.le_sup
      (f := fun i : Fin (n+n+4) => InternalNot.wireNotDepth D (child (layeredCore n 4) i)) mem
    change InternalNot.wireNotDepth D (layeredCore n 3) ≤ _ at enough
    simpa only [layered_depth_high] using enough
  rw [InternalNot.wireNotDepth_neg _ _ _ gate] at upper ⊢
  change InternalNot.wireNotDepth D (layeredCore n 4)+1 ≤ 1+1 at upper
  change InternalNot.wireNotDepth D (layeredCore n 4)+1 = 2
  omega

private theorem complement_digit_in_unit {j m : ℕ} (mPos : 0 < m) (bound : j < m) :
    1-(j:ℝ)/(m:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  have mPos' : 0 < (m:ℝ) := by exact_mod_cast mPos
  have cap : (j:ℝ)/(m:ℝ) ≤ 1 := (div_le_one mPos').mpr (by exact_mod_cast bound.le)
  exact ⟨sub_nonneg.mpr cap, sub_le_self _ (div_nonneg (Nat.cast_nonneg _) mPos'.le)⟩

private noncomputable def complementAlphabet (m : ℕ) : Finset ℝ :=
  Finset.univ.image (fun x : Fin m => 1-(x.val:ℝ)/(m:ℝ))

private theorem complementAlphabet_card (m : ℕ) : (complementAlphabet m).card ≤ m := by
  unfold complementAlphabet
  exact Finset.card_image_le.trans (by simp)

private theorem complementAlphabet_member {m j : ℕ} (range : j < m) :
    1-(j:ℝ)/(m:ℝ) ∈ complementAlphabet m := by
  unfold complementAlphabet
  rw [Finset.mem_image]
  exact ⟨(⟨j,range⟩ : Fin m),Finset.mem_univ _,rfl⟩

private theorem layered_ranges (w : V → ℝ) (enough : n*K+1 ≤ a*b) :
    (eval D w (layeredCore n 3) ∈ complementAlphabet a ∧ eval D w (layeredCore n 3) ∈ Set.Icc (0:ℝ) 1) ∧
      (eval D w (layeredCore n 5) ∈ complementAlphabet b ∧ eval D w (layeredCore n 5) ∈ Set.Icc (0:ℝ) 1) := by
  let R := totalRank inputAt Q w
  have cap : R < a*b := (Nat.lt_succ_of_le (totalRank_le inputAt Q w)).trans_le enough
  obtain ⟨upper,lower,upperRange,lowerRange⟩ := rank_digits a b R aPos bPos cap
  have highValue : eval D w (layeredCore n 3) = 1-((R/b:ℕ):ℝ)/(a:ℝ) := by
    rw [layered_eval_high]
    change 1-upperDigit a b (R:ℝ) = _
    rw [upper]
  have lowValue : eval D w (layeredCore n 5) = 1-((R%b:ℕ):ℝ)/(b:ℝ) := by
    rw [layered_eval_low]
    change 1-((R:ℝ)/(b:ℝ)+(a:ℝ)*(1-upperDigit a b (R:ℝ))-(a:ℝ)) = _
    rw [lower]
  rw [highValue,lowValue]
  exact ⟨⟨complementAlphabet_member upperRange,complement_digit_in_unit aPos upperRange⟩,
    ⟨complementAlphabet_member lowerRange,complement_digit_in_unit bPos lowerRange⟩⟩

end LayeredGridEval

/-- Two serial complements split the rank into high and low digits.
Their alphabet sizes multiply, with only one additional counted gate. -/
theorem finite_grid_tables_two_complements (inputAt : Fin n → V) (Q : Fin n → ℝ → Fin (K+1))
    (mono : ∀ i, Monotone (Q i)) (F : Fin p → (Fin n → Fin (K+1)) → ℝ)
    (a b : ℕ) (aPos : 0 < a) (bPos : 0 < b) (enough : n*K+1 ≤ a*b) :
    ∃ (C : Circuit V (n+n+(7+p))) (g₁ g₂ : Fin (n+n+(7+p))) (out : Fin p → Fin (n+n+(7+p)))
      (A₁ A₂ : Finset ℝ),
      C.notGates = {g₁,g₂} ∧ InternalNot.wireNotDepth C g₁ = 1 ∧ InternalNot.wireNotDepth C g₂ = 2 ∧
      C.nonlinearGates.card ≤ n+p+1 ∧ A₁.card ≤ a ∧ A₂.card ≤ b ∧
      (∀ w : V → ℝ, (eval C w g₁ ∈ A₁ ∧ eval C w g₁ ∈ Set.Icc (0:ℝ) 1) ∧
        (eval C w g₂ ∈ A₂ ∧ eval C w g₂ ∈ Set.Icc (0:ℝ) 1)) ∧
      ∀ (w : V → ℝ) j, eval C w (out j) = F j (fun i => Q i (w (inputAt i))) := by
  refine ⟨layeredGridCircuit inputAt Q mono F a b aPos bPos,layeredCore n 3,layeredCore n 5,
    layeredOut n,complementAlphabet a,complementAlphabet b,
    layered_notGates inputAt Q mono F a b aPos bPos,layered_depth_high inputAt Q mono F a b aPos bPos,
    layered_depth_low inputAt Q mono F a b aPos bPos,layered_nonlinearGates inputAt Q mono F a b aPos bPos,
    complementAlphabet_card a,complementAlphabet_card b,?_,
    layered_eval_output inputAt Q mono F a b aPos bPos⟩
  intro w
  exact layered_ranges inputAt Q mono F a b aPos bPos w enough

private def stairDigit (K j : ℕ) (i : Fin n) : ℕ := min K (j-K*i.val)

private theorem stair_sum (n K j : ℕ) (cap : j ≤ n*K) :
    (∑ i : Fin n, stairDigit K j i) = j := by
  induction n generalizing j with
  | zero =>
    simp only [Nat.zero_mul, Nat.le_zero] at cap
    simp [cap]
  | succ n ih =>
    rw [Nat.succ_mul] at cap
    rw [Fin.sum_univ_succ]
    have tail : (∑ i : Fin n, stairDigit K j i.succ) =
        ∑ i : Fin n, stairDigit K (j-K) i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [stairDigit, Fin.val_succ, Nat.mul_succ, Nat.sub_sub]
      rw [Nat.add_comm (K*i.val) K]
    rw [tail, ih _ (by omega : j-K ≤ n*K)]
    simp only [stairDigit, Fin.val_zero, Nat.mul_zero, Nat.sub_zero]
    omega

/-- The universal alphabet bound is sharp. Just the negative sum on the
integer grid forces one complement to take n*K+1 values, regardless of
the count of monotone gates. -/
theorem negative_sum_grid_complement_lower {s : ℕ}
    (C : Circuit (Fin n) s) (g out : Fin s) (A : Finset ℝ) (sole : C.notGates = {g})
    (onGrid : ∀ w : Fin n → ℝ, (∀ i, ∃ d : ℕ, d ≤ K ∧ w i = (d:ℝ)) →
      eval C w g ∈ A ∧ eval C w out = -(∑ i, w i)) :
    n*K+1 ≤ A.card := by
  classical
  let step (j : Fin (n*K+1)) (i : Fin n) : ℝ := (stairDigit K j.val i : ℝ)
  have ascending : Monotone step := by
    intro a b ordered i
    have digitOrder : stairDigit K a.val i ≤ stairDigit K b.val i :=
      min_le_min_left K (Nat.sub_le_sub_right (show a.val ≤ b.val from ordered) _)
    change (stairDigit K a.val i : ℝ) ≤ (stairDigit K b.val i : ℝ)
    exact_mod_cast digitOrder
  have values (j : Fin (n*K+1)) : eval C (step j) g ∈ A ∧ eval C (step j) out = -(j.val:ℝ) := by
    obtain ⟨member, cost⟩ := onGrid (step j) (fun i => ⟨_, min_le_left _ _,rfl⟩)
    refine ⟨member, ?_⟩
    rw [cost]
    dsimp only [step]
    rw [← Nat.cast_sum, stair_sum n K _ (Nat.le_of_lt_succ j.isLt)]
  let trace (j : Fin (n*K+1)) := eval C (step j) g
  have distinct {a b : Fin (n*K+1)} (ordered : a < b) : trace a ≠ trace b := by
    intro equal
    have outputOrder := InternalNot.eval_le_of_nots_eq C _ _ (ascending ordered.le) out
      (fun wire _ neg => by
        rw [sole, Finset.mem_singleton] at neg
        simpa only [neg] using equal)
    rw [(values a).2, (values b).2] at outputOrder
    have strict : (a.val:ℝ) < (b.val:ℝ) := by
      exact_mod_cast (show a.val < b.val from ordered)
    linarith only [outputOrder, strict]
  have injective : Function.Injective trace := by
    intro a b equal
    rcases lt_trichotomy a b with forward | same | backward
    · exact False.elim (distinct forward equal)
    · exact same
    · exact False.elim (distinct backward equal.symm)
  calc
    n*K+1 = (Finset.univ.image trace).card := by
      rw [Finset.card_image_of_injective _ injective]
      simp only [Finset.card_univ, Fintype.card_fin]
    _ ≤ A.card := by
      apply Finset.card_le_card
      intro value member
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp member
      exact (values j).1

private theorem grid_affine_eval_mono {W : Type} {m : ℕ}
    (D : AffineMonotone.Circuit W m) {w z : W → ℝ} (ordered : w ≤ z)
    (g : Fin m) : AffineMonotone.eval D w g ≤ AffineMonotone.eval D z g := by
  conv_lhs => rw [AffineMonotone.eval]
  conv_rhs => rw [AffineMonotone.eval]
  cases D.gates g with
  | input i => exact ordered i
  | affine bias weight nonneg =>
    exact add_le_add le_rfl (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (grid_affine_eval_mono D ordered (AffineMonotone.child g a)) (nonneg a))
  | nonlinear f mono l r =>
    exact mono ⟨grid_affine_eval_mono D ordered (AffineMonotone.child g l),
      grid_affine_eval_mono D ordered (AffineMonotone.child g r)⟩
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

/-- A strictly decreasing staircase of output values requires enough signatures
across the complement-depth layers. The negative sum has such a staircase
of length n*K+1 on the integer grid. -/
theorem negative_sum_grid_layered_lower {s d : ℕ}
    (C : Circuit (Fin n) s) (out : Fin s) (levels : Fin s → Finset ℝ)
    (cap : Fin d → ℕ) (budget : C.respectsLevelBudget levels cap)
    (onGrid : ∀ w : Fin n → ℝ, (∀ i, ∃ z : ℕ, z ≤ K ∧ w i = (z : ℝ)) →
      (∀ g ∈ C.notGates, eval C w g ∈ levels g) ∧ eval C w out = -(∑ i, w i)) :
    n*K+1 ≤ ∏ i, (cap i+1) := by
  by_contra failed
  have enough : (∏ i, (cap i+1)) ≤ n*K := by omega
  let step (j : Fin (n*K+1)) (i : Fin n) : ℝ := (stairDigit K j.val i : ℝ)
  have ascending : Monotone step := by
    intro a b ordered i
    have digit_order : stairDigit K a.val i ≤ stairDigit K b.val i :=
      min_le_min_left K (Nat.sub_le_sub_right (show a.val ≤ b.val from ordered) _)
    change (stairDigit K a.val i : ℝ) ≤ (stairDigit K b.val i : ℝ)
    exact_mod_cast digit_order
  have values (j : Fin (n*K+1)) :
      (∀ g ∈ C.notGates, eval C (step j) g ∈ levels g) ∧ eval C (step j) out = -(j.val : ℝ) := by
    obtain ⟨member, cost⟩ := onGrid (step j) (fun i => ⟨stairDigit K j.val i, min_le_left _ _, rfl⟩)
    refine ⟨member, ?_⟩
    rw [cost]
    dsimp only [step]
    rw [← Nat.cast_sum, stair_sum n K j.val (Nat.le_of_lt_succ j.isLt)]
  obtain ⟨i, D, _, _, fit⟩ := InternalNot.exists_pinned_quantized_box (r := n*K)
    C step ascending levels cap budget (fun j => (values j).1) enough
  have order : step i.castSucc ≤ step i.succ := ascending (by
    change i.val ≤ i.val+1
    exact Nat.le_succ i.val)
  have output_order := grid_affine_eval_mono D order out
  rw [fit _ le_rfl order out, fit _ order le_rfl out, (values i.castSucc).2, (values i.succ).2]
    at output_order
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at output_order
  linarith only [output_order]

open Polytope (point weightedScore)
open PerfectCover (Triple perfectCNF)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)

private noncomputable def allowedDigits (ρ : ℝ) (K : ℕ) (w : ℝ) : Finset (Fin (K+1)) := by
  classical
  exact insert 0 (Finset.univ.filter (fun d : Fin (K+1) => ρ^(K-d.val) ≤ w))

private theorem mem_allowed (ρ : ℝ) (K : ℕ) (w : ℝ) (d : Fin (K+1)) :
    d ∈ allowedDigits ρ K w ↔ d = 0 ∨ ρ^(K-d.val) ≤ w := by
  classical
  simp only [allowedDigits, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def geometricDigit (ρ : ℝ) (K : ℕ) (w : ℝ) : Fin (K+1) :=
  (allowedDigits ρ K w).max' ⟨0, (mem_allowed ρ K w 0).mpr (Or.inl rfl)⟩

private theorem geometricDigit_mono (ρ : ℝ) (K : ℕ) : Monotone (geometricDigit ρ K) := by
  intro a b le
  apply Finset.le_max'
  rcases (mem_allowed ρ K a _).mp (Finset.max'_mem _ _) with atZero | accepted
  · exact (mem_allowed ρ K b _).mpr (Or.inl atZero)
  · exact (mem_allowed ρ K b _).mpr (Or.inr (accepted.trans le))

private theorem geometric_bounds (ρ : ℝ) (pos : 0 < ρ) (ltOne : ρ < 1) (K : ℕ) (w : ℝ)
    (range : ρ^K ≤ w ∧ w ≤ 1) :
    ρ*w ≤ ρ^(K-(geometricDigit ρ K w).val) ∧ ρ^(K-(geometricDigit ρ K w).val) ≤ w := by
  let d := geometricDigit ρ K w
  change ρ*w ≤ ρ^(K-d.val) ∧ ρ^(K-d.val) ≤ w
  constructor
  · have leK := Nat.le_of_lt_succ d.isLt
    rcases eq_or_lt_of_le leK with atTop | below
    · have cap := mul_le_mul_of_nonneg_left range.2 pos.le
      simpa only [atTop, Nat.sub_self, pow_zero] using (cap.trans (by simpa using ltOne.le))
    · let next : Fin (K+1) := ⟨d.val+1, by omega⟩
      have outside : ¬ ρ^(K-next.val) ≤ w := by
        intro accepted
        have contradiction := Finset.le_max' _ _ ((mem_allowed ρ K w next).mpr (Or.inr accepted))
        change d.val+1 ≤ d.val at contradiction
        omega
      have step : K-d.val = (K-next.val)+1 := by
        change K-d.val = (K-(d.val+1))+1
        omega
      rw [step, pow_succ, mul_comm _ ρ]
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge outside).le pos.le
  · rcases (mem_allowed ρ K w d).mp (Finset.max'_mem _ _) with atZero | accepted
    · simpa only [atZero, Fin.val_zero, Nat.sub_zero] using range.1
    · exact accepted

private theorem point_nonneg (b : V → Bool) (i : V) : 0 ≤ point b i := by
  cases h : b i <;> simp [point, h]

private theorem score_bounds [Fintype V] (w v : V → ℝ) (ρ : ℝ)
    (ordered : ∀ i, ρ*w i ≤ v i ∧ v i ≤ w i) (b : V → Bool) :
    ρ * weightedScore w (point b) ≤ weightedScore v (point b) ∧
      weightedScore v (point b) ≤ weightedScore w (point b) := by
  unfold weightedScore
  rw [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ordered i).1 (point_nonneg b i)
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (ordered i).2 (point_nonneg b i)

/-- For every legal weight vector the two outputs bound their corresponding
optima with one-sided multiplicative accuracy. -/
def ApproximatesExtremaOn (B : Finset Triple) (legal : (↥B → ℝ) → Prop)
    (maxVal minVal : (↥B → ℝ) → ℝ) (ρ : ℝ) : Prop :=
  ∀ w, legal w →
    ((∀ b, Satisfies b (perfectCNF B) → ρ*weightedScore w (point b) ≤ maxVal w) ∧
      ∃ b, Satisfies b (perfectCNF B) ∧ maxVal w ≤ weightedScore w (point b)) ∧
    ((∀ b, Satisfies b (perfectCNF B) → minVal w ≤ weightedScore w (point b)/ρ) ∧
      ∃ b, Satisfies b (perfectCNF B) ∧ weightedScore w (point b) ≤ minVal w)

/-- A monotone quantizer at every triple permits both extrema to be read
from one finite-range complement. Only the coordinate rounding bounds
are needed on the promised weight domain. -/
theorem perfect3dm_quantized_complement (B : Finset Triple) (possible : Satisfiable (perfectCNF B))
    (legal : (↥B → ℝ) → Prop) (ρ : ℝ) (pos : 0 < ρ)
    (Q : ↥B → ℝ → Fin (K+1)) (mono : ∀ i, Monotone (Q i))
    (representative : ↥B → Fin (K+1) → ℝ)
    (rounding : ∀ w, legal w → ∀ i, ρ*w i ≤ representative i (Q i (w i)) ∧
      representative i (Q i (w i)) ≤ w i) :
    ∃ (s : ℕ) (C : Circuit ↥B s) (g maxOut minOut : Fin s) (A : Finset ℝ),
      C.notGates = {g} ∧ C.nonlinearGates.card ≤ B.card+2 ∧ A.card ≤ B.card*K+1 ∧
      (∀ w : ↥B → ℝ, eval C w g ∈ A ∧ eval C w g ∈ Set.Icc (0:ℝ) 1) ∧
      ApproximatesExtremaOn B legal (fun w => eval C w maxOut) (fun w => eval C w minOut) ρ := by
  classical
  let W := Finset.univ.filter (fun b : ↥B → Bool => Satisfies b (perfectCNF B))
  have memW (b : ↥B → Bool) : b ∈ W ↔ Satisfies b (perfectCNF B) := by simp [W]
  have present : W.Nonempty := by
    obtain ⟨b, valid⟩ := possible
    exact ⟨b, (memW b).mpr valid⟩
  let idx := Fintype.equivFin ↥B
  let rnd (a : Fin (Fintype.card ↥B) → Fin (K+1)) (i : ↥B) :=
    representative i (a (idx i))
  let table : Fin 2 → (Fin (Fintype.card ↥B) → Fin (K+1)) → ℝ :=
    ![fun a => W.sup' present (fun b => weightedScore (rnd a) (point b)),
      fun a => W.inf' present (fun b => weightedScore (rnd a) (point b)) / ρ]
  obtain ⟨C,g,out,A,negCount,gateCount,alphabetCount,alphabetValues,decode⟩ :=
    finite_grid_tables idx.symm (fun i => Q (idx.symm i)) (fun i => mono (idx.symm i)) table
  simp only [Fintype.card_coe] at gateCount alphabetCount
  refine ⟨_,C,g,out 0,out 1,A,negCount,gateCount,alphabetCount,alphabetValues,?_⟩
  unfold ApproximatesExtremaOn
  intro w wLegal
  let digit (i : Fin (Fintype.card ↥B)) := Q (idx.symm i) (w (idx.symm i))
  let weights (i : ↥B) := representative i (Q i (w i))
  have rounded : rnd digit = weights := by
    funext i
    simp [rnd, digit, weights]
  let roundedWeight (b : ↥B → Bool) := weightedScore weights (point b)
  have maxAt : eval C w (out 0) = W.sup' present roundedWeight := by
    rw [decode w 0]
    change W.sup' present (fun b => weightedScore (rnd digit) (point b)) = _
    rw [rounded]
  have minAt : eval C w (out 1) = W.inf' present roundedWeight / ρ := by
    rw [decode w 1]
    change W.inf' present (fun b => weightedScore (rnd digit) (point b)) / ρ = _
    rw [rounded]
  dsimp only
  rw [maxAt, minAt]
  have score (b : ↥B → Bool) :
      ρ * weightedScore w (point b) ≤ roundedWeight b ∧
        roundedWeight b ≤ weightedScore w (point b) :=
    score_bounds w weights ρ (rounding w wLegal) b
  constructor
  · constructor
    · intro b valid
      exact (score b).1.trans
        (Finset.le_sup' roundedWeight ((memW b).mpr valid))
    · obtain ⟨b, member, atMax⟩ := Finset.exists_mem_eq_sup' present roundedWeight
      exact ⟨b, (memW b).mp member, atMax.le.trans (score b).2⟩
  · constructor
    · intro b valid
      apply div_le_div_of_nonneg_right _ pos.le
      exact (Finset.inf'_le roundedWeight ((memW b).mpr valid)).trans (score b).2
    · obtain ⟨b, member, atMin⟩ := Finset.exists_mem_eq_inf' present roundedWeight
      refine ⟨b, (memW b).mp member, (le_div_iff₀ pos).mpr ?_⟩
      rw [mul_comm, atMin]
      exact (score b).1


/-- When every weight belongs to [ρ^K,1], geometric rounding achieves
the stated relative precision. The complement alphabet applies on all real inputs. -/
theorem perfect3dm_bounded_complement (B : Finset Triple) (possible : Satisfiable (perfectCNF B))
    (ρ : ℝ) (pos : 0 < ρ) (ltOne : ρ < 1) (K : ℕ) :
    ∃ (s : ℕ) (C : Circuit ↥B s) (g maxOut minOut : Fin s) (A : Finset ℝ),
      C.notGates = {g} ∧ C.nonlinearGates.card ≤ B.card+2 ∧ A.card ≤ B.card*K+1 ∧
      (∀ w : ↥B → ℝ, eval C w g ∈ A ∧ eval C w g ∈ Set.Icc (0:ℝ) 1) ∧
      ApproximatesExtremaOn B (fun w => ∀ i, ρ^K ≤ w i ∧ w i ≤ 1)
        (fun w => eval C w maxOut) (fun w => eval C w minOut) ρ :=
  perfect3dm_quantized_complement B possible _ ρ pos (fun _ => geometricDigit ρ K)
    (fun _ => geometricDigit_mono ρ K) (fun _ d => ρ^(K-d.val))
    (fun w legal i => geometric_bounds ρ pos ltOne K (w i) (legal i))

open BinaryWeights (DyadicUnitWeights TwoPositiveWeights)

private noncomputable def twoLevelDigit (span : ℕ) (w : ℝ) : Fin 2 := by
  classical
  exact if 1+(span:ℝ) ≤ w then 1 else 0

private theorem twoLevelDigit_mono (span : ℕ) : Monotone (twoLevelDigit span) := by
  intro a b order
  by_cases passA : 1+(span:ℝ) ≤ a
  · simp [twoLevelDigit, passA, passA.trans order]
  · simp only [twoLevelDigit, ite_eq_right passA]
    exact Fin.zero_le _

/-- On known two-choice weights, both outputs are exact. This applies to
the same independent two-choice weights used in the scaled lower bound. -/
theorem perfect3dm_two_weight_complement (B : Finset Triple) (possible : Satisfiable (perfectCNF B))
    (span : ↥B → ℕ) (positive : ∀ t, 0 < span t) :
    ∃ (s : ℕ) (C : Circuit ↥B s) (g maxOut minOut : Fin s) (A : Finset ℝ),
      C.notGates = {g} ∧ C.nonlinearGates.card ≤ B.card+2 ∧ A.card ≤ B.card+1 ∧
      (∀ w : ↥B → ℝ, eval C w g ∈ A ∧ eval C w g ∈ Set.Icc (0:ℝ) 1) ∧
      ApproximatesExtremaOn B (TwoPositiveWeights span)
        (fun w => eval C w maxOut) (fun w => eval C w minOut) 1 := by
  let rep (i : ↥B) (d : Fin 2) : ℝ := 1+(span i:ℝ)*(d.val:ℝ)
  have round (w : ↥B → ℝ) (legal : TwoPositiveWeights span w) (i : ↥B) :
      rep i (twoLevelDigit (span i) (w i)) = w i := by
    rcases legal i with low | high
    · have pos : 0 < (span i:ℝ) := by exact_mod_cast positive i
      have no : ¬ 1+(span i:ℝ) ≤ 1 := by linarith
      simp [low, rep, twoLevelDigit, no]
    · simp [high, rep, twoLevelDigit]
  simpa only [Nat.mul_one] using
    perfect3dm_quantized_complement (K := 1) B possible (TwoPositiveWeights span) 1 zero_lt_one
      (fun i => twoLevelDigit (span i)) (fun i => twoLevelDigit_mono (span i)) rep
      (fun w legal i => by rw [round w legal i, one_mul]; exact ⟨le_rfl,le_rfl⟩)


/-- On fixed two-choice weights, two serial complements give both exact
3DM values. Each alphabet can be of order the square root of the board size. -/
theorem perfect3dm_two_weight_two_complements (B : Finset Triple) (possible : Satisfiable (perfectCNF B))
    (span : ↥B → ℕ) (positive : ∀ t, 0 < span t)
    (a b : ℕ) (aPos : 0 < a) (bPos : 0 < b) (enough : B.card+1 ≤ a*b) :
    ∃ (s : ℕ) (C : Circuit ↥B s) (g₁ g₂ maxOut minOut : Fin s) (A₁ A₂ : Finset ℝ),
      C.notGates = {g₁,g₂} ∧ InternalNot.wireNotDepth C g₁ = 1 ∧ InternalNot.wireNotDepth C g₂ = 2 ∧
      C.nonlinearGates.card ≤ B.card+3 ∧ A₁.card ≤ a ∧ A₂.card ≤ b ∧
      (∀ w : ↥B → ℝ, (eval C w g₁ ∈ A₁ ∧ eval C w g₁ ∈ Set.Icc (0:ℝ) 1) ∧
        (eval C w g₂ ∈ A₂ ∧ eval C w g₂ ∈ Set.Icc (0:ℝ) 1)) ∧
      ApproximatesExtremaOn B (TwoPositiveWeights span)
        (fun w => eval C w maxOut) (fun w => eval C w minOut) 1 := by
  classical
  let W := Finset.univ.filter (fun b : ↥B → Bool => Satisfies b (perfectCNF B))
  have memW (b : ↥B → Bool) : b ∈ W ↔ Satisfies b (perfectCNF B) := by simp [W]
  have present : W.Nonempty := by
    obtain ⟨b,valid⟩ := possible
    exact ⟨b,(memW b).mpr valid⟩
  let idx := Fintype.equivFin ↥B
  let rnd (u : Fin (Fintype.card ↥B) → Fin 2) (t : ↥B) := 1+(span t:ℝ)*((u (idx t)).val:ℝ)
  let table : Fin 2 → (Fin (Fintype.card ↥B) → Fin 2) → ℝ :=
    ![fun u => W.sup' present (fun b => weightedScore (rnd u) (point b)),
      fun u => W.inf' present (fun b => weightedScore (rnd u) (point b))]
  have rankBound : Fintype.card ↥B*1+1 ≤ a*b := by simpa using enough
  obtain ⟨C,g₁,g₂,out,A₁,A₂,negs,depth₁,depth₂,count,alphabet₁,alphabet₂,levels,decode⟩ :=
    finite_grid_tables_two_complements (K := 1) idx.symm (fun i => twoLevelDigit (span (idx.symm i)))
      (fun i => twoLevelDigit_mono (span (idx.symm i))) table a b aPos bPos rankBound
  simp only [Fintype.card_coe] at count
  refine ⟨_,C,g₁,g₂,out 0,out 1,A₁,A₂,negs,depth₁,depth₂,count,alphabet₁,alphabet₂,levels,?_⟩
  unfold ApproximatesExtremaOn
  intro w legal
  let u := fun i => twoLevelDigit (span (idx.symm i)) (w (idx.symm i))
  have rounded : rnd u = w := by
    funext t
    simp only [rnd,u,idx.symm_apply_apply]
    rcases legal t with low | high
    · have positiveReal : 0 < (span t:ℝ) := by exact_mod_cast positive t
      have below : ¬ 1+(span t:ℝ) ≤ 1 := by linarith
      simp [low,twoLevelDigit,below]
    · simp [high,twoLevelDigit]
  let cost (b : ↥B → Bool) := weightedScore w (point b)
  have maxAt : eval C w (out 0) = W.sup' present cost := by
    rw [decode w 0]
    change W.sup' present (fun b => weightedScore (rnd u) (point b)) = _
    rw [rounded]
  have minAt : eval C w (out 1) = W.inf' present cost := by
    rw [decode w 1]
    change W.inf' present (fun b => weightedScore (rnd u) (point b)) = _
    rw [rounded]
  dsimp only
  rw [maxAt,minAt]
  simp only [one_mul,div_one]
  constructor
  · refine ⟨fun b sat => Finset.le_sup' cost ((memW b).mpr sat),?_⟩
    obtain ⟨b,member,atMax⟩ := Finset.exists_mem_eq_sup' present cost
    exact ⟨b,(memW b).mp member,atMax.le⟩
  · refine ⟨fun b sat => Finset.inf'_le cost ((memW b).mpr sat),?_⟩
    obtain ⟨b,member,atMin⟩ := Finset.exists_mem_eq_inf' present cost
    exact ⟨b,(memW b).mp member,atMin.ge⟩

private theorem dyadic_above_geometric {P : ℕ} {w : V → ℝ} (dyadic : DyadicUnitWeights P w) (i : V) :
    (199/200 : ℝ)^(200*P) ≤ w i ∧ w i ≤ 1 := by
  refine ⟨?_, (dyadic.positiveUnit i).2⟩
  obtain ⟨a, pos, _, wForm⟩ := dyadic i
  have half : (199/200 : ℝ)^200 ≤ 1/2 := by norm_num
  have denom : 0 < (2:ℝ)^P := by positivity
  have oneLe : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast pos
  rw [pow_mul, wForm, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (1/2 : ℝ)^P := pow_le_pow_left₀ (by positivity) half _
    _ = 1/(2:ℝ)^P := by rw [div_pow, one_pow]
    _ ≤ _ := div_le_div_of_nonneg_right oneLe denom.le

/-- Positive dyadic weights with P fractional bits admit the two simultaneous
approximations using at most 200*T*P+1 complement levels. -/
theorem perfect3dm_dyadic_complement (B : Finset Triple) (possible : Satisfiable (perfectCNF B)) (P : ℕ) :
    ∃ (s : ℕ) (C : Circuit ↥B s) (g maxOut minOut : Fin s) (A : Finset ℝ),
      C.notGates = {g} ∧ C.nonlinearGates.card ≤ B.card+2 ∧ A.card ≤ 200*B.card*P+1 ∧
      (∀ w : ↥B → ℝ, eval C w g ∈ A ∧ eval C w g ∈ Set.Icc (0:ℝ) 1) ∧
      ApproximatesExtremaOn B (DyadicUnitWeights P) (fun w => eval C w maxOut) (fun w => eval C w minOut)
        (199/200) := by
  obtain ⟨s,C,g,hi,lo,A,negCount,gateCount,alphabetCount,alphabetValues,approx⟩ :=
    perfect3dm_bounded_complement B possible (199/200) (by norm_num) (by norm_num) (200*P)
  have count : A.card ≤ 200*B.card*P+1 := by
    convert alphabetCount using 1
    ring
  exact ⟨s,C,g,hi,lo,A,negCount,gateCount,count,alphabetValues,
    fun w legal => approx w (dyadic_above_geometric legal)⟩

end PEqualNP.ResolutionCover.BoundedComplement

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open BinaryWeights (RelativeApproximatesOn TwoPositiveWeights)
open BoundedComplement (ApproximatesExtremaOn)
open InternalNot (Circuit eval interval_budget_of_single)
open PerfectCover (Triple perfectCNF)

variable {c : ℕ}

/-- The two-weight hard boards admit exact simultaneous optimization
with one complement of at most T+1 levels. On those same weights,
one complement with r levels still gives the maximum-weight lower bound. -/
theorem scaled_two_weight_complement_separation (N : Fin (2*c) → Finset (Fin c)) (m h L r : ℕ)
    (rPos : 0 < r) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (source : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (span : ↥B → ℕ),
      r*(4*c*m+2*c+u) ≤ B.card ∧ B.card ≤ r*(294*2^h*(22*c*m+6*c+8*u)) ∧
      NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      (∀ t, 0 < span t ∧ 1+span t ≤ 1+B.card*2^r) ∧
      (∀ (s : ℕ) (D : Circuit ↥B s) (gate : Fin s) (A : Finset ℝ),
        D.notGates = {gate} → A.card ≤ r →
        (∀ w, TwoPositiveWeights span w → eval D w gate ∈ A) →
        RelativeApproximatesOn B (TwoPositiveWeights span) (fun w => eval D w D.output) (1/200) →
        L ≤ ScaledMaxPlus.compressionBudget u D.nonlinearGates.card+2*u+2) ∧
      ∃ (s : ℕ) (C : Circuit ↥B s) (gate maxOut minOut : Fin s) (A : Finset ℝ),
        C.notGates = {gate} ∧ C.nonlinearGates.card ≤ B.card+2 ∧ A.card ≤ B.card+1 ∧
        (∀ w : ↥B → ℝ, eval C w gate ∈ A ∧ eval C w gate ∈ Set.Icc (0:ℝ) 1) ∧
        ApproximatesExtremaOn B (TwoPositiveWeights span)
          (fun w => eval C w maxOut) (fun w => eval C w minOut) 1 := by
  obtain ⟨B,_,span,smallBoard,largeBoard,girth,degree,possible,_,_,spanBound,lower⟩ :=
    scaled_positive_family N m h L r rPos cPos mPos hTwo small source
  refine ⟨B,span,smallBoard,largeBoard,girth,degree,possible,spanBound,?_,
    BoundedComplement.perfect3dm_two_weight_complement B possible span (fun t => (spanBound t).1)⟩
  intro s D gate A sole few allowed approx
  exact lower s D (interval_budget_of_single D _ gate sole A r rPos few allowed) approx

end PEqualNP.SparsePartite.Collision
