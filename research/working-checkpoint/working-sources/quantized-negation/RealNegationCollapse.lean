import LayeredNotMatchingLowerBound

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators
open MonotoneReal (binary bitValue)

variable {n : ℕ}

private def naturalCode (x : Fin n → Bool) : ℕ := ∑ i, 2^i.val * (x i).toNat

private theorem naturalCode_succ (x : Fin (n+1) → Bool) :
    naturalCode x = (x 0).toNat + 2 * naturalCode (fun i : Fin n => x i.succ) := by
  simp only [naturalCode, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  apply congrArg (fun z : ℕ => (x 0).toNat + z)
  exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)

private theorem naturalCode_injective (n : ℕ) : Function.Injective (@naturalCode n) := by
  induction n with
  | zero =>
    intro x y _
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    intro x y same
    rw [naturalCode_succ x, naturalCode_succ y] at same
    have xBit := Bool.toNat_le (x 0)
    have yBit := Bool.toNat_le (y 0)
    have firstNat : (x 0).toNat = (y 0).toNat := by omega
    have bit_injective : Function.Injective Bool.toNat := by
      intro a b sameBit
      cases a <;> cases b <;> simp_all
    have first := bit_injective firstNat
    have restNat : naturalCode (fun i : Fin n => x i.succ) = naturalCode (fun i : Fin n => y i.succ) := by
      omega
    have rest := ih restNat
    exact funext (Fin.cases first (fun i => congrFun rest i))

private noncomputable def bitScale (n : ℕ) : ℝ := 1/((n : ℝ)+1)

private theorem bitScale_pos (n : ℕ) : 0 < bitScale n := by
  unfold bitScale
  positivity

private noncomputable def codeWeight (n : ℕ) (i : Fin n) : ℝ :=
  bitScale n * ((2:ℝ)^i.val / (2:ℝ)^n)

private theorem codeWeight_nonneg (n : ℕ) (i : Fin n) : 0 ≤ codeWeight n i := by
  unfold codeWeight bitScale
  positivity

private theorem codeWeight_le_scale (n : ℕ) (i : Fin n) : codeWeight n i ≤ bitScale n := by
  have ratio : (2:ℝ)^i.val / (2:ℝ)^n ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr
    simpa only [one_mul] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) i.isLt.le
  simpa only [codeWeight, mul_one] using mul_le_mul_of_nonneg_left ratio (bitScale_pos n).le

private noncomputable def realCode (x : Fin n → Bool) : ℝ :=
  bitScale n * ((naturalCode x:ℝ) / (2:ℝ)^n)

private theorem bitValue_cast_toNat (b : Bool) : bitValue b = (b.toNat:ℝ) := by
  cases b <;> norm_num [bitValue]

private theorem weightedCode (x : Fin n → Bool) : (∑ i, codeWeight n i * binary x i) = realCode x := by
  simp only [realCode, naturalCode, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    codeWeight, binary, bitValue_cast_toNat, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem realCode_injective (n : ℕ) : Function.Injective (@realCode n) := by
  intro x y same
  unfold realCode at same
  have divEq := mul_left_cancel₀ (ne_of_gt (bitScale_pos n)) same
  have cross := congrArg (fun z : ℝ => z * (2:ℝ)^n) divEq
  have positive : (2:ℝ)^n ≠ 0 := by positivity
  simp only [div_mul_cancel₀ _ positive] at cross
  have natEq : naturalCode x = naturalCode y := by exact_mod_cast cross
  exact naturalCode_injective n natEq

private noncomputable def codePoint (x : Fin n → Bool) : ℝ × ℝ := (realCode x, 1-realCode x)

private theorem codePoint_le_eq {x y : Fin n → Bool} (le : codePoint x ≤ codePoint y) : x = y := by
  have forward : realCode x ≤ realCode y := le.1
  have backward : 1-realCode x ≤ 1-realCode y := le.2
  exact realCode_injective n (le_antisymm forward (by linarith only [backward]))

private noncomputable def decoderFloor (F : (Fin n → Bool) → ℝ) : ℝ := by
  classical
  exact (Finset.univ.image F).min' ⟨F (fun _ => false), Finset.mem_image_of_mem F (Finset.mem_univ _)⟩

private theorem decoderFloor_le (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : decoderFloor F ≤ F x := by
  classical
  exact Finset.min'_le _ (F x) (Finset.mem_image_of_mem F (Finset.mem_univ x))

private noncomputable def decoderCandidates (F : (Fin n → Bool) → ℝ) (p : ℝ × ℝ) : Finset ℝ := by
  classical
  exact insert (decoderFloor F) ((Finset.univ.filter (fun x => codePoint x ≤ p)).image F)

private theorem mem_decoderCandidates (F : (Fin n → Bool) → ℝ) (p : ℝ × ℝ) (v : ℝ) :
    v ∈ decoderCandidates F p ↔ v = decoderFloor F ∨ ∃ x, codePoint x ≤ p ∧ F x = v := by
  classical
  simp only [decoderCandidates, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem decoderCandidates_nonempty (F : (Fin n → Bool) → ℝ) (p : ℝ × ℝ) :
    (decoderCandidates F p).Nonempty :=
  ⟨decoderFloor F, (mem_decoderCandidates F p _).mpr (Or.inl rfl)⟩

private noncomputable def decoder (F : (Fin n → Bool) → ℝ) (p : ℝ × ℝ) : ℝ :=
  (decoderCandidates F p).max' (decoderCandidates_nonempty F p)

private theorem decoder_mono (F : (Fin n → Bool) → ℝ) : Monotone (decoder F) := by
  intro p q ordered
  have member : decoder F p ∈ decoderCandidates F p := Finset.max'_mem _ _
  have grown : decoder F p ∈ decoderCandidates F q := by
    rcases (mem_decoderCandidates F p _).mp member with floor | ⟨x, below, value⟩
    · exact (mem_decoderCandidates F q _).mpr (Or.inl floor)
    · exact (mem_decoderCandidates F q _).mpr (Or.inr ⟨x, below.trans ordered, value⟩)
  exact Finset.le_max' _ _ grown

private theorem decoder_at_code (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    decoder F (codePoint x) = F x := by
  apply le_antisymm
  · apply Finset.max'_le
    intro v member
    rcases (mem_decoderCandidates F (codePoint x) v).mp member with eq | ⟨y, below, eq⟩
    · rw [eq]
      exact decoderFloor_le F x
    · rw [← eq, codePoint_le_eq below]
  · exact Finset.le_max' _ _ ((mem_decoderCandidates F (codePoint x) _).mpr (Or.inr ⟨x,le_rfl,rfl⟩))

private noncomputable def countWeight (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.lastCases 0 (fun _ => bitScale n)

private theorem countWeight_nonneg (n : ℕ) (i : Fin (n+1)) : 0 ≤ countWeight n i := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [countWeight]
  · simpa only [countWeight, Fin.lastCases_castSucc] using (bitScale_pos n).le

private noncomputable def companionWeight (n : ℕ) : Fin (n+3) → ℝ :=
  Fin.lastCases 1 (Fin.lastCases 0 (Fin.lastCases 0 (fun i => bitScale n - codeWeight n i)))

private theorem companionWeight_nonneg (n : ℕ) (i : Fin (n+3)) : 0 ≤ companionWeight n i := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [companionWeight]
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · simp [companionWeight]
    · refine Fin.lastCases ?_ (fun a => ?_) a
      · simp [companionWeight]
      · simpa only [companionWeight, Fin.lastCases_castSucc, sub_nonneg] using codeWeight_le_scale n a

private noncomputable def decoderSuffix (F : (Fin n → Bool) → ℝ) (i : Fin 5) : Gate (Fin n) (n+i.val) :=
  match i with
  | ⟨0, _⟩ => .mono (.affine 0 (codeWeight n) (codeWeight_nonneg n))
  | ⟨1, _⟩ => .mono (.affine 0 (countWeight n) (countWeight_nonneg n))
  | ⟨2, _⟩ => .neg (Fin.last (n+1))
  | ⟨3, _⟩ => .mono (.affine 0 (companionWeight n) (companionWeight_nonneg n))
  | ⟨4, _⟩ => .mono (.nonlinear (decoder F) (decoder_mono F) (Fin.castAdd 3 (Fin.last n)) (Fin.last (n+3)))
  | ⟨i+5, h⟩ => False.elim (by omega)

private noncomputable def decoderCircuit (F : (Fin n → Bool) → ℝ) : Circuit (Fin n) (n+5) where
  gates := Fin.addCases (motive := fun g => Gate (Fin n) g.val)
    (fun i => .mono (.input i)) (decoderSuffix F)
  output := Fin.natAdd n (4 : Fin 5)

private theorem decoderCircuit_gate_raw (F : (Fin n → Bool) → ℝ) (i : Fin n) :
    (decoderCircuit F).gates (i.castAdd 5) = .mono (.input i) := by
  simp only [decoderCircuit, Fin.addCases_left]

private theorem decoderCircuit_gate_suffix (F : (Fin n → Bool) → ℝ) (i : Fin 5) :
    (decoderCircuit F).gates (Fin.natAdd n i) = decoderSuffix F i := by
  simp only [decoderCircuit, Fin.addCases_right]

private theorem decoderCircuit_gate_kinds (F : (Fin n → Bool) → ℝ) (g : Fin (n+5)) :
    (decoderCircuit F).isNot g = decide (g = Fin.natAdd n (2 : Fin 5)) ∧
    (decoderCircuit F).isNonlinear g = decide (g = Fin.natAdd n (4 : Fin 5)) := by
  refine Fin.addCases ?_ ?_ g
  · intro i
    have different (a : Fin 5) : i.castAdd 5 ≠ Fin.natAdd n a := by
      intro eq
      have valEq := congrArg Fin.val eq
      change i.val = n+a.val at valEq
      omega
    simp [Circuit.isNot, Circuit.isNonlinear, decoderCircuit_gate_raw, different]
  · intro i
    fin_cases i <;> simp [Circuit.isNot, Circuit.isNonlinear, decoderCircuit_gate_suffix, decoderSuffix,
      Fin.ext_iff]

private theorem decoderCircuit_notGates (F : (Fin n → Bool) → ℝ) :
    (decoderCircuit F).notGates = {Fin.natAdd n (2 : Fin 5)} := by
  ext g
  simp only [Circuit.mem_notGates, (decoderCircuit_gate_kinds F g).1, decide_eq_true_eq, Finset.mem_singleton]

private theorem decoderCircuit_nonlinearGates (F : (Fin n → Bool) → ℝ) :
    (decoderCircuit F).nonlinearGates = {Fin.natAdd n (4 : Fin 5)} := by
  ext g
  simp only [Circuit.mem_nonlinearGates, (decoderCircuit_gate_kinds F g).2, decide_eq_true_eq, Finset.mem_singleton]

private theorem eval_decoder_raw (F : (Fin n → Bool) → ℝ) (w : Fin n → ℝ) (i : Fin n) :
    eval (decoderCircuit F) w (i.castAdd 5) = w i := by
  rw [eval, decoderCircuit_gate_raw]

private theorem eval_decoder_code (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    eval (decoderCircuit F) (binary x) (Fin.natAdd n (0 : Fin 5)) = realCode x := by
  rw [eval, decoderCircuit_gate_suffix]
  change 0 + (∑ i : Fin n, codeWeight n i * eval (decoderCircuit F) (binary x) (i.castAdd 5)) = _
  simp only [zero_add, eval_decoder_raw, weightedCode]

private theorem eval_decoder_count (F : (Fin n → Bool) → ℝ) (w : Fin n → ℝ) :
    eval (decoderCircuit F) w (Fin.natAdd n (1 : Fin 5)) = bitScale n * ∑ i, w i := by
  rw [eval, decoderCircuit_gate_suffix]
  change 0 + (∑ i : Fin (n+1), countWeight n i * eval (decoderCircuit F) w
    (child (Fin.natAdd n (1 : Fin 5)) i)) = _
  simp only [zero_add, Fin.sum_univ_castSucc, countWeight, Fin.lastCases_castSucc,
    Fin.lastCases_last, zero_mul, add_zero]
  change (∑ i : Fin n, bitScale n * eval (decoderCircuit F) w (i.castAdd 5)) = _
  simp only [eval_decoder_raw, Finset.mul_sum]

private theorem eval_decoder_not (F : (Fin n → Bool) → ℝ) (w : Fin n → ℝ) :
    eval (decoderCircuit F) w (Fin.natAdd n (2 : Fin 5)) = 1 - bitScale n * ∑ i, w i := by
  rw [eval, decoderCircuit_gate_suffix]
  change 1 - eval (decoderCircuit F) w (Fin.natAdd n (1 : Fin 5)) = _
  rw [eval_decoder_count]

private theorem eval_decoder_companion (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    eval (decoderCircuit F) (binary x) (Fin.natAdd n (3 : Fin 5)) = 1-realCode x := by
  rw [eval, decoderCircuit_gate_suffix]
  change 0 + (∑ i : Fin (n+3), companionWeight n i * eval (decoderCircuit F) (binary x)
    (child (Fin.natAdd n (3 : Fin 5)) i)) = _
  simp only [zero_add, Fin.sum_univ_castSucc, companionWeight, Fin.lastCases_castSucc,
    Fin.lastCases_last, zero_mul, add_zero, one_mul]
  change (∑ i : Fin n, (bitScale n - codeWeight n i) * eval (decoderCircuit F) (binary x) (i.castAdd 5)) +
    eval (decoderCircuit F) (binary x) (Fin.natAdd n (2 : Fin 5)) = _
  rw [eval_decoder_not]
  simp only [eval_decoder_raw, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, weightedCode]
  ring

private theorem eval_decoder_output (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    eval (decoderCircuit F) (binary x) (decoderCircuit F).output = F x := by
  change eval (decoderCircuit F) (binary x) (Fin.natAdd n (4 : Fin 5)) = _
  rw [eval, decoderCircuit_gate_suffix]
  change decoder F (eval (decoderCircuit F) (binary x) (Fin.natAdd n (0 : Fin 5)),
    eval (decoderCircuit F) (binary x) (Fin.natAdd n (3 : Fin 5))) = _
  rw [eval_decoder_code, eval_decoder_companion]
  exact decoder_at_code F x

/-- All values of the one complement are determined by the Hamming count. -/
noncomputable def complementValues (n : ℕ) : Finset ℝ :=
  Finset.univ.image (fun j : Fin (n+1) => 1 - bitScale n * (j.val:ℝ))

theorem complementValues_card (n : ℕ) : (complementValues n).card ≤ n+1 := by
  simpa only [complementValues, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin (n+1))))
      (f := fun j : Fin (n+1) => 1 - bitScale n * (j.val:ℝ)))

theorem complementValues_Icc (n : ℕ) (v : ℝ) (mem : v ∈ complementValues n) : v ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp mem
  have countLt : (j.val:ℝ) < (n:ℝ)+1 := by exact_mod_cast j.isLt
  have positive : 0 < (n:ℝ)+1 := by positivity
  have ratio : (j.val:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ positive).mpr (by simpa only [one_mul] using countLt.le)
  have value : bitScale n * (j.val:ℝ) = (j.val:ℝ)/((n:ℝ)+1) := by unfold bitScale; ring
  constructor
  · rw [value]
    exact sub_nonneg.mpr ratio
  · have nonneg : 0 ≤ bitScale n * (j.val:ℝ) := mul_nonneg (bitScale_pos n).le (Nat.cast_nonneg _)
    linarith only [nonneg]

private theorem eval_decoder_not_mem (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    eval (decoderCircuit F) (binary x) (Fin.natAdd n (2 : Fin 5)) ∈ complementValues n := by
  let count := ∑ i, (x i).toNat
  have bound : count ≤ n := by
    calc
      count ≤ ∑ _ : Fin n, (1:ℕ) := Finset.sum_le_sum (fun i _ => Bool.toNat_le (x i))
      _ = n := by simp
  rw [eval_decoder_not]
  apply Finset.mem_image.mpr
  refine ⟨⟨count,Nat.lt_succ_of_le bound⟩,Finset.mem_univ _,?_⟩
  simp only [count, binary, bitValue_cast_toNat, Nat.cast_sum]

/-- Arbitrary binary-cube functions admit one complement taking only Hamming-count
values and one binary nondecreasing gate, with free monotone affine gates. -/
theorem real_negation_collapse (F : (Fin n → Bool) → ℝ) :
    ∃ (C : Circuit (Fin n) (n+5)) (values : Finset ℝ),
      C.notGates.card = 1 ∧ C.nonlinearGates.card = 1 ∧ values.card ≤ n+1 ∧
      (∀ v ∈ values, v ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x g, g ∈ C.notGates → eval C (binary x) g ∈ values) ∧
      ∀ x, eval C (binary x) C.output = F x := by
  refine ⟨decoderCircuit F, complementValues n, ?_, ?_, complementValues_card n, complementValues_Icc n,
    ?_, eval_decoder_output F⟩
  · rw [decoderCircuit_notGates, Finset.card_singleton]
  · rw [decoderCircuit_nonlinearGates, Finset.card_singleton]
  · intro x g mem
    rw [decoderCircuit_notGates,Finset.mem_singleton] at mem
    rw [mem]
    exact eval_decoder_not_mem F x

end PEqualNP.ResolutionCover.InternalNot
