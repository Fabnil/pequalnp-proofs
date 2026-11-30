import IntegerizedRealCircuit

namespace PEqualNP.ResolutionCover.ExplicitReal

variable {V : Type} {s : ℕ}

/-- Bound the absolute values of the bias and each coefficient of every affine gate. -/
def Circuit.CoeffBound (C : Circuit V s) (A : ℝ) : Prop :=
  ∀ (g : Fin s) (bias : ℚ) (terms : List (Fin g.val × Weight)),
    C.gates g = .affine bias terms →
      |(bias : ℝ)| ≤ A ∧ ∀ term ∈ terms, |(term.2.val : ℝ)| ≤ A

private theorem abs_list_sum_le_len_mul (xs : List ℝ) (R : ℝ)
    (each : ∀ x ∈ xs, |x| ≤ R) : |xs.sum| ≤ (xs.length : ℝ) * R := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have head : |x| ≤ R := each x (by simp)
      have tail : |xs.sum| ≤ (xs.length : ℝ) * R :=
        ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        |x + xs.sum| ≤ |x| + |xs.sum| := abs_add_le _ _
        _ ≤ R + (xs.length : ℝ) * R := add_le_add head tail
        _ = ((xs.length : ℝ) + 1) * R := by ring

/-- Each stage needs at most one factor of the coefficient bound times its read budget plus two. -/
theorem eval_abs_le_pow_of_read_bound (C : Circuit V s) (w : V → ℝ) (A B : ℝ) (r : ℕ)
    (aGe : 1 ≤ A) (bGe : 1 ≤ B) (coeff : C.CoeffBound A)
    (reads : ∀ g, (C.gates g).readCount ≤ r) (inputs : ∀ v, |w v| ≤ B) (g : Fin s) :
    |eval C w g| ≤ B * (A * ((r + 2 : ℕ) : ℝ)) ^ (g.val + 1) := by
  let K : ℝ := A * ((r + 2 : ℕ) : ℝ)
  let M : ℝ := B * K ^ g.val
  have aNonneg : 0 ≤ A := zero_le_one.trans aGe
  have bNonneg : 0 ≤ B := zero_le_one.trans bGe
  have rTwo : (2 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ r + 2 by omega)
  have kTwo : 2 ≤ K := rTwo.trans (by
    dsimp only [K]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right aGe (Nat.cast_nonneg (r + 2) : (0 : ℝ) ≤ _))
  have kGe : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans kTwo
  have bLeM : B ≤ M := by
    dsimp only [M]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n := g.val) kGe) bNonneg
  have mGe : 1 ≤ M := bGe.trans bLeM
  have mNonneg : 0 ≤ M := zero_le_one.trans mGe
  have grow : M ≤ M * K := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left kGe mNonneg
  have prior (a : Fin g.val) : |eval C w (child g a)| ≤ M := by
    have eLe : (child g a).val + 1 ≤ g.val := Nat.succ_le_of_lt (child_lt g a)
    have earlier := eval_abs_le_pow_of_read_bound C w A B r aGe bGe coeff reads inputs
      (child g a)
    exact earlier.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ kGe eLe) bNonneg)
  change |eval C w g| ≤ B * K ^ (g.val + 1)
  rw [pow_succ, ← mul_assoc]
  change |eval C w g| ≤ M * K
  cases gate : C.gates g with
  | input v =>
      rw [eval, gate]
      exact (inputs v).trans (bLeM.trans grow)
  | affine bias terms =>
      let parts := terms.map fun term => (term.2.val : ℝ) * eval C w (child g term.1)
      have coeffBounds := coeff g bias terms gate
      have each (z : ℝ) (hz : z ∈ parts) : |z| ≤ A * M := by
        change z ∈ terms.map (fun term => (term.2.val : ℝ) * eval C w (child g term.1)) at hz
        obtain ⟨term, mem, rfl⟩ := List.mem_map.mp hz
        rw [abs_mul]
        exact mul_le_mul (coeffBounds.2 term mem) (prior term.1) (abs_nonneg _) aNonneg
      have termsBound : terms.length ≤ r := by
        simpa only [gate, Gate.readCount] using reads g
      have len : (parts.length : ℝ) ≤ (r : ℝ) := by
        dsimp only [parts]
        rw [List.length_map]
        exact_mod_cast termsBound
      have amNonneg : 0 ≤ A * M := mul_nonneg aNonneg mNonneg
      have aLeAM : A ≤ A * M := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left mGe aNonneg
      rw [eval, gate]
      change |(bias : ℝ) + parts.sum| ≤ M * K
      calc
        |(bias : ℝ) + parts.sum| ≤ |(bias : ℝ)| + |parts.sum| := abs_add_le _ _
        _ ≤ A + (parts.length : ℝ) * (A * M) :=
          add_le_add coeffBounds.1 (abs_list_sum_le_len_mul parts (A * M) each)
        _ ≤ A * M + (r : ℝ) * (A * M) :=
          add_le_add aLeAM (mul_le_mul_of_nonneg_right len amNonneg)
        _ ≤ M * K := by
          dsimp only [K]
          push_cast
          nlinarith only [amNonneg]
  | clamp a =>
      have clampBound (z : ℝ) : |BoundedComplement.unitClamp z| ≤ 1 := by
        unfold BoundedComplement.unitClamp
        rw [abs_of_nonneg (le_min zero_le_one (le_max_left 0 z))]
        exact min_le_left _ _
      rw [eval, gate]
      exact (clampBound _).trans (mGe.trans grow)
  | minimum a b =>
      have ha := abs_le.mp (prior a)
      have hb := abs_le.mp (prior b)
      rw [eval, gate]
      exact (abs_le.mpr ⟨le_min ha.1 hb.1, (min_le_left _ _).trans ha.2⟩).trans grow
  | maximum a b =>
      have ha := abs_le.mp (prior a)
      have hb := abs_le.mp (prior b)
      rw [eval, gate]
      exact (abs_le.mpr ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hb.2⟩).trans grow
  | neg a =>
      rw [eval, gate]
      calc
        |1 - eval C w (child g a)| ≤ 1 + |eval C w (child g a)| := by
          simpa only [sub_eq_add_neg, abs_neg, abs_one] using
            abs_add_le (1 : ℝ) (-eval C w (child g a))
        _ ≤ 1 + M := by linarith only [prior a]
        _ ≤ M * 2 := by linarith only [mGe]
        _ ≤ M * K := mul_le_mul_of_nonneg_left kTwo mNonneg
termination_by g.val
decreasing_by exact child_lt _ _

theorem Circuit.gate_readCount_le (C : Circuit V s) (g : Fin s) :
    (C.gates g).readCount ≤ C.readCount := by
  unfold Circuit.readCount
  exact Finset.single_le_sum (f := fun j => (C.gates j).readCount)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ g)

theorem eval_abs_le_pow (C : Circuit V s) (w : V → ℝ) (A B : ℝ)
    (aGe : 1 ≤ A) (bGe : 1 ≤ B) (coeff : C.CoeffBound A)
    (inputs : ∀ v, |w v| ≤ B) (g : Fin s) :
    |eval C w g| ≤ B * (A * ((C.readCount + 2 : ℕ) : ℝ)) ^ (g.val + 1) :=
  eval_abs_le_pow_of_read_bound C w A B C.readCount aGe bGe coeff C.gate_readCount_le inputs g

/-- The estimate charges each denominator its own encoding budget. -/
theorem denominators_prod_le_two_pow (parameters : List ℚ) (denBits : ℚ → ℕ)
    (encoded : ∀ a ∈ parameters, a.den ≤ 2 ^ denBits a) :
    (parameters.map Rat.den).prod ≤ 2 ^ ((parameters.map denBits).sum) := by
  induction parameters with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      exact Nat.mul_le_mul (encoded a (by simp)) (ih (fun b hb => encoded b (by simp [hb])))

theorem abs_ratCast_le_num_natAbs (a : ℚ) : |(a : ℝ)| ≤ (a.num.natAbs : ℝ) := by
  have denGe : 1 ≤ (a.den : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt a.den_pos
  rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg a.den : (0 : ℝ) ≤ _),
    Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) denGe

/-- Transfer a real magnitude bound to the integer representing its scaled value. -/
theorem scaled_integer_magnitude (z : ℤ) (D K B e : ℕ) (v : ℝ)
    (scaled : (z : ℝ) = (D : ℝ) ^ e * v)
    (bound : |v| ≤ (B : ℝ) * (K : ℝ) ^ e) :
    z.natAbs ≤ B * (D * K) ^ e := by
  have scaleNonneg : 0 ≤ (D : ℝ) ^ e := pow_nonneg (Nat.cast_nonneg D) _
  have castBound : (z.natAbs : ℝ) ≤ ((B * (D * K) ^ e : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, scaled, abs_mul, abs_of_nonneg scaleNonneg]
    calc
      (D : ℝ) ^ e * |v| ≤ (D : ℝ) ^ e * ((B : ℝ) * (K : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left bound scaleNonneg
      _ = ((B * (D * K) ^ e : ℕ) : ℝ) := by
        push_cast
        rw [mul_pow]
        ring
  exact_mod_cast castBound

/-- The bound gives a magnitude width. A separate sign bit suffices. -/
theorem scaled_integer_magnitude_lt_two_pow (z : ℤ) (D K B e d k b : ℕ)
    (dBound : D ≤ 2 ^ d) (kBound : K ≤ 2 ^ k) (bBound : B ≤ 2 ^ b)
    (magnitude : z.natAbs ≤ B * (D * K) ^ e) :
    z.natAbs < 2 ^ (b + (d + k) * e + 1) := by
  have base : D * K ≤ 2 ^ (d + k) := by
    rw [pow_add]
    exact Nat.mul_le_mul dBound kBound
  have bound : z.natAbs ≤ 2 ^ (b + (d + k) * e) := magnitude.trans (by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul bBound (Nat.pow_le_pow_left base _))
  apply bound.trans_lt
  rw [pow_succ]
  have positive := Nat.two_pow_pos (b + (d + k) * e)
  omega

end PEqualNP.ResolutionCover.ExplicitReal
