import AffineMaximumCounting

namespace PEqualNP.ResolutionCover.BalancedSlice.AffineMaximumOn

open scoped BigOperators

variable {V : Type} [Fintype V]

theorem constant (domain : (V → ℝ) → Prop) (value : ℝ) :
    AffineMaximumOn domain (fun _ => value) 1 := by
  refine ⟨fun _ => value, fun _ _ => 0, fun w _ => ⟨fun _ => ?_, ⟨0, ?_⟩⟩⟩ <;> simp [affineValue]

theorem coordinate (domain : (V → ℝ) → Prop) (v : V) :
    AffineMaximumOn domain (fun w => w v) 1 := by
  classical
  let coeff : V → ℝ := fun u => if u = v then 1 else 0
  have value (w : V → ℝ) : affineValue 0 coeff w = w v := by
    simp [affineValue, coeff, ite_mul]
  exact ⟨fun _ => 0, fun _ => coeff, fun w _ => ⟨fun _ => (value w).le, ⟨0, value w⟩⟩⟩

variable {domain : (V → ℝ) → Prop} {F G : (V → ℝ) → ℝ} {m n : ℕ}

theorem congr (form : AffineMaximumOn domain F m) (same : ∀ w, domain w → F w = G w) :
    AffineMaximumOn domain G m := by
  obtain ⟨bias, coeff, represented⟩ := form
  refine ⟨bias, coeff, fun w hw => ?_⟩
  rw [← same w hw]
  exact represented w hw

theorem weaken (form : AffineMaximumOn domain F m) (cap : m ≤ n) :
    AffineMaximumOn domain F n := by
  obtain ⟨bias, coeff, represented⟩ := form
  by_cases positive : 0 < m
  · let index (i : Fin n) : Fin m := ⟨i.val % m, Nat.mod_lt _ positive⟩
    refine ⟨bias ∘ index, coeff ∘ index, fun w hw => ?_⟩
    obtain ⟨upper, i, active⟩ := represented w hw
    refine ⟨fun j => upper (index j), ⟨Fin.castLE cap i, ?_⟩⟩
    have same : index (Fin.castLE cap i) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [Function.comp_apply, same] using active
  · refine ⟨fun _ => 0, fun _ _ => 0, fun w hw => ?_⟩
    obtain ⟨_, i, _⟩ := represented w hw
    have impossible : False := positive (Nat.zero_lt_of_lt i.isLt)
    exact impossible.elim

private theorem affineValue_binary (bias a b bx by' : ℝ) (x y w : V → ℝ) :
    affineValue (bias+a*bx+b*by') (fun v => a*x v+b*y v) w =
      bias+a*affineValue bx x w+b*affineValue by' y w := by
  have term (v : V) : (a*x v+b*y v)*w v = a*(x v*w v)+b*(y v*w v) := by ring
  simp only [affineValue, term, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A nonnegative binary affine combination uses one form per pair of terms. -/
theorem affine_binary (left : AffineMaximumOn domain F m) (right : AffineMaximumOn domain G n)
    (bias a b : ℝ) (aNonneg : 0 ≤ a) (bNonneg : 0 ≤ b) :
    AffineMaximumOn domain (fun w => bias+a*F w+b*G w) (m*n) := by
  obtain ⟨bx, x, representedX⟩ := left
  obtain ⟨by', y, representedY⟩ := right
  let index : Fin (m*n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  refine ⟨fun i => bias+a*bx (index i).1+b*by' (index i).2,
    fun i v => a*x (index i).1 v+b*y (index i).2 v, fun w hw => ?_⟩
  obtain ⟨upperX, i, attainsX⟩ := representedX w hw
  obtain ⟨upperY, j, attainsY⟩ := representedY w hw
  constructor
  · intro k
    rw [affineValue_binary]
    exact add_le_add (add_le_add (le_refl bias) (mul_le_mul_of_nonneg_left (upperX _) aNonneg))
      (mul_le_mul_of_nonneg_left (upperY _) bNonneg)
  · refine ⟨index.symm (i,j), ?_⟩
    simp only [Equiv.apply_symm_apply, affineValue_binary, attainsX, attainsY]

theorem affine_unary (form : AffineMaximumOn domain F m) (bias a : ℝ) (aNonneg : 0 ≤ a) :
    AffineMaximumOn domain (fun w => bias+a*F w) m := by
  simpa only [Nat.mul_one, mul_zero, add_zero] using
    form.affine_binary (constant domain 0) bias a 0 aNonneg (le_refl 0)

/-- The finite maximum is represented by the disjoint union of the member forms. -/
theorem max_family {J : Type} [Fintype J] {family : J → (V → ℝ) → ℝ} {value : (V → ℝ) → ℝ}
    (terms : J → ℕ) (each : ∀ j, AffineMaximumOn domain (family j) (terms j))
    (envelope : ∀ w, domain w → (∀ j, family j w ≤ value w) ∧ ∃ j, family j w = value w) :
    AffineMaximumOn domain value (∑ j, terms j) := by
  classical
  choose bias coeff represented using each
  have count : Fintype.card (Σ j : J, Fin (terms j)) = ∑ j, terms j := by simp
  let index : Fin (∑ j, terms j) ≃ Σ j : J, Fin (terms j) :=
    (finCongr count.symm).trans (Fintype.equivFin _).symm
  refine ⟨fun i => bias (index i).1 (index i).2, fun i => coeff (index i).1 (index i).2, fun w hw => ?_⟩
  obtain ⟨upper, j, attains⟩ := envelope w hw
  constructor
  · intro k
    exact ((represented (index k).1 w hw).1 (index k).2).trans (upper (index k).1)
  · obtain ⟨i, active⟩ := (represented j w hw).2
    let item : Σ j : J, Fin (terms j) := ⟨j,i⟩
    refine ⟨index.symm item, ?_⟩
    change affineValue (bias (index (index.symm item)).1 (index (index.symm item)).2)
      (coeff (index (index.symm item)).1 (index (index.symm item)).2) w = value w
    rw [index.apply_symm_apply item]
    exact active.trans attains

theorem max_family_bounded {J : Type} [Fintype J] {family : J → (V → ℝ) → ℝ}
    {value : (V → ℝ) → ℝ} (terms : J → ℕ) (cap : ℕ)
    (each : ∀ j, AffineMaximumOn domain (family j) (terms j)) (bound : ∀ j, terms j ≤ cap)
    (envelope : ∀ w, domain w → (∀ j, family j w ≤ value w) ∧ ∃ j, family j w = value w) :
    AffineMaximumOn domain value (Fintype.card J*cap) := by
  apply (max_family terms each envelope).weaken
  calc
    _ ≤ ∑ _ : J, cap := Finset.sum_le_sum fun j _ => bound j
    _ = _ := by simp

theorem maximum (left : AffineMaximumOn domain F m) (right : AffineMaximumOn domain G n) :
    AffineMaximumOn domain (fun w => max (F w) (G w)) (m+n) := by
  let family (b : Bool) : (V → ℝ) → ℝ := if b then G else F
  let terms (b : Bool) : ℕ := if b then n else m
  have each (b : Bool) : AffineMaximumOn domain (family b) (terms b) := by
    cases b
    · exact left
    · exact right
  have envelope (w : V → ℝ) (_ : domain w) :
      (∀ b, family b w ≤ max (F w) (G w)) ∧ ∃ b, family b w = max (F w) (G w) := by
    constructor
    · intro b
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    · by_cases le : G w ≤ F w
      · exact ⟨false, (max_eq_left le).symm⟩
      · exact ⟨true, (max_eq_right (le_of_not_ge le)).symm⟩
  simpa only [terms, Fintype.sum_bool, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false, Nat.add_comm] using
    max_family terms each envelope

end PEqualNP.ResolutionCover.BalancedSlice.AffineMaximumOn
