import Mathlib

namespace RigidityMidBarriers

section Affine

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq F]

/-- The number of coordinates changed by adding an error vector. -/
def errorWeight (e : I → F) : ℕ :=
  (Finset.univ.filter fun i => e i ≠ 0).card

private theorem errorWeight_add_single [DecidableEq I]
    (e : I → F) (i : I) (c : F) :
    errorWeight (e + c • Pi.single i 1) ≤ errorWeight e + 1 := by
  unfold errorWeight
  calc
    _ ≤ (insert i (Finset.univ.filter fun j => e j ≠ 0)).card := by
      apply Finset.card_le_card
      intro j hj
      by_cases h : j = i
      · simp [h]
      · have hj' : e j ≠ 0 := by
          simpa [Pi.single_eq_of_ne h] using (Finset.mem_filter.mp hj).2
        simp [hj']
    _ ≤ _ := Finset.card_insert_le _ _

/-- Robust containment of an affine space in a predicate increases its
necessary codimension by the allowed coordinate error budget. -/
theorem affine_robust_codimension
    (P : (I → F) → Prop) (a : I → F) (D b : ℕ) (hb : 0 < b)
    (hcodim : ∀ V : Submodule F (I → F),
      (∀ v ∈ V, P (a + v)) → Module.finrank F V + b ≤ Fintype.card I)
    (V : Submodule F (I → F))
    (hrobust : ∀ v ∈ V, ∀ e : I → F, errorWeight e ≤ D → P (a + v + e)) :
    Module.finrank F V + (D + b) ≤ Fintype.card I := by
  classical
  induction D generalizing V with
  | zero =>
      have h := hcodim V (by
        intro v hv
        simpa using hrobust v hv 0 (by simp [errorWeight]))
      simpa using h
  | succ D ih =>
      have h := hcodim V (by
        intro v hv
        simpa using hrobust v hv 0 (by simp [errorWeight]))
      have hV : V ≠ ⊤ := by
        intro heq
        rw [heq, finrank_top, Module.finrank_fintype_fun_eq_card] at h
        omega
      have hex : ∃ i : I, Pi.single i (1 : F) ∉ V := by
        by_contra h'
        apply hV
        rw [eq_top_iff, ← (Pi.basisFun F I).span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        simpa [Pi.basisFun_apply] using not_exists.mp h' i
      obtain ⟨i, hi⟩ := hex
      let u : I → F := Pi.single i 1
      let W : Submodule F (I → F) := V ⊔ F ∙ u
      have hu : u ∉ V := hi
      have hdim : Module.finrank F W = Module.finrank F V + 1 :=
        Submodule.finrank_sup_span_singleton hu
      have hW : ∀ w ∈ W, ∀ e : I → F, errorWeight e ≤ D → P (a + w + e) := by
        intro w hw e he
        change w ∈ V ⊔ F ∙ u at hw
        rcases Submodule.mem_sup.mp hw with ⟨v, hv, z, hz, rfl⟩
        rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
        have her : errorWeight (e + c • u) ≤ D + 1 :=
          (errorWeight_add_single e i c).trans (Nat.add_le_add_right he 1)
        convert hrobust v hv (e + c • u) her using 1
        abel
      have hlarge := ih W hW
      omega

end Affine

section Factorization

variable {F E I J T B : Type*} [Field F] [Field E] [Algebra F E]
variable [Fintype J] [Fintype T] [Fintype B]

/-- Expanding each coefficient of an extension-field bilinear form in its
base-field basis gives an explicit rank factorization after applying a
base-field linear functional. -/
theorem rank_le_bilinear_factor (basis : Module.Basis B F E) (readout : E →ₗ[F] F)
    (x : I → T → E) (y : T → J → E) :
    (Matrix.of fun i j => readout (∑ t, x i t * y t j)).rank ≤
      Fintype.card T * Fintype.card B := by
  classical
  let L : Matrix I (T × B) F := Matrix.of fun i p => basis.repr (x i p.1) p.2
  let R : Matrix (T × B) J F := Matrix.of fun p j => readout (basis p.2 * y p.1 j)
  have hmul : (Matrix.of fun i j => readout (∑ t, x i t * y t j)) = L * R := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, L, R, Fintype.sum_prod_type, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    calc
      readout (x i t * y t j) =
          readout ((∑ b, basis.repr (x i t) b • basis b) * y t j) := by
        rw [basis.sum_repr]
      _ = _ := by
        simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  rw [hmul]
  simpa only [Fintype.card_prod] using (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

end Factorization

#print axioms affine_robust_codimension
#print axioms rank_le_bilinear_factor

end RigidityMidBarriers
