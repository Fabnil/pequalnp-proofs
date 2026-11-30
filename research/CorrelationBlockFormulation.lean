import CorrelationBlockSlack

namespace PEqualNP.ResolutionCover.Polytope

open CorrelationTrace (Pair)
open scoped BigOperators

/-- Keeping only the within-block correlation constraints gives a relaxation
with a slack loss of at most one for each additional block. -/
theorem correlation_block_formulation (n k m : ℕ) (room : n ≤ k*m) :
    ∃ P : Set (Pair n → ℝ), Nonempty (LinearFormulation P (n*n+k*2^m)) ∧
      correlationPolytope n ⊆ P ∧ ∀ a x, x ∈ P → -((k:ℝ)-1) ≤ slack a x := by
  classical
  let code : Fin n → Fin k × Fin m := fun i => finProdFinEquiv.symm (Fin.castLE room i)
  have code_injective : Function.Injective code :=
    finProdFinEquiv.symm.injective.comp (Fin.castLE_injective room)
  let part (i : Fin n) := (code i).1
  let slot (i : Fin n) := (code i).2
  let assignment (c : Fin m → Bool) (p : Pair n) : ℝ :=
    correlationVertex c (slot p.1, slot p.2)
  let W := Pair n ⊕ (Fin k × (Fin m → Bool))
  let Key := Fin k ⊕ {p : Pair n // part p.1 = part p.2}
  let wire := Fintype.equivFin W
  let key := Fintype.equivFin Key
  let Z := Fin (Fintype.card W) → ℝ
  let coordinate (i : W) : Z →ₗ[ℝ] ℝ := LinearMap.proj (wire i)
  let inequalities (i : Fin (Fintype.card W)) : Z →ᵃ[ℝ] ℝ :=
    (-(LinearMap.proj i : Z →ₗ[ℝ] ℝ)).toAffineMap
  let equations (i : Fin (Fintype.card Key)) : Z →ᵃ[ℝ] ℝ :=
    match key.symm i with
    | .inl j => (∑ c : Fin m → Bool, coordinate (.inr (j,c))).toAffineMap - AffineMap.const ℝ Z 1
    | .inr p => (coordinate (.inl p.val) -
        ∑ c : Fin m → Bool, assignment c p.val • coordinate (.inr (part p.val.1,c))).toAffineMap
  let projection : Z →ᵃ[ℝ] (Pair n → ℝ) :=
    (readCoordinates (fun p => wire (.inl p))).toAffineMap
  let feasible : Set Z := {z | (∀ i, inequalities i z ≤ 0) ∧ ∀ i, equations i z = 0}
  let P := projection '' feasible
  have massEq (z : Z) (j : Fin k) : equations (key (.inl j)) z =
      (∑ c : Fin m → Bool, z (wire (.inr (j,c)))) - 1 := by
    simp [equations, coordinate, LinearMap.sum_apply]
    rfl
  have blockEq (z : Z) (p : Pair n) (same : part p.1 = part p.2) :
      equations (key (.inr ⟨p,same⟩)) z =
        z (wire (.inl p)) - ∑ c : Fin m → Bool,
          assignment c p * z (wire (.inr (part p.1,c))) := by
    simp [equations, coordinate, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  have coordinateNonneg {z : Z} (hz : z ∈ feasible) (i : W) : 0 ≤ z (wire i) := by
    exact neg_nonpos.mp (hz.1 (wire i))
  have feasibleConvex : Convex ℝ feasible := by
    have same : feasible =
        (⋂ i, (inequalities i) ⁻¹' Set.Iic 0) ∩ (⋂ i, (equations i) ⁻¹' {0}) := by
      ext z
      simp only [feasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff]
    rw [same]
    exact (convex_iInter (fun i => (convex_Iic (0:ℝ)).affine_preimage (inequalities i))).inter
      (convex_iInter (fun i => (convex_singleton (0:ℝ)).affine_preimage (equations i)))
  let F : LinearFormulation P (Fintype.card W) :=
    ⟨Fintype.card W, Fintype.card Key, inequalities, equations, projection, rfl⟩
  have count : Fintype.card W = n*n+k*2^m := by
    simp [W, CorrelationTrace.Pair, Fintype.card_bool]
  refine ⟨P, ⟨count ▸ F⟩, ?_, ?_⟩
  · apply convexHull_min _ (feasibleConvex.affine_image projection)
    rintro _ ⟨b,rfl⟩
    let bits (j : Fin k) (i : Fin m) : Bool :=
      Function.extend code b (fun _ => false) (j,i)
    have bitAt (i : Fin n) : bits (part i) (slot i) = b i :=
      code_injective.extend_apply b (fun _ => false) i
    let values : W → ℝ
      | .inl p => correlationVertex b p
      | .inr (j,c) => if c = bits j then 1 else 0
    let z : Z := fun i => values (wire.symm i)
    have at_x (p : Pair n) : z (wire (.inl p)) = correlationVertex b p := by simp [z,values]
    have at_y (j : Fin k) (c : Fin m → Bool) :
        z (wire (.inr (j,c))) = if c = bits j then 1 else 0 := by simp [z,values]
    refine ⟨z, ⟨?_, ?_⟩, funext at_x⟩
    · intro i
      change -values (wire.symm i) ≤ 0
      apply neg_nonpos.mpr
      rcases wire.symm i with p | ⟨j,c⟩
      · change 0 ≤ point b p.1 * point b p.2
        apply mul_nonneg <;> unfold point <;> split <;> norm_num
      · change 0 ≤ if c = bits j then (1:ℝ) else 0
        split <;> norm_num
    · intro i
      obtain ⟨spec,rfl⟩ := key.surjective i
      rcases spec with j | ⟨⟨u,v⟩,same⟩
      · rw [massEq]
        simp [at_y, Finset.sum_ite_eq']
      · rw [blockEq, at_x]
        simp only [at_y, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        unfold assignment correlationVertex
        change point b u * point b v - point (bits (part u)) (slot u) *
          point (bits (part u)) (slot v) = 0
        have rightBit : bits (part u) (slot v) = b v := by rw [same, bitAt]
        simp only [point, bitAt, rightBit, sub_self]
  · rintro a _ ⟨z,hz,rfl⟩
    apply slack_lower_of_blocks part a (projection z)
    · intro u v _
      exact coordinateNonneg hz (.inl (u,v))
    · intro j
      let pad (c : Fin m → Bool) (u : Fin n) : Bool := if part u = j then c (slot u) else false
      let y : Pair n → ℝ := ∑ c : Fin m → Bool,
        z (wire (.inr (j,c))) • correlationVertex (pad c)
      have total : ∑ c : Fin m → Bool, z (wire (.inr (j,c))) = 1 := by
        have h := hz.2 (key (.inl j))
        rw [massEq] at h
        exact sub_eq_zero.mp h
      have yMem : y ∈ correlationPolytope n :=
        mem_convexHull_of_exists_fintype (fun c => z (wire (.inr (j,c))))
          (fun c => correlationVertex (pad c)) (fun c => coordinateNonneg hz (.inr (j,c)))
          total (fun c => ⟨pad c,rfl⟩) rfl
      have agrees (u v : Fin n) (hu : blockMask part j a u = true)
          (hv : blockMask part j a v = true) : projection z (u,v) = y (u,v) := by
        have uPart : part u = j := (show a u = true ∧ part u = j by simpa [blockMask] using hu).2
        have vPart : part v = j := (show a v = true ∧ part v = j by simpa [blockMask] using hv).2
        have same := uPart.trans vPart.symm
        have tying := hz.2 (key (.inr ⟨(u,v),same⟩))
        rw [blockEq] at tying
        have entry := sub_eq_zero.mp tying
        change z (wire (.inl (u,v))) =
          ∑ c : Fin m → Bool, assignment c (u,v) * z (wire (.inr (part u,c))) at entry
        change z (wire (.inl (u,v))) = y (u,v)
        rw [entry, uPart]
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [mul_comm]
        have left : pad c u = c (slot u) := ite_eq_left uPart
        have right : pad c v = c (slot v) := ite_eq_left vPart
        simp only [assignment, correlationVertex, point, left, right]
      rw [slack_congr_on_marked _ agrees]
      exact slack_nonnegative _ y yMem

end PEqualNP.ResolutionCover.Polytope
