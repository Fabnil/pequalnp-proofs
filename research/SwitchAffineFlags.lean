import PerfectCoverPolytopes

namespace PEqualNP.ResolutionCover.HighGirth

open PEqualNP.Outside.L_meta_61145
open Polytope (point)
open scoped BigOperators

variable {n m h s : ℕ} {E : Fin m → Fin 3 → Fin n}

private theorem point_eq_bit {I : Type} (b : I → Bool) (i : I) :
    point b i = (Chain.bit (b i):ℝ) := by
  cases value : b i <;> simp [point, Chain.bit, value]

/-- Add the old row coordinates in the fiber suffix addressed by a switch. -/
noncomputable def suffixFlagSum (E : Fin m → Fin 3 → Fin n) (K : Gadget E) :
    (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ a ∈ (Finset.univ : Finset (Fin (degree E K.1 K.2.1))).filter
    (fun a => K.2.2.val ≤ a.val), x (rowAt E K.1 ⟨K.2.1,a⟩)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

theorem phase_bit_eq_tail_of_old (E : Fin m → Fin 3 → Fin n) {x : Menu n}
    {R : Finset (Fin m)} (old : Old E x R) (K : Gadget E) :
    Chain.bit (phase E R K) =
      Chain.Tail (mark E K.1 K.2.1 R) K.2.2.castSucc := by
  let count := Chain.Tail (mark E K.1 K.2.1 R) K.2.2.castSucc
  have full : (∑ a, Chain.bit (mark E K.1 K.2.1 R a)) ≤ 1 := by
    rw [mark_count, old K.1 K.2.1]
    split <;> omega
  have small : count ≤ 1 := (Chain.tail_le _ _).trans full
  have same : decide (0 < count) = decide (count = 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  change Chain.bit (decide (0 < count)) = count
  rw [same, Chain.bit_decide small]

theorem phase_point_eq_suffixFlagSum (E : Fin m → Fin 3 → Fin n) {x : Menu n}
    {R : Finset (Fin m)} (old : Old E x R) (K : Gadget E) :
    point (phase E R) K = suffixFlagSum E K (point (fun r => decide (r ∈ R))) := by
  rw [point_eq_bit, phase_bit_eq_tail_of_old E old K, Chain.Tail, Nat.cast_sum]
  change (∑ a ∈ Finset.univ.filter (fun a : Fin (degree E K.1 K.2.1) => K.2.2.val ≤ a.val),
    (Chain.bit (mark E K.1 K.2.1 R a):ℝ)) = _
  apply Finset.sum_congr rfl
  intro a _
  rw [point_eq_bit, mark]

/-- A tagged row reads the old flag for a diagonal, a switch's suffix sum
for an active row, or its complement for a passive row. -/
noncomputable def tagFlagAffine (E : Fin m → Fin 3 → Fin n) (S : Switch h s)
    (tag : EncTag E S) : (Fin m → ℝ) →ᵃ[ℝ] ℝ := by
  classical
  exact match tag with
  | .inr r => AffineMap.proj r
  | .inl (K,t) =>
    if t.val ∈ S.active then (suffixFlagSum E K).toAffineMap
    else AffineMap.const ℝ (Fin m → ℝ) 1 - (suffixFlagSum E K).toAffineMap

theorem tagFlagAffine_apply_cover (hs : 0 < s) (S : Switch h s) {x : Menu n}
    {R : Finset (Fin m)} (old : Old E x R) (tag : EncTag E S) :
    tagFlagAffine E S tag (point (fun r => decide (r ∈ R))) =
      point (fun t : Triple => decide (t ∈ girthLift (E := E) hs S R)) (encodeEmb hs S tag) := by
  classical
  rcases tag with ⟨K,t⟩ | r
  · have passive : t.val ∈ S.passive ↔ t.val ∉ S.active := by
      refine ⟨fun hp ha => Finset.disjoint_left.mp S.disjoint hp ha, fun ha => ?_⟩
      exact (Finset.mem_union.mp (S.partition.symm ▸ t.property)).resolve_right ha
    change tagFlagAffine E S (.inl (K,t)) (point (fun r => decide (r ∈ R))) =
      point (fun t : Triple => decide (t ∈ girthLift (E := E) hs S R)) (piece hs S K t)
    simp only [tagFlagAffine]
    by_cases active : t.val ∈ S.active
    · rw [ite_eq_left active]
      change suffixFlagSum E K (point (fun r => decide (r ∈ R))) =
        point (fun t : Triple => decide (t ∈ girthLift (E := E) hs S R)) (piece hs S K t)
      rw [← phase_point_eq_suffixFlagSum E old K]
      cases value : phase E R K <;> simp [point, mem_girthLift_piece, chosen, passive, active, value]
    · rw [ite_eq_right active]
      change 1-suffixFlagSum E K (point (fun r => decide (r ∈ R))) =
        point (fun t : Triple => decide (t ∈ girthLift (E := E) hs S R)) (piece hs S K t)
      rw [← phase_point_eq_suffixFlagSum E old K]
      cases value : phase E R K <;> simp [point, mem_girthLift_piece, chosen, passive, active, value]
  · change point (fun r => decide (r ∈ R)) r =
      point (fun t : Triple => decide (t ∈ girthLift (E := E) hs S R)) (diagonal n r)
    simp [point, mem_girthLift_diag]

private theorem lift_tag_exists (hs : 0 < s) (S : Switch h s) {B : Finset Triple}
    (sub : B ⊆ boardOf (encodeEmb (E := E) hs S)) (t : ↥B) :
    ∃ tag, encodeEmb (E := E) hs S tag = t.val := by
  have member : t.val ∈ Finset.univ.map (encodeEmb (E := E) hs S) := sub t.property
  obtain ⟨tag,_,eq⟩ := Finset.mem_map.mp member
  exact ⟨tag,eq⟩

/-- An affine map of the old row coordinates to any retained lifted rows. -/
noncomputable def liftedFlagAffine (hs : 0 < s) (S : Switch h s) {B : Finset Triple}
    (sub : B ⊆ boardOf (encodeEmb (E := E) hs S)) :
    (Fin m → ℝ) →ᵃ[ℝ] (↥B → ℝ) :=
  AffineMap.pi fun t => tagFlagAffine E S (Classical.choose (lift_tag_exists hs S sub t))

theorem liftedFlagAffine_apply_tag (hs : 0 < s) (S : Switch h s) {B : Finset Triple}
    (sub : B ⊆ boardOf (encodeEmb (E := E) hs S)) (z : Fin m → ℝ)
    (tag : EncTag E S) (member : encodeEmb hs S tag ∈ B) :
    liftedFlagAffine hs S sub z ⟨encodeEmb hs S tag,member⟩ = tagFlagAffine E S tag z := by
  rw [liftedFlagAffine, AffineMap.pi_apply]
  have same : Classical.choose (lift_tag_exists hs S sub ⟨encodeEmb hs S tag,member⟩) = tag :=
    (encodeEmb hs S).injective (Classical.choose_spec (lift_tag_exists hs S sub _))
  rw [same]

theorem liftedFlagAffine_apply_cover (hs : 0 < s) (S : Switch h s) {B : Finset Triple}
    (sub : B ⊆ boardOf (encodeEmb (E := E) hs S)) {x : Menu n} {R : Finset (Fin m)}
    (old : Old E x R) :
    liftedFlagAffine hs S sub (point (fun r => decide (r ∈ R))) =
      point (fun t : ↥B => decide (t.val ∈ girthLift (E := E) hs S R)) := by
  funext t
  rw [liftedFlagAffine, AffineMap.pi_apply, tagFlagAffine_apply_cover hs S old,
    Classical.choose_spec (lift_tag_exists hs S sub t)]
  rfl

end PEqualNP.ResolutionCover.HighGirth
