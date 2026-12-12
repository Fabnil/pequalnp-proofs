import Mathlib

namespace PEqualNP.Research.AffineMaximalFlats

open scoped Nat

section Directions

variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
  [FiniteDimensional K V]

/-- A common direction of the cover arms already belongs to a flat of
maximum dimension in their union. -/
theorem common_le_direction_of_maximum {ι : Type*} (cover : ι → AffineSubspace K P)
    (A : AffineSubspace K P) (a : P) (ha : a ∈ A) (U : Submodule K V)
    (common : ∀ i, U ≤ (cover i).direction)
    (covers : ∀ x ∈ A, ∃ i, x ∈ cover i)
    (largest : ∀ B : AffineSubspace K P, (∀ x ∈ B, ∃ i, x ∈ cover i) →
      Module.finrank K B.direction ≤ Module.finrank K A.direction) :
    U ≤ A.direction := by
  let B := AffineSubspace.mk' a (A.direction ⊔ U)
  have covered : ∀ x ∈ B, ∃ i, x ∈ cover i := by
    intro x hx
    obtain ⟨v, hv, u, hu, hsum⟩ := Submodule.mem_sup.mp (AffineSubspace.mem_mk'.mp hx)
    obtain ⟨i, hi⟩ := covers (v +ᵥ a) (A.vadd_mem_of_mem_direction hv ha)
    refine ⟨i, ?_⟩
    simpa only [← add_vadd, add_comm u v, hsum, vsub_vadd] using
      (cover i).vadd_mem_of_mem_direction (common i hu) hi
  have rank : Module.finrank K (A.direction ⊔ U : Submodule K V) ≤
      Module.finrank K A.direction := by
    have dirEq : B.direction = A.direction ⊔ U := AffineSubspace.direction_mk' _ _
    have rankEq := congrArg (fun D : Submodule K V => Module.finrank K D) dirEq
    exact rankEq.ge.trans (largest B covered)
  have equal : A.direction = A.direction ⊔ U :=
    Submodule.eq_of_le_of_finrank_le le_sup_left rank
  exact equal ▸ le_sup_right

private theorem intersection_rank_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (W : Submodule K V) (directions : ι → Submodule K V) (loss : ℕ)
    (individual : ∀ i ∈ s, Module.finrank K W ≤
      Module.finrank K (W ⊓ directions i : Submodule K V) + loss) :
    Module.finrank K W ≤ Module.finrank K (W ⊓ s.inf directions : Submodule K V) +
      s.card * loss := by
  induction s using Finset.induction_on with
  | empty =>
    have equal : W ⊓ (∅ : Finset ι).inf directions = W := by rw [Finset.inf_empty, inf_top_eq]
    have rankEq := congrArg (fun U : Submodule K V => Module.finrank K U) equal
    simpa only [Finset.card_empty, zero_mul, add_zero] using rankEq.ge
  | @insert i s fresh ih =>
    rw [Finset.inf_insert, Finset.card_insert_of_notMem fresh, Nat.add_mul, one_mul]
    have rankI := individual i (Finset.mem_insert_self _ _)
    have rankS := ih fun j hj => individual j (Finset.mem_insert_of_mem hj)
    have included : (W ⊓ directions i) ⊔ (W ⊓ s.inf directions) ≤ W :=
      sup_le inf_le_left inf_le_left
    have rankSum := Submodule.finrank_mono included
    have equal : (W ⊓ directions i) ⊓ (W ⊓ s.inf directions) = W ⊓ (directions i ⊓ s.inf directions) := by
      simp [inf_left_comm, inf_comm]
    have rankEq := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ directions i)
      (W ⊓ s.inf directions)
    rw [equal] at rankEq
    omega

private theorem span_rank_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (W : Submodule K V) (directions : ι → Submodule K V) (loss : ℕ)
    (individual : ∀ i ∈ s, Module.finrank K (directions i) ≤
      Module.finrank K (W ⊓ directions i : Submodule K V) + loss) :
    Module.finrank K (W ⊔ s.sup directions : Submodule K V) ≤
      Module.finrank K W + s.card * loss := by
  induction s using Finset.induction_on with
  | empty =>
    have equal : W ⊔ (∅ : Finset ι).sup directions = W := by rw [Finset.sup_empty, sup_bot_eq]
    have rankEq := congrArg (fun U : Submodule K V => Module.finrank K U) equal
    simpa only [Finset.card_empty, zero_mul, add_zero] using rankEq.le
  | @insert i s fresh ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem fresh, Nat.add_mul, one_mul]
    have rankI := individual i (Finset.mem_insert_self _ _)
    have rankS := ih fun j hj => individual j (Finset.mem_insert_of_mem hj)
    have included : W ⊓ directions i ≤ (W ⊔ s.sup directions) ⊓ directions i :=
      inf_le_inf_right _ le_sup_left
    have rankOverlap := Submodule.finrank_mono included
    have rankEq := Submodule.finrank_sup_add_finrank_inf_eq (W ⊔ s.sup directions)
      (directions i)
    rw [sup_right_comm W (s.sup directions) (directions i), sup_assoc] at rankEq
    omega

/-- The joint directions have bounded dimension after quotienting by the
common directions of an irredundant subcover. The individual overlap bound
is supplied by the private-point codimension lemma. -/
theorem joint_rank_le_common_add {ι : Type*} [Fintype ι] (W : Submodule K V)
    (directions : ι → Submodule K V) (loss : ℕ)
    (near : ∀ i, Module.finrank K W ≤ Module.finrank K (W ⊓ directions i : Submodule K V) + loss)
    (noLarger : ∀ i, Module.finrank K (directions i) ≤ Module.finrank K W)
    (commonInside : Finset.univ.inf directions ≤ W) :
    Module.finrank K (W ⊔ Finset.univ.sup directions : Submodule K V) ≤
      Module.finrank K (Finset.univ.inf directions : Submodule K V) + 2 * (Fintype.card ι * loss) := by
  classical
  have lower := intersection_rank_bound Finset.univ W directions loss (fun i _ => near i)
  have upper := span_rank_bound Finset.univ W directions loss
    (fun i _ => (noLarger i).trans (near i))
  rw [inf_eq_right.mpr commonInside, Finset.card_univ] at lower
  rw [Finset.card_univ] at upper
  omega

/-- A point private to one arm of an affine cover forces a large overlap with
that arm. One linear constraint for each competing arm witnesses the bound. -/
theorem finrank_le_overlap_add_of_private {ι : Type*} [Fintype ι]
    (cover : ι → AffineSubspace K P) (A : AffineSubspace K P) (i : ι)
    (a : P) (ha : a ∈ A) (hi : a ∈ cover i)
    (privatePoint : ∀ j, j ≠ i → a ∉ cover j)
    (armNonempty : ∀ j, (cover j : Set P).Nonempty)
    (covers : ∀ x ∈ A, ∃ j, x ∈ cover j) :
    Module.finrank K A.direction ≤
      Module.finrank K (A.direction ⊓ (cover i).direction : Submodule K V) +
        (Fintype.card ι - 1) := by
  classical
  let Other := {j : ι // j ≠ i}
  have separates (j : Other) :
      ∃ f : V →ₗ[K] K, ∀ x ∈ cover j.val, f (x -ᵥ a) ≠ 0 := by
    obtain ⟨b, hb⟩ := armNonempty j.val
    have outside : a -ᵥ b ∉ (cover j.val).direction := by
      intro h
      exact privatePoint j.val j.property (by
        simpa only [vsub_vadd] using (cover j.val).vadd_mem_of_mem_direction h hb)
    obtain ⟨f, hf, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem outside inferInstance
    refine ⟨f, fun x hx hxzero => hf ?_⟩
    have hxb : f (x -ᵥ b) = 0 := by
      have hm : f (x -ᵥ b) ∈ (cover j.val).direction.map f :=
        ⟨x -ᵥ b, (cover j.val).vsub_mem_direction hx hb, rfl⟩
      rwa [hz, Submodule.mem_bot] at hm
    have equality := congrArg f (vsub_add_vsub_cancel x a b)
    rw [map_add, hxzero, zero_add, hxb] at equality
    exact equality
  choose f hf using separates
  let L : A.direction →ₗ[K] (Other → K) :=
    LinearMap.pi (fun j => (f j).comp A.direction.subtype)
  let W := A.direction ⊓ (cover i).direction
  have contained : LinearMap.ker L ≤ W.comap A.direction.subtype := by
    intro v hv
    obtain ⟨j, hj⟩ := covers (v.val +ᵥ a) (A.vadd_mem_of_mem_direction v.property ha)
    by_cases equal : j = i
    · subst j
      exact ⟨v.property, by
        change v.val ∈ (cover i).direction
        simpa only [vadd_vsub] using (cover i).vsub_mem_direction hj hi⟩
    · have zero := congrFun (LinearMap.mem_ker.mp hv) (⟨j, equal⟩ : Other)
      have nonzero := hf (⟨j, equal⟩ : Other) (v.val +ᵥ a) hj
      rw [vadd_vsub] at nonzero
      exact (nonzero zero).elim
  have eq := (Submodule.comapSubtypeEquivOfLe (inf_le_left : W ≤ A.direction)).finrank_eq
  have kerBound := Submodule.finrank_mono contained
  rw [eq] at kerBound
  have rangeBound := (LinearMap.range L).finrank_le
  rw [Module.finrank_pi] at rangeBound
  have fewer : Fintype.card Other < Fintype.card ι :=
    Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := i) (by
      rintro ⟨j, hj⟩
      exact j.property hj)
  have dimensions := L.finrank_range_add_finrank_ker
  omega

end Directions

section Quotient

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- A flat saturated in the quotient directions is exactly the inverse image
of its quotient image. -/
private theorem comap_map_mkQ_eq (A : AffineSubspace K V) (J : Submodule K V)
    (inside : J ≤ A.direction) :
    (A.map J.mkQ.toAffineMap).comap J.mkQ.toAffineMap = A := by
  apply le_antisymm _ (AffineSubspace.le_comap_map _ _)
  intro x hx
  obtain ⟨y, hy, heq⟩ := hx
  have zero : J.mkQ (x - y) = 0 := by
    change J.mkQ y = J.mkQ x at heq
    rw [map_sub, heq, sub_self]
  have inJ : x - y ∈ J := by
    rw [← J.ker_mkQ]
    exact zero
  simpa using A.vadd_mem_of_mem_direction (inside inJ) hy

private theorem finrank_map_mkQ_add (A : AffineSubspace K V) (J : Submodule K V)
    (inside : J ≤ A.direction) :
    Module.finrank K (A.map J.mkQ.toAffineMap).direction + Module.finrank K J =
      Module.finrank K A.direction := by
  let L := J.mkQ.comp A.direction.subtype
  have direct := L.finrank_range_add_finrank_ker
  have rangeEq : LinearMap.range L = A.direction.map J.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have kerEq : LinearMap.ker L = J.comap A.direction.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear, ← rangeEq, ←
    (Submodule.comapSubtypeEquivOfLe inside).finrank_eq, ← kerEq]
  exact direct

/-- The affine hull of a private-point cover of a maximum-dimensional flat
has bounded dimension after quotienting by the arms' common direction. -/
theorem quotient_hull_small_of_private {ι : Type*} [Fintype ι]
    (cover : ι → AffineSubspace K V) (A : AffineSubspace K V) (nonempty : (A : Set V).Nonempty)
    (covers : ∀ x ∈ A, ∃ i, x ∈ cover i)
    (privatePoints : ∀ i, ∃ a ∈ A, a ∈ cover i ∧ ∀ j, j ≠ i → a ∉ cover j)
    (largest : ∀ B : AffineSubspace K V, (∀ x ∈ B, ∃ i, x ∈ cover i) →
      Module.finrank K B.direction ≤ Module.finrank K A.direction) :
    let H := affineSpan K (⋃ i, (cover i : Set V))
    let J := Finset.univ.inf (fun i => (cover i).direction)
    A ≤ H ∧ J ≤ A.direction ∧
      Module.finrank K (H.map J.mkQ.toAffineMap).direction ≤
        2 * (Fintype.card ι * (Fintype.card ι - 1)) := by
  classical
  let H := affineSpan K (⋃ i, (cover i : Set V))
  let directions := fun i => (cover i).direction
  let J := Finset.univ.inf directions
  have sub : A ≤ H := by
    intro x hx
    obtain ⟨i, hi⟩ := covers x hx
    exact subset_affineSpan K _ (Set.mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨root, rootIn⟩ := nonempty
  have period : J ≤ A.direction :=
    common_le_direction_of_maximum cover A root rootIn J
      (fun i => Finset.inf_le (Finset.mem_univ i)) covers largest
  let D := A.direction ⊔ Finset.univ.sup directions
  let B := AffineSubspace.mk' root D
  have baseDirs : A.direction ≤ D := le_sup_left
  have base_in : A ≤ B := fun x hx =>
    AffineSubspace.mem_mk'.mpr (baseDirs (A.vsub_mem_direction hx rootIn))
  have H_in : H ≤ B := affineSpan_le.mpr (by
    intro x hx
    obtain ⟨i, xi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨a, ha, ai, _⟩ := privatePoints i
    have bound : directions i ≤ Finset.univ.sup directions :=
      Finset.le_sup (f := directions) (Finset.mem_univ i)
    have inD : Finset.univ.sup directions ≤ D := le_sup_right
    have diff : x -ᵥ a ∈ B.direction := by
      change x -ᵥ a ∈ (AffineSubspace.mk' root D).direction
      rw [AffineSubspace.direction_mk']
      exact inD (bound ((cover i).vsub_mem_direction xi ai))
    change x ∈ B
    simpa only [vsub_vadd] using B.vadd_mem_of_mem_direction diff (base_in ha))
  have near : ∀ i, Module.finrank K A.direction ≤
      Module.finrank K (A.direction ⊓ directions i : Submodule K V) + (Fintype.card ι - 1) := by
    intro i
    obtain ⟨a, ha, ai, other⟩ := privatePoints i
    exact finrank_le_overlap_add_of_private cover A i a ha ai other (fun j => by
      obtain ⟨b, _, hb, _⟩ := privatePoints j
      exact ⟨b, hb⟩) covers
  have dimensionBound := joint_rank_le_common_add A.direction directions (Fintype.card ι - 1)
    near (fun i => largest (cover i) (fun x hx => ⟨i, hx⟩)) period
  have includedRank := Submodule.finrank_mono (AffineSubspace.direction_le H_in)
  change Module.finrank K H.direction ≤
    Module.finrank K (AffineSubspace.mk' root D).direction at includedRank
  rw [AffineSubspace.direction_mk'] at includedRank
  have quotientRank := finrank_map_mkQ_add H J
    (period.trans (AffineSubspace.direction_le sub))
  change A ≤ H ∧ J ≤ A.direction ∧ _
  refine ⟨sub, period, ?_⟩
  change Module.finrank K (H.map J.mkQ.toAffineMap).direction ≤ _
  have totalBound : Module.finrank K H.direction ≤
      Module.finrank K J + 2 * (Fintype.card ι * (Fintype.card ι - 1)) :=
    includedRank.trans dimensionBound
  omega

end Quotient

section Count

variable {K V P : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
  [AddTorsor V P] [FiniteDimensional K V] [Finite P]

/-- The number of nonempty flats in a nonempty affine space of dimension at
most `r` is at most `|K|^(r*(r+1))`. A padded affine basis provides a code. -/
theorem natCard_nonempty_flats_le (H : AffineSubspace K P) (nonempty : (H : Set P).Nonempty)
    (r : ℕ) (rankBound : Module.finrank K H.direction ≤ r) :
    Nat.card {A : AffineSubspace K P // (A : Set P).Nonempty ∧ A ≤ H} ≤
      Nat.card K ^ (r * (r + 1)) := by
  classical
  let generate : (Fin (r + 1) → H) → {A : AffineSubspace K P // (A : Set P).Nonempty ∧ A ≤ H} :=
    fun points => ⟨affineSpan K (Set.range (fun i => (points i : P))),
      ⟨⟨points 0, subset_affineSpan K _ ⟨0, rfl⟩⟩, affineSpan_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact (points i).property)⟩⟩
  have surjective : Function.Surjective generate := by
    intro elem
    let A := elem.val
    have hA : (A : Set P).Nonempty := elem.property.1
    have incl : A ≤ H := elem.property.2
    let : Nonempty A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
    let d := Module.finrank K A.direction
    have small : d ≤ r := (Submodule.finrank_mono (AffineSubspace.direction_le incl)).trans rankBound
    obtain ⟨basis⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
      (k := K) (V := A.direction) (P := A) (ι := Fin (d + 1)) (by simp [d])
    let take : Fin (r + 1) → Fin (d + 1) :=
      fun i => if h : i.val < d + 1 then ⟨i.val, h⟩ else 0
    have onto : Function.Surjective take := by
      intro i
      refine ⟨Fin.castLE (Nat.succ_le_succ small) i, ?_⟩
      change (if h : i.val < d + 1 then ⟨i.val, h⟩ else 0) = i
      rw [dite_eq_left i.isLt]
    let points : Fin (r + 1) → H := fun i => ⟨basis (take i), incl (basis (take i)).property⟩
    refine ⟨points, Subtype.ext ?_⟩
    have span : affineSpan K (Set.range (fun i => (basis i : P))) = A := by
      have topSpan := congrArg (fun B : AffineSubspace K A => B.map A.subtype) basis.tot
      rw [AffineSubspace.map_span, ← Set.range_comp', AffineMap.map_top] at topSpan
      have rangeEq : A.subtype.range = A := by
        ext x
        change (∃ a : A, (a : P) = x) ↔ x ∈ A
        exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
      rw [rangeEq] at topSpan
      exact topSpan
    change affineSpan K (Set.range (fun i => (points i : P))) = A
    rw [← span]
    congr 1
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨take i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := onto i
      exact ⟨j, by simp [points, hj]⟩
  obtain ⟨root, rootIn⟩ := nonempty
  let : Nonempty H := ⟨⟨root, rootIn⟩⟩
  have pointsCard : Nat.card H = Nat.card K ^ Module.finrank K H.direction :=
    (Nat.card_congr (Equiv.vaddConst (⟨root, rootIn⟩ : H)).symm).trans
      (Module.natCard_eq_pow_finrank (K := K))
  refine (Nat.card_le_card_of_surjective generate surjective).trans ?_
  rw [Nat.card_fun, Nat.card_fin, pointsCard, ← pow_mul]
  exact Nat.pow_le_pow_right (Nat.card_pos) (Nat.mul_le_mul_right _ rankBound)

end Count

section Maximum

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A nonempty flat contained in a support, with largest dimension among all
flats contained in the support. -/
def HasMaximumDimensionIn (A : AffineSubspace K V) (support : Set V) : Prop :=
  (A : Set V).Nonempty ∧ (A : Set V) ⊆ support ∧
    ∀ B : AffineSubspace K V, (B : Set V) ⊆ support →
      Module.finrank K B.direction ≤ Module.finrank K A.direction

private def HasPrivatePoints {ι : Type*} (cover : ι → AffineSubspace K V)
    (A : AffineSubspace K V) : Prop :=
  ∀ i, ∃ a ∈ A, a ∈ cover i ∧ ∀ j, j ≠ i → a ∉ cover j

private theorem exists_private_subcover {ι : Type*} [Fintype ι]
    (cover : ι → AffineSubspace K V) (A : AffineSubspace K V)
    (maximum : HasMaximumDimensionIn A (⋃ i, (cover i : Set V))) :
    ∃ s : Finset ι, s.Nonempty ∧
      HasMaximumDimensionIn A (⋃ i : s, (cover i.val : Set V)) ∧
      HasPrivatePoints (fun i : s => cover i.val) A := by
  classical
  let covers (s : Finset ι) : Prop := ∀ x ∈ A, ∃ i : s, x ∈ cover i.val
  have full : covers Finset.univ := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (maximum.2.1 hx)
    exact ⟨⟨i, Finset.mem_univ i⟩, hi⟩
  obtain ⟨s, least⟩ := exists_minimalFor_of_wellFoundedLT covers Finset.card ⟨_, full⟩
  have nonempty : s.Nonempty := by
    obtain ⟨a, ha⟩ := maximum.1
    obtain ⟨i, _⟩ := least.prop a ha
    exact ⟨i.val, i.property⟩
  refine ⟨s, nonempty, ⟨maximum.1, ?_, ?_⟩, ?_⟩
  · intro a ha
    exact Set.mem_iUnion.mpr (least.prop a ha)
  · intro B hB
    apply maximum.2.2 B
    intro b hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hB hb)
    exact Set.mem_iUnion.mpr ⟨i.val, hi⟩
  · intro i
    have necessary : ¬ covers (s.erase i.val) :=
      least.not_prop_of_lt (Finset.card_erase_lt_of_mem i.property)
    unfold covers at necessary
    push Not at necessary
    obtain ⟨a, ha, away⟩ := necessary
    obtain ⟨j, hj⟩ := least.prop a ha
    have same : j.val = i.val := by
      by_contra h
      exact away ⟨j.val, Finset.mem_erase.mpr ⟨h, j.property⟩⟩ hj
    have hi : a ∈ cover i.val := by simpa only [same] using hj
    refine ⟨a, ha, hi, ?_⟩
    intro j hj
    exact away ⟨j.val, Finset.mem_erase.mpr ⟨fun h => hj (Subtype.ext h), j.property⟩⟩

variable [FiniteDimensional K V] [Finite K] [Finite V]

private theorem natCard_maximum_flats_for_private_cover {ι : Type*} [Fintype ι]
    (cover : ι → AffineSubspace K V) (r : ℕ)
    (enough : 2 * (Fintype.card ι * (Fintype.card ι - 1)) ≤ r) :
    Nat.card {A : AffineSubspace K V // HasMaximumDimensionIn A (⋃ i, (cover i : Set V)) ∧
      HasPrivatePoints cover A} ≤ Nat.card K ^ (r * (r + 1)) := by
  classical
  let Candidates := {A : AffineSubspace K V // HasMaximumDimensionIn A (⋃ i, (cover i : Set V)) ∧
    HasPrivatePoints cover A}
  change Nat.card Candidates ≤ _
  rcases isEmpty_or_nonempty Candidates with empty | some
  · let : IsEmpty Candidates := empty
    simp
  obtain ⟨root⟩ := some
  let H := affineSpan K (⋃ i, (cover i : Set V))
  let J := Finset.univ.inf (fun i => (cover i).direction)
  let quotientHull := H.map J.mkQ.toAffineMap
  let : Finite (V ⧸ J) := Finite.of_surjective J.mkQ J.mkQ_surjective
  let : Finite (AffineSubspace K (V ⧸ J)) :=
    Finite.of_injective _ AffineSubspace.coe_injective
  have bounds (A : Candidates) : A.val ≤ H ∧ J ≤ A.val.direction ∧
      Module.finrank K quotientHull.direction ≤ r := by
    have largest := A.property.1
    obtain ⟨included, period, rankBound⟩ := quotient_hull_small_of_private cover A.val largest.1
      (fun x hx => Set.mem_iUnion.mp (largest.2.1 hx)) A.property.2
      (fun B hB => largest.2.2 B (fun y hy => Set.mem_iUnion.mpr (hB y hy)))
    exact ⟨included, period, rankBound.trans enough⟩
  let encode (A : Candidates) :
      {B : AffineSubspace K (V ⧸ J) // (B : Set (V ⧸ J)).Nonempty ∧ B ≤ quotientHull} :=
    ⟨A.val.map J.mkQ.toAffineMap, by
      obtain ⟨a, ha⟩ := A.property.1.1
      exact ⟨J.mkQ a, ⟨a, ha, rfl⟩⟩,
      AffineSubspace.map_mono _ (bounds A).1⟩
  have injective : Function.Injective encode := by
    intro A B same
    have maps := congrArg Subtype.val same
    change A.val.map J.mkQ.toAffineMap = B.val.map J.mkQ.toAffineMap at maps
    apply Subtype.ext
    rw [← comap_map_mkQ_eq _ J (bounds A).2.1, ← comap_map_mkQ_eq _ J (bounds B).2.1, maps]
  have hullNonempty : (quotientHull : Set (V ⧸ J)).Nonempty :=
    (encode root).property.1.mono (encode root).property.2
  exact (Nat.card_le_card_of_injective encode injective).trans
    (natCard_nonempty_flats_le quotientHull hullNonempty r (bounds root).2.2)

/-- A union of `k` affine flats over a finite field has at most
`(2^k-1) * |K|^(r*(r+1))` maximum-dimensional nonempty affine flats,
where `r = 2*k*(k-1)`. The bound is independent of ambient dimension. -/
theorem natCard_maximum_flats_le {ι : Type*} [Fintype ι]
    (cover : ι → AffineSubspace K V) :
    let k := Fintype.card ι
    let r := 2 * (k * (k - 1))
    Nat.card {A : AffineSubspace K V // HasMaximumDimensionIn A (⋃ i, (cover i : Set V))} ≤
      (2 ^ k - 1) * Nat.card K ^ (r * (r + 1)) := by
  classical
  let k := Fintype.card ι
  let r := 2 * (k * (k - 1))
  let capacity := Nat.card K ^ (r * (r + 1))
  let Candidates := {A : AffineSubspace K V // HasMaximumDimensionIn A (⋃ i, (cover i : Set V))}
  let Index := {s : Finset ι // s.Nonempty}
  let Fiber (s : Index) := {A : AffineSubspace K V //
    HasMaximumDimensionIn A (⋃ i : s.val, (cover i.val : Set V)) ∧
      HasPrivatePoints (fun i : s.val => cover i.val) A}
  let : Finite (AffineSubspace K V) := Finite.of_injective _ AffineSubspace.coe_injective
  have existsIndex (A : Candidates) : ∃ s : Index,
      HasMaximumDimensionIn A.val (⋃ i : s.val, (cover i.val : Set V)) ∧
        HasPrivatePoints (fun i : s.val => cover i.val) A.val := by
    obtain ⟨s, nonempty, bounds⟩ := exists_private_subcover cover A.val A.property
    exact ⟨⟨s, nonempty⟩, bounds⟩
  choose index privateCover using existsIndex
  have cap (s : Index) : Nat.card (Fiber s) ≤ capacity := by
    have sizes : Fintype.card (↑s.val : Type _) ≤ k := by
      rw [Fintype.card_coe]
      exact Finset.card_le_univ s.val
    exact natCard_maximum_flats_for_private_cover (fun i : s.val => cover i.val) r
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul sizes (Nat.sub_le_sub_right sizes 1)))
  let package (A : Candidates) : Σ s : Index, Fiber s :=
    ⟨index A, ⟨A.val, privateCover A⟩⟩
  have packageInj : Function.Injective package := fun A B h =>
    Subtype.ext (congrArg (fun p : Σ s : Index, Fiber s => p.2.val) h)
  let encode (p : Σ s : Index, Fiber s) : Index × Fin capacity :=
    (p.1, Fin.castLE (cap p.1) (Finite.equivFin (Fiber p.1) p.2))
  have encodeInj : Function.Injective encode := by
    rintro ⟨s, A⟩ ⟨t, B⟩ same
    have eq := congrArg Prod.fst same
    change s = t at eq
    subst t
    have codes : Finite.equivFin (Fiber s) A = Finite.equivFin (Fiber s) B :=
      Fin.ext (congrArg (fun p : Index × Fin capacity => p.2.val) same)
    cases (Finite.equivFin (Fiber s)).injective codes
    rfl
  have numberIndices : Nat.card Index = 2 ^ k - 1 := by
    let e : Index ≃ {s : Finset ι // ¬ s = ∅} :=
      Equiv.subtypeEquivRight (fun s => Finset.nonempty_iff_ne_empty)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq ∅, Fintype.card_finset]
  change Nat.card Candidates ≤ (2 ^ k - 1) * capacity
  have le := Nat.card_le_card_of_injective (encode ∘ package) (encodeInj.comp packageInj)
  rwa [Nat.card_prod, Nat.card_fin, numberIndices] at le

/-- The maximum-flat bound with the defining predicate written out. -/
theorem natCard_maximum_flats_in_union_le {ι : Type*} [Fintype ι]
    (cover : ι → AffineSubspace K V) :
    let k := Fintype.card ι
    let r := 2 * (k * (k - 1))
    let S : Set V := ⋃ i, (cover i : Set V)
    Nat.card {A : AffineSubspace K V // (A : Set V).Nonempty ∧ (A : Set V) ⊆ S ∧
      ∀ B : AffineSubspace K V, (B : Set V) ⊆ S →
        Module.finrank K B.direction ≤ Module.finrank K A.direction} ≤
      (2 ^ k - 1) * Nat.card K ^ (r * (r + 1)) :=
  natCard_maximum_flats_le cover

end Maximum

/-- An affine map which permutes a finite list of points in a flat fixes
their affine sum when the list length is one in the scalar field. -/
theorem exists_fixed_mem_of_permuted_points {K V P ι : Type*}
    [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P] [Fintype ι]
    (A : AffineSubspace K P) (a : P) (ha : a ∈ A) (g : P →ᵃ[K] P)
    (σ : Equiv.Perm ι) (points : ι → P) (inside : ∀ i, points i ∈ A)
    (permutes : ∀ i, g (points i) = points (σ i)) (size : (Fintype.card ι : K) = 1) :
    ∃ x ∈ A, g x = x := by
  classical
  let differences : ι → V := fun i => points i -ᵥ a
  let average : V := ∑ i, differences i
  have direction : average ∈ A.direction :=
    A.direction.sum_mem (fun i _ => A.vsub_mem_direction (inside i) ha)
  refine ⟨average +ᵥ a, A.vadd_mem_of_mem_direction direction ha, ?_⟩
  have linearImage (i : ι) : g.linear (differences i) = (differences (σ i)) + (a -ᵥ g a) := by
    change g.linear (points i -ᵥ a) = (points (σ i) -ᵥ a) + (a -ᵥ g a)
    rw [AffineMap.linear_apply_vsub, permutes]
    exact (vsub_add_vsub_cancel (points (σ i)) a (g a)).symm
  have constantSum : (Fintype.card ι) • (a -ᵥ g a) = a -ᵥ g a := by
    rw [← Nat.cast_smul_eq_nsmul K, size, one_smul]
  change g ((∑ i, differences i) +ᵥ a) = (∑ i, differences i) +ᵥ a
  rw [AffineMap.map_vadd, map_sum]
  simp only [linearImage, Finset.sum_add_distrib, Equiv.sum_comp, Finset.sum_const,
    Finset.card_univ, constantSum, add_vadd, vsub_vadd]

/-- A prime-order action on a finite collection with fewer than `p` objects
fixes every object in that collection. -/
theorem perm_eq_one_of_prime_pow {α : Type*} [Fintype α] {p : ℕ} (prime : p.Prime)
    (small : Fintype.card α < p) (σ : Equiv.Perm α) (period : σ ^ p = 1) : σ = 1 := by
  classical
  rcases (Nat.dvd_prime prime).mp (orderOf_dvd_of_pow_eq_one period) with one | full
  · exact orderOf_eq_one_iff.mp one
  · have d : orderOf σ ∣ Fintype.card (Equiv.Perm α) := orderOf_dvd_card
    rw [full, Fintype.card_perm] at d
    exact (not_le_of_gt small (prime.dvd_factorial.mp d)).elim

end PEqualNP.Research.AffineMaximalFlats

#print axioms PEqualNP.Research.AffineMaximalFlats.common_le_direction_of_maximum
#print axioms PEqualNP.Research.AffineMaximalFlats.joint_rank_le_common_add
#print axioms PEqualNP.Research.AffineMaximalFlats.finrank_le_overlap_add_of_private
#print axioms PEqualNP.Research.AffineMaximalFlats.quotient_hull_small_of_private
#print axioms PEqualNP.Research.AffineMaximalFlats.natCard_nonempty_flats_le
#print axioms PEqualNP.Research.AffineMaximalFlats.natCard_maximum_flats_le
#print axioms PEqualNP.Research.AffineMaximalFlats.exists_fixed_mem_of_permuted_points
#print axioms PEqualNP.Research.AffineMaximalFlats.perm_eq_one_of_prime_pow
#print axioms PEqualNP.Research.AffineMaximalFlats.natCard_maximum_flats_in_union_le
