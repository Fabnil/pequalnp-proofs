import BoardConnectivity
import SubboardCovers

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple incident perfectCNF boardEmbedding perfect_iff_unique)
open Polytope (point weightedScore)
open scoped BigOperators

private def componentRelation (B : Finset Triple) : Setoid ↥B where
  r x y := RowReach B x.val y.val
  iseqv := ⟨fun _ => .refl, rowReach_symm, fun first second => first.trans second⟩

/-- The components of the incidence graph, indexed by their classes of rows. -/
abbrev Component (B : Finset Triple) := Quotient (componentRelation B)

def componentOf (B : Finset Triple) (x : ↥B) : Component B := Quotient.mk _ x

theorem componentOf_surjective (B : Finset Triple) : Function.Surjective (componentOf B) :=
  Quotient.mk_surjective

noncomputable instance componentFintype (B : Finset Triple) : Fintype (Component B) := by
  letI : Finite (Component B) := Finite.of_surjective (componentOf B) (componentOf_surjective B)
  exact Fintype.ofFinite (Component B)

theorem component_count_le (B : Finset Triple) : Fintype.card (Component B) ≤ B.card := by
  simpa only [Fintype.card_coe] using Fintype.card_le_of_surjective (componentOf B)
    (componentOf_surjective B)

theorem componentOf_eq_iff (B : Finset Triple) (x y : ↥B) :
    componentOf B x = componentOf B y ↔ RowReach B x.val y.val :=
  ⟨Quotient.exact (s := componentRelation B), Quotient.sound (s := componentRelation B)⟩

noncomputable def componentBoard (B : Finset Triple) (k : Component B) : Finset Triple := by
  classical
  exact B.filter (fun t => ∃ ht : t ∈ B, componentOf B ⟨t,ht⟩ = k)

theorem component_subset (B : Finset Triple) (k : Component B) : componentBoard B k ⊆ B := by
  classical
  exact Finset.filter_subset _ _

theorem mem_componentBoard_iff {B : Finset Triple} (k : Component B) (t : ↥B) :
    t.val ∈ componentBoard B k ↔ componentOf B t = k := by
  classical
  simp only [componentBoard, Finset.mem_filter]
  exact ⟨fun ⟨_, _, eq⟩ => eq, fun eq => ⟨t.property,t.property,eq⟩⟩

theorem component_nonempty (B : Finset Triple) (k : Component B) : (componentBoard B k).Nonempty := by
  obtain ⟨t,rfl⟩ := componentOf_surjective B k
  exact ⟨t.val, (mem_componentBoard_iff _ t).mpr rfl⟩

theorem component_card_le (B : Finset Triple) (k : Component B) : (componentBoard B k).card ≤ B.card :=
  Finset.card_le_card (component_subset B k)

noncomputable def componentIncl (B : Finset Triple) (k : Component B) : ↥(componentBoard B k) ↪ ↥B :=
  boardEmbedding (component_subset B k)

@[simp] theorem componentIncl_val (B : Finset Triple) (k : Component B) (t : ↥(componentBoard B k)) :
    (componentIncl B k t).val = t.val := rfl

@[simp] theorem componentOf_incl (B : Finset Triple) (k : Component B) (t : ↥(componentBoard B k)) :
    componentOf B (componentIncl B k t) = k :=
  (mem_componentBoard_iff k (componentIncl B k t)).mp t.property

theorem component_mem_of_shared {B : Finset Triple} {k : Component B} {x y : Triple}
    (hx : x ∈ componentBoard B k) (hy : y ∈ B) {i : Fin 3} (same : x i = y i) :
    y ∈ componentBoard B k := by
  let a : ↥B := ⟨x,component_subset B k hx⟩
  let b : ↥B := ⟨y,hy⟩
  have eq : componentOf B a = componentOf B b :=
    (componentOf_eq_iff B a b).mpr (rowReach_of_shared a.property b.property same)
  exact (mem_componentBoard_iff k b).mpr (eq.symm.trans ((mem_componentBoard_iff k a).mp hx))

theorem component_reach {B : Finset Triple} {k : Component B} {x y : Triple}
    (hx : x ∈ componentBoard B k) (path : RowReach B x y) : RowReach (componentBoard B k) x y := by
  have local_path : y ∈ componentBoard B k ∧ RowReach (componentBoard B k) x y := by
    induction path with
    | refl => exact ⟨hx,.refl⟩
    | tail _ step ih =>
      obtain ⟨prev,reach⟩ := ih
      obtain ⟨_,onBoard,i,eq⟩ := step
      have next := component_mem_of_shared prev onBoard eq
      exact ⟨next,reach.tail ⟨prev,next,i,eq⟩⟩
  exact local_path.2

theorem component_connected (B : Finset Triple) (k : Component B) : BoardConnected (componentBoard B k) := by
  refine ⟨component_nonempty B k, ?_⟩
  intro x hx y hy
  let a := componentIncl B k ⟨x,hx⟩
  let b := componentIncl B k ⟨y,hy⟩
  have eq : componentOf B a = componentOf B b :=
    (componentOf_incl B k _).trans (componentOf_incl B k _).symm
  exact component_reach hx ((componentOf_eq_iff B a b).mp eq)

theorem component_noShort (B : Finset Triple) (k : Component B) {h : ℕ} (long : NoShort h B) :
    NoShort h (componentBoard B k) := by
  intro l cap cycle
  obtain ⟨e,a,rows,labels,steps⟩ := cycle
  exact long l cap ⟨e,a,rows,labels,fun j => ⟨component_subset B k (steps j).1,(steps j).2⟩⟩

theorem component_degree (B : Finset Triple) (k : Component B) {d : ℕ}
    (degree : ∀ i j, (degreeFiber B i j).card ≤ d) :
    ∀ i j, (degreeFiber (componentBoard B k) i j).card ≤ d := by
  intro i j
  have subset : degreeFiber (componentBoard B k) i j ⊆ degreeFiber B i j := by
    intro t hit
    obtain ⟨mem,label⟩ := mem_degreeFiber.mp hit
    exact mem_degreeFiber.mpr ⟨component_subset B k mem,label⟩
  exact (Finset.card_le_card subset).trans (degree i j)

/-- Every row of the full board occurs in exactly one component board. -/
noncomputable def componentRows (B : Finset Triple) : (Σ k : Component B, ↥(componentBoard B k)) ≃ ↥B :=
  Equiv.ofBijective (fun u => componentIncl B u.1 u.2) (by
    constructor
    · rintro ⟨k,t⟩ ⟨l,u⟩ equal
      have eq : k = l := (componentOf_incl B k t).symm.trans
        ((congrArg (componentOf B) equal).trans (componentOf_incl B l u))
      subst l
      exact congrArg (Sigma.mk k) ((componentIncl B k).injective equal)
    · intro t
      exact ⟨⟨componentOf B t,⟨t.val,(mem_componentBoard_iff _ t).mpr rfl⟩⟩,Subtype.ext rfl⟩)

@[simp] theorem componentRows_apply (B : Finset Triple) (k : Component B) (t : ↥(componentBoard B k)) :
    componentRows B ⟨k,t⟩ = componentIncl B k t := rfl

theorem sum_component_card (B : Finset Triple) :
    (∑ k : Component B, (componentBoard B k).card) = B.card := by
  simpa only [Fintype.card_sigma,Fintype.card_coe] using Fintype.card_congr (componentRows B)

noncomputable def restrictComponent (B : Finset Triple) (k : Component B) {W : Type*} (f : ↥B → W) :
    ↥(componentBoard B k) → W :=
  fun t => f (componentIncl B k t)

noncomputable def combineComponents (B : Finset Triple) {W : Type*}
    (f : ∀ k : Component B, ↥(componentBoard B k) → W) : ↥B → W :=
  fun t => let u := (componentRows B).symm t; f u.1 u.2

@[simp] theorem restrictComponent_combine (B : Finset Triple) {W : Type*}
    (f : ∀ k : Component B, ↥(componentBoard B k) → W) (k : Component B) :
    restrictComponent B k (combineComponents B f) = f k := by
  funext t
  have reindex : (componentRows B).symm (componentIncl B k t) = ⟨k,t⟩ :=
    (componentRows B).symm_apply_apply ⟨k,t⟩
  exact congrArg (fun u : Σ j : Component B, ↥(componentBoard B j) => f u.1 u.2) reindex

@[simp] theorem combineComponents_restrict (B : Finset Triple) {W : Type*} (f : ↥B → W) :
    combineComponents B (fun k => restrictComponent B k f) = f := by
  funext t
  change f (componentRows B ((componentRows B).symm t)) = f t
  rw [Equiv.apply_symm_apply]

/-- A label shared by two rows always belongs to one component, so its
exact-one constraint stays intact on restriction. -/
theorem satisfies_components_iff (B : Finset Triple) (flags : ↥B → Bool) :
    Satisfies flags (perfectCNF B) ↔
      ∀ k : Component B, Satisfies (restrictComponent B k flags) (perfectCNF (componentBoard B k)) := by
  constructor
  · intro fit k
    apply (perfect_iff_unique _ _).mpr
    rintro i j ⟨x,hx,hit⟩
    obtain ⟨y,hy,unique⟩ := (perfect_iff_unique B flags).mp fit i j
      ⟨x,component_subset B k hx,hit⟩
    have member := component_mem_of_shared hx y.property (hit.trans hy.1.symm)
    refine ⟨⟨y.val,member⟩,hy,?_⟩
    intro z hz
    have same : componentIncl B k z = y := unique _ hz
    exact Subtype.ext (congrArg (fun t : ↥B => t.val) same)
  · intro fit
    apply (perfect_iff_unique B flags).mpr
    rintro i j ⟨x,hx,hit⟩
    let k := componentOf B ⟨x,hx⟩
    have hx' : x ∈ componentBoard B k := (mem_componentBoard_iff k ⟨x,hx⟩).mpr rfl
    obtain ⟨y,hy,unique⟩ := (perfect_iff_unique _ _).mp (fit k) i j ⟨x,hx',hit⟩
    refine ⟨componentIncl B k y,hy,?_⟩
    intro z hz
    have member := component_mem_of_shared hx' z.property (hit.trans hz.1.symm)
    have same : (⟨z.val,member⟩ : ↥(componentBoard B k)) = y := unique _ hz
    exact Subtype.ext (congrArg (fun t : ↥(componentBoard B k) => t.val) same)

theorem satisfies_combine_iff (B : Finset Triple)
    (flags : ∀ k : Component B, ↥(componentBoard B k) → Bool) :
    Satisfies (combineComponents B flags) (perfectCNF B) ↔
      ∀ k : Component B, Satisfies (flags k) (perfectCNF (componentBoard B k)) := by
  rw [satisfies_components_iff]
  simp only [restrictComponent_combine]

theorem satisfiable_components_iff (B : Finset Triple) :
    Satisfiable (perfectCNF B) ↔ ∀ k : Component B, Satisfiable (perfectCNF (componentBoard B k)) := by
  constructor
  · rintro ⟨flags,fit⟩ k
    exact ⟨restrictComponent B k flags,(satisfies_components_iff B flags).mp fit k⟩
  · intro possible
    choose flags fit using possible
    exact ⟨combineComponents B flags,(satisfies_combine_iff B flags).mpr fit⟩

theorem weightedScore_components (B : Finset Triple) (w : ↥B → ℝ) (flags : ↥B → Bool) :
    weightedScore w (point flags) =
      ∑ k : Component B, weightedScore (restrictComponent B k w) (point (restrictComponent B k flags)) := by
  simp only [weightedScore]
  rw [← Equiv.sum_comp (componentRows B), Fintype.sum_sigma]
  rfl

end PEqualNP.ResolutionCover.ConnectedGap
