import PerfectCoverMonotoneArithmetic

/-!
# Max-plus optimization on sparse perfect 3DM boards

Binary-cost optima determine the top-degree support of a circuit for any uniform
family of zero-one solutions. The matching polytope is the corresponding face of
the Newton polytope, so its extended formulation uses two inequalities per maximum.

On balanced perfect 3DM boards, an upper bound of one on each vertex-star mask
forces every generated exponent to be a partial matching. Attaining the side
size on each perfect matching mask forces every perfect matching into the support.
These two one-sided tests already suffice for the exponential lower bound.

The circuit uses nonnegative integer slopes and zero offsets. General finite
max-plus circuits with input variables and zero or bottom constants fit this
model by using unit coordinate, zero exponent, and empty-support leaves.
For the corresponding binary-domain support theorem see Jukna's Comment B3,
https://web.vu.lt/mif/s.jukna/tropical/commentB3.html.
-/
namespace PEqualNP.ResolutionCover.NewtonFlow

open scoped BigOperators Pointwise

variable {V : Type} {s : Nat} [Fintype V]

/-- Sum the exponents of the selected variables. -/
def score (p : V →₀ ℕ) (mask : V → Bool) : ℕ :=
  ∑ i : V, if mask i then p i else 0

/-- A maximum score includes a witness from the support. -/
def MaxFor (A : Set (V →₀ ℕ)) (mask : V → Bool) (m : ℕ) : Prop :=
  (∀ p ∈ A, score p mask ≤ m) ∧ ∃ p ∈ A, score p mask = m

theorem score_add (p q : V →₀ ℕ) (mask : V → Bool) :
    score (p+q) mask = score p mask + score q mask := by
  unfold score
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases mask i <;> simp [Finsupp.add_apply]

private theorem maxFor_unique {A : Set (V →₀ ℕ)} {mask : V → Bool} {m n : ℕ}
    (hm : MaxFor A mask m) (hn : MaxFor A mask n) : m = n := by
  obtain ⟨p,hp,eqp⟩ := hm.2
  obtain ⟨q,hq,eqq⟩ := hn.2
  exact le_antisymm (eqp ▸ hn.1 p hp) (eqq ▸ hm.1 q hq)

private theorem maxFor_union {A B : Set (V →₀ ℕ)} {mask : V → Bool} {m n : ℕ}
    (hm : MaxFor A mask m) (hn : MaxFor B mask n) : MaxFor (A ∪ B) mask (max m n) := by
  constructor
  · rintro p (hp | hp)
    · exact (hm.1 p hp).trans (le_max_left _ _)
    · exact (hn.1 p hp).trans (le_max_right _ _)
  · rcases le_total m n with ordered | ordered
    · obtain ⟨p,hp,eq⟩ := hn.2
      exact ⟨p,Or.inr hp,eq.trans (max_eq_right ordered).symm⟩
    · obtain ⟨p,hp,eq⟩ := hm.2
      exact ⟨p,Or.inl hp,eq.trans (max_eq_left ordered).symm⟩

private theorem maxFor_setAdd {A B : Set (V →₀ ℕ)} {mask : V → Bool} {m n : ℕ}
    (hm : MaxFor A mask m) (hn : MaxFor B mask n) : MaxFor (A+B) mask (m+n) := by
  constructor
  · rintro _ ⟨p,hp,q,hq,rfl⟩
    rw [score_add]
    exact Nat.add_le_add (hm.1 p hp) (hn.1 q hq)
  · obtain ⟨p,hp,eqp⟩ := hm.2
    obtain ⟨q,hq,eqq⟩ := hn.2
    exact ⟨p+q,Set.add_mem_add hp hq,by rw [score_add,eqp,eqq]⟩

/-- Bottom represents an empty support. All other values are natural scores. -/
def tropicalValue (C : Circuit V s) (mask : V → Bool) (g : Fin s) : WithBot ℕ :=
  match C.gates g with
  | .zero => ⊥
  | .monomial p => (score p mask : WithBot ℕ)
  | .add l r => max (tropicalValue C mask (child g l)) (tropicalValue C mask (child g r))
  | .mul l r => tropicalValue C mask (child g l) + tropicalValue C mask (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private def valueSpec (A : Set (V →₀ ℕ)) (mask : V → Bool) : WithBot ℕ → Prop
  | none => A = ∅
  | some m => MaxFor A mask m

private theorem valueSpec_union {A B : Set (V →₀ ℕ)} {mask : V → Bool} {a b : WithBot ℕ}
    (left : valueSpec A mask a) (right : valueSpec B mask b) :
    valueSpec (A ∪ B) mask (max a b) := by
  cases a with
  | bot =>
    change A = ∅ at left
    subst A
    simpa only [Set.empty_union,max_bot_left] using right
  | coe m =>
    cases b with
    | bot =>
      change B = ∅ at right
      subst B
      rw [Set.union_empty,max_bot_right]
      exact left
    | coe n => exact maxFor_union left right

private theorem valueSpec_setAdd {A B : Set (V →₀ ℕ)} {mask : V → Bool} {a b : WithBot ℕ}
    (left : valueSpec A mask a) (right : valueSpec B mask b) :
    valueSpec (A+B) mask (a+b) := by
  cases a with
  | bot =>
    change A = ∅ at left
    subst A
    rw [WithBot.bot_add]
    change (∅+B : Set (V →₀ ℕ)) = ∅
    exact Set.empty_add
  | coe m =>
    cases b with
    | bot =>
      change B = ∅ at right
      subst B
      rw [WithBot.add_bot]
      change (A+∅ : Set (V →₀ ℕ)) = ∅
      exact Set.add_empty
    | coe n => exact maxFor_setAdd left right

private theorem tropicalValue_spec (C : Circuit V s) (mask : V → Bool) (g : Fin s) :
    valueSpec (C.monomials g) mask (tropicalValue C mask g) := by
  rw [Circuit.monomials,tropicalValue]
  cases C.gates g with
  | zero => rfl
  | monomial p =>
    change MaxFor {p} mask (score p mask)
    exact ⟨fun q hq => by rw [Set.mem_singleton_iff.mp hq],p,rfl,rfl⟩
  | add l r =>
    exact valueSpec_union (tropicalValue_spec C mask (child g l))
      (tropicalValue_spec C mask (child g r))
  | mul l r =>
    exact valueSpec_setAdd (tropicalValue_spec C mask (child g l))
      (tropicalValue_spec C mask (child g r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem tropicalValue_eq_iff_maxFor (C : Circuit V s) (mask : V → Bool) (g : Fin s) (m : ℕ) :
    tropicalValue C mask g = (m : WithBot ℕ) ↔ MaxFor (C.monomials g) mask m := by
  have sound := tropicalValue_spec C mask g
  cases value : tropicalValue C mask g with
  | bot =>
    have empty : C.monomials g = ∅ := by simpa only [value,valueSpec] using sound
    change (⊥ : WithBot ℕ) = (m : WithBot ℕ) ↔ _
    simp [empty,MaxFor]
  | coe m₀ =>
    have optimal : MaxFor (C.monomials g) mask m₀ := by simpa only [value,valueSpec] using sound
    change Option.some m₀ = Option.some m ↔ _
    exact ⟨fun same => Option.some.inj same ▸ optimal,
      fun another => congrArg Option.some (maxFor_unique optimal another)⟩

theorem tropicalValue_eq_bot_iff_empty (C : Circuit V s) (mask : V → Bool) (g : Fin s) :
    tropicalValue C mask g = ⊥ ↔ C.monomials g = ∅ := by
  have sound := tropicalValue_spec C mask g
  cases value : tropicalValue C mask g with
  | bot =>
    have empty : C.monomials g = ∅ := by simpa only [value,valueSpec] using sound
    change (⊥ : WithBot ℕ) = ⊥ ↔ _
    simp [empty]
  | coe m =>
    have optimal : MaxFor (C.monomials g) mask m := by simpa only [value,valueSpec] using sound
    obtain ⟨p,hp,_⟩ := optimal.2
    have nonempty : C.monomials g ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨p,hp⟩
    change (m : WithBot ℕ) = ⊥ ↔ _
    simp [nonempty]

end PEqualNP.ResolutionCover.NewtonFlow

namespace PEqualNP.ResolutionCover

/-- A supporting level of the convex hull is generated by the points at that level. -/
theorem convexHull_levelSet {V : Type} (S : Set (V → ℝ)) (f : (V → ℝ) →ₗ[ℝ] ℝ)
    (k : ℝ) (upper : ∀ x ∈ S, f x ≤ k) :
    convexHull ℝ S ∩ {x | f x = k} = convexHull ℝ (S ∩ {x | f x = k}) := by
  let F : Set (V → ℝ) := convexHull ℝ (S ∩ {x | f x = k})
  let T : Set (V → ℝ) := {x | f x ≤ k ∧ (f x = k → x ∈ F)}
  have sub : S ⊆ T := by
    intro x hx
    exact ⟨upper x hx,fun atLevel => subset_convexHull ℝ _ ⟨hx,atLevel⟩⟩
  have conv : Convex ℝ T := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb sum
    have value : f (a • x + b • y) = a * f x + b * f y := by simp [smul_eq_mul]
    have capSum : a * k + b * k = k := by rw [← add_mul,sum,one_mul]
    have leftCap := mul_le_mul_of_nonneg_left hx.1 ha.le
    have rightCap := mul_le_mul_of_nonneg_left hy.1 hb.le
    refine ⟨by rw [value,← capSum]; exact add_le_add leftCap rightCap,?_⟩
    intro atLevel
    have leftLevel : f x = k := by
      apply le_antisymm hx.1
      apply le_of_not_gt
      intro strict
      have below := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left strict ha) rightCap
      rw [← value,atLevel,capSum] at below
      exact (lt_irrefl k) below
    have rightLevel : f y = k := by
      apply le_antisymm hy.1
      apply le_of_not_gt
      intro strict
      have below := add_lt_add_of_le_of_lt leftCap (mul_lt_mul_of_pos_left strict hb)
      rw [← value,atLevel,capSum] at below
      exact (lt_irrefl k) below
    exact (convex_convexHull ℝ _) (hx.2 leftLevel) (hy.2 rightLevel) ha.le hb.le sum
  apply Set.Subset.antisymm
  · intro x hx
    exact (convexHull_min sub conv hx.1).2 hx.2
  · have levelConvex : Convex ℝ {x | f x = k} := by
      simpa only [Set.preimage_singleton] using (convex_singleton k).linear_preimage f
    intro x hx
    exact ⟨convexHull_mono Set.inter_subset_left hx,
      convexHull_min Set.inter_subset_right levelConvex hx⟩

namespace Polytope

/-- Add one affine equation to an extended formulation at the same inequality count. -/
noncomputable def LinearFormulation.cut {V : Type} {P : Set (V → ℝ)} {r : Nat}
    (E : LinearFormulation P r) (f : (V → ℝ) →ᵃ[ℝ] ℝ) (k : ℝ) :
    LinearFormulation (P ∩ {x | f x = k}) r := by
  let cutEquation := f.comp E.projection - AffineMap.const ℝ (Fin E.dimension → ℝ) k
  refine
    { dimension := E.dimension
      equations := E.equations + 1
      le := E.le
      eq := Fin.cases cutEquation E.eq
      projection := E.projection
      projects := ?_ }
  ext x
  constructor
  · rintro ⟨z,⟨hle,heq⟩,rfl⟩
    have old (j : Fin E.equations) : E.eq j z = 0 := by
      simpa only [Fin.cases_succ] using heq j.succ
    have new : cutEquation z = 0 := by
      simpa only [Fin.cases_zero] using heq 0
    refine ⟨?_,sub_eq_zero.mp new⟩
    have projected : E.projection z ∈ E.projection ''
        {y | (∀ i, E.le i y ≤ 0) ∧ ∀ j, E.eq j y = 0} := ⟨z,⟨hle,old⟩,rfl⟩
    exact Eq.mp (congrArg (fun Q : Set (V → ℝ) => E.projection z ∈ Q) E.projects) projected
  · rintro ⟨hx,atLevel⟩
    have feasible : x ∈ E.projection '' {z | (∀ i, E.le i z ≤ 0) ∧ ∀ j, E.eq j z = 0} := by
      rwa [E.projects]
    obtain ⟨z,⟨hle,old⟩,rfl⟩ := feasible
    have new : cutEquation z = 0 := sub_eq_zero.mpr atLevel
    refine ⟨z,⟨hle,?_⟩,rfl⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cases_zero] using new
    · simpa only [Fin.cases_succ] using old i

end Polytope

end PEqualNP.ResolutionCover

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF matchingFiber incident)
open scoped BigOperators

/-- Every perfect matching selects one row per label in each part. We count the first part. -/
theorem card_selected_eq_of_perfect (B : Finset Triple) (b : ↥B → Bool)
    (sat : Satisfies b (perfectCNF B)) :
    (Finset.univ.filter (fun t : ↥B => b t = true)).card = (B.image (fun t => t 0)).card := by
  classical
  let selected : Finset ↥B := Finset.univ.filter (fun t => b t = true)
  let labels := B.image (fun t => t 0)
  have maps : (selected : Set ↥B).MapsTo (fun t => t.val 0) labels := by
    intro t _
    exact Finset.mem_image_of_mem (fun u : Triple => u 0) t.property
  have valid := (satisfies_cover_iff b (matchingFiber B) (incident B)).mp sat
  change selected.card = labels.card
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ = ∑ _ ∈ labels, 1 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨t,ht,hit⟩ := Finset.mem_image.mp hj
      have present : incident B (0,j) := ⟨t,ht,hit⟩
      have count := valid (0,j)
      rw [ite_eq_left present] at count
      simpa only [selected,matchingFiber,Finset.filter_filter,and_comm] using count
    _ = labels.card := by simp

/-- A matching polytope with a correlation-polytope projection has a matching. -/
theorem matching_sat_of_projection {n : Nat} (B : Finset Triple)
    (tap : CorrelationTrace.Pair n → ↥B)
    (projection : Polytope.readCoordinates tap '' Polytope.matchingPolytope B =
      Polytope.correlationPolytope n) : Satisfiable (perfectCNF B) := by
  have vertex := Polytope.correlationVertex_mem (fun _ : Fin n => false)
  rw [← projection] at vertex
  obtain ⟨x,hx,_⟩ := vertex
  have nonempty : (Polytope.matchingPolytope B).Nonempty := ⟨x,hx⟩
  unfold Polytope.matchingPolytope Polytope.satPolytope at nonempty
  have points := convexHull_nonempty_iff.mp nonempty
  unfold Polytope.satPoints at points
  rw [Set.image_nonempty] at points
  exact points

end PEqualNP.ResolutionCover

namespace PEqualNP.ResolutionCover.NewtonFlow

open scoped BigOperators

variable {V : Type} [Fintype V]

/-- The coordinates on which a binary weighting is one. -/
def selected (mask : V → Bool) : Finset V :=
  Finset.univ.filter (fun i => mask i = true)

@[simp] theorem mem_selected (mask : V → Bool) (i : V) :
    i ∈ selected mask ↔ mask i = true := by
  simp [selected]

theorem selected_injective : Function.Injective (selected : (V → Bool) → Finset V) := by
  intro b c h
  funext i
  have same : b i = true ↔ c i = true := by
    rw [← mem_selected b, ← mem_selected c, h]
  cases hb : b i <;> cases hc : c i <;> simp_all

/-- The total degree is the score at the all-one weighting. -/
noncomputable def totalDegree (p : V →₀ ℕ) : ℕ := ∑ i : V, p i

theorem bitExponent_of_le_one (p : V →₀ ℕ) (bound : ∀ i, p i ≤ 1) :
    ∃ b : V → Bool, bitExponent b = p := by
  refine ⟨fun i => decide (p i = 1), ?_⟩
  ext i
  have hi := bound i
  rcases (show p i = 0 ∨ p i = 1 by omega) with h | h <;> simp [h]

theorem score_single [DecidableEq V] (p : V →₀ ℕ) (i : V) :
    score p (fun j => decide (j = i)) = p i := by
  simp [score]

theorem score_bitExponent [DecidableEq V] (b mask : V → Bool) :
    score (bitExponent b) mask = (selected b ∩ selected mask).card := by
  have filterEq : selected b ∩ selected mask =
      Finset.univ.filter (fun i => b i = true ∧ mask i = true) := by
    ext i
    simp
  rw [filterEq, Finset.card_eq_sum_ones, Finset.sum_filter, score]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hb : b i <;> cases mask i <;> simp [hb]

theorem score_bitExponent_self (b : V → Bool) :
    score (bitExponent b) b = (selected b).card := by
  classical
  rw [score_bitExponent, Finset.inter_self]

theorem score_bitExponent_le_card (b mask : V → Bool) :
    score (bitExponent b) mask ≤ (selected b).card := by
  classical
  rw [score_bitExponent]
  exact Finset.card_le_card Finset.inter_subset_left

theorem totalDegree_bitExponent (b : V → Bool) :
    totalDegree (bitExponent b) = (selected b).card := by
  classical
  calc
    _ = score (bitExponent b) (fun _ => true) := by simp [totalDegree, score]
    _ = _ := by rw [score_bitExponent]; simp [selected]

theorem subset_of_score_eq (b mask : V → Bool)
    (full : score (bitExponent b) mask = (selected b).card) : selected b ⊆ selected mask := by
  classical
  rw [score_bitExponent] at full
  have same := Finset.eq_of_subset_of_card_le
    (Finset.inter_subset_left : selected b ∩ selected mask ⊆ selected b) full.ge
  rw [← same]
  exact Finset.inter_subset_right

theorem eq_of_card_le_score (b mask : V → Bool) (small : (selected b).card ≤ (selected mask).card)
    (attains : (selected mask).card ≤ score (bitExponent b) mask) : b = mask := by
  have full := le_antisymm (score_bitExponent_le_card b mask) (small.trans attains)
  apply selected_injective
  exact Finset.eq_of_subset_of_card_le (subset_of_score_eq b mask full) (full ▸ attains)

/-- Binary optima identify the top-degree support of a circuit for a uniform family.
Every generated exponent has degree at most the common cardinality, and the
generators of that degree are precisely the prescribed indicator exponents. -/
theorem topDegree_of_binary_optima {A : Set (V →₀ ℕ)} {Valid : (V → Bool) → Prop}
    {k : ℕ} (uniform : ∀ b, Valid b → (selected b).card = k)
    (exactOnBinary : ∀ mask, ∃ m, MaxFor A mask m ∧
      MaxFor {p | ∃ b, Valid b ∧ bitExponent b = p} mask m) :
    (∀ p ∈ A, totalDegree p ≤ k) ∧
      A ∩ {p | totalDegree p = k} = {p | ∃ b, Valid b ∧ bitExponent b = p} := by
  classical
  have binary (p : V →₀ ℕ) (hp : p ∈ A) : ∃ b, bitExponent b = p := by
    apply bitExponent_of_le_one
    intro i
    obtain ⟨m,actual,ideal⟩ := exactOnBinary (fun j => decide (j = i))
    obtain ⟨_,⟨b,_,rfl⟩,attained⟩ := ideal.2
    rw [score_single, bitExponent_apply] at attained
    have le := actual.1 p hp
    rw [score_single] at le
    exact le.trans (by rw [← attained]; split <;> omega)
  have completion (b : V → Bool) (hb : bitExponent b ∈ A) :
      ∃ c, Valid c ∧ selected b ⊆ selected c := by
    obtain ⟨m,actual,ideal⟩ := exactOnBinary b
    have lower := actual.1 (bitExponent b) hb
    rw [score_bitExponent_self] at lower
    obtain ⟨_,⟨c,hc,rfl⟩,attained⟩ := ideal.2
    have full : score (bitExponent c) b = (selected b).card := by
      apply le_antisymm _ (attained.symm ▸ lower)
      rw [score_bitExponent, Finset.inter_comm]
      exact Finset.card_le_card Finset.inter_subset_left
    have symmetric : score (bitExponent b) c = score (bitExponent c) b := by
      rw [score_bitExponent, score_bitExponent, Finset.inter_comm]
    exact ⟨c,hc,subset_of_score_eq b c (symmetric.trans full)⟩
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨b,rfl⟩ := binary p hp
    obtain ⟨c,hc,subset⟩ := completion b hp
    rw [totalDegree_bitExponent, ← uniform c hc]
    exact Finset.card_le_card subset
  · ext p
    constructor
    · rintro ⟨hp,degree⟩
      obtain ⟨b,rfl⟩ := binary p hp
      obtain ⟨c,hc,subset⟩ := completion b hp
      have equal : selected b = selected c := Finset.eq_of_subset_of_card_le subset (by
        change totalDegree (bitExponent b) = k at degree
        rw [← totalDegree_bitExponent b, uniform c hc, degree])
      exact ⟨c,hc,congrArg bitExponent (selected_injective equal).symm⟩
    · rintro ⟨b,hb,rfl⟩
      refine ⟨?_, (totalDegree_bitExponent b).trans (uniform b hb)⟩
      obtain ⟨m,actual,ideal⟩ := exactOnBinary b
      have lower := ideal.1 (bitExponent b) ⟨b,hb,rfl⟩
      rw [score_bitExponent_self, uniform b hb] at lower
      obtain ⟨p,hp,attained⟩ := actual.2
      obtain ⟨c,rfl⟩ := binary p hp
      obtain ⟨d,hd,subset⟩ := completion c hp
      have upper : (selected c).card ≤ k := (Finset.card_le_card subset).trans_eq (uniform d hd)
      have equal := eq_of_card_le_score c b (upper.trans_eq (uniform b hb).symm)
        ((uniform b hb).trans_le (lower.trans_eq attained.symm))
      simpa only [equal] using hp

end PEqualNP.ResolutionCover.NewtonFlow

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF matchingFiber incident)
open scoped BigOperators

private theorem card_selected_fibers (B : Finset Triple) (b : ↥B → Bool) (i : Fin 3) :
    (Finset.univ.filter (fun t : ↥B => b t = true)).card =
      ∑ j ∈ B.image (fun t => t i),
        (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card := by
  let selected : Finset ↥B := Finset.univ.filter (fun t => b t = true)
  let labels := B.image (fun t => t i)
  have maps : (selected : Set ↥B).MapsTo (fun t => t.val i) labels := by
    intro t _
    exact Finset.mem_image_of_mem (fun u : Triple => u i) t.property
  change selected.card = _
  rw [Finset.card_eq_sum_card_fiberwise maps]
  simp only [selected,labels,Finset.filter_filter]

/-- A selection with at most one row at each label uses no more rows than labels. -/
theorem card_selected_le_of_stars (B : Finset Triple) (b : ↥B → Bool) (i : Fin 3)
    (stars : ∀ j : ℕ, (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card ≤ 1) :
    (Finset.univ.filter (fun t : ↥B => b t = true)).card ≤ (B.image (fun t => t i)).card := by
  rw [card_selected_fibers B b i]
  calc
    _ ≤ ∑ _ ∈ B.image (fun t => t i), 1 := Finset.sum_le_sum fun j _ => stars j
    _ = _ := by simp

/-- A selection of the full part size is perfect if each label has at most one selected row. -/
theorem matching_of_star_bounds (B : Finset Triple) (b : ↥B → Bool) (k : ℕ)
    (parts : ∀ i : Fin 3, (B.image (fun t => t i)).card = k)
    (card : (Finset.univ.filter (fun t : ↥B => b t = true)).card = k)
    (stars : ∀ (i : Fin 3) (j : ℕ),
      (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card ≤ 1) :
    Satisfies b (perfectCNF B) := by
  classical
  have one (i : Fin 3) (j : ℕ) (present : j ∈ B.image (fun t => t i)) :
      (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card = 1 := by
    have total : (∑ j' ∈ B.image (fun t => t i),
        (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j')).card) =
          ∑ _ ∈ B.image (fun t => t i), 1 := by
      rw [← card_selected_fibers B b i,card]
      simpa using (parts i).symm
    exact (Finset.sum_eq_sum_iff_of_le (fun j' _ => stars i j')).mp total j present
  apply (satisfies_cover_iff b (matchingFiber B) (incident B)).mpr
  rintro ⟨i,j⟩
  have same : (matchingFiber B (i,j)).filter (fun t => b t = true) =
      Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j) := by
    simp only [matchingFiber,Finset.filter_filter,and_comm]
  rw [same]
  by_cases present : incident B (i,j)
  · rw [ite_eq_left present]
    exact one i j (Finset.mem_image.mpr present)
  · rw [ite_eq_right present]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro t _ hit
    exact present ⟨t.val,t.property,hit.2⟩

end PEqualNP.ResolutionCover

namespace PEqualNP.ResolutionCover.NewtonFlow

open PEqualNP.ProofComplexity
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation matchingPolytope)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open scoped BigOperators

variable {V : Type} [Fintype V] {s : ℕ}

/-- A circuit agrees with the optimum of the matching problem to within one unit
on every binary weighting. Its evaluation uses nonnegative integral exponents
and zero offsets. A bottom output is excluded by the finite-value witness. -/
def BinaryMatchingAccuracy (B : Finset Triple) (C : Circuit ↥B s) : Prop :=
  ∀ mask, ∃ m q : ℕ, tropicalValue C mask C.output = (m : WithBot ℕ) ∧
    MaxFor (↑(matchingPolynomial B).support : Set (↥B →₀ ℕ)) mask q ∧
    |(m : ℝ) - (q : ℝ)| < 1

private theorem nat_eq_of_abs_sub_lt_one {m q : ℕ} (close : |(m : ℝ) - (q : ℝ)| < 1) :
    m = q := by
  have inequalities := abs_lt.mp close
  rcases lt_trichotomy m q with less | equal | greater
  · have gap : (m : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt less
    linarith [inequalities.1]
  · exact equal
  · have gap : (q : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt greater
    linarith [inequalities.2]

private noncomputable def coordinateSum : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : V, LinearMap.proj i

@[simp] private theorem coordinateSum_exponent (p : V →₀ ℕ) :
    coordinateSum (Circuit.exponent p) = (totalDegree p : ℝ) := by
  simp [coordinateSum, LinearMap.sum_apply, Circuit.exponent, totalDegree]

/-- Restricting the Newton polytope to its top-degree face requires one equation
and preserves the two-inequalities-per-maximum budget. -/
theorem topDegree_formulation (C : Circuit V s) (S : Set (V →₀ ℕ)) (k : ℕ)
    (bound : ∀ p ∈ C.monomials C.output, totalDegree p ≤ k)
    (degreeFace : C.monomials C.output ∩ {p | totalDegree p = k} = S) :
    Nonempty (LinearFormulation (convexHull ℝ (Circuit.exponent '' S)) (2*(additions C).card)) := by
  let A := C.monomials C.output
  have upper : ∀ x ∈ Circuit.exponent '' A, coordinateSum x ≤ (k : ℝ) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [coordinateSum_exponent]
    exact_mod_cast bound p hp
  have images : (Circuit.exponent '' A) ∩ {x | coordinateSum x = (k : ℝ)} =
      Circuit.exponent '' S := by
    rw [← degreeFace]
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, level⟩
      change coordinateSum (Circuit.exponent p) = (k : ℝ) at level
      rw [coordinateSum_exponent] at level
      exact ⟨p, ⟨hp, by exact_mod_cast level⟩, rfl⟩
    · rintro ⟨p, ⟨hp, degree⟩, rfl⟩
      change totalDegree p = k at degree
      exact ⟨⟨p, hp, rfl⟩, by simp [degree]⟩
  obtain ⟨E⟩ := newton_formulation C C.output
  have cut := E.cut coordinateSum.toAffineMap (k : ℝ)
  change LinearFormulation (convexHull ℝ (Circuit.exponent '' A) ∩
    {x | coordinateSum x = (k : ℝ)}) (2*(additions C).card) at cut
  rw [convexHull_levelSet _ _ _ upper, images] at cut
  exact ⟨cut⟩

/-- Binary-cost optimization already yields a formulation for the polytope of
perfect matchings. The circuit can generate additional, dominated exponents. -/
theorem binary_matching_formulation (B : Finset Triple) (C : Circuit ↥B s)
    (accuracy : BinaryMatchingAccuracy B C) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*(additions C).card)) := by
  let k := (B.image (fun t => t 0)).card
  have targets : {p | ∃ b, Satisfies b (perfectCNF B) ∧ bitExponent b = p} =
      (↑(matchingPolynomial B).support : Set (↥B →₀ ℕ)) :=
    Set.ext fun x => (mem_matchingPolynomial_support B x).symm
  have optima : ∀ mask, ∃ m, MaxFor (C.monomials C.output) mask m ∧
      MaxFor {p | ∃ b, Satisfies b (perfectCNF B) ∧ bitExponent b = p} mask m := by
    intro mask
    obtain ⟨m, q, actual, ideal, close⟩ := accuracy mask
    have same := nat_eq_of_abs_sub_lt_one close
    subst q
    exact ⟨m, (tropicalValue_eq_iff_maxFor C mask C.output m).mp actual, targets.symm ▸ ideal⟩
  obtain ⟨bound, face⟩ := topDegree_of_binary_optima
    (k := k) (fun b hb => card_selected_eq_of_perfect B b hb) optima
  rw [targets] at face
  rw [← matchingPolynomial_newton B]
  exact topDegree_formulation C _ k bound face

/-- Sparse balanced perfect 3DM contains feasible boards on which binary-cost
max-plus optimization requires exponentially many maximum gates. -/
theorem binary_matching_tropical_max_bound (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), BinaryMatchingAccuracy B C →
        (3/2 : ℝ)^n ≤ 2*((additions C).card : ℝ)+1 := by
  obtain ⟨B, k, tap, lower, upper, girth, kpos, parts, degree, _, projection⟩ :=
    Polytope.correlation_polytope_projection n h nPos hTwo
  refine ⟨B, k, lower, upper, girth, kpos, parts, degree,
    matching_sat_of_projection B tap projection, ?_⟩
  intro s C accuracy
  obtain ⟨E⟩ := binary_matching_formulation B C accuracy
  have corr := E.project (Polytope.readCoordinates tap).toAffineMap projection
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using Polytope.correlation_inequality_bound_real corr

/-- Choosing n = 2^h gives logarithmic incidence girth in the board size. -/
theorem binary_matching_tropical_max_bound_growing_girth (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ),
      (2^h)^2 ≤ B.card ∧ B.card ≤ 3234*(2^h)^3 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), BinaryMatchingAccuracy B C →
        (3/2 : ℝ)^(2^h) ≤ 2*((additions C).card : ℝ)+1 := by
  let n : ℕ := 2^h
  have npos : 0 < n := by dsimp [n]; positivity
  obtain ⟨B, k, lower, upper, girth, kpos, parts, degree, sat, hard⟩ :=
    binary_matching_tropical_max_bound n h npos hTwo
  have bound : 294*n*(n+10*n*n) ≤ 3234*n^3 := by
    have le : n ≤ n*n := by nlinarith [Nat.succ_le_of_lt npos]
    calc
      _ ≤ 294*n*(n*n+10*n*n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
      _ = _ := by ring
  exact ⟨B, k, (show n^2 ≤ n+n*n by simp [pow_two]).trans lower,
    upper.trans bound, girth, kpos, parts, degree, sat, hard⟩

end PEqualNP.ResolutionCover.NewtonFlow

namespace PEqualNP.ResolutionCover.NewtonFlow

open PEqualNP.ProofComplexity
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation matchingPolytope)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open scoped BigOperators

variable {s : ℕ}

/-- Only triples incident with the designated bank and label get unit weight. -/
def starMask (B : Finset Triple) (i : Fin 3) (j : ℕ) : ↥B → Bool :=
  fun t => decide (t.val i = j)

/-- Two one-sided tests on binary weights. A star has reported value at most one,
and the indicator of a perfect matching has reported value at least its size. -/
def StarMatchingCertificate (B : Finset Triple) (C : Circuit ↥B s) : Prop :=
  (∀ i j, tropicalValue C (starMask B i j) C.output ≤ ((1 : ℕ) : WithBot ℕ)) ∧
  ∀ b, Satisfies b (perfectCNF B) →
    ((selected b).card : WithBot ℕ) ≤ tropicalValue C b C.output

private theorem score_le_tropicalValue {V : Type} [Fintype V] (C : Circuit V s)
    (g : Fin s) (mask : V → Bool) (p : V →₀ ℕ) (hp : p ∈ C.monomials g) :
    (score p mask : WithBot ℕ) ≤ tropicalValue C mask g := by
  have notBottom : tropicalValue C mask g ≠ ⊥ := by
    intro bottom
    have empty := (tropicalValue_eq_bot_iff_empty C mask g).mp bottom
    simp only [empty, Set.mem_empty_iff_false] at hp
  obtain ⟨m, value⟩ := WithBot.ne_bot_iff_exists.mp notBottom
  rw [← value]
  exact WithBot.coe_le_coe.mpr (((tropicalValue_eq_iff_maxFor C mask g m).mp value.symm).1 p hp)

private theorem score_star (B : Finset Triple) (b : ↥B → Bool) (i : Fin 3) (j : ℕ) :
    score (bitExponent b) (starMask B i j) =
      (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card := by
  classical
  rw [score_bitExponent]
  congr 1
  ext t
  simp [starMask]

/-- The two tests force all exponents to be partial matchings. On a balanced
board, those of maximum allowed degree are exactly the perfect matchings. -/
theorem topDegree_of_star_certificate (B : Finset Triple) (C : Circuit ↥B s) (k : ℕ)
    (parts : ∀ i : Fin 3, (B.image (fun t => t i)).card = k)
    (certificate : StarMatchingCertificate B C) :
    (∀ p ∈ C.monomials C.output, totalDegree p ≤ k) ∧
      C.monomials C.output ∩ {p | totalDegree p = k} =
        {p | ∃ b, Satisfies b (perfectCNF B) ∧ bitExponent b = p} := by
  have scoreBound (p : ↥B →₀ ℕ) (hp : p ∈ C.monomials C.output) (i : Fin 3) (j : ℕ) :
      score p (starMask B i j) ≤ 1 :=
    WithBot.coe_le_coe.mp ((score_le_tropicalValue C C.output _ p hp).trans (certificate.1 i j))
  have binary (p : ↥B →₀ ℕ) (hp : p ∈ C.monomials C.output) :
      ∃ b : ↥B → Bool, bitExponent b = p := by
    apply bitExponent_of_le_one
    intro t
    have entry : p t ≤ score p (starMask B 0 (t.val 0)) := by
      unfold score
      calc
        p t = (if starMask B 0 (t.val 0) t then p t else 0) := by simp [starMask]
        _ ≤ _ := Finset.single_le_sum
          (f := fun u : ↥B => if starMask B 0 (t.val 0) u then p u else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    exact entry.trans (scoreBound p hp 0 (t.val 0))
  have stars (b : ↥B → Bool) (hp : bitExponent b ∈ C.monomials C.output) (i : Fin 3) (j : ℕ) :
      (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card ≤ 1 := by
    rw [← score_star B b i j]
    exact scoreBound _ hp i j
  have small (b : ↥B → Bool) (hp : bitExponent b ∈ C.monomials C.output) :
      (selected b).card ≤ k :=
    (card_selected_le_of_stars B b 0 (stars b hp 0)).trans_eq (parts 0)
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := binary p hp
    rw [totalDegree_bitExponent]
    exact small b hp
  · ext p
    constructor
    · rintro ⟨hp, degree⟩
      obtain ⟨b, rfl⟩ := binary p hp
      change totalDegree (bitExponent b) = k at degree
      rw [totalDegree_bitExponent] at degree
      exact ⟨b, matching_of_star_bounds B b k parts degree (stars b hp), rfl⟩
    · rintro ⟨b, valid, rfl⟩
      have degree := (card_selected_eq_of_perfect B b valid).trans (parts 0)
      refine ⟨?_, (totalDegree_bitExponent b).trans degree⟩
      have lower := certificate.2 b valid
      have notBottom : tropicalValue C b C.output ≠ ⊥ := by
        intro bottom
        rw [bottom] at lower
        exact WithBot.not_coe_le_bot _ lower
      obtain ⟨m, value⟩ := WithBot.ne_bot_iff_exists.mp notBottom
      rw [← value] at lower
      have lowerNat : (selected b).card ≤ m := WithBot.coe_le_coe.mp lower
      obtain ⟨p, hp, attained⟩ := ((tropicalValue_eq_iff_maxFor C b C.output m).mp value.symm).2
      obtain ⟨c, rfl⟩ := binary p hp
      have same := eq_of_card_le_score c b ((small c hp).trans_eq degree.symm)
        (lowerNat.trans_eq attained.symm)
      simpa only [same] using hp

/-- A local upper test and matching-specific lower tests suffice for the same
extended formulation, even if other binary inputs are unrestricted. -/
theorem star_matching_formulation (B : Finset Triple) (C : Circuit ↥B s) (k : ℕ)
    (parts : ∀ i : Fin 3, (B.image (fun t => t i)).card = k)
    (certificate : StarMatchingCertificate B C) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*(additions C).card)) := by
  obtain ⟨bound, face⟩ := topDegree_of_star_certificate B C k parts certificate
  have targets : {p | ∃ b, Satisfies b (perfectCNF B) ∧ bitExponent b = p} =
      (↑(matchingPolynomial B).support : Set (↥B →₀ ℕ)) :=
    Set.ext fun p => (mem_matchingPolynomial_support B p).symm
  rw [targets] at face
  rw [← matchingPolynomial_newton B]
  exact topDegree_formulation C _ k bound face

/-- The same sparse, bounded-degree, high-girth boards already require many
maximum gates under the two one-sided tests. -/
theorem star_matching_tropical_max_bound (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), StarMatchingCertificate B C →
        (3/2 : ℝ)^n ≤ 2*((additions C).card : ℝ)+1 := by
  obtain ⟨B, k, tap, lower, upper, girth, kpos, parts, degree, _, projection⟩ :=
    Polytope.correlation_polytope_projection n h nPos hTwo
  refine ⟨B, k, lower, upper, girth, kpos, parts, degree,
    matching_sat_of_projection B tap projection, ?_⟩
  intro s C certificate
  obtain ⟨E⟩ := star_matching_formulation B C k parts certificate
  have corr := E.project (Polytope.readCoordinates tap).toAffineMap projection
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using Polytope.correlation_inequality_bound_real corr

end PEqualNP.ResolutionCover.NewtonFlow
