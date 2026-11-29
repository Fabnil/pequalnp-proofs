import PathProductAssignment
import MagnitudeBoundedAssignment
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Sigma

/-!
# Cloning minima by their distinct output-path products

Make one clone of each minimum for each distinct positive product along
a path to the output. In units p, a gate reading an earlier gate through
weight w now reads its clone in units pw with coefficient one. Gates
without positive output paths produce no clones.

For Boolean inputs, cap the scaled raw weights and shifts at T.
The cloned diagram preserves the capped output, and preserves the exact
output whenever it was below T. Binary assignments with approximation
error at most n/8 admit T = 2n. When the positive dependency weights
are powers of one positive base with absolute exponent at most b, there
are at most a(2ab+1) clones for a counted minima.
-/

namespace PEqualNP.ResolutionCover.PathScale

variable {V : Type} {s : ℕ} {gates : Finset (Fin s)}

private noncomputable def directProduct (c : ℝ) : Finset ℝ :=
  if 0 < c then {c} else ∅

private noncomputable def extendProducts (c : ℝ) (P : Finset ℝ) : Finset ℝ :=
  if 0 < c then P.image (fun q => c * q) else ∅

private theorem mem_directProduct (c p : ℝ) :
    p ∈ directProduct c ↔ 0 < c ∧ p = c := by
  by_cases hc : 0 < c <;> simp [directProduct, hc]

private theorem mem_extendProducts (c : ℝ) (P : Finset ℝ) (p : ℝ) :
    p ∈ extendProducts c P ↔ 0 < c ∧ ∃ q ∈ P, c * q = p := by
  by_cases hc : 0 < c <;> simp [extendProducts, hc]

/-- All products along positive dependency paths from `h` to the output.
The two operand coefficients are separate choices when a path enters a minimum. -/
noncomputable def Diagram.pathProducts (D : Diagram V gates) (h : ↥gates) : Finset ℝ :=
  directProduct (D.output.prior h) ∪
    (Finset.univ : Finset ↥gates).biUnion (fun g =>
      if _later : h.val.val < g.val.val then
        let P := D.pathProducts g
        extendProducts ((D.left g).prior h) P ∪ extendProducts ((D.right g).prior h) P
      else ∅)
termination_by s - h.val.val
decreasing_by
  have := g.val.isLt
  omega

theorem Diagram.mem_pathProducts (D : Diagram V gates) (h : ↥gates) (p : ℝ) :
    p ∈ D.pathProducts h ↔
      (0 < D.output.prior h ∧ p = D.output.prior h) ∨
      ∃ g : ↥gates, h.val.val < g.val.val ∧
        ((0 < (D.left g).prior h ∧ ∃ q ∈ D.pathProducts g, (D.left g).prior h * q = p) ∨
         (0 < (D.right g).prior h ∧ ∃ q ∈ D.pathProducts g, (D.right g).prior h * q = p)) := by
  rw [pathProducts, Finset.mem_union, mem_directProduct]
  apply or_congr Iff.rfl
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine exists_congr fun g => ?_
  by_cases later : h.val.val < g.val.val <;> simp [later, mem_extendProducts]

theorem Diagram.pathProducts_positive (D : Diagram V gates) (h : ↥gates) {p : ℝ}
    (hp : p ∈ D.pathProducts h) : 0 < p := by
  rcases (D.mem_pathProducts h p).mp hp with ⟨positive, rfl⟩ | ⟨g, later, link⟩
  · exact positive
  · rcases link with ⟨weight, q, member, rfl⟩ | ⟨weight, q, member, rfl⟩
    · exact mul_pos weight (D.pathProducts_positive g member)
    · exact mul_pos weight (D.pathProducts_positive g member)
termination_by s - h.val.val
decreasing_by all_goals
  have := g.val.isLt
  omega

end PEqualNP.ResolutionCover.PathScale

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators

variable {V G : Type}

/-- A copy of a gate at one of its path products. -/
abbrev CloneIndex (products : G → Finset ℝ) := Σ h : G, ↥(products h)

/-- The operand for a copy scaled by `p`. A positive prior coefficient selects
the single copy at the corresponding product, with coefficient one. -/
noncomputable def CutForm.clonedForm (F : CutForm V G) (products : G → Finset ℝ)
    (T p : ℝ) (cutoff : 0 ≤ T) (unit : 0 ≤ p) : CutForm V (CloneIndex products) where
  offset := cap T (p * F.offset)
  raw v := cap T (p * F.raw v)
  prior j := if 0 < F.prior j.1 ∧ j.2.val = p * F.prior j.1 then 1 else 0
  offset_nonneg := cap_nonneg cutoff (mul_nonneg unit F.offset_nonneg)
  raw_nonneg v := cap_nonneg cutoff (mul_nonneg unit (F.raw_nonneg v))
  prior_nonneg j := by split <;> norm_num

theorem CutForm.clonedForm_bounded (F : CutForm V G) (products : G → Finset ℝ)
    (T p : ℝ) (cutoff : 0 ≤ T) (unit : 0 ≤ p) :
    (F.clonedForm products T p cutoff unit).WeightsBounded (max T 1) := by
  refine ⟨(cap_le _ _).trans (le_max_left _ _),
    fun _ => (cap_le _ _).trans (le_max_left _ _), ?_⟩
  intro j
  change (if 0 < F.prior j.1 ∧ j.2.val = p * F.prior j.1 then 1 else 0 : ℝ) ≤ max T 1
  split
  · exact le_max_right _ _
  · exact zero_le_one.trans (le_max_right _ _)

theorem CutForm.cap_clone_eq [Fintype V] [Fintype G] (F : CutForm V G)
    (products : G → Finset ℝ) (T p : ℝ) (cutoff : 0 ≤ T) (unit : 0 ≤ p)
    (closure : ∀ h, 0 < F.prior h → p * F.prior h ∈ products h)
    (x : V → Bool) (y : G → ℝ) (z : CloneIndex products → ℝ)
    (hy : ∀ h, 0 ≤ y h) (hz : ∀ j, 0 ≤ z j)
    (agree : ∀ h, 0 < F.prior h → ∀ q : ↥(products h),
      cap T (q.val * y h) = cap T (z ⟨h, q⟩)) :
    cap T (p * F.eval x y) = cap T ((F.clonedForm products T p cutoff unit).eval x z) := by
  classical
  let K := F.clonedForm products T p cutoff unit
  have bit_nonneg (v : V) : 0 ≤ MonotoneReal.bitValue (x v) := by
    cases x v <;> simp [MonotoneReal.bitValue]
  have rawEq : cap T (∑ v, (p * F.raw v) * MonotoneReal.bitValue (x v)) =
      cap T (∑ v, K.raw v * MonotoneReal.bitValue (x v)) := by
    refine cap_sum Finset.univ cutoff
      (fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg v))
      (fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg v)) ?_
    intro v _
    exact cap_weightedBit T _ _
  have priorEq : cap T (∑ h, (p * F.prior h) * y h) = cap T (∑ j, K.prior j * z j) := by
    rw [Fintype.sum_sigma]
    refine cap_sum Finset.univ cutoff
      (fun h _ => mul_nonneg (mul_nonneg unit (F.prior_nonneg h)) (hy h))
      (fun h _ => Finset.sum_nonneg (fun q _ => mul_nonneg (K.prior_nonneg ⟨h, q⟩) (hz ⟨h, q⟩))) ?_
    intro h _
    by_cases positive : 0 < F.prior h
    · let q₀ : ↥(products h) := ⟨p * F.prior h, closure h positive⟩
      have evaluated : (∑ q : ↥(products h), K.prior ⟨h, q⟩ * z ⟨h, q⟩) = z ⟨h, q₀⟩ := by
        rw [Finset.sum_eq_single q₀]
        · simp [K, CutForm.clonedForm, positive, q₀]
        · intro q _ different
          have distinctValue : q.val ≠ p * F.prior h := fun eq => different (Subtype.ext eq)
          simp [K, CutForm.clonedForm, distinctValue]
        · simp
      rw [evaluated]
      exact agree h positive q₀
    · have zero : F.prior h = 0 := le_antisymm (le_of_not_gt positive) (F.prior_nonneg h)
      simp [K, CutForm.clonedForm, zero]
  have offsetEq : cap T (p * F.offset) = cap T K.offset := (cap_idem T _).symm
  unfold CutForm.eval
  simp only [mul_add, Finset.mul_sum, ← mul_assoc p]
  apply cap_add_congr cutoff
  · exact add_nonneg (mul_nonneg unit F.offset_nonneg)
      (Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg v))
  · exact Finset.sum_nonneg fun h _ => mul_nonneg (mul_nonneg unit (F.prior_nonneg h)) (hy h)
  · exact add_nonneg K.offset_nonneg
      (Finset.sum_nonneg fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg v))
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (K.prior_nonneg j) (hz j)
  · exact cap_add_congr cutoff (mul_nonneg unit F.offset_nonneg)
      (Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg v))
      K.offset_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg v))
      offsetEq rawEq
  · exact priorEq

end PEqualNP.ResolutionCover.PathScale

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators

variable {s : ℕ} {gates : Finset (Fin s)}

abbrev ProductCloneLabels (P : ↥gates → Finset ℝ) := Σ g : ↥gates, ↥(P g)

def cloneCount (P : ↥gates → Finset ℝ) : ℕ := ∑ g : ↥gates, (P g).card

def cloneGates (P : ↥gates → Finset ℝ) : Finset (Fin (cloneCount P)) := Finset.univ

theorem cloneGates_card (P : ↥gates → Finset ℝ) :
    (cloneGates P).card = ∑ g : ↥gates, (P g).card := by
  rw [cloneGates, Finset.card_univ, Fintype.card_fin, cloneCount]

private noncomputable def cloneRank (P : ↥gates → Finset ℝ) :
    Lex (ProductCloneLabels P) ≃o Fin (cloneCount P) :=
  (monoEquivOfFin (Lex (ProductCloneLabels P)) (by
    rw [← Fintype.card_congr (toLex : ProductCloneLabels P ≃ Lex (ProductCloneLabels P))]
    simp only [ProductCloneLabels, Fintype.card_sigma, Fintype.card_coe, cloneCount])).symm

/-- Number clone labels by original gate, then by path product within that gate. -/
noncomputable def cloneEquiv (P : ↥gates → Finset ℝ) :
    ProductCloneLabels P ≃ ↥(cloneGates P) where
  toFun a := ⟨cloneRank P (toLex a), Finset.mem_univ _⟩
  invFun i := ofLex ((cloneRank P).symm i.val)
  left_inv a := by simp only [OrderIso.symm_apply_apply, ofLex_toLex]
  right_inv i := Subtype.ext (by simp only [toLex_ofLex, OrderIso.apply_symm_apply])

theorem cloneEquiv_earlier (P : ↥gates → Finset ℝ) {a b : ProductCloneLabels P}
    (earlier : a.1.val.val < b.1.val.val) :
    (cloneEquiv P a).val.val < (cloneEquiv P b).val.val := by
  have ordered : toLex a < toLex b := Sigma.Lex.lt_def.mpr (Or.inl earlier)
  exact (cloneRank P).lt_iff_lt.mpr ordered

theorem cloneEquiv_earlier_iff (P : ↥gates → Finset ℝ) (a b : ProductCloneLabels P)
    (different : a.1 ≠ b.1) :
    (cloneEquiv P a).val.val < (cloneEquiv P b).val.val ↔ a.1.val.val < b.1.val.val := by
  refine ⟨?_, cloneEquiv_earlier P⟩
  intro earlier
  have ordered : toLex a < toLex b := (cloneRank P).lt_iff_lt.mp earlier
  rcases Sigma.Lex.lt_def.mp ordered with original | ⟨same, _⟩
  · exact original
  · exact (different same).elim

end PEqualNP.ResolutionCover.PathScale

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators

variable {V G H : Type} {s : ℕ} {gates : Finset (Fin s)}

def CutForm.relabel (F : CutForm V G) (e : G ≃ H) : CutForm V H where
  offset := F.offset
  raw := F.raw
  prior := F.prior ∘ e.symm
  offset_nonneg := F.offset_nonneg
  raw_nonneg := F.raw_nonneg
  prior_nonneg := fun h => F.prior_nonneg (e.symm h)

theorem CutForm.eval_relabel [Fintype V] [Fintype G] [Fintype H]
    (F : CutForm V G) (e : G ≃ H) (x : V → Bool) (z : H → ℝ) :
    (F.relabel e).eval x z = F.eval x (fun g => z (e g)) := by
  have total : (∑ h, (F.relabel e).prior h * z h) = ∑ g, F.prior g * z (e g) :=
    (Fintype.sum_equiv e _ _ (fun g => by simp [CutForm.relabel])).symm
  exact congrArg (fun sum => F.offset + (∑ v, F.raw v * MonotoneReal.bitValue (x v)) + sum) total

theorem CutForm.relabel_bounded {F : CutForm V G} {U : ℝ} (bound : F.WeightsBounded U) (e : G ≃ H) :
    (F.relabel e).WeightsBounded U :=
  ⟨bound.1, bound.2.1, fun h => bound.2.2 (e.symm h)⟩

def Diagram.PriorOrdered (D : Diagram V gates) : Prop :=
  ∀ g h, ¬ h.val.val < g.val.val → (D.left g).prior h = 0 ∧ (D.right g).prior h = 0

private noncomputable def cloneArm (D : Diagram V gates)
    (F : ↥gates → CutForm V ↥gates) (T : ℝ) (cutoff : 0 ≤ T)
    (q : ProductCloneLabels D.pathProducts) : CutForm V ↥(cloneGates D.pathProducts) :=
  ((F q.1).clonedForm D.pathProducts T q.2.val cutoff
    (D.pathProducts_positive q.1 q.2.property).le).relabel (cloneEquiv D.pathProducts)

/-- One new gate for each original gate and each distinct output-path product. -/
noncomputable def Diagram.cloneAndCap (D : Diagram V gates)
    (T : ℝ) (cutoff : 0 ≤ T) : Diagram V (cloneGates D.pathProducts) where
  left g := cloneArm D D.left T cutoff ((cloneEquiv D.pathProducts).symm g)
  right g := cloneArm D D.right T cutoff ((cloneEquiv D.pathProducts).symm g)
  output := (D.output.clonedForm D.pathProducts T 1 cutoff zero_le_one).relabel (cloneEquiv D.pathProducts)

theorem Diagram.cloneAndCap_bounded (D : Diagram V gates)
    (T : ℝ) (cutoff : 0 ≤ T) : (D.cloneAndCap T cutoff).WeightsBounded (max T 1) := by
  refine ⟨fun g => ?_, CutForm.relabel_bounded
    (D.output.clonedForm_bounded D.pathProducts T 1 cutoff zero_le_one) _⟩
  let q := (cloneEquiv D.pathProducts).symm g
  have positive := (D.pathProducts_positive q.1 q.2.property).le
  exact ⟨CutForm.relabel_bounded
      ((D.left q.1).clonedForm_bounded D.pathProducts T q.2.val cutoff positive) _,
    CutForm.relabel_bounded
      ((D.right q.1).clonedForm_bounded D.pathProducts T q.2.val cutoff positive) _⟩

private theorem scale_min {p : ℝ} (nonneg : 0 ≤ p) (x y : ℝ) : p*min x y = min (p*x) (p*y) := by
  rcases le_total x y with order | order
  · rw [min_eq_left order, min_eq_left (mul_le_mul_of_nonneg_left order nonneg)]
  · rw [min_eq_right order, min_eq_right (mul_le_mul_of_nonneg_left order nonneg)]

/-- Each clone preserves its scaled old value after capping. The final form
has unscaled units, so the capped output is exactly preserved. -/
theorem Diagram.cap_cloneAndCap_eq [Fintype V] (D : Diagram V gates) (ordered : D.PriorOrdered)
    (T : ℝ) (cutoff : 0 ≤ T) (x : V → Bool) :
    cap T (D.eval x) = cap T ((D.cloneAndCap T cutoff).eval x) := by
  let K := D.cloneAndCap T cutoff
  let e := cloneEquiv D.pathProducts
  have agrees : ∀ (g : ↥gates) (p : ↥(D.pathProducts g)),
      cap T (p.val*D.gateValue x g) = cap T (K.gateValue x (e ⟨g,p⟩)) := by
    suffices ∀ k : ℕ, ∀ (g : ↥gates), g.val.val = k → ∀ p : ↥(D.pathProducts g),
        cap T (p.val*D.gateValue x g) = cap T (K.gateValue x (e ⟨g,p⟩)) by
      exact fun g p => this g.val.val g rfl p
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro g index p
      have unit := (D.pathProducts_positive g p.property).le
      let z : ProductCloneLabels D.pathProducts → ℝ := fun j => K.earlierValues x (e ⟨g,p⟩) (e j)
      have earlier (h : ↥gates) (seen : h.val.val < g.val.val) (q : ↥(D.pathProducts h)) :
          cap T (q.val*D.earlierValues x g h) = cap T (z ⟨h,q⟩) := by
        have newSeen : (e ⟨h,q⟩).val.val < (e ⟨g,p⟩).val.val :=
          cloneEquiv_earlier D.pathProducts seen
        simpa only [z, Diagram.earlierValues, ite_eq_left seen, ite_eq_left newSeen] using
          ih h.val.val (index ▸ seen) h rfl q
      have leftEarlier (h : ↥gates) (pos : 0 < (D.left g).prior h) : h.val.val < g.val.val := by
        by_contra missing
        exact (ne_of_gt pos) (ordered g h missing).1
      have rightEarlier (h : ↥gates) (pos : 0 < (D.right g).prior h) : h.val.val < g.val.val := by
        by_contra missing
        exact (ne_of_gt pos) (ordered g h missing).2
      have leftClosed (h : ↥gates) (pos : 0 < (D.left g).prior h) :
          p.val*(D.left g).prior h ∈ D.pathProducts h :=
        (D.mem_pathProducts h _).mpr
          (Or.inr ⟨g, leftEarlier h pos, Or.inl ⟨pos, p.val, p.property, mul_comm _ _⟩⟩)
      have rightClosed (h : ↥gates) (pos : 0 < (D.right g).prior h) :
          p.val*(D.right g).prior h ∈ D.pathProducts h :=
        (D.mem_pathProducts h _).mpr
          (Or.inr ⟨g, rightEarlier h pos, Or.inr ⟨pos, p.val, p.property, mul_comm _ _⟩⟩)
      have left := (D.left g).cap_clone_eq D.pathProducts T p.val cutoff unit leftClosed
        x (D.earlierValues x g) z (D.earlierValues_nonneg x g)
        (fun j => K.earlierValues_nonneg x (e ⟨g,p⟩) (e j))
        (fun h pos q => earlier h (leftEarlier h pos) q)
      have right := (D.right g).cap_clone_eq D.pathProducts T p.val cutoff unit rightClosed
        x (D.earlierValues x g) z (D.earlierValues_nonneg x g)
        (fun j => K.earlierValues_nonneg x (e ⟨g,p⟩) (e j))
        (fun h pos q => earlier h (rightEarlier h pos) q)
      have leftForm : K.left (e ⟨g, p⟩) =
          ((D.left g).clonedForm D.pathProducts T p.val cutoff unit).relabel e := by
        exact congrArg (cloneArm D D.left T cutoff) (e.symm_apply_apply ⟨g,p⟩)
      have rightForm : K.right (e ⟨g, p⟩) =
          ((D.right g).clonedForm D.pathProducts T p.val cutoff unit).relabel e := by
        exact congrArg (cloneArm D D.right T cutoff) (e.symm_apply_apply ⟨g,p⟩)
      rw [Diagram.gateValue_eq D, Diagram.gateValue_eq K, scale_min unit, cap_min, cap_min]
      rw [leftForm, rightForm, CutForm.eval_relabel, CutForm.eval_relabel]
      exact congrArg₂ min left right
  have outClosed (h : ↥gates) (pos : 0 < D.output.prior h) :
      1*D.output.prior h ∈ D.pathProducts h :=
    (D.mem_pathProducts h _).mpr (Or.inl ⟨pos, one_mul _⟩)
  have result := D.output.cap_clone_eq D.pathProducts T 1 cutoff zero_le_one outClosed
    x (D.gateValue x) (fun j => K.gateValue x (e j)) (D.gateValue_nonneg x)
    (fun j => K.gateValue_nonneg x (e j))
    (fun h _ p => agrees h p)
  change cap T (D.output.eval x (D.gateValue x)) =
    cap T (((D.output.clonedForm D.pathProducts T 1 cutoff zero_le_one).relabel e).eval x (K.gateValue x))
  rw [CutForm.eval_relabel]
  simpa only [one_mul] using result

theorem Diagram.eval_cloneAndCap_eq_of_lt [Fintype V] (D : Diagram V gates)
    (ordered : D.PriorOrdered) (T : ℝ) (cutoff : 0 ≤ T)
    (x : V → Bool) (small : D.eval x < T) :
    (D.cloneAndCap T cutoff).eval x = D.eval x := by
  let K := D.cloneAndCap T cutoff
  have same := D.cap_cloneAndCap_eq ordered T cutoff x
  have smallK : K.eval x ≤ T := by
    by_contra! large
    change cap T (D.eval x) = cap T (K.eval x) at same
    rw [cap_of_le small.le, cap_of_ge large.le] at same
    exact (ne_of_lt small) same
  change cap T (D.eval x) = cap T (K.eval x) at same
  rw [cap_of_le small.le, cap_of_le smallK] at same
  exact same.symm

end PEqualNP.ResolutionCover.PathScale

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators

variable {V : Type} {s : ℕ} {gates : Finset (Fin s)}

/-- Positive dependency coefficients are powers of `M` with bounded integer exponents. -/
structure Diagram.PowerDependencies (D : Diagram V gates) (M : ℝ) (b : ℕ) : Prop where
  output : ∀ h, 0 < D.output.prior h → ∃ k : ℤ, k.natAbs ≤ b ∧ D.output.prior h = M ^ k
  left : ∀ g h, 0 < (D.left g).prior h → ∃ k : ℤ, k.natAbs ≤ b ∧ (D.left g).prior h = M ^ k
  right : ∀ g h, 0 < (D.right g).prior h → ∃ k : ℤ, k.natAbs ≤ b ∧ (D.right g).prior h = M ^ k

private def laterCount (gates : Finset (Fin s)) (h : Fin s) : ℕ :=
  (gates.filter (fun j => h.val < j.val)).card

private theorem laterCount_add_one_le (S : Finset (Fin s)) (h : Fin s)
    (included : gates.filter (fun j => h.val < j.val) ⊆ S) (member : h ∈ S) :
    laterCount gates h + 1 ≤ S.card := by
  let later := gates.filter (fun j => h.val < j.val)
  have absent : h ∉ later := by simp [later]
  have cap := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨member, included⟩)
  rw [Finset.card_insert_of_notMem absent] at cap
  exact cap

private theorem laterCount_step {h g : ↥gates} (later : h.val.val < g.val.val) :
    laterCount gates g.val + 1 ≤ laterCount gates h.val := by
  apply laterCount_add_one_le
  · intro j hj
    obtain ⟨member, ordered⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨member, later.trans ordered⟩
  · exact Finset.mem_filter.mpr ⟨g.property, later⟩

private theorem Diagram.pathProducts_pow_later (D : Diagram V gates) (M : ℝ) (b : ℕ)
    (positive : 0 < M) (weights : D.PowerDependencies M b)
    (h : ↥gates) {p : ℝ} (hp : p ∈ D.pathProducts h) :
    ∃ k : ℤ, k.natAbs ≤ (laterCount gates h.val + 1) * b ∧ p = M ^ k := by
  rcases (D.mem_pathProducts h p).mp hp with ⟨weight, same⟩ | ⟨g, later, path⟩
  · obtain ⟨k, kCap, kEq⟩ := weights.output h weight
    have cap : b ≤ (laterCount gates h.val + 1) * b := by
      simpa only [one_mul] using Nat.mul_le_mul_right b (show 1 ≤ laterCount gates h.val + 1 by omega)
    exact ⟨k, kCap.trans cap, same.trans kEq⟩
  · have combine {u q : ℝ} (edge : ∃ i : ℤ, i.natAbs ≤ b ∧ u = M ^ i)
        (tail : ∃ j : ℤ, j.natAbs ≤ (laterCount gates g.val + 1) * b ∧ q = M ^ j) :
        ∃ k : ℤ, k.natAbs ≤ (laterCount gates h.val + 1) * b ∧ u * q = M ^ k := by
      obtain ⟨i, iCap, iEq⟩ := edge
      obtain ⟨j, jCap, jEq⟩ := tail
      refine ⟨i + j, ?_, ?_⟩
      · calc
          (i + j).natAbs ≤ i.natAbs + j.natAbs := Int.natAbs_add_le i j
          _ ≤ b + (laterCount gates g.val + 1) * b := Nat.add_le_add iCap jCap
          _ = (laterCount gates g.val + 1 + 1) * b := by
            simpa only [Nat.add_mul, one_mul] using Nat.add_comm b ((laterCount gates g.val + 1) * b)
          _ ≤ (laterCount gates h.val + 1) * b :=
            Nat.mul_le_mul_right b (Nat.add_le_add_right (laterCount_step later) 1)
      · rw [iEq, jEq, zpow_add₀ positive.ne']
    rcases path with ⟨weight, q, member, rfl⟩ | ⟨weight, q, member, rfl⟩
    · exact combine (weights.left g h weight) (D.pathProducts_pow_later M b positive weights g member)
    · exact combine (weights.right g h weight) (D.pathProducts_pow_later M b positive weights g member)
termination_by s - h.val.val
decreasing_by all_goals
  have := g.val.isLt
  omega

theorem Diagram.pathProducts_pow_of_mem (D : Diagram V gates) (M : ℝ) (b : ℕ)
    (positive : 0 < M) (weights : D.PowerDependencies M b)
    (h : ↥gates) {p : ℝ} (hp : p ∈ D.pathProducts h) :
    ∃ k : ℤ, k.natAbs ≤ gates.card * b ∧ p = M ^ k := by
  obtain ⟨k, bound, same⟩ := D.pathProducts_pow_later M b positive weights h hp
  have count : laterCount gates h.val + 1 ≤ gates.card :=
    laterCount_add_one_le gates h.val (Finset.filter_subset _ _) h.property
  exact ⟨k, bound.trans (Nat.mul_le_mul_right b count), same⟩

theorem Diagram.pathProducts_card_le (D : Diagram V gates) (M : ℝ) (b : ℕ)
    (positive : 0 < M) (weights : D.PowerDependencies M b) (h : ↥gates) :
    (D.pathProducts h).card ≤ 2 * gates.card * b + 1 := by
  classical
  let N : ℕ := gates.card * b
  let exponents : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have subset : D.pathProducts h ⊆ exponents.image (fun k : ℤ => M ^ k) := by
    intro p hp
    obtain ⟨k, bound, same⟩ := D.pathProducts_pow_of_mem M b positive weights h hp
    have boundZ : (k.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast bound
    rw [Int.natCast_natAbs] at boundZ
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr (abs_le.mp boundZ), same.symm⟩
  calc
    _ ≤ (exponents.image (fun k : ℤ => M ^ k)).card := Finset.card_le_card subset
    _ ≤ exponents.card := Finset.card_image_le
    _ = 2 * N + 1 := by
      dsimp only [exponents]
      rw [Int.card_Icc]
      omega
    _ = _ := by simp [N, Nat.mul_assoc]

theorem Diagram.sum_pathProducts_card_le (D : Diagram V gates) (M : ℝ) (b : ℕ)
    (positive : 0 < M) (weights : D.PowerDependencies M b) :
    (∑ h : ↥gates, (D.pathProducts h).card) ≤ gates.card * (2 * gates.card * b + 1) := by
  calc
    _ ≤ ∑ _ : ↥gates, (2 * gates.card * b + 1) :=
      Finset.sum_le_sum fun h _ => D.pathProducts_card_le M b positive weights h
    _ = _ := by simp

end PEqualNP.ResolutionCover.PathScale

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval baseline)
open Assignment (Input Approximates score)

variable {s : ℕ}

theorem binary_assignment_deficit_le (n : ℕ) (C : Circuit (Input n 1) s)
    (maxOnly : MaxOnly C) (ε : ℝ)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε) (x : Input n 1 → Bool) :
    (deficitDiagram C maxOnly).eval x ≤ (n : ℝ)+2*ε := by
  let w : Input n 1 → ℝ := MonotoneReal.binary (fun i => !(x i))
  have binary (i : Input n 1) : w i = 0 ∨ w i = 1 := by
    cases h : x i <;> simp [w, MonotoneReal.binary, MonotoneReal.bitValue, h]
  have nonnegative (i : Input n 1) : 0 ≤ w i := by
    rcases binary i with zero | one
    · simp [zero]
    · simp [one]
  let id : Fin 1 → Equiv.Perm (Fin n) := fun _ => Equiv.refl _
  have scoreNonneg : 0 ≤ score w id := by
    unfold score
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nonnegative _
  have lower : score w id ≤ eval C w C.output + ε := (approx w binary).1 id
  have baselineUpper : baseline C C.output ≤ (n : ℝ)+ε := by
    simpa only [Nat.cast_one, one_mul] using
      (LevelCircuits.assignment_baseline_bounds n 1 C ε approx).2
  have complementary : MonotoneReal.binary x = fun i => 1-w i := by
    funext i
    cases h : x i <;> norm_num [w, MonotoneReal.binary, MonotoneReal.bitValue, h]
  have exactValue : (deficitDiagram C maxOnly).eval x = baseline C C.output - eval C w C.output := by
    rw [eval_deficitDiagram C maxOnly x, complementary]
    exact AffineMonotone.eval_deficit C maxOnly w C.output
  rw [exactValue]
  linarith only [baselineUpper, lower, scoreNonneg]

/-- The actual distinct path products give an exact bounded-coefficient
diagram for binary assignment. Its counted-gate total is their sum. -/
theorem binary_assignment_path_clone_normalization (n : ℕ) (npos : 0 < n)
    (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ) (accuracy : ε ≤ (n : ℝ)/8)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε) :
    ∃ (k : ℕ) (clones : Finset (Fin k)) (K : Diagram (Input n 1) clones),
      clones.card = ∑ h : ↥C.deficit.nonlinearGates, ((deficitDiagram C maxOnly).pathProducts h).card ∧
      K.WeightsBounded (2*(n : ℝ)) ∧ ∀ x, K.eval x = (deficitDiagram C maxOnly).eval x := by
  let D := deficitDiagram C maxOnly
  have ordered : D.PriorOrdered := deficitDiagram_prior_zero_of_not_lt C maxOnly
  have cutoff : 0 ≤ 2*(n : ℝ) := by positivity
  have sizePositive : 0 < (n : ℝ) := by exact_mod_cast npos
  have sizeAtLeastOne : 1 ≤ (n : ℝ) := by exact_mod_cast npos
  have capAtLeastOne : 1 ≤ 2*(n : ℝ) := by linarith only [sizeAtLeastOne]
  refine ⟨cloneCount D.pathProducts, cloneGates D.pathProducts,
    D.cloneAndCap (2*(n : ℝ)) cutoff, ?_, ?_, ?_⟩
  · exact cloneGates_card D.pathProducts
  · simpa only [max_eq_left capAtLeastOne] using D.cloneAndCap_bounded (2*(n : ℝ)) cutoff
  · intro x
    apply D.eval_cloneAndCap_eq_of_lt ordered (2*(n : ℝ)) cutoff x
    have bound := binary_assignment_deficit_le n C maxOnly ε approx x
    change D.eval x ≤ _ at bound
    linarith only [bound, sizePositive, accuracy]

/-- A common power palette yields a bounded diagram of polynomial size
in the counted gates and exponent bound, uniformly over the base. -/
theorem binary_assignment_power_path_normalization (n : ℕ) (npos : 0 < n)
    (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ) (accuracy : ε ≤ (n : ℝ)/8)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (M : ℝ) (b : ℕ) (positive : 0 < M)
    (weights : (deficitDiagram C maxOnly).PowerDependencies M b) :
    let a := C.deficit.nonlinearGates.card
    ∃ (k : ℕ) (clones : Finset (Fin k)) (K : Diagram (Input n 1) clones),
      clones.card ≤ a*(2*a*b+1) ∧
      K.WeightsBounded (2*(n : ℝ)) ∧ ∀ x, K.eval x = (deficitDiagram C maxOnly).eval x := by
  dsimp only
  obtain ⟨k, clones, K, count, coeff, exactValue⟩ :=
    binary_assignment_path_clone_normalization n npos C maxOnly ε accuracy approx
  refine ⟨k, clones, K, ?_, coeff, exactValue⟩
  rw [count]
  exact (deficitDiagram C maxOnly).sum_pathProducts_card_le M b positive weights

end PEqualNP.ResolutionCover.PathScale
