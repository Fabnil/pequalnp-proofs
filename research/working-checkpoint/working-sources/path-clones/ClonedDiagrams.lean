import CloneIndex
import CloneForms
import PathCatalog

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
