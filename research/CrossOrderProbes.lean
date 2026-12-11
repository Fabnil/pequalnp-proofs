import Mathlib

namespace PEqualNP.Research.CrossOrderProbes

open scoped BigOperators

variable {ι α K : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Field K]

def atom (a : ι → K) (x : ι → Bool) : K :=
  ∏ i, if x i then a i else 1

def probe (r : ι → K) (f : (ι → Bool) → K) : K :=
  ∑ x, f x * ∏ i, if x i then 1 else -r i

theorem probe_atom (a r : ι → K) :
    probe r (atom a) = ∏ i, (a i - r i) := by
  unfold probe atom
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦ (if b then a i else 1) *
    (if b then 1 else -r i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [sub_eq_add_neg]

theorem probe_sum (frequency : α → ι → K) (coefficient : α → K) (r : ι → K) :
    probe r (fun x ↦ ∑ a, coefficient a * atom (frequency a) x) =
      ∑ a, coefficient a * ∏ i, (frequency a i - r i) := by
  calc
    _ = ∑ x, ∑ a, coefficient a *
        (atom (frequency a) x * ∏ i, if x i then 1 else -r i) := by
      simp only [probe, Finset.sum_mul, mul_assoc]
    _ = ∑ a, coefficient a * probe r (atom (frequency a)) := by
      rw [Finset.sum_comm]
      simp only [probe, Finset.mul_sum]
    _ = _ := by simp only [probe_atom]

private def kernelSum (frequency coefficient : α → K) (z : ι → K) : K :=
  ∑ a, coefficient a * ∏ i, (frequency a - z i)

private theorem kernel_update (frequency coefficient : α → K)
    (z : ι → K) (i : ι) (u r s : K) :
    (r - s) * kernelSum frequency coefficient (Function.update z i u) =
      (u - s) * kernelSum frequency coefficient (Function.update z i r) +
      (r - u) * kernelSum frequency coefficient (Function.update z i s) := by
  have split (a : α) (w : K) :
      (∏ j, (frequency a - Function.update z i w j)) =
        (frequency a - w) * ∏ j ∈ Finset.univ.erase i, (frequency a - z j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [kernelSum, Finset.mul_sum, ← Finset.sum_add_distrib, split]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private theorem kernel_vanishing (frequency coefficient : α → K) {r s : K}
    (hrs : r ≠ s)
    (h : ∀ z : ι → K, (∀ i, z i = r ∨ z i = s) →
      kernelSum frequency coefficient z = 0) :
    ∀ z : ι → K, kernelSum frequency coefficient z = 0 := by
  classical
  have extend (free : Finset ι) :
      ∀ z : ι → K, (∀ i, i ∉ free → z i = r ∨ z i = s) →
        kernelSum frequency coefficient z = 0 := by
    induction free using Finset.induction_on with
    | empty =>
        intro z hz
        exact h z fun i ↦ hz i (Finset.notMem_empty i)
    | @insert i free hi ih =>
        intro z hz
        have fix (w : K) (hw : w = r ∨ w = s) :
            kernelSum frequency coefficient (Function.update z i w) = 0 := by
          apply ih
          intro j hj
          by_cases hji : j = i
          · subst j
            simpa using hw
          · rw [Function.update_of_ne hji]
            exact hz j (by simpa [Finset.mem_insert, hji] using hj)
        have step := kernel_update frequency coefficient z i (z i) r s
        rw [fix r (Or.inl rfl), fix s (Or.inr rfl), Function.update_eq_self,
          mul_zero, mul_zero, add_zero] at step
        exact (mul_eq_zero.mp step).resolve_left (sub_ne_zero.mpr hrs)
  exact fun z ↦ extend Finset.univ z (by simp)

/-- One probe coordinate for each competing frequency suffices to detect a nonzero sum. -/
theorem two_point_grid_detects [DecidableEq α] (frequency coefficient : α → K)
    (hf : Function.Injective frequency) (witness : α) (hw : coefficient witness ≠ 0)
    {r s : K} (hrs : r ≠ s) :
    ∃ z : {a : α // a ≠ witness} → K, (∀ i, z i = r ∨ z i = s) ∧
      (∑ a, coefficient a * ∏ i : {a : α // a ≠ witness}, (frequency a - z i)) ≠ 0 := by
  classical
  by_contra! h
  have hv := kernel_vanishing frequency coefficient hrs h (fun i ↦ frequency i.val)
  unfold kernelSum at hv
  rw [Finset.sum_eq_single witness] at hv
  · exact (mul_ne_zero hw
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr
        fun heq ↦ i.property (hf heq.symm))) hv
  · intro a _ ha
    have hprod :
        (∏ i : {a : α // a ≠ witness}, (frequency a - frequency i.val)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨a, ha⟩) (sub_self (frequency a))
    rw [hprod, mul_zero]
  · simp

/-- A radial sum with a nonzero frequency outside the atom alphabet forces a cover of the
    free probe grid. The coordinates indexed by the competing frequencies are used to
    separate the radial summands and do not contribute to the cover count. -/
theorem atom_cover_bound [DecidableEq α] {D σ : Type*} [Fintype D] [DecidableEq D] [Fintype σ]
    (root : D → K) (frequency coefficient : α → K) (witness : α)
    (hf : Function.Injective frequency) (hc : coefficient witness ≠ 0)
    (hw : ∀ d, frequency witness ≠ root d)
    (index : σ → ι ⊕ {a : α // a ≠ witness} → D) (weight : σ → K)
    (heq : ∀ x : (ι ⊕ {a : α // a ≠ witness}) → Bool,
      (∑ j, weight j * ∏ i, if x i then root (index j i) else 1) =
        ∑ a, coefficient a * ∏ i, if x i then frequency a else 1) :
    Fintype.card D ^ Fintype.card ι ≤
      Fintype.card σ * (Fintype.card D - 1) ^ Fintype.card ι := by
  classical
  change (∀ x, (∑ j, weight j * atom (fun i ↦ root (index j i)) x) =
      ∑ a, coefficient a * atom (fun _ ↦ frequency a) x) at heq
  have cover (outside : ι → D) : ∃ j : σ, ∀ i, outside i ≠ index j (Sum.inl i) := by
    let c' a := coefficient a * ∏ i, (frequency a - root (outside i))
    have hc' : c' witness ≠ 0 :=
      mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hw (outside i)))
    obtain ⟨inside, _, hnonzero⟩ :=
      two_point_grid_detects frequency c' hf witness hc' (zero_ne_one : (0 : K) ≠ 1)
    let r := Sum.elim (root ∘ outside) inside
    have hprobe := congrArg (probe r) (funext heq)
    simp only [probe_sum] at hprobe
    have hright :
        (∑ a, coefficient a * ∏ i, (frequency a - r i)) ≠ 0 := by
      simpa only [Fintype.prod_sum_type, r, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply, ← mul_assoc, c'] using hnonzero
    by_contra! h
    have hleft (j : σ) : (∏ i, (root (index j i) - r i)) = 0 := by
      obtain ⟨i, hi⟩ := h j
      apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i))
      simp [r, hi]
    exact hright (by simpa only [hleft, mul_zero, Finset.sum_const_zero] using hprobe.symm)
  choose select good using cover
  let e : (ι → D) → Σ j : σ, (∀ i : ι, {d : D // d ≠ index j (Sum.inl i)}) :=
    fun u ↦ ⟨select u, fun i ↦ ⟨u i, good u i⟩⟩
  have he : Function.Injective e := by
    intro u v h
    funext i
    exact congrArg (fun p ↦ (p.2 i).val) h
  have count (d : D) : Fintype.card {t : D // t ≠ d} = Fintype.card D - 1 := by
    rw [Fintype.card_subtype_compl (· = d)]
    simp
  simpa [Fintype.card_pi, count] using Fintype.card_le_of_injective e he

/-- The Boolean restrictions of two distinct one-coordinate characters detect every
    nonzero combination of their distinct tensor products. -/
theorem separate_boolean_frequencies (rootValue : K) (hRoot : rootValue ≠ 1)
    (coefficient : (ι → Bool) → K) (witness : ι → Bool) (hc : coefficient witness ≠ 0) :
    ∃ y : ι → Bool,
      (∑ u : ι → Bool, coefficient u * ∏ i, if y i && u i then rootValue else 1) ≠ 0 := by
  classical
  let a (u : ι → Bool) (i : ι) : K := if u i then rootValue else 1
  let r (i : ι) : K := if witness i then 1 else rootValue
  have hFrequency (u : ι → Bool) (hu : u ≠ witness) :
      (∏ i, (a u i - r i)) = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ witness i := by
      by_contra! h
      exact hu (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hw : witness i <;> cases ht : u i <;> simp_all [a, r]
  have hWitness : (∏ i, (a witness i - r i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply sub_ne_zero.mpr
    cases hw : witness i
    · simpa [a, r, hw] using Ne.symm hRoot
    · simpa [a, r, hw] using hRoot
  have hn :
      probe r (fun y ↦ ∑ u, coefficient u * atom (a u) y) ≠ 0 := by
    rw [probe_sum, Finset.sum_eq_single witness]
    · exact mul_ne_zero hc hWitness
    · intro u _ hu
      rw [hFrequency u hu, mul_zero]
    · simp
  by_contra! hz
  have hzero (y : ι → Bool) : (∑ u, coefficient u * atom (a u) y) = 0 := by
    simpa only [atom, a, Bool.and_eq_true, ite_and] using hz y
  exact hn (by simp [probe, hzero])

end PEqualNP.Research.CrossOrderProbes

#print axioms PEqualNP.Research.CrossOrderProbes.probe_atom
#print axioms PEqualNP.Research.CrossOrderProbes.probe_sum
#print axioms PEqualNP.Research.CrossOrderProbes.two_point_grid_detects
#print axioms PEqualNP.Research.CrossOrderProbes.atom_cover_bound
#print axioms PEqualNP.Research.CrossOrderProbes.separate_boolean_frequencies
