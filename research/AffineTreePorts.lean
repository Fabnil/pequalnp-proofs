import Mathlib

open scoped BigOperators

namespace PEqualNP.ResolutionCover.SliceComparator.AffineTreePorts

noncomputable section

private theorem scaledGap_le {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (k : ℕ) :
    (k : ℝ) * (1 - a) * a ^ k ≤ 1 - a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hPow : a ^ (k + 1) ≤ a ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg h₀ _) h₁
    calc
      ((k + 1 : ℕ) : ℝ) * (1 - a) * a ^ (k + 1) ≤
          ((k + 1 : ℕ) : ℝ) * (1 - a) * a ^ k :=
        mul_le_mul_of_nonneg_left hPow (mul_nonneg (by positivity) (by linarith))
      _ = (k : ℝ) * (1 - a) * a ^ k + (1 - a) * a ^ k := by push_cast; ring
      _ ≤ 1 - a ^ k + (1 - a) * a ^ k := add_le_add ih (le_refl _)
      _ = 1 - a ^ (k + 1) := by rw [pow_succ]; ring

private theorem sum_bound {ι : Type*} [Fintype ι] {u : ι → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hu : ∀ i, u i ≤ r) (A : Finset ι) :
    ∑ i ∈ A, u i ≤ (Fintype.card ι : ℝ) * r := by
  calc
    ∑ i ∈ A, u i ≤ ∑ _i ∈ A, r := Finset.sum_le_sum fun i _ => hu i
    _ = (A.card : ℝ) * r := by simp
    _ ≤ (Fintype.card ι : ℝ) * r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ A) hr

private theorem sum_bound_on {ι : Type*} [Fintype ι] {u : ι → ℝ} {r : ℝ}
    (A : Finset ι) (hr : 0 ≤ r) (hu : ∀ i ∈ A, u i ≤ r) :
    ∑ i ∈ A, u i ≤ (Fintype.card ι : ℝ) * r := by
  calc
    ∑ i ∈ A, u i ≤ ∑ _i ∈ A, r := Finset.sum_le_sum hu
    _ = (A.card : ℝ) * r := by simp
    _ ≤ (Fintype.card ι : ℝ) * r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ A) hr

/-- An odd support family avoiding every subset of total normalized weight
less than one has a distribution with bounded individual marginals.
The weights are given as (K)-th powers of the desired marginal bounds.
-/
theorem exists_odd_distribution {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (K : ℕ)
    (hK : 4 * Fintype.card ι ^ 3 ≤ K) (odd : Finset ι → Prop)
    (avoid : ∀ T : Finset ι, (∑ i ∈ T, (a i) ^ K) < 1 →
      ∃ U : Finset ι, odd U ∧ Disjoint T U) :
    ∃ (mass : Option ι → ℝ) (out : Option ι → Finset ι),
      (∀ t, 0 ≤ mass t) ∧
      (∑ t, mass t) = 1 ∧
      (∀ t, odd (out t)) ∧
      ∀ i, (∑ t, if i ∈ out t then mass t else 0) ≤ a i := by
  classical
  let n : ℝ := Fintype.card ι
  have hn : 1 ≤ n := by
    dsimp [n]
    have hnNat : 1 ≤ Fintype.card ι := Fintype.card_pos
    exact_mod_cast hnNat
  let c : ℝ := 2 * n
  have hc : 0 < c := by dsimp [c]; linarith
  have hk : 4 * n ^ 3 ≤ (K : ℝ) := by
    dsimp [n]
    exact_mod_cast hK
  have hk₀ : 0 < (K : ℝ) := by
    exact (mul_pos (by norm_num) (pow_pos (by linarith) _)).trans_le hk
  have hkNat : 0 < K := by exact_mod_cast hk₀
  let w (i : ι) : ℝ := (a i) ^ K
  have hw₀ (i : ι) : 0 ≤ w i := pow_nonneg (ha i) _
  let small : Finset ι := Finset.univ.filter fun i => c * w i ≤ 1
  let big (i : ι) : Prop := 1 < c * w i ∧ a i < 1
  let step (i : ι) : ℝ := if big i then 1 - a i else 0
  have step_nonneg (i : ι) : 0 ≤ step i := by
    dsimp [step]
    split
    · rename_i h
      exact sub_nonneg.mpr h.2.le
    · exact le_rfl
  have small_cheap : (∑ i ∈ small, w i) < 1 := by
    have bound := sum_bound_on small (show 0 ≤ 1 / c by positivity) (u := w)
      (fun i hi => by
        have h : c * w i ≤ 1 := (Finset.mem_filter.mp hi).2
        exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using h))
    have half : n * (1 / c) = 1 / 2 := by dsimp [c]; field_simp
    exact bound.trans_lt (by rw [half]; norm_num)
  have steps_gap (i : ι) (hi : big i) : (K : ℝ) * step i ≤ c * (1 - w i) := by
    have h := scaledGap_le (ha i) hi.2.le K
    have nonneg : 0 ≤ (K : ℝ) * (1 - a i) :=
      mul_nonneg hk₀.le (sub_nonneg.mpr hi.2.le)
    have h' := mul_le_mul_of_nonneg_left h hc.le
    rw [show step i = 1 - a i by simp [step, hi]]
    calc
      (K : ℝ) * (1 - a i) = ((K : ℝ) * (1 - a i)) * 1 := by ring
      _ ≤ ((K : ℝ) * (1 - a i)) * (c * w i) :=
        mul_le_mul_of_nonneg_left hi.1.le nonneg
      _ ≤ c * (1 - w i) := by
        simpa [w, mul_assoc, mul_left_comm, mul_comm] using h'
  have steps_total : (∑ i, step i) ≤ 1 := by
    have bound := sum_bound (show 0 ≤ c / (K : ℝ) by positivity)
      (u := step) (fun i => by
        by_cases hi : big i
        · apply (le_div_iff₀ hk₀).mpr
          calc
            step i * (K : ℝ) ≤ c * (1 - w i) := by
              simpa [mul_comm] using steps_gap i hi
            _ ≤ c := by
              simpa using mul_le_of_le_one_right hc.le
                (show 1 - w i ≤ 1 by linarith [hw₀ i])
        · rw [show step i = 0 by simp [step, hi]]
          positivity) Finset.univ
    refine bound.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hk₀, one_mul]
    have hn₃ := mul_le_mul_of_nonneg_right hn (sq_nonneg n)
    exact (show n * c ≤ 4 * n ^ 3 by dsimp [c]; nlinarith).trans hk
  let screened (j : ι) : Finset ι := Finset.univ.filter fun i => c * w i ≤ 1 - w j
  let trial : Option ι → Finset ι := fun
    | none => small
    | some j => if big j then insert j (screened j) else small
  have trial_cheap (u : Option ι) : (∑ i ∈ trial u, w i) < 1 := by
    cases u with
    | none => exact small_cheap
    | some j =>
      dsimp [trial]
      split
      · rename_i hj
        have wlt : w j < 1 := pow_lt_one₀ (ha j) hj.2 hkNat.ne'
        have absent : j ∉ screened j := by
          intro h
          have : c * w j ≤ 1 - w j := (Finset.mem_filter.mp h).2
          linarith [hj.1, hw₀ j]
        rw [Finset.sum_insert absent]
        have bound := sum_bound_on (screened j)
          (div_nonneg (sub_nonneg.mpr wlt.le) hc.le) (u := w)
          (fun i hi => by
            have h : c * w i ≤ 1 - w j := (Finset.mem_filter.mp hi).2
            exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using h))
        have half : n * ((1 - w j) / c) = (1 - w j) / 2 := by
          dsimp [c]
          field_simp
        linarith [bound, half]
      · exact small_cheap
  let mass : Option ι → ℝ := fun
    | none => 1 - ∑ j, step j
    | some j => step j
  have mass_nonneg (u : Option ι) : 0 ≤ mass u := by
    cases u with
    | none => exact sub_nonneg.mpr steps_total
    | some j => exact step_nonneg j
  have mass_total : (∑ u, mass u) = 1 := by
    rw [Fintype.sum_option]
    change 1 - (∑ j, step j) + (∑ j, step j) = 1
    ring
  choose out out_odd out_disjoint using fun u => avoid (trial u) (trial_cheap u)
  refine ⟨mass, out, mass_nonneg, mass_total, out_odd, ?_⟩
  intro i
  have marginal_le (u : Option ι) :
      (if i ∈ out u then mass u else 0) ≤ (if i ∈ trial u then 0 else mass u) := by
    by_cases hi : i ∈ trial u
    · have ho : i ∉ out u := fun h => Finset.disjoint_left.mp (out_disjoint u) hi h
      simp [hi, ho]
    · rw [ite_eq_right hi]
      split
      · rfl
      · exact mass_nonneg u
  refine (Finset.sum_le_sum fun u _ => marginal_le u).trans ?_
  by_cases hi : 1 ≤ a i
  · refine le_trans ?_ hi
    rw [← mass_total]
    exact Finset.sum_le_sum fun u _ => by split <;> simp [mass_nonneg]
  have hilt := lt_of_not_ge hi
  by_cases his : c * w i ≤ 1
  · have incl : i ∈ small := by simp [small, his]
    rw [Fintype.sum_option]
    simp only [trial, incl, ite_true, zero_add, mass]
    have nonneg_bound : 0 ≤ (c ^ 2 / (K : ℝ)) * w i :=
      mul_nonneg (div_nonneg (sq_nonneg c) hk₀.le) (hw₀ i)
    have summand (j : ι) :
        (if i ∈ (if big j then insert j (screened j) else small) then 0 else step j) ≤
          (c ^ 2 / (K : ℝ)) * w i := by
      by_cases hj : big j
      · by_cases hscreen : c * w i ≤ 1 - w j
        · have hm : i ∈ screened j := by simp [screened, hscreen]
          rw [ite_eq_left hj, ite_eq_left (Finset.mem_insert_of_mem hm)]
          exact nonneg_bound
        · have hscreen' := lt_of_not_ge hscreen
          have step_le : step j ≤ (c ^ 2 / (K : ℝ)) * w i := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hk₀]
            calc
              step j * (K : ℝ) ≤ c * (1 - w j) := by
                simpa [mul_comm] using steps_gap j hj
              _ ≤ c ^ 2 * w i := by
                simpa only [pow_two, mul_assoc] using
                  mul_le_mul_of_nonneg_left hscreen'.le hc.le
          rw [ite_eq_left hj]
          split
          · exact nonneg_bound
          · exact step_le
      · rw [ite_eq_right hj, ite_eq_left incl]
        exact nonneg_bound
    have total := sum_bound nonneg_bound summand Finset.univ
    refine total.trans ?_
    have ratio : n * (c ^ 2 / (K : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hk₀, one_mul]
      exact (show n * c ^ 2 ≤ 4 * n ^ 3 by dsimp [c]; ring_nf; rfl).trans hk
    have sum_le : n * ((c ^ 2 / (K : ℝ)) * w i) ≤ w i := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (hw₀ i) ratio
    exact sum_le.trans (by
      simpa [w] using pow_le_pow_of_le_one (ha i) hilt.le hkNat)
  · have hib : big i := ⟨lt_of_not_ge his, hilt⟩
    have present : i ∈ trial (some i) := by simp [trial, hib]
    have remove (u : Option ι) :
        (if i ∈ trial u then 0 else mass u) ≤ (if u = some i then 0 else mass u) := by
      by_cases hu : u = some i
      · subst u
        simp [present]
      · simp only [hu, ite_false]
        split <;> simp [mass_nonneg]
    refine (Finset.sum_le_sum fun u _ => remove u).trans ?_
    have splitAt :=
      Finset.sum_erase_add (Finset.univ : Finset (Option ι)) mass
        (Finset.mem_univ (some i))
    have drop :
        (∑ u, if u = some i then 0 else mass u) =
          ∑ u ∈ (Finset.univ : Finset (Option ι)).erase (some i), mass u := by
      rw [← Finset.filter_ne', Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ => by by_cases hu : u = some i <;> simp [hu]
    rw [drop]
    have chosen : mass (some i) = 1 - a i := by simp [mass, step, hib]
    linarith

/-- A nonzero target class is excluded by zeroing the selected ports exactly
when its linear form can be represented using only those ports. -/
theorem supported_form_iff {ι : Type*} [DecidableEq ι]
    (D : Submodule (ZMod 2) (ι → ZMod 2)) (form : D →ₗ[ZMod 2] ZMod 2)
    (ports : Finset ι) :
    (∀ x : D, (∀ i : ports, (x : ι → ZMod 2) i = 0) → form x = 0) ↔
      ∃ coefficients : ports → ZMod 2,
        ∀ x : D, (∑ i : ports, (x : ι → ZMod 2) i * coefficients i) = form x := by
  classical
  constructor
  · intro vanishes
    let project : D →ₗ[ZMod 2] (ports → ZMod 2) := {
      toFun x i := (x : ι → ZMod 2) i
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    have includeKer : LinearMap.ker project ≤ LinearMap.ker form := by
      intro x hx
      apply LinearMap.mem_ker.mpr
      exact vanishes x fun i => congrFun (LinearMap.mem_ker.mp hx) i
    let reduced : project.range →ₗ[ZMod 2] ZMod 2 :=
      ((LinearMap.ker project).liftQ form includeKer).comp
        project.quotKerEquivRange.symm.toLinearMap
    obtain ⟨extension, hext⟩ := reduced.exists_extend
    have evaluates (x : D) : extension (project x) = form x := by
      let p := project.quotKerEquivRange (Submodule.Quotient.mk x)
      have portVal : (p : ports → ZMod 2) = project x :=
        project.quotKerEquivRange_apply_mk x
      have extVal := DFunLike.congr_fun hext p
      change extension (p : ports → ZMod 2) = reduced p at extVal
      rw [← portVal, extVal]
      simp [p, reduced]
    let basisWire (i : ports) :=
      LinearMap.single (R := ZMod 2) (φ := fun _ : ports => ZMod 2) i
    refine ⟨fun i => extension (basisWire i 1), fun x => ?_⟩
    calc
      (∑ i : ports, (x : ι → ZMod 2) i * extension (basisWire i 1)) =
          ∑ i : ports, extension (basisWire i (project x i)) := by
        apply Finset.sum_congr rfl
        intro i _
        have linear := map_smul (extension.comp (basisWire i)) (project x i) 1
        simpa [project, smul_eq_mul] using linear.symm
      _ = extension (∑ i : ports, basisWire i (project x i)) :=
        (map_sum extension _ _).symm
      _ = extension (project x) := by
        congr 1
        apply LinearMap.sum_single_apply
      _ = form x := evaluates x
  · rintro ⟨coefficients, rep⟩ x zeros
    rw [← rep x]
    simp [zeros]

/-- Selecting a child of odd class with probability at most `parentBound`
and then sampling the child integrates to the product bound on a raw leaf. -/
theorem conditioned_marginal_le {ι : Type*} [Fintype ι]
    (mass value : ι → ℝ) (active : ι → Prop) [DecidablePred active]
    (nonnegative : ∀ i, 0 ≤ mass i) (parentBound childBound : ℝ) (hc : 0 ≤ childBound)
    (parent : (∑ i, if active i then mass i else 0) ≤ parentBound)
    (child : ∀ i, value i ≤ if active i then childBound else 0) :
    ∑ i, mass i * value i ≤ parentBound * childBound := by
  calc
    ∑ i, mass i * value i ≤ ∑ i, mass i * (if active i then childBound else 0) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (child i) (nonnegative i)
    _ = ∑ i, (if active i then mass i else 0) * childBound := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : active i <;> simp [hi]
    _ = (∑ i, if active i then mass i else 0) * childBound := by
      rw [Finset.sum_mul]
    _ ≤ parentBound * childBound := mul_le_mul_of_nonneg_right parent hc

end

end PEqualNP.ResolutionCover.SliceComparator.AffineTreePorts
