import Mathlib

open Finset

namespace BoxUniqueThreshold

variable {X J : Type*} [Fintype X] [Fintype J]

def label (b : X → Bool) (x : X) : ℝ := if b x then 1 else 0

def profile (v : X → J → ℝ) (y : X → ℝ) : J → ℝ := ∑ x, y x • v x

def uniqueInBox (v : X → J → ℝ) (b : X → Bool) : Prop :=
  ∀ y : X → ℝ, (∀ x, y x ∈ Set.Icc (0 : ℝ) 1) →
    profile v y = profile v (label b) → y = label b

def signed (v : X → J → ℝ) (b : X → Bool) (x : X) : J → ℝ :=
  if b x then v x else -v x

def strictThreshold (v : X → J → ℝ) (b : X → Bool) : Prop :=
  ∃ c : J → ℝ, ∀ x, 0 < ∑ j, c j * signed v b x j

/-- A convex dependence among signed rows would give a second feasible point. -/
theorem separate (v : X → J → ℝ) (b : X → Bool) (hu : uniqueInBox v b) :
    strictThreshold v b := by
  classical
  let A : (X → ℝ) →ₗ[ℝ] (J → ℝ) := {
    toFun := fun w ↦ ∑ x, w x • signed v b x
    map_add' := by intro w w'; simp [add_smul, sum_add_distrib]
    map_smul' := by intro r w; simp [smul_sum, mul_smul] }
  let W : Set (X → ℝ) := Set.Icc 0 1 ∩ {w | ∑ x, w x = 1}
  have compact : IsCompact W :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have convex : Convex ℝ W := by
    apply (convex_Icc _ _).inter
    intro u hu v hv a b _ _ hab
    change ∑ x, u x = 1 at hu
    change ∑ x, v x = 1 at hv
    change ∑ x, (a • u + b • v) x = 1
    simp [sum_add_distrib, ← mul_sum, hu, hv, hab]
  have hz : (0 : J → ℝ) ∉ A '' W := by
    rintro ⟨w, ⟨⟨hw, hle⟩, hs⟩, hwz⟩
    change ∑ x, w x = 1 at hs
    change ∀ x, 0 ≤ w x at hw
    change ∀ x, w x ≤ 1 at hle
    let y : X → ℝ := fun x ↦ if b x then 1 - w x else w x
    have hy (x : X) : y x ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [y, Set.mem_Icc]
      split_ifs <;> constructor <;> linarith [hw x, hle x]
    have hprof : profile v (label b) - profile v y = A w := by
      unfold profile
      rw [← sum_sub_distrib]
      change _ = ∑ x, w x • signed v b x
      apply sum_congr rfl
      intro x _
      cases h : b x <;> simp [label, y, signed, h, sub_smul]
    rw [hwz] at hprof
    have he := hu y hy (sub_eq_zero.mp hprof).symm
    have hw0 (x : X) : w x = 0 := by
      have he' := congrFun he x
      cases h : b x <;> simp [y, label, h] at he' <;> linarith
    simp [hw0] at hs
  obtain ⟨f, t, h0, hf⟩ := geometric_hahn_banach_point_closed
    (convex.linear_image A)
    ((compact.image A.continuous_of_finiteDimensional).isClosed) hz
  rw [map_zero] at h0
  refine ⟨fun j ↦ f (Pi.single j 1), fun x ↦ ?_⟩
  have hm : signed v b x ∈ A '' W := by
    refine ⟨fun i ↦ if i = x then 1 else 0, ⟨?_, ?_⟩, ?_⟩
    · constructor <;> intro i <;> by_cases hi : i = x <;> simp [hi]
    · change ∑ i, (if i = x then (1 : ℝ) else 0) = 1
      simp
    · change ∑ i, (if i = x then (1 : ℝ) else 0) • signed v b i = _
      simp [ite_smul]
  have hsum : ∑ j, f (Pi.single j 1) * signed v b x j = f (signed v b x) := by
    calc
      _ = ∑ j, f (Pi.single j (signed v b x j)) := by
        apply sum_congr rfl
        intro j _
        rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul']
        simp
      _ = _ := by rw [← map_sum, univ_sum_single]
  rw [hsum]
  exact h0.trans (hf _ hm)

/-- Every strict classifier admits just one bounded real table with its profile. -/
theorem recover (v : X → J → ℝ) (b : X → Bool) (ht : strictThreshold v b) :
    uniqueInBox v b := by
  obtain ⟨c, hc⟩ := ht
  intro y hy h
  let cost := fun x ↦ (label b x - y x) * (∑ j, c j * v x j)
  have hz : ∑ x, cost x = 0 := by
    have he : ∑ x, (label b x - y x) • v x = 0 := by
      simp only [sub_smul, sum_sub_distrib]
      exact sub_eq_zero.mpr h.symm
    simp only [cost, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    have hj : ∑ x, (label b x - y x) * v x j = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
        congrArg (fun f : J → ℝ ↦ f j) he
    simp_rw [mul_left_comm _ (c j)]
    rw [← mul_sum, hj, mul_zero]
  have hc' (x : X) : 0 ≤ cost x ∧ (cost x = 0 → y x = label b x) := by
    have hp := hc x
    have hbox := hy x
    rw [Set.mem_Icc] at hbox
    cases hx : b x
    · simp [signed, hx, sum_neg_distrib] at hp
      simp only [cost, label, hx, Bool.false_eq_true, ↓reduceIte, zero_sub, neg_mul]
      constructor
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hbox.1 hp.le]
      · intro hzero
        exact (mul_eq_zero.mp (neg_eq_zero.mp hzero)).resolve_right hp.ne
    · simp [signed, hx] at hp
      simp only [cost, label, hx, ↓reduceIte]
      constructor
      · exact mul_nonneg (sub_nonneg.mpr hbox.2) hp.le
      · intro hzero
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hp.ne')).symm
  funext x
  exact (hc' x).2 ((sum_eq_zero_iff_of_nonneg (fun i _ ↦ (hc' i).1)).mp hz x (mem_univ x))

theorem unique_iff_strict (v : X → J → ℝ) (b : X → Bool) :
    uniqueInBox v b ↔ strictThreshold v b :=
  ⟨separate v b, recover v b⟩

end BoxUniqueThreshold
