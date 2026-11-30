import ContinuousComplementPrecision
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Pinning continuous complements near finite alphabets

If a continuous real signal on a connected domain stays within δ of
one of k levels, it stays within k*δ of a single constant. Overlapping
tolerance intervals are allowed. The bound follows by comparing the
length of an interval in the image with the sum of the band lengths.

In a circuit, the constants pin all complement gates at once. The error
depends on the gate-wise Lipschitz bounds and the affine coefficients.
For the two-weight perfect 3DM boards, the pinning error fits in the
colour-separator margin when it is at most H*c/5, where H is the number
of rows in a perfect matching and c is the number of colours.
-/

namespace PEqualNP.ResolutionCover.InternalNot

open MeasureTheory
open scoped BigOperators ENNReal

/-- A connected subset of a union of equal-radius bands has diameter at
most the sum of their lengths, including when the bands overlap. -/
theorem sub_le_of_preconnected_finite_bands {S : Set ℝ} (connected : IsPreconnected S)
    (A : Finset ℝ) (δ : ℝ) (nonneg : 0 ≤ δ)
    (close : ∀ x ∈ S, ∃ a ∈ A, |x-a| ≤ δ) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    x-y ≤ 2*δ*(A.card:ℝ) := by
  let band (a : ℝ) := Set.Icc (a-δ) (a+δ)
  have covered : S ⊆ ⋃ a ∈ A, band a := by
    intro z hz
    obtain ⟨a, ha, near⟩ := close z hz
    obtain ⟨low, high⟩ := abs_le.mp near
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, ⟨by linarith, by linarith⟩⟩⟩
  have bandLength (a : ℝ) : volume (band a) = ENNReal.ofReal (2*δ) := by
    change volume (Set.Icc (a-δ) (a+δ)) = _
    rw [Real.volume_Icc]
    congr 1
    ring
  have sumLength : (∑ a ∈ A, volume (band a)) = ENNReal.ofReal (2*δ*(A.card:ℝ)) := by
    simp only [bandLength, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm, ENNReal.ofReal_mul (by positivity : 0 ≤ 2*δ)]
    simp
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2*δ*(A.card:ℝ))).mp
  calc
    _ = volume (Set.Icc y x) := Real.volume_Icc.symm
    _ ≤ volume (⋃ a ∈ A, band a) := measure_mono ((connected.Icc_subset hy hx).trans covered)
    _ ≤ ∑ a ∈ A, volume (band a) := measure_biUnion_finset_le A band
    _ = _ := sumLength

/-- The midpoint of the lower and upper endpoints pins the entire
connected image to within the alphabet cardinality times the noise. -/
theorem exists_center_of_preconnected_finite_bands {S : Set ℝ} (connected : IsPreconnected S)
    (present : S.Nonempty) (A : Finset ℝ) (δ : ℝ) (nonneg : 0 ≤ δ)
    (close : ∀ x ∈ S, ∃ a ∈ A, |x-a| ≤ δ) :
    ∃ c : ℝ, ∀ x ∈ S, |x-c| ≤ δ*(A.card:ℝ) := by
  let radius : ℝ := δ*(A.card:ℝ)
  obtain ⟨z, hz⟩ := present
  have diameter {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : x-y ≤ 2*radius := by
    have bound := sub_le_of_preconnected_finite_bands connected A δ nonneg close hx hy
    linarith only [bound, mul_assoc (2:ℝ) δ (A.card:ℝ)]
  have above : BddAbove S := ⟨z+2*radius, fun x hx => by linarith only [diameter hx hz]⟩
  have below : BddBelow S := ⟨z-2*radius, fun x hx => by linarith only [diameter hz hx]⟩
  have spread : sSup S - sInf S ≤ 2*radius := by
    apply sub_le_iff_le_add.mpr
    apply csSup_le ⟨z, hz⟩
    intro x hx
    have lower : x - 2*radius ≤ sInf S :=
      le_csInf ⟨z, hz⟩ (fun y hy => by linarith only [diameter hx hy])
    linarith only [lower]
  refine ⟨(sSup S + sInf S)/2, fun x hx => ?_⟩
  have bottom := csInf_le below hx
  have top := le_csSup above hx
  exact abs_le.mpr ⟨by linarith only [bottom, spread], by linarith only [top, spread]⟩

variable {V : Type} {s : ℕ}

/-- A single pinning works on the entire connected input domain, with
one tolerable error bound for all complements. -/
theorem exists_pinned_of_close_finite_not_images (C : Circuit V s) (L : Fin s → ℝ)
    (lip : C.GateLipschitz L) {S : Set (V → ℝ)} (connected : IsPreconnected S)
    (present : S.Nonempty) (A : Fin s → Finset ℝ) (δ : Fin s → ℝ)
    (nonneg : ∀ g ∈ C.notGates, 0 ≤ δ g)
    (ε : ℝ) (εNonneg : 0 ≤ ε)
    (radii : ∀ g ∈ C.notGates, δ g * ((A g).card:ℝ) ≤ ε)
    (close : ∀ w ∈ S, ∀ g ∈ C.notGates, ∃ a ∈ A g, |eval C w g-a| ≤ δ g) :
    ∃ D : AffineMonotone.Circuit V s, D.nonlinearGates = C.nonlinearGates ∧
      D.output = C.output ∧
      ∀ w ∈ S, ∀ g, |AffineMonotone.eval D w g - eval C w g| ≤ ε*pinSensitivity C L g := by
  classical
  have centers (g : Fin s) : ∃ c : ℝ, g ∈ C.notGates →
      ∀ w ∈ S, |eval C w g-c| ≤ ε := by
    by_cases member : g ∈ C.notGates
    · let value := fun w : V → ℝ => eval C w g
      have imageConnected : IsPreconnected (value '' S) :=
        connected.image value
          (continuous_eval_of_continuous_nonlinear C (lip.continuousNonlinear C) g).continuousOn
      have imageCovered : ∀ x ∈ value '' S, ∃ a ∈ A g, |x-a| ≤ δ g := by
        rintro _ ⟨w, hw, rfl⟩
        exact close w hw g member
      obtain ⟨c, near⟩ := exists_center_of_preconnected_finite_bands imageConnected
        (present.image value) (A g) (δ g) (nonneg g member) imageCovered
      exact ⟨c, fun _ w hw => (near (value w) ⟨w, hw, rfl⟩).trans (radii g member)⟩
    · exact ⟨0, fun impossible => (member impossible).elim⟩
  choose pins near using centers
  refine ⟨C.pin pins, pin_nonlinearGates C pins, rfl, fun w hw g => ?_⟩
  apply eval_pin_error C L lip pins ε εNonneg w _ g
  intro j member
  rw [abs_sub_comm]
  exact near j member w hw

/-- A continuous value trapped near the two bits stays near a single bit on a preconnected set. -/
theorem exists_constant_bit_near_on_preconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (connected : IsPreconnected S) (nonempty : S.Nonempty)
    {f : X → ℝ} (continuous : ContinuousOn f S) (δ : ℝ) (separated : δ < 1/2)
    (close : ∀ w ∈ S, |f w| ≤ δ ∨ |f w-1| ≤ δ) :
    ∃ bit : ℝ, (bit = 0 ∨ bit = 1) ∧ ∀ w ∈ S, |bit-f w| ≤ δ := by
  have noMiddle : (1/2 : ℝ) ∉ f '' S := by
    rintro ⟨w, member, value⟩
    have near := close w member
    rw [value] at near
    rcases near with h | h
    · norm_num at h
      linarith only [h, separated]
    · norm_num at h
      linarith only [h, separated]
  have cannotMix {x y : X} (hx : x ∈ S) (hy : y ∈ S)
      (zero : |f x| ≤ δ) (one : |f y-1| ≤ δ) : False := by
    have middle : (1/2 : ℝ) ∈ Set.Icc (f x) (f y) :=
      ⟨by linarith only [(abs_le.mp zero).2, separated],
        by linarith only [(abs_le.mp one).1, separated]⟩
    exact noMiddle (connected.intermediate_value hx hy continuous middle)
  obtain ⟨w0, member0⟩ := nonempty
  rcases close w0 member0 with nearZero | nearOne
  · refine ⟨0, Or.inl rfl, ?_⟩
    intro w member
    rcases close w member with zero | one
    · rw [abs_sub_comm, sub_zero]
      exact zero
    · exact (cannotMix member0 member nearZero one).elim
  · refine ⟨1, Or.inr rfl, ?_⟩
    intro w member
    rcases close w member with zero | one
    · exact (cannotMix member member0 zero nearOne).elim
    · rw [abs_sub_comm]
      exact one

theorem exists_uniform_near_binary_pins (C : Circuit V s) (continuous : C.ContinuousNonlinear)
    {S : Set (V → ℝ)} (connected : IsPreconnected S) (nonempty : S.Nonempty)
    (δ : ℝ) (separated : δ < 1/2)
    (close : ∀ w ∈ S, ∀ g ∈ C.notGates, |eval C w g| ≤ δ ∨ |eval C w g-1| ≤ δ) :
    ∃ pins : Fin s → ℝ, (∀ g ∈ C.notGates, pins g = 0 ∨ pins g = 1) ∧
      ∀ w ∈ S, ∀ g ∈ C.notGates, |pins g-eval C w g| ≤ δ := by
  classical
  have choices (g : ↥C.notGates) : ∃ bit : ℝ, (bit = 0 ∨ bit = 1) ∧
      ∀ w ∈ S, |bit-eval C w g.val| ≤ δ :=
    exists_constant_bit_near_on_preconnected connected nonempty
      (continuous_eval_of_continuous_nonlinear C continuous g.val).continuousOn δ separated
      (fun w member => close w member g.val g.property)
  choose bits valid using choices
  let pins (g : Fin s) := if member : g ∈ C.notGates then bits ⟨g,member⟩ else 0
  refine ⟨pins, ?_, ?_⟩
  · intro g member
    simp only [pins, dite_eq_left member]
    exact (valid ⟨g,member⟩).1
  · intro w inside g member
    simp only [pins, dite_eq_left member]
    exact (valid ⟨g,member⟩).2 w inside

/-- Positive affine gates have maximum-norm Lipschitz constant at most one. -/
def Circuit.AffineNonexpansive (C : Circuit V s) : Prop :=
  ∀ (g : Fin s) (bias : ℝ) (weight : Fin g.val → ℝ) (nonneg : ∀ a, 0 ≤ weight a),
    C.gates g = .mono (.affine bias weight nonneg) → (∑ a, weight a) ≤ 1

theorem pinSensitivity_le_one (C : Circuit V s) (L : Fin s → ℝ) (lip : C.GateLipschitz L)
    (affine : C.AffineNonexpansive) (nonlinear : ∀ g ∈ C.nonlinearGates, L g ≤ 1) (g : Fin s) :
    pinSensitivity C L g ≤ 1 := by
  cases gate : C.gates g with
  | neg a =>
    simp [pinSensitivity, gate]
  | mono op =>
    cases op with
    | input i =>
      rw [pinSensitivity, gate]
      exact zero_le_one
    | affine bias weight nonneg =>
      rw [pinSensitivity, gate]
      calc
        _ ≤ ∑ a, weight a * 1 := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (pinSensitivity_le_one C L lip affine nonlinear (child g a))
            (nonneg a)
        _ ≤ 1 := by simpa only [mul_one] using affine g bias weight nonneg gate
    | nonlinear F mono a b =>
      rw [pinSensitivity, gate]
      have member : g ∈ C.nonlinearGates := by simp [Circuit.isNonlinear, gate]
      have maxLe := max_le (pinSensitivity_le_one C L lip affine nonlinear (child g a))
        (pinSensitivity_le_one C L lip affine nonlinear (child g b))
      calc
        _ ≤ L g * 1 := mul_le_mul_of_nonneg_left maxLe (lip.1 g)
        _ ≤ 1 := by simpa only [mul_one] using nonlinear g member
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- Pinning a near-binary circuit on a preconnected set incurs only the propagated pinning error. -/
theorem exists_pinned_near_binary_on_preconnected (C : Circuit V s) (L : Fin s → ℝ)
    (lip : C.GateLipschitz L) {S : Set (V → ℝ)} (connected : IsPreconnected S) (nonempty : S.Nonempty)
    (δ : ℝ) (δnonneg : 0 ≤ δ) (separated : δ < 1/2)
    (close : ∀ w ∈ S, ∀ g ∈ C.notGates, |eval C w g| ≤ δ ∨ |eval C w g-1| ≤ δ) :
    ∃ D : AffineMonotone.Circuit V s,
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
        ∀ w ∈ S, ∀ g, |AffineMonotone.eval D w g-eval C w g| ≤ δ*pinSensitivity C L g := by
  obtain ⟨pins, _, closePins⟩ := exists_uniform_near_binary_pins C
    (Circuit.GateLipschitz.continuousNonlinear C lip) connected nonempty δ separated close
  refine ⟨C.pin pins, pin_nonlinearGates C pins, rfl, ?_⟩
  intro w inside g
  exact eval_pin_error C L lip pins δ δnonneg w (closePins w inside) g

theorem exists_pinned_near_binary_nonexpansive (C : Circuit V s) (L : Fin s → ℝ)
    (lip : C.GateLipschitz L) (affine : C.AffineNonexpansive)
    (nonlinear : ∀ g ∈ C.nonlinearGates, L g ≤ 1) {S : Set (V → ℝ)}
    (connected : IsPreconnected S) (nonempty : S.Nonempty)
    (δ : ℝ) (δnonneg : 0 ≤ δ) (separated : δ < 1/2)
    (close : ∀ w ∈ S, ∀ g ∈ C.notGates, |eval C w g| ≤ δ ∨ |eval C w g-1| ≤ δ) :
    ∃ D : AffineMonotone.Circuit V s,
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
        ∀ w ∈ S, ∀ g, |AffineMonotone.eval D w g-eval C w g| ≤ δ := by
  obtain ⟨D, dCount, dOutput, error⟩ := exists_pinned_near_binary_on_preconnected C L lip
    connected nonempty δ δnonneg separated close
  refine ⟨D, dCount, dOutput, fun w inside g => (error w inside g).trans ?_⟩
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (pinSensitivity_le_one C L lip affine nonlinear g) δnonneg

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open BinaryWeights (RelativeApproximatesOn TwoPositiveWeights twoWeightBox twoWeightBox_preconnected)
open PerfectCover (matchingCopies)
open InternalNot (Circuit eval pinSensitivity exists_pinned_of_close_finite_not_images)

variable {c : ℕ}

/-- One copy of the degree-three board suffices for the lower transfer.
Every complement may have its own finite alphabet and tolerance. The
box hypothesis and the output sensitivity replace a bound on NOT count. -/
theorem continuous_noisy_two_weight_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (few : collisionPairCount N ≤ 28*c) (source : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ B : PartiteMarkedBoard (pairs N m) h,
      ∀ (s : ℕ) (C : Circuit ↥(matchingCopies 1 B.board) s)
        (norms : Fin s → ℝ) (A : Fin s → Finset ℝ) (δ : Fin s → ℝ) (ε : ℝ),
        C.GateLipschitz norms → 0 ≤ ε →
        (∀ g ∈ C.notGates, 0 ≤ δ g ∧ δ g*((A g).card:ℝ) ≤ ε) →
        (∀ w ∈ twoWeightBox (positiveSpan B 1), ∀ g ∈ C.notGates,
          ∃ a ∈ A g, |eval C w g-a| ≤ δ g) →
        ε*pinSensitivity C norms C.output ≤ (B.q:ℝ)*(c:ℝ)/5 →
        RelativeApproximatesOn (matchingCopies 1 B.board) (TwoPositiveWeights (positiveSpan B 1))
          (fun w => eval C w C.output) (1/200) →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2 := by
  obtain ⟨B⟩ := sparse_partite_marked_board (pairs N m) (by omega) mPos h hTwo
  refine ⟨B, ?_⟩
  intro s C norms A δ ε lip εNonneg radii close margin approx
  let span := positiveSpan B 1
  let baseline : ↥(matchingCopies 1 B.board) → ℝ := fun _ => 1
  have baselineLegal : TwoPositiveWeights span baseline := fun _ => Or.inl rfl
  obtain ⟨D, count, output, pinned⟩ := exists_pinned_of_close_finite_not_images C norms lip
    (twoWeightBox_preconnected span) ⟨baseline, baselineLegal.mem_twoWeightBox⟩
    A δ (fun g hg => (radii g hg).1) ε εNonneg (fun g hg => (radii g hg).2) close
  have sep := scaled_positive_separator_of_noisy_box B (by decide : 0 < 1) C (0 : Fin 1)
    D count (ε*pinSensitivity C norms C.output) (by
      intro x
      have admissible : TwoPositiveWeights span (positiveActiveWeight B 1 (0 : Fin 1) x) :=
        positiveActiveWeight_levels B 1 (0 : Fin 1) x
      simpa only [output] using pinned _ admissible.mem_twoWeightBox D.output)
    (by simpa only [Nat.one_mul] using margin) cPos few approx
  have lower := (list_lower_of_color_separator N m L source) _ sep
  simpa only [card_test] using lower

end PEqualNP.SparsePartite.Collision
