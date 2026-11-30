import ScaledPositiveNegationMatchingLowerBound

/-!
# Pinning an approximately finite-range real complement

On an ordered chain, round each value of the unique complement to the
least permitted level whose upper error tolerance reaches that value.
The rounded signal is antitone. Once two adjacent endpoints round to
the same level, the entire box between them is close to that level.

The pinning error is propagated through positive affine gates and
binary gates with specified Lipschitz bounds in the maximum norm.
-/

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

variable {V : Type} {s r : ℕ}

/-- A gate-wise bound on the change under perturbing the two operands. -/
def Circuit.GateLipschitz (C : Circuit V s) (L : Fin s → ℝ) : Prop :=
  (∀ g, 0 ≤ L g) ∧
  ∀ (g : Fin s) (F : ℝ × ℝ → ℝ) (mono : Monotone F) (l q : Fin g.val),
    C.gates g = .mono (.nonlinear F mono l q) →
    ∀ a b : ℝ × ℝ, |F a-F b| ≤ L g * max |a.1-b.1| |a.2-b.2|

/-- The factor by which a common error at the complement wires can grow. -/
noncomputable def pinSensitivity (C : Circuit V s) (L : Fin s → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .mono (.input _) => 0
  | .mono (.affine _ weight _) => ∑ i, weight i * pinSensitivity C L (child g i)
  | .mono (.nonlinear _ _ l q) =>
    L g * max (pinSensitivity C L (child g l)) (pinSensitivity C L (child g q))
  | .neg _ => 1
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- Replacing every complement with a value within δ changes a wire by
at most δ times the propagated sensitivity of that wire. -/
theorem eval_pin_error (C : Circuit V s) (L : Fin s → ℝ) (lip : C.GateLipschitz L)
    (pins : Fin s → ℝ) (δ : ℝ) (δnonneg : 0 ≤ δ) (w : V → ℝ)
    (close : ∀ g ∈ C.notGates, |pins g-eval C w g| ≤ δ) (g : Fin s) :
    |AffineMonotone.eval (C.pin pins) w g-eval C w g| ≤ δ*pinSensitivity C L g := by
  cases gate : C.gates g with
  | neg a =>
    have pinned : (C.pin pins).gates g = .constant (pins g) := by simp [Circuit.pin, gate]
    rw [AffineMonotone.eval_constant _ _ _ _ pinned, pinSensitivity, gate, mul_one]
    exact close g ((C.mem_notGates_iff g).mpr ⟨a,gate⟩)
  | mono op =>
    have pinned : (C.pin pins).gates g = op := by simp [Circuit.pin, gate]
    rw [AffineMonotone.eval, pinned, eval, gate, pinSensitivity, gate]
    cases op with
    | input v => simp
    | affine bias weight nonneg =>
      let gap (i : Fin g.val) :=
        AffineMonotone.eval (C.pin pins) w (child g i) - eval C w (child g i)
      change |(bias+∑ i, weight i * AffineMonotone.eval (C.pin pins) w (child g i)) -
        (bias+∑ i, weight i * eval C w (child g i))| ≤ δ*∑ i, weight i*pinSensitivity C L (child g i)
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [← mul_sub]
      refine (Finset.abs_sum_le_sum_abs (fun i => weight i*gap i) _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (nonneg i)]
      have bound := mul_le_mul_of_nonneg_left (eval_pin_error C L lip pins δ δnonneg w close (child g i))
        (nonneg i)
      simpa only [gap, mul_left_comm (weight i) δ] using bound
    | nonlinear F mono l q =>
      let left := (AffineMonotone.eval (C.pin pins) w (child g l),
        AffineMonotone.eval (C.pin pins) w (child g q))
      let right := (eval C w (child g l), eval C w (child g q))
      change |F left-F right| ≤ δ*(L g*max (pinSensitivity C L (child g l)) (pinSensitivity C L (child g q)))
      refine (lip.2 g F mono l q gate left right).trans ?_
      rw [mul_left_comm δ, mul_max_of_nonneg _ _ δnonneg]
      exact mul_le_mul_of_nonneg_left
        (max_le_max (eval_pin_error C L lip pins δ δnonneg w close (child g l))
          (eval_pin_error C L lip pins δ δnonneg w close (child g q))) (lip.1 g)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private noncomputable def aboveBand (A : Finset ℝ) (δ z : ℝ) : Finset ℝ :=
  A.filter (fun a => z ≤ a+δ)

private theorem mem_aboveBand (A : Finset ℝ) (δ z a : ℝ) :
    a ∈ aboveBand A δ z ↔ a ∈ A ∧ z ≤ a+δ := by
  classical
  simp only [aboveBand, Finset.mem_filter]

private theorem aboveBand_nonempty {A : Finset ℝ} {δ z : ℝ}
    (close : ∃ a ∈ A, |z-a| ≤ δ) : (aboveBand A δ z).Nonempty := by
  obtain ⟨a,member,error⟩ := close
  exact ⟨a,(mem_aboveBand A δ z a).mpr ⟨member,by linarith [(abs_le.mp error).2]⟩⟩

private noncomputable def roundBand {A : Finset ℝ} {δ z : ℝ} (close : ∃ a ∈ A, |z-a| ≤ δ) : ℝ :=
  (aboveBand A δ z).min' (aboveBand_nonempty close)

private theorem roundBand_spec {A : Finset ℝ} {δ z : ℝ} (close : ∃ a ∈ A, |z-a| ≤ δ) :
    roundBand close ∈ A ∧ |z-roundBand close| ≤ δ := by
  have chosen := (mem_aboveBand A δ z _).mp
    (Finset.min'_mem (aboveBand A δ z) (aboveBand_nonempty close))
  change roundBand close ∈ A ∧ z ≤ roundBand close+δ at chosen
  have near := close
  obtain ⟨a,member,error⟩ := near
  have above := (mem_aboveBand A δ z a).mpr ⟨member,by linarith [(abs_le.mp error).2]⟩
  have leA : roundBand close ≤ a := Finset.min'_le _ _ above
  exact ⟨chosen.1,abs_le.mpr ⟨by linarith [(abs_le.mp error).1], by linarith [chosen.2]⟩⟩

private theorem roundBand_mono {A : Finset ℝ} {δ a b : ℝ} (ordered : a ≤ b)
    {x : ∃ u ∈ A, |a-u| ≤ δ} {y : ∃ u ∈ A, |b-u| ≤ δ} :
    roundBand x ≤ roundBand y := by
  have chosen := (mem_aboveBand A δ b _).mp
    (Finset.min'_mem (aboveBand A δ b) (aboveBand_nonempty y))
  exact Finset.min'_le _ _ ((mem_aboveBand A δ a _).mpr ⟨chosen.1,ordered.trans chosen.2⟩)

private theorem one_not_antitone (C : Circuit V s) (g : Fin s) (sole : C.notGates = {g}) :
    Antitone (fun w : V → ℝ => eval C w g) := by
  intro w z ordered
  apply eval_not_antitone_of_earlier_eq C w z ordered g (by simp [sole])
  intro j before neg
  have eq : j = g := by simpa only [sole, Finset.mem_singleton] using neg
  exact ((ne_of_lt before) eq).elim

/-- If the complement comes within δ of one of r levels at every
endpoint, one adjacent box permits it to be pinned up to δ. No
separation between the levels is required. -/
theorem exists_nearly_constant_complement (C : Circuit V s) (g : Fin s)
    (sole : C.notGates = {g}) (endpoints : Fin (r+1) → V → ℝ) (ordered : Monotone endpoints)
    (A : Finset ℝ) (few : A.card ≤ r) (δ : ℝ)
    (close : ∀ j, ∃ a ∈ A, |eval C (endpoints j) g-a| ≤ δ) :
    ∃ (i : Fin r) (a : ℝ), a ∈ A ∧
      ∀ w, endpoints i.castSucc ≤ w → w ≤ endpoints i.succ → |eval C w g-a| ≤ δ := by
  classical
  let level (j : Fin (r+1)) := roundBand (close j)
  have anti := one_not_antitone C g sole
  have levelAnti : Antitone level :=
    fun _ _ h => roundBand_mono (anti (ordered h))
  have chosen : ∃ i : Fin r, level i.castSucc = level i.succ := by
    by_contra fail
    have descending : StrictAnti level :=
      Fin.strictAnti_iff_succ_lt.mpr (fun i =>
        lt_of_le_of_ne (levelAnti (Fin.castSucc_le_succ i)) (fun eq => fail ⟨i,eq.symm⟩))
    have card : r+1 ≤ A.card := by
      calc
        _ = (Finset.univ.image level).card := by simp [Finset.card_image_of_injective _ descending.injective]
        _ ≤ A.card := Finset.card_le_card (by
          intro a member
          obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp member
          exact (roundBand_spec (close j)).1)
    omega
  obtain ⟨i, same⟩ := chosen
  have low := (roundBand_spec (close i.castSucc))
  have high := (roundBand_spec (close i.succ))
  change level i.castSucc ∈ A ∧ |eval C (endpoints i.castSucc) g-level i.castSucc| ≤ δ at low
  change level i.succ ∈ A ∧ |eval C (endpoints i.succ) g-level i.succ| ≤ δ at high
  refine ⟨i,level i.castSucc,low.1,?_⟩
  rw [← same] at high
  intro w below above
  exact abs_le.mpr ⟨by linarith [anti above, (abs_le.mp high.2).1],
    by linarith [anti below, (abs_le.mp low.2).2]⟩

/-- An approximate pinning preserves the counted gate set and bounds
the error throughout one box. -/
theorem exists_pinned_noisy_box (C : Circuit V s) (L : Fin s → ℝ) (lip : C.GateLipschitz L)
    (g : Fin s) (sole : C.notGates = {g}) (endpoints : Fin (r+1) → V → ℝ) (ordered : Monotone endpoints)
    (A : Finset ℝ) (few : A.card ≤ r) (δ : ℝ) (δnonneg : 0 ≤ δ)
    (close : ∀ j, ∃ a ∈ A, |eval C (endpoints j) g-a| ≤ δ) :
    ∃ (i : Fin r) (D : AffineMonotone.Circuit V s),
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w, endpoints i.castSucc ≤ w → w ≤ endpoints i.succ →
        ∀ t, |AffineMonotone.eval D w t-eval C w t| ≤ δ*pinSensitivity C L t := by
  obtain ⟨i,a,_,near⟩ := exists_nearly_constant_complement C g sole endpoints ordered A few δ close
  refine ⟨i,C.pin (fun _ => a),pin_nonlinearGates _ _,rfl,?_⟩
  intro w below above t
  apply eval_pin_error C L lip _ δ δnonneg w _ t
  intro j member
  have eq : j = g := by simpa only [sole, Finset.mem_singleton] using member
  rw [eq, abs_sub_comm]
  exact near w below above

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open PerfectCover (matchingCopies)
open BinaryWeights (RelativeApproximatesOn TwoPositiveWeights)
open MonotoneReal (binary affine_shift_input_real)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_nonlinearGates)

variable {c m r h s : ℕ} {N : Fin (2*c) → Finset (Fin c)}

private theorem scaled_margin_with_noise (H I c : ℕ) (j : Fin r)
    (hPos : 0 < H) (cPos : 0 < c) (few : I ≤ 28*c) (ε : ℝ)
    (small : ε ≤ (H:ℝ)*(c:ℝ)/5) :
    2*(1/200 : ℝ)*scaledPrefixMass H I j + 2*ε <
      (positiveCopyScale H j:ℝ)*(c:ℝ) := by
  let a : ℝ := (positiveCopyScale H j:ℝ)
  have posA : 0 < a := by
    change 0 < (positiveCopyScale H j:ℝ)
    exact_mod_cast positiveCopyScale_pos H j hPos
  have initial : (H:ℝ) ≤ a := by
    change (H:ℝ) ≤ (positiveCopyScale H j:ℝ)
    exact_mod_cast le_positiveCopyScale H j
  have cOne : (1:ℝ) ≤ (c:ℝ) := by exact_mod_cast (show 1 ≤ c from cPos)
  have capI : (I:ℝ) ≤ 28*(c:ℝ) := by exact_mod_cast few
  have mass : scaledPrefixMass H I j ≤ (57*(c:ℝ))*a := by
    have penalty := mul_le_mul_of_nonneg_left (prefix_scale_sum_le H j) (Nat.cast_nonneg I : (0:ℝ) ≤ (I:ℝ))
    have term := mul_le_mul_of_nonneg_right capI (show 0 ≤ 2*a by positivity)
    have main := add_le_add initial (penalty.trans term)
    have one := mul_le_mul_of_nonneg_right cOne posA.le
    unfold scaledPrefixMass
    dsimp only [a] at main one ⊢
    nlinarith only [main, one]
  have error : ε ≤ a*(c:ℝ)/5 := small.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right initial (Nat.cast_nonneg c)) (by norm_num))
  have positive : 0 < a*(c:ℝ) := mul_pos posA (by exact_mod_cast cPos)
  change 2*(1/200 : ℝ)*scaledPrefixMass H I j + 2*ε < a*(c:ℝ)
  nlinarith only [mass, error, positive]

/-- A monotone approximation on the active weights of one box yields the
same separator whenever its absolute error fits inside the remaining margin. -/
theorem scaled_positive_separator_of_noisy_box (B : PartiteMarkedBoard (pairs N m) h)
    (rPos : 0 < r) (C : InternalNot.Circuit ↥(matchingCopies r B.board) s) (j : Fin r)
    (D : AffineMonotone.Circuit ↥(matchingCopies r B.board) s)
    (dCount : D.nonlinearGates = C.nonlinearGates)
    (ε : ℝ)
    (closeOnWeights : ∀ x : Test N m → Bool,
      |AffineMonotone.eval D (positiveActiveWeight B r j x) D.output -
        InternalNot.eval C (positiveActiveWeight B r j x) C.output| ≤ ε)
    (tolerance : ε ≤ ((r*B.q:ℕ):ℝ)*(c:ℝ)/5)
    (cPos : 0 < c) (small : collisionPairCount N ≤ 28*c)
    (approx : RelativeApproximatesOn (matchingCopies r B.board) (TwoPositiveWeights (positiveSpan B r))
      (fun w => InternalNot.eval C w C.output) (1/200)) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  let σ := positiveActiveWires B r j
  let D' := specializeAffine D σ
  let H := r*B.q
  let scale : ℝ := (positiveCopyScale H j : ℝ)
  let η : ℝ := 1/200
  have hPos : 0 < H := Nat.mul_pos rPos B.qPos
  have scaleNonneg : 0 ≤ scale := Nat.cast_nonneg _
  have etaNonneg : 0 ≤ η := by dsimp only [η]; norm_num
  obtain ⟨t,E,size,same⟩ := AffineMonotone.compress_to_monotone_real D'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card := by
    simpa only [D', specializeAffine_nonlinearGates, dCount] using size
  obtain ⟨v,R,extra,shift⟩ := affine_shift_input_real E 1 scale scaleNonneg
  have value (x : Test N m → Bool) :
      |R.eval (binary x) R.output - InternalNot.eval C (positiveActiveWeight B r j x) C.output| ≤ ε := by
    rw [shift, same]
    have proj := specializeAffine_eval D σ (fun i => 1+scale*binary x i) D.output
    change AffineMonotone.eval D' (fun i => 1+scale*binary x i) D.output = _ at proj
    change |AffineMonotone.eval D' (fun i => 1+scale*binary x i) D.output - _| ≤ _
    rw [proj]
    change |AffineMonotone.eval D (positiveActiveWeight B r j x) D.output - _| ≤ _
    exact closeOnWeights x
  let mass := scaledPrefixMass H (collisionPairCount N) j
  let high := (1-η)*mass-ε
  let low := (1+η)*(mass-scale*(c:ℝ))+ε
  have strict : 2*η*mass+2*ε < scale*(c:ℝ) :=
    scaled_margin_with_noise H (collisionPairCount N) c j hPos cPos small ε tolerance
  have margins : low < high := by
    have slack : 0 ≤ η*(scale*(c:ℝ)) :=
      mul_nonneg etaNonneg (mul_nonneg scaleNonneg (Nat.cast_nonneg c))
    dsimp only [low,high]
    nlinarith only [strict, slack]
  let θ := (high+low)/2
  refine ⟨v+1, R.withThreshold θ, by omega, ?_, ?_⟩
  · intro x yes
    have cap := (scaled_positive_color_caps_at B r j (fun w => InternalNot.eval C w C.output) η etaNonneg cPos x
      (approx _ (positiveActiveWeight_levels B r j x))).1 yes
    have floor : high ≤ R.eval (binary x) R.output := by
      dsimp only [high,mass]
      linarith only [cap,(abs_le.mp (value x)).1]
    have accepts : θ ≤ R.eval (binary x) R.output :=
      (show θ ≤ high by dsimp only [θ]; linarith only [margins]).trans floor
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left accepts]
  · intro x no
    have cap := (scaled_positive_color_caps_at B r j (fun w => InternalNot.eval C w C.output) η etaNonneg cPos x
      (approx _ (positiveActiveWeight_levels B r j x))).2 no
    rw [balanced_color_deficit cPos] at cap
    have ceil : R.eval (binary x) R.output ≤ low := by
      dsimp only [low,mass,scale,H]
      linarith only [cap,(abs_le.mp (value x)).2]
    have rejects : R.eval (binary x) R.output < θ :=
      ceil.trans_lt (show low < θ by dsimp only [θ]; linarith only [margins])
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt rejects)]

/-- The same positive two-weight reduction tolerates an additive error in
the complement alphabet, with the sensitivity propagated to the output. -/
theorem noisy_scaled_positive_separator (B : PartiteMarkedBoard (pairs N m) h)
    (rPos : 0 < r) (C : InternalNot.Circuit ↥(matchingCopies r B.board) s)
    (g : Fin s) (sole : C.notGates = {g}) (L : Fin s → ℝ) (lip : C.GateLipschitz L)
    (A : Finset ℝ) (few : A.card ≤ r) (δ : ℝ) (δnonneg : 0 ≤ δ)
    (close : ∀ j, ∃ a ∈ A, |InternalNot.eval C (positivePrefixWeight B r j) g-a| ≤ δ)
    (tolerance : δ*InternalNot.pinSensitivity C L C.output ≤ ((r*B.q:ℕ):ℝ)*(c:ℝ)/5)
    (cPos : 0 < c) (small : collisionPairCount N ≤ 28*c)
    (approx : RelativeApproximatesOn (matchingCopies r B.board) (TwoPositiveWeights (positiveSpan B r))
      (fun w => InternalNot.eval C w C.output) (1/200)) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  obtain ⟨j,D,dCount,dOutput,pinned⟩ := InternalNot.exists_pinned_noisy_box C L lip g sole
    (positivePrefixWeight B r) (positivePrefixWeight_mono B r) A few δ δnonneg close
  apply scaled_positive_separator_of_noisy_box B rPos C j D dCount _ _ tolerance cPos small approx
  intro x
  obtain ⟨below,above⟩ := positiveActiveWeight_between B r j x
  simpa only [dOutput] using pinned _ below above D.output

end PEqualNP.SparsePartite.Collision
