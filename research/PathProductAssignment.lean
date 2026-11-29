import RelativeDeficitAssignment

/-!
# Coefficient normalization by positive path products

Cut the deficit circuit at its counted minima. Scale each live minimum
by the least positive product along an output path. A bound on the ratios
of path products then puts the nonzero inter-minimum weights in [1, ρ].

After changing units, cap the raw Boolean weights and the nonnegative
offsets at T. A nonzero inter-minimum weight at least one preserves
saturation at T, so the output capped at T is unchanged.
For binary assignment with error at most n/8, the true deficit is strictly
less than T = 2n. The normalized diagram thus preserves its output exactly
and all coefficients are at most max(2n, ρ).
-/

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators

noncomputable def cap (T x : ℝ) : ℝ := min T x

theorem cap_of_le {T x : ℝ} (h : x ≤ T) : cap T x = x := min_eq_right h

theorem cap_of_ge {T x : ℝ} (h : T ≤ x) : cap T x = T := min_eq_left h

theorem cap_le (T x : ℝ) : cap T x ≤ T := min_le_left T x

theorem cap_nonneg {T x : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) : 0 ≤ cap T x :=
  le_min hT hx

theorem cap_idem (T x : ℝ) : cap T (cap T x) = cap T x := cap_of_le (cap_le T x)

theorem cap_mul_of_one_le {T x c : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hc : 1 ≤ c) :
    cap T (c * cap T x) = cap T (c * x) := by
  by_cases h : x ≤ T
  · rw [cap_of_le h]
  · have hTx : T ≤ x := le_of_not_ge h
    have hTc : T ≤ c * T := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hT
    have hxc : x ≤ c * x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hx
    rw [cap_of_ge hTx, cap_of_ge hTc, cap_of_ge (hTx.trans hxc)]

theorem cap_mul_congr {T x y c : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 1 ≤ c) (agree : cap T x = cap T y) : cap T (c * x) = cap T (c * y) := by
  rw [← cap_mul_of_one_le hT hx hc, ← cap_mul_of_one_le hT hy hc, agree]

theorem cap_add_caps {T x y : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cap T (cap T x + cap T y) = cap T (x + y) := by
  by_cases hxt : x ≤ T
  · by_cases hyt : y ≤ T
    · rw [cap_of_le hxt, cap_of_le hyt]
    · have hty : T ≤ y := le_of_not_ge hyt
      have hcap : T ≤ x + T := by linarith
      have hsum : T ≤ x + y := by linarith
      rw [cap_of_le hxt, cap_of_ge hty, cap_of_ge hcap, cap_of_ge hsum]
  · have htx : T ≤ x := le_of_not_ge hxt
    have hcap : T ≤ T + cap T y := le_add_of_nonneg_right (cap_nonneg hT hy)
    have hsum : T ≤ x + y := by linarith
    rw [cap_of_ge htx, cap_of_ge hcap, cap_of_ge hsum]

theorem cap_add_congr {T x y x' y' : ℝ} (hT : 0 ≤ T)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (agreeX : cap T x = cap T x') (agreeY : cap T y = cap T y') :
    cap T (x + y) = cap T (x' + y') := by
  calc
    cap T (x + y) = cap T (cap T x + cap T y) := (cap_add_caps hT hx hy).symm
    _ = cap T (cap T x' + cap T y') := by rw [agreeX, agreeY]
    _ = cap T (x' + y') := cap_add_caps hT hx' hy'

theorem cap_sum {ι : Type*} (I : Finset ι) {T : ℝ} {x y : ι → ℝ} (hT : 0 ≤ T)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hy : ∀ i ∈ I, 0 ≤ y i)
    (agree : ∀ i ∈ I, cap T (x i) = cap T (y i)) :
    cap T (∑ i ∈ I, x i) = cap T (∑ i ∈ I, y i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    have hxI : ∀ j ∈ I, 0 ≤ x j := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hyI : ∀ j ∈ I, 0 ≤ y j := fun j hj => hy j (Finset.mem_insert_of_mem hj)
    exact cap_add_congr hT (hx i (Finset.mem_insert_self ..)) (Finset.sum_nonneg hxI)
      (hy i (Finset.mem_insert_self ..)) (Finset.sum_nonneg hyI) (agree i (Finset.mem_insert_self ..))
      (ih hxI hyI (fun j hj => agree j (Finset.mem_insert_of_mem hj)))

theorem cap_min (T x y : ℝ) : cap T (min x y) = min (cap T x) (cap T y) := by
  rcases le_total x y with h | h
  · have hcap : cap T x ≤ cap T y := min_le_min le_rfl h
    rw [min_eq_left h, min_eq_left hcap]
  · have hcap : cap T y ≤ cap T x := min_le_min le_rfl h
    rw [min_eq_right h, min_eq_right hcap]

theorem cap_min_congr {T x x' y y' : ℝ}
    (agreeX : cap T x = cap T x') (agreeY : cap T y = cap T y') :
    cap T (min x y) = cap T (min x' y') := by
  rw [cap_min T x y, cap_min T x' y', agreeX, agreeY]

theorem cap_weightedBit (T c : ℝ) (x : Bool) :
    cap T (c * MonotoneReal.bitValue x) = cap T (cap T c * MonotoneReal.bitValue x) := by
  cases x <;> simp [MonotoneReal.bitValue, cap_idem]

end PEqualNP.ResolutionCover.PathScale

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators

variable {V G : Type}

/-- A nonnegative affine operand in a circuit cut at its minima. -/
structure CutForm (V G : Type) where
  offset : ℝ
  raw : V → ℝ
  prior : G → ℝ
  offset_nonneg : 0 ≤ offset
  raw_nonneg : ∀ v, 0 ≤ raw v
  prior_nonneg : ∀ h, 0 ≤ prior h

noncomputable def CutForm.eval [Fintype V] [Fintype G] (F : CutForm V G)
    (x : V → Bool) (y : G → ℝ) : ℝ :=
  F.offset + (∑ v, F.raw v * MonotoneReal.bitValue (x v)) + ∑ h, F.prior h * y h

private theorem bit_nonneg (b : Bool) : 0 ≤ MonotoneReal.bitValue b := by
  cases b <;> simp [MonotoneReal.bitValue]

theorem CutForm.eval_nonneg [Fintype V] [Fintype G] (F : CutForm V G)
    (x : V → Bool) (y : G → ℝ) (available : ∀ h, 0 ≤ y h) : 0 ≤ F.eval x y :=
  add_nonneg (add_nonneg F.offset_nonneg
    (Finset.sum_nonneg fun v _ => mul_nonneg (F.raw_nonneg v) (bit_nonneg (x v))))
    (Finset.sum_nonneg fun h _ => mul_nonneg (F.prior_nonneg h) (available h))

def CutForm.rescalesBetween (F : CutForm V G) (factor : ℝ) (scale : G → ℝ) (ρ : ℝ) : Prop :=
  ∀ h, F.prior h = 0 ∨ 1 ≤ factor*F.prior h/scale h ∧ factor*F.prior h/scale h ≤ ρ

/-- Change units at the prior minima, and cap the raw Boolean weights and offset. -/
noncomputable def CutForm.rescaleCap (F : CutForm V G) (T factor : ℝ)
    (cutoff : 0 ≤ T) (unit : 0 ≤ factor) (scale : G → ℝ) (positive : ∀ h, 0 < scale h) :
    CutForm V G where
  offset := cap T (factor*F.offset)
  raw := fun v => cap T (factor*F.raw v)
  prior := fun h => factor*F.prior h/scale h
  offset_nonneg := le_min cutoff (mul_nonneg unit F.offset_nonneg)
  raw_nonneg := fun v => le_min cutoff (mul_nonneg unit (F.raw_nonneg v))
  prior_nonneg := fun h => div_nonneg (mul_nonneg unit (F.prior_nonneg h)) (positive h).le

/-- Boolean raw weights can be capped individually. The scaled prior
coefficients that are nonzero must be at least one so that a capped prior
value still saturates its contribution. -/
theorem CutForm.cap_rescale_eq [Fintype V] [Fintype G] (F : CutForm V G)
    (T factor ρ : ℝ) (cutoff : 0 ≤ T) (unit : 0 ≤ factor) (scale : G → ℝ)
    (positive : ∀ h, 0 < scale h) (weights : F.rescalesBetween factor scale ρ)
    (x : V → Bool) (y z : G → ℝ) (hy : ∀ h, 0 ≤ y h) (hz : ∀ h, 0 ≤ z h)
    (agree : ∀ h, cap T (scale h*y h) = cap T (z h)) :
    cap T (factor*F.eval x y) = cap T ((F.rescaleCap T factor cutoff unit scale positive).eval x z) := by
  let K := F.rescaleCap T factor cutoff unit scale positive
  have rawEq : cap T (∑ v, (factor*F.raw v)*MonotoneReal.bitValue (x v)) =
      cap T (∑ v, K.raw v*MonotoneReal.bitValue (x v)) := by
    refine cap_sum Finset.univ cutoff
      (fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg (x v)))
      (fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg (x v))) ?_
    intro v _
    exact cap_weightedBit T _ _
  have priorEq : cap T (∑ h, (factor*F.prior h)*y h) = cap T (∑ h, K.prior h*z h) := by
    refine cap_sum Finset.univ cutoff
      (fun h _ => mul_nonneg (mul_nonneg unit (F.prior_nonneg h)) (hy h))
      (fun h _ => mul_nonneg (K.prior_nonneg h) (hz h)) ?_
    intro h _
    rcases weights h with zero | ⟨gain, _⟩
    · simp [K, CutForm.rescaleCap, zero]
    · have cancellation : (factor*F.prior h)*y h = K.prior h*(scale h*y h) := by
        dsimp [K, CutForm.rescaleCap]
        field_simp [(positive h).ne']
      rw [cancellation]
      exact cap_mul_congr cutoff (mul_nonneg (positive h).le (hy h)) (hz h) gain (agree h)
  have offsetEq : cap T (factor*F.offset) = cap T K.offset := by
    simp [K, CutForm.rescaleCap, cap]
  unfold CutForm.eval
  simp only [mul_add, Finset.mul_sum, ← mul_assoc factor]
  apply cap_add_congr cutoff
  · exact add_nonneg (mul_nonneg unit F.offset_nonneg)
      (Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg (x v)))
  · exact Finset.sum_nonneg fun h _ => mul_nonneg (mul_nonneg unit (F.prior_nonneg h)) (hy h)
  · exact add_nonneg K.offset_nonneg
      (Finset.sum_nonneg fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg (x v)))
  · exact Finset.sum_nonneg fun h _ => mul_nonneg (K.prior_nonneg h) (hz h)
  · exact cap_add_congr cutoff (mul_nonneg unit F.offset_nonneg)
      (Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg unit (F.raw_nonneg v)) (bit_nonneg (x v)))
      K.offset_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (K.raw_nonneg v) (bit_nonneg (x v)))
      offsetEq rawEq
  · exact priorEq

end PEqualNP.ResolutionCover.PathScale

namespace PEqualNP.ResolutionCover.PathScale

variable {V : Type} {s : ℕ} {gates : Finset (Fin s)}

/-- A bipartite affine cut at each of the counted minima, in topological
order. Operands can read only earlier minima. -/
structure Diagram (V : Type) {s : ℕ} (gates : Finset (Fin s)) where
  left : ↥gates → CutForm V ↥gates
  right : ↥gates → CutForm V ↥gates
  output : CutForm V ↥gates

noncomputable def Diagram.gateValue [Fintype V] (D : Diagram V gates)
    (x : V → Bool) (g : ↥gates) : ℝ :=
  let prior := fun h : ↥gates =>
    if h.val.val < g.val.val then D.gateValue x h else 0
  min ((D.left g).eval x prior) ((D.right g).eval x prior)
termination_by g.val.val

noncomputable def Diagram.earlierValues [Fintype V] (D : Diagram V gates)
    (x : V → Bool) (g : ↥gates) (h : ↥gates) : ℝ :=
  if h.val.val < g.val.val then D.gateValue x h else 0

theorem Diagram.gateValue_eq [Fintype V] (D : Diagram V gates) (x : V → Bool) (g : ↥gates) :
    D.gateValue x g =
      min ((D.left g).eval x (D.earlierValues x g)) ((D.right g).eval x (D.earlierValues x g)) := by
  rw [gateValue]
  rfl

noncomputable def Diagram.eval [Fintype V] (D : Diagram V gates) (x : V → Bool) : ℝ :=
  D.output.eval x (D.gateValue x)

theorem Diagram.gateValue_nonneg [Fintype V] (D : Diagram V gates) (x : V → Bool)
    (g : ↥gates) : 0 ≤ D.gateValue x g := by
  rw [gateValue_eq]
  have available (h : ↥gates) : 0 ≤ D.earlierValues x g h := by
    unfold earlierValues
    split
    · rename_i earlier
      exact D.gateValue_nonneg x h
    · exact le_rfl
  exact le_min ((D.left g).eval_nonneg x _ available) ((D.right g).eval_nonneg x _ available)
termination_by g.val.val

theorem Diagram.earlierValues_nonneg [Fintype V] (D : Diagram V gates) (x : V → Bool)
    (g h : ↥gates) : 0 ≤ D.earlierValues x g h := by
  unfold earlierValues
  split
  · exact D.gateValue_nonneg x h
  · exact le_rfl

structure Diagram.Compatible (D : Diagram V gates) (scale : ↥gates → ℝ) (ρ : ℝ) : Prop where
  positive : ∀ h, 0 < scale h
  left : ∀ g, (D.left g).rescalesBetween (scale g) scale ρ
  right : ∀ g, (D.right g).rescalesBetween (scale g) scale ρ
  output : D.output.rescalesBetween 1 scale ρ

noncomputable def Diagram.rescaleCap (D : Diagram V gates) (T : ℝ) (cutoff : 0 ≤ T)
    (scale : ↥gates → ℝ) (positive : ∀ h, 0 < scale h) : Diagram V gates where
  left g := (D.left g).rescaleCap T (scale g) cutoff (positive g).le scale positive
  right g := (D.right g).rescaleCap T (scale g) cutoff (positive g).le scale positive
  output := D.output.rescaleCap T 1 cutoff zero_le_one scale positive

private theorem mul_min_nonneg_left {factor : ℝ} (nonneg : 0 ≤ factor) (x y : ℝ) :
    factor*min x y = min (factor*x) (factor*y) := by
  rcases le_total x y with order | order
  · rw [min_eq_left order, min_eq_left (mul_le_mul_of_nonneg_left order nonneg)]
  · rw [min_eq_right order, min_eq_right (mul_le_mul_of_nonneg_left order nonneg)]

/-- The normalization preserves the clipped output on every Boolean input.
The scale hypotheses concern only dependencies between computed minima. -/
theorem Diagram.cap_rescale_eq [Fintype V] (D : Diagram V gates) (T ρ : ℝ) (cutoff : 0 ≤ T)
    (scale : ↥gates → ℝ) (compat : D.Compatible scale ρ) (x : V → Bool) :
    cap T (D.eval x) = cap T ((D.rescaleCap T cutoff scale compat.positive).eval x) := by
  let K := D.rescaleCap T cutoff scale compat.positive
  have agrees : ∀ g : ↥gates, cap T (scale g * D.gateValue x g) = cap T (K.gateValue x g) := by
    suffices ∀ i : ℕ, ∀ g : ↥gates, g.val.val = i →
        cap T (scale g * D.gateValue x g) = cap T (K.gateValue x g) by
      exact fun g => this g.val.val g rfl
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro g index
      have earlier (h : ↥gates) :
          cap T (scale h * D.earlierValues x g h) = cap T (K.earlierValues x g h) := by
        by_cases seen : h.val.val < g.val.val
        · simpa only [earlierValues, ite_eq_left seen] using ih h.val.val (index ▸ seen) h rfl
        · simp only [earlierValues, ite_eq_right seen, mul_zero]
      rw [gateValue_eq D, gateValue_eq K, mul_min_nonneg_left (compat.positive g).le, cap_min, cap_min]
      have left := (D.left g).cap_rescale_eq T (scale g) ρ cutoff (compat.positive g).le
        scale compat.positive (compat.left g) x _ _ (D.earlierValues_nonneg x g)
        (K.earlierValues_nonneg x g) earlier
      have right := (D.right g).cap_rescale_eq T (scale g) ρ cutoff (compat.positive g).le
        scale compat.positive (compat.right g) x _ _ (D.earlierValues_nonneg x g)
        (K.earlierValues_nonneg x g) earlier
      exact congrArg₂ min left right
  change cap T (D.output.eval x (D.gateValue x)) =
    cap T ((D.output.rescaleCap T 1 cutoff zero_le_one scale compat.positive).eval x (K.gateValue x))
  simpa only [one_mul] using D.output.cap_rescale_eq T 1 ρ cutoff zero_le_one
    scale compat.positive compat.output x _ _ (D.gateValue_nonneg x) (K.gateValue_nonneg x) agrees

theorem Diagram.eval_rescale_eq_of_lt [Fintype V] (D : Diagram V gates) (T ρ : ℝ) (cutoff : 0 ≤ T)
    (scale : ↥gates → ℝ) (compat : D.Compatible scale ρ) (x : V → Bool) (small : D.eval x < T) :
    (D.rescaleCap T cutoff scale compat.positive).eval x = D.eval x := by
  have saturated := D.cap_rescale_eq T ρ cutoff scale compat x
  let K := D.rescaleCap T cutoff scale compat.positive
  have smallK : K.eval x ≤ T := by
    by_contra! large
    change min T (D.eval x) = min T (K.eval x) at saturated
    rw [min_eq_right small.le, min_eq_left large.le] at saturated
    exact (ne_of_lt small) saturated
  change min T (D.eval x) = min T (K.eval x) at saturated
  rw [min_eq_right small.le, min_eq_right smallK] at saturated
  exact saturated.symm

end PEqualNP.ResolutionCover.PathScale

namespace PEqualNP.ResolutionCover.PathScale

variable {V G : Type} {s : ℕ} {gates : Finset (Fin s)}

def CutForm.WeightsBounded (F : CutForm V G) (U : ℝ) : Prop :=
  F.offset ≤ U ∧ (∀ v, F.raw v ≤ U) ∧ (∀ h, F.prior h ≤ U)

theorem CutForm.rescaleCap_bounded (F : CutForm V G) (T factor ρ : ℝ)
    (cutoff : 0 ≤ T) (unit : 0 ≤ factor) (scale : G → ℝ) (positive : ∀ h, 0 < scale h)
    (weights : F.rescalesBetween factor scale ρ) :
    (F.rescaleCap T factor cutoff unit scale positive).WeightsBounded (max T ρ) := by
  refine ⟨(cap_le _ _).trans (le_max_left _ _),
    fun _ => (cap_le _ _).trans (le_max_left _ _), ?_⟩
  intro h
  change factor*F.prior h/scale h ≤ max T ρ
  rcases weights h with zero | ⟨_, capped⟩
  · simpa only [zero, mul_zero, zero_div] using cutoff.trans (le_max_left T ρ)
  · exact capped.trans (le_max_right _ _)

def Diagram.WeightsBounded (D : Diagram V gates) (U : ℝ) : Prop :=
  (∀ g, (D.left g).WeightsBounded U ∧ (D.right g).WeightsBounded U) ∧
    D.output.WeightsBounded U

theorem Diagram.rescaleCap_bounded (D : Diagram V gates) (T ρ : ℝ) (cutoff : 0 ≤ T)
    (scale : ↥gates → ℝ) (compat : D.Compatible scale ρ) :
    (D.rescaleCap T cutoff scale compat.positive).WeightsBounded (max T ρ) :=
  ⟨fun g => ⟨(D.left g).rescaleCap_bounded T (scale g) ρ cutoff (compat.positive g).le
      scale compat.positive (compat.left g),
    (D.right g).rescaleCap_bounded T (scale g) ρ cutoff (compat.positive g).le
      scale compat.positive (compat.right g)⟩,
    D.output.rescaleCap_bounded T 1 ρ cutoff zero_le_one scale compat.positive compat.output⟩

end PEqualNP.ResolutionCover.PathScale

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly child child_lt cutCoeff cutCoeff_nonneg cutCoeff_zero_of_later
  cutAffine_eq_of_known deficitSlack deficit_cutBias_zero deficit_nonlinear_shape)

variable {V : Type} {s : ℕ}

private theorem exists_deficit_operands (C : Circuit V s) (g : ↥C.deficit.nonlinearGates) :
    ∃ p : Fin g.val.val × Fin g.val.val, ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f),
      C.deficit.gates g.val = .nonlinear f mono p.1 p.2 := by
  have counted := (C.deficit.mem_nonlinearGates g.val).mp g.property
  cases gate : C.deficit.gates g.val with
  | input i => simp [AffineMonotone.Circuit.isNonlinear, gate] at counted
  | affine bias weight nonneg => simp [AffineMonotone.Circuit.isNonlinear, gate] at counted
  | nonlinear f mono l r => exact ⟨(l, r), f, mono, rfl⟩

noncomputable def deficitOperands (C : Circuit V s) (g : ↥C.deficit.nonlinearGates) :
    Fin g.val.val × Fin g.val.val := Classical.choose (exists_deficit_operands C g)

theorem deficitOperands_shape (C : Circuit V s) (g : ↥C.deficit.nonlinearGates) :
    ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f),
      C.deficit.gates g.val = .nonlinear f mono (deficitOperands C g).1 (deficitOperands C g).2 :=
  Classical.choose_spec (exists_deficit_operands C g)

private theorem deficitOperands_nonneg (C : Circuit V s) (maxOnly : MaxOnly C)
    (g : ↥C.deficit.nonlinearGates) :
    0 ≤ deficitSlack C g.val (deficitOperands C g).1 ∧
      0 ≤ deficitSlack C g.val (deficitOperands C g).2 := by
  obtain ⟨f, mono, shape⟩ := deficitOperands_shape C g
  obtain ⟨_, left, right, _⟩ := deficit_nonlinear_shape C maxOnly g.val shape
  exact ⟨left, right⟩

noncomputable def deficitCut (C : Circuit V s) (u : Fin s) (offset : ℝ) (nonneg : 0 ≤ offset) :
    CutForm V ↥C.deficit.nonlinearGates where
  offset := offset
  raw v := cutCoeff C.deficit u (.inl v)
  prior g := cutCoeff C.deficit u (.inr g)
  offset_nonneg := nonneg
  raw_nonneg v := cutCoeff_nonneg C.deficit u (.inl v)
  prior_nonneg g := cutCoeff_nonneg C.deficit u (.inr g)

/-- Cut the deficit circuit at each minimum, incorporating its two shifts into
the corresponding operand cuts. -/
noncomputable def deficitDiagram (C : Circuit V s) (maxOnly : MaxOnly C) :
    Diagram V C.deficit.nonlinearGates where
  left g := deficitCut C (child g.val (deficitOperands C g).1)
    (deficitSlack C g.val (deficitOperands C g).1) (deficitOperands_nonneg C maxOnly g).1
  right g := deficitCut C (child g.val (deficitOperands C g).2)
    (deficitSlack C g.val (deficitOperands C g).2) (deficitOperands_nonneg C maxOnly g).2
  output := deficitCut C C.deficit.output 0 le_rfl

theorem deficitDiagram_prior_zero_of_not_lt (C : Circuit V s) (maxOnly : MaxOnly C)
    (g h : ↥C.deficit.nonlinearGates) (later : ¬ h.val.val < g.val.val) :
    ((deficitDiagram C maxOnly).left g).prior h = 0 ∧
      ((deficitDiagram C maxOnly).right g).prior h = 0 :=
  ⟨cutCoeff_zero_of_later C.deficit _ h ((child_lt g.val _).trans_le (Nat.le_of_not_lt later)),
    cutCoeff_zero_of_later C.deficit _ h ((child_lt g.val _).trans_le (Nat.le_of_not_lt later))⟩

theorem deficitCut_eval_of_known [Fintype V] (C : Circuit V s) (u : Fin s)
    (offset : ℝ) (nonneg : 0 ≤ offset) (x : V → Bool) (y : ↥C.deficit.nonlinearGates → ℝ)
    (known : ∀ h : ↥C.deficit.nonlinearGates, h.val.val ≤ u.val →
      y h = AffineMonotone.eval C.deficit (MonotoneReal.binary x) h.val) :
    (deficitCut C u offset nonneg).eval x y =
      AffineMonotone.eval C.deficit (MonotoneReal.binary x) u + offset := by
  let env : AffineMonotone.CutInputs C.deficit → ℝ := Sum.elim (MonotoneReal.binary x) y
  have cut := cutAffine_eq_of_known C.deficit u (MonotoneReal.binary x) env (fun _ => rfl) known
  rw [deficit_cutBias_zero C u, zero_add, Fintype.sum_sum_type] at cut
  unfold CutForm.eval
  rw [add_assoc, add_comm ((deficitCut C u offset nonneg).offset)]
  exact congrArg (fun z : ℝ => z + offset) cut

theorem gateValue_deficitDiagram [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C)
    (x : V → Bool) (g : ↥C.deficit.nonlinearGates) :
    (deficitDiagram C maxOnly).gateValue x g =
      AffineMonotone.eval C.deficit (MonotoneReal.binary x) g.val := by
  let D := deficitDiagram C maxOnly
  have known (p : Fin g.val.val) (h : ↥C.deficit.nonlinearGates)
      (before : h.val.val ≤ (child g.val p).val) :
      D.earlierValues x g h = AffineMonotone.eval C.deficit (MonotoneReal.binary x) h.val := by
    have earlier := before.trans_lt (child_lt g.val p)
    rw [Diagram.earlierValues, ite_eq_left earlier]
    exact gateValue_deficitDiagram C maxOnly x h
  obtain ⟨f, mono, shape⟩ := deficitOperands_shape C g
  have formula := (deficit_nonlinear_shape C maxOnly g.val shape).1
  rw [Diagram.gateValue_eq, AffineMonotone.eval, shape]
  change _ = f (_, _)
  rw [formula]
  exact congrArg₂ min
    (deficitCut_eval_of_known C _ _ _ x _ (known (deficitOperands C g).1))
    (deficitCut_eval_of_known C _ _ _ x _ (known (deficitOperands C g).2))
termination_by g.val.val
decreasing_by exact earlier

theorem eval_deficitDiagram [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C) (x : V → Bool) :
    (deficitDiagram C maxOnly).eval x =
      AffineMonotone.eval C.deficit (MonotoneReal.binary x) C.deficit.output := by
  change (deficitCut C C.deficit.output 0 le_rfl).eval x ((deficitDiagram C maxOnly).gateValue x) = _
  simpa only [add_zero] using deficitCut_eval_of_known C C.deficit.output 0 le_rfl
    x ((deficitDiagram C maxOnly).gateValue x) (fun h _ => gateValue_deficitDiagram C maxOnly x h)

end PEqualNP.ResolutionCover.PathScale

namespace PEqualNP.ResolutionCover.PathScale

variable {V : Type} {s : ℕ} {gates : Finset (Fin s)}

/-- Product sets for the positive dependency paths from each minimum to the output. -/
structure ProductCover (D : Diagram V gates) where
  products : ↥gates → Finset ℝ
  nonempty : ∀ h, (products h).Nonempty
  positive : ∀ h p, p ∈ products h → 0 < p
  output_mem : ∀ h, 0 < D.output.prior h → D.output.prior h ∈ products h
  left_mem : ∀ g h, 0 < (D.left g).prior h →
    ∀ p ∈ products g, (D.left g).prior h * p ∈ products h
  right_mem : ∀ g h, 0 < (D.right g).prior h →
    ∀ p ∈ products g, (D.right g).prior h * p ∈ products h

variable {D : Diagram V gates}

noncomputable def ProductCover.minimumScale (P : ProductCover D) (h : ↥gates) : ℝ :=
  (P.products h).min' (P.nonempty h)

theorem ProductCover.minimumScale_mem (P : ProductCover D) (h : ↥gates) :
    P.minimumScale h ∈ P.products h :=
  Finset.min'_mem _ _

theorem ProductCover.minimumScale_pos (P : ProductCover D) (h : ↥gates) :
    0 < P.minimumScale h :=
  P.positive h _ (P.minimumScale_mem h)

theorem ProductCover.minimumScale_le (P : ProductCover D) (h : ↥gates) {p : ℝ}
    (member : p ∈ P.products h) : P.minimumScale h ≤ p :=
  Finset.min'_le _ _ member

private theorem ProductCover.ratio_bounds (P : ProductCover D) {ρ : ℝ}
    (spread : ∀ h p, p ∈ P.products h → p ≤ ρ * P.minimumScale h)
    (h : ↥gates) {p : ℝ} (member : p ∈ P.products h) :
    1 ≤ p / P.minimumScale h ∧ p / P.minimumScale h ≤ ρ := by
  have positive := P.minimumScale_pos h
  exact ⟨(le_div_iff₀ positive).mpr (by simpa only [one_mul] using P.minimumScale_le h member),
    (div_le_iff₀ positive).mpr (spread h p member)⟩

/-- Scaling each gate by its minimum path product normalizes each positive edge
into the interval from one to the maximum allowed path-product ratio. -/
theorem ProductCover.compatible (P : ProductCover D) (ρ : ℝ)
    (spread : ∀ h p, p ∈ P.products h → p ≤ ρ * P.minimumScale h) :
    D.Compatible P.minimumScale ρ := by
  refine ⟨P.minimumScale_pos, ?_, ?_, ?_⟩
  · intro g h
    rcases eq_or_lt_of_le ((D.left g).prior_nonneg h) with zero | positive
    · exact Or.inl zero.symm
    · refine Or.inr (P.ratio_bounds spread h ?_)
      simpa only [mul_comm] using P.left_mem g h positive _ (P.minimumScale_mem g)
  · intro g h
    rcases eq_or_lt_of_le ((D.right g).prior_nonneg h) with zero | positive
    · exact Or.inl zero.symm
    · refine Or.inr (P.ratio_bounds spread h ?_)
      simpa only [mul_comm] using P.right_mem g h positive _ (P.minimumScale_mem g)
  · intro h
    rcases eq_or_lt_of_le (D.output.prior_nonneg h) with zero | positive
    · exact Or.inl zero.symm
    · exact Or.inr (by
        simpa only [one_mul] using P.ratio_bounds spread h (P.output_mem h positive))

end PEqualNP.ResolutionCover.PathScale

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval baseline)
open Assignment (Input Approximates score)

variable {s : ℕ}

private theorem binary_assignment_deficit_lt_twice (n : ℕ) (npos : 0 < n)
    (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ) (accuracy : ε ≤ (n : ℝ)/8)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε) (x : Input n 1 → Bool) :
    (deficitDiagram C maxOnly).eval x < 2*(n : ℝ) := by
  let w : Input n 1 → ℝ := MonotoneReal.binary (fun i => !(x i))
  have binary (i : Input n 1) : w i = 0 ∨ w i = 1 := by
    cases h : x i <;> simp [w, MonotoneReal.binary, MonotoneReal.bitValue, h]
  have nonnegative (i : Input n 1) : 0 ≤ w i := by
    rcases binary i with zero | one
    · simp [zero]
    · simp [one]
  let P : Fin 1 → Equiv.Perm (Fin n) := fun _ => Equiv.refl _
  have scoreNonneg : 0 ≤ score w P := by
    unfold score
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nonnegative _
  have lower : score w P ≤ eval C w C.output + ε := (approx w binary).1 P
  have baselineUpper : baseline C C.output ≤ (n : ℝ)+ε := by
    obtain ⟨Q, bound⟩ := (approx (fun _ => 1) (fun _ => Or.inr rfl)).2
    simpa [baseline, score, nsmul_eq_mul] using bound
  have complementary : MonotoneReal.binary x = fun i => 1-w i := by
    funext i
    cases h : x i <;> norm_num [w, MonotoneReal.binary, MonotoneReal.bitValue, h]
  have exactValue : (deficitDiagram C maxOnly).eval x = baseline C C.output - eval C w C.output := by
    rw [eval_deficitDiagram C maxOnly x, complementary]
    exact AffineMonotone.eval_deficit C maxOnly w C.output
  have sizePositive : 0 < (n : ℝ) := by exact_mod_cast npos
  rw [exactValue]
  linarith only [sizePositive, accuracy, baselineUpper, lower, scoreNonneg]

/-- A path-product spread bound permits exact coefficient normalization on the
whole binary assignment cube, with the original number of counted minima. -/
theorem binary_assignment_bounded_path_normalization (n : ℕ) (npos : 0 < n)
    (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ) (accuracy : ε ≤ (n : ℝ)/8)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (paths : ProductCover (deficitDiagram C maxOnly)) (ρ : ℝ)
    (spread : ∀ h p, p ∈ paths.products h → p ≤ ρ * paths.minimumScale h) :
    ∃ K : Diagram (Input n 1) C.deficit.nonlinearGates,
      K.WeightsBounded (max (2*(n : ℝ)) ρ) ∧
      ∀ x, K.eval x = (deficitDiagram C maxOnly).eval x := by
  let D := deficitDiagram C maxOnly
  let compat := paths.compatible ρ spread
  have cutoff : 0 ≤ 2*(n : ℝ) := by positivity
  refine ⟨D.rescaleCap (2*(n : ℝ)) cutoff paths.minimumScale compat.positive,
    D.rescaleCap_bounded _ ρ cutoff paths.minimumScale compat, ?_⟩
  intro x
  exact D.eval_rescale_eq_of_lt _ ρ cutoff paths.minimumScale compat x
    (binary_assignment_deficit_lt_twice n npos C maxOnly ε accuracy approx x)

end PEqualNP.ResolutionCover.PathScale
