import QuantizedNegationMatchingLowerBound

/-!
# Constant relative error with geometrically scaled positive weights

A fixed board is formed from r copies of the marked partite board.
All weights have baseline one. On each copy j the increase at a
marked row is H*2^j, where H is the total number of selected rows.
The upper weight is fixed for each row before choosing any input.
The monotone chain turns on marks copy by copy.

Let I count the intersecting list pairs. With copy j active, the
positive score is H plus I times the sum of scales through j.
A list-colored input loses at least c times the active scale.
The sum of earlier scales and the active scale is at most twice the
active scale, and H is at most the active scale. With I ≤ 28*c the
relative error 1/200 leaves a strict score gap in every interval.

Thus r copies suffice at constant relative error whenever the
complement budget permits pinning on r adjacent intervals. This
includes one real complement with at most r levels, b Boolean NOT
gates at arbitrary depth when 2^b ≤ r, or any layered precision
budget with product_i(p_i+1) ≤ r. The separator budget is
2*(g+1)*(u+g+1)+2*u+2. The affine input prefix adds the last 2*u+2
vertices together with the threshold.

For T triples, the integer weights are at most 1+T*2^r. Each fits
in r+floor(log₂(T+1))+1 bits. There are also just two predetermined
choices per row. The conclusion therefore holds on the smaller
domain described by one choice bit per row, as well as for
approximators and precision budgets valid on the whole integer range.

## Application

For the expanding four-palette lists, take m = Θ(c log c) and
h = floor(log₂(c)/2). The base board has at most
O(c^(7/2)*(log c)^2) triples, and the external lower bound
L = 2^Ω(c) follows from de Rezende and Vinyals, Theorems 11 and 28
and Lemma 20 (https://doi.org/10.4230/LIPIcs.CCC.2025.36).

Taking r = 2^floor(log₂(c)) gives logarithmic incidence girth and
2^Ω(T^(2/9)/(log T)^(4/9)) counted gates at error 1/200.
A single real complement may have r = Θ(c) values. Alternatively
the class allows floor(log₂(c)) Boolean complement gates.

Taking r = 2^floor(c/log₂(c)) gives c = Θ(log T*log log T) and
2^Ω(log T*log log T) counted gates at the same relative error.
The budget r for a sole real complement is at least a constant
times T/((log T)^(7/2)*(log log T)^(11/2)). Equivalently, the
Boolean count is log₂ T-O(log log T) with no nesting restriction.
Incidence girth is Ω(log log T), and even the full binary writing
of all weights takes O(T^2) bits since r ≤ T. Lean checks the
finite board, weights, transfer, and bit-length inequality.
-/

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)

/-- Each coordinate is an integer between one and the stated inclusive ceiling. -/
def PositiveIntegerWeights {V : Type} (limit : ℕ) (w : V → ℝ) : Prop :=
  ∀ t, ∃ z : ℕ, 1 ≤ z ∧ z ≤ limit ∧ w t = (z : ℝ)

/-- The two available positive integer weights can differ by row. -/
def TwoPositiveWeights {V : Type} (span : V → ℕ) (w : V → ℝ) : Prop :=
  ∀ t, w t = 1 ∨ w t = 1+(span t : ℝ)

theorem two_positive_weights_integer {V : Type} (span : V → ℕ) (limit : ℕ)
    (within : ∀ t, 1+span t ≤ limit) (w : V → ℝ)
    (choices : TwoPositiveWeights span w) : PositiveIntegerWeights limit w := by
  intro t
  rcases choices t with base | increased
  · exact ⟨1,le_rfl,(Nat.le_add_right 1 (span t)).trans (within t),by simpa using base⟩
  · exact ⟨1+span t,Nat.le_add_right 1 (span t),within t,by simpa only [Nat.cast_add, Nat.cast_one] using increased⟩

def RelativeApproximatesOn (B : Finset Triple) (legal : (↥B → ℝ) → Prop)
    (F : (↥B → ℝ) → ℝ) (η : ℝ) : Prop :=
  ∀ w, legal w →
    (∀ b, Satisfies b (perfectCNF B) → (1-η)*weightedScore w (point b) ≤ F w) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ (1+η)*weightedScore w (point b)

abbrev PositiveRelativeApproximates (B : Finset Triple) (limit : ℕ)
    (F : (↥B → ℝ) → ℝ) (η : ℝ) : Prop :=
  RelativeApproximatesOn B (PositiveIntegerWeights limit) F η

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.ResolutionCover.InternalNot

variable {V : Type} {s d : ℕ}

/-- Layer budgets apply to complement ranges on the specified input domain. -/
def Circuit.QuantizedOn (C : Circuit V s) (legal : (V → ℝ) → Prop) (cap : Fin d → ℕ) : Prop :=
  ∃ levels : Fin s → Finset ℝ, C.respectsLevelBudget levels cap ∧
    ∀ w, legal w → ∀ g ∈ C.notGates, eval C w g ∈ levels g

theorem quantized_on_of_single (C : Circuit V s) (legal : (V → ℝ) → Prop) (gate : Fin s)
    (sole : C.notGates = {gate}) (allowed : Finset ℝ) (K : ℕ)
    (few : allowed.card ≤ K) (atGate : ∀ w, legal w → eval C w gate ∈ allowed) :
    C.QuantizedOn legal (fun _ : Fin 1 => K-1) := by
  classical
  refine ⟨fun _ => allowed, ⟨?_,?_⟩, ?_⟩
  · intro g _
    simpa only [sole, Finset.card_singleton] using wireNotDepth_le_notCount C g
  · intro i
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ 1*(allowed.card-1) := by
        apply Nat.mul_le_mul_right
        exact (Finset.card_filter_le _ _).trans (by rw [sole, Finset.card_singleton])
      _ ≤ _ := by rw [Nat.one_mul]; exact Nat.sub_le_sub_right few 1
  · intro w admissible g neg
    have unique : g = gate := by simpa only [sole, Finset.mem_singleton] using neg
    simpa only [unique] using atGate w admissible

/-- Either the total Boolean NOT count or the layer capacities suffice to
find a constant interval on every legal monotone chain of this length. -/
def Circuit.IntervalBudget (C : Circuit V s) (legal : (V → ℝ) → Prop) (r : ℕ) : Prop :=
  ((∀ w, legal w → ∀ g ∈ C.notGates, eval C w g = 0 ∨ eval C w g = 1) ∧
    2^C.notGates.card ≤ r) ∨
  ∃ (depth : ℕ) (cap : Fin depth → ℕ),
    C.QuantizedOn legal cap ∧ (∏ i, (cap i+1)) ≤ r

theorem interval_budget_of_boolean (C : Circuit V s) (legal : (V → ℝ) → Prop) (b : ℕ)
    (bits : ∀ w, legal w → ∀ g ∈ C.notGates, eval C w g = 0 ∨ eval C w g = 1)
    (few : C.notGates.card ≤ b) : C.IntervalBudget legal (2^b) :=
  Or.inl ⟨bits, Nat.pow_le_pow_right (by decide) few⟩

theorem interval_budget_of_single (C : Circuit V s) (legal : (V → ℝ) → Prop) (gate : Fin s)
    (sole : C.notGates = {gate}) (allowed : Finset ℝ) (K : ℕ) (KPos : 0 < K)
    (few : allowed.card ≤ K) (atGate : ∀ w, legal w → eval C w gate ∈ allowed) :
    C.IntervalBudget legal K := by
  refine Or.inr ⟨1,fun _ : Fin 1 => K-1,quantized_on_of_single C legal gate sole allowed K few atGate,?_⟩
  have width : K-1+1 = K := Nat.sub_add_cancel KPos
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, width, le_refl]

theorem exists_pinned_legal_box {r : ℕ} (C : Circuit V s) (legal : (V → ℝ) → Prop)
    (budget : C.IntervalBudget legal r) (endpoints : Fin (r+1) → V → ℝ)
    (ordered : Monotone endpoints) (admissible : ∀ i, legal (endpoints i)) :
    ∃ (i : Fin r) (D : AffineMonotone.Circuit V s),
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w, endpoints i.castSucc ≤ w → w ≤ endpoints i.succ →
        ∀ g, AffineMonotone.eval D w g = eval C w g := by
  rcases budget with ⟨bits,enough⟩ | ⟨_,cap,⟨levels,capOK,values⟩,enough⟩
  · exact exists_pinned_box C endpoints ordered (fun i => bits _ (admissible i)) enough
  · exact exists_pinned_quantized_box C endpoints ordered levels cap capOK
      (fun i => values _ (admissible i)) enough

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.ResolutionCover.MonotoneReal

variable {U : Type} {t : ℕ}

/-- Compose every input with the same increasing affine map. Reflection
of the old circuit lets us reuse the shifted-input prefix construction. -/
theorem affine_shift_input_real [Fintype U] (D : Circuit U t) (b scale : ℝ)
    (scaleNonneg : 0 ≤ scale) :
    ∃ (v : ℕ) (E : Circuit U v), v ≤ t + 2*Fintype.card U + 1 ∧
      ∀ w : U → ℝ, E.eval w E.output = D.eval (fun i => b+scale*w i) D.output := by
  obtain ⟨v,E,size,same⟩ := reflect_shifted_input_real D.reflect (-b-scale) scale scaleNonneg
  refine ⟨v,E,size,fun w => ?_⟩
  rw [same w, eval_reflect, neg_neg]
  have samples : (fun i => -((-b-scale)+scale*(1-w i))) = fun i => b+scale*w i := by
    funext i
    ring
  rw [samples]
  rfl

end PEqualNP.ResolutionCover.MonotoneReal

namespace PEqualNP.SparsePartite.Collision

open scoped BigOperators

variable {r : ℕ}

/-- The copy at position `j` receives a scale that doubles with its position. -/
def positiveCopyScale (H : ℕ) (j : Fin r) : ℕ := H*2^j.val

theorem positiveCopyScale_pos (H : ℕ) (j : Fin r) (hPos : 0 < H) :
    0 < positiveCopyScale H j :=
  Nat.mul_pos hPos (Nat.two_pow_pos _)

theorem positiveCopyScale_le (H : ℕ) (j : Fin r) :
    positiveCopyScale H j ≤ H*2^r :=
  Nat.mul_le_mul_left H (Nat.pow_le_pow_right (by decide : 0 < 2) j.isLt.le)

theorem le_positiveCopyScale (H : ℕ) (j : Fin r) : H ≤ positiveCopyScale H j := by
  have unit : 1 ≤ (2 : ℕ)^j.val := Nat.succ_le_of_lt (Nat.two_pow_pos _)
  simpa only [positiveCopyScale, Nat.mul_one] using Nat.mul_le_mul_left H unit

@[simp] theorem positiveCopyScale_cast (H : ℕ) (j : Fin r) :
    (positiveCopyScale H j : ℝ) = (H : ℝ)*(2 : ℝ)^j.val := by
  simp [positiveCopyScale]

noncomputable def scaledPrefixMass (H I : ℕ) (j : Fin r) : ℝ :=
  (H : ℝ)+(I : ℝ)*∑ i : Fin r, if i.val ≤ j.val then (positiveCopyScale H i : ℝ) else 0

private theorem sum_range_two (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 : ℝ)^i) = (2 : ℝ)^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem prefix_scale_sum (H : ℕ) (j : Fin r) :
    (∑ i : Fin r, if i.val ≤ j.val then (positiveCopyScale H i : ℝ) else 0) =
      (H : ℝ)*((2 : ℝ)^(j.val+1)-1) := by
  have range : (Finset.range r).filter (fun i => i ≤ j.val) = Finset.range (j.val+1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun member => Nat.lt_succ_of_le member.2
    · exact fun member => ⟨member.trans_le (Nat.succ_le_of_lt j.isLt), Nat.le_of_lt_succ member⟩
  simp only [positiveCopyScale_cast]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i ≤ j.val then (H : ℝ)*(2 : ℝ)^i else 0)]
  rw [← Finset.sum_filter, range, ← Finset.mul_sum, sum_range_two]

theorem prefix_scale_sum_le (H : ℕ) (j : Fin r) :
    (∑ i : Fin r, if i.val ≤ j.val then (positiveCopyScale H i : ℝ) else 0) ≤
      2*(positiveCopyScale H j : ℝ) := by
  rw [prefix_scale_sum, positiveCopyScale_cast, pow_succ]
  calc
    _ ≤ (H : ℝ)*((2 : ℝ)^j.val*2) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem scaledPrefixMass_margin (H I c : ℕ) (j : Fin r) (hPos : 0 < H) (cPos : 0 < c)
    (small : I ≤ 28*c) :
    2*(1/200 : ℝ)*scaledPrefixMass H I j < (positiveCopyScale H j : ℝ)*(c : ℝ) := by
  let active : ℝ := (positiveCopyScale H j : ℝ)
  have activePos : 0 < active := by
    change 0 < (positiveCopyScale H j : ℝ)
    exact_mod_cast positiveCopyScale_pos H j hPos
  have initial : (H : ℝ) ≤ active := by
    change (H : ℝ) ≤ (positiveCopyScale H j : ℝ)
    exact_mod_cast le_positiveCopyScale H j
  have one : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c from cPos)
  have cap : (I : ℝ) ≤ 28*(c : ℝ) := by exact_mod_cast small
  have mass : scaledPrefixMass H I j ≤ (1+56*(c : ℝ))*active := by
    have penalty := mul_le_mul_of_nonneg_left (prefix_scale_sum_le H j)
      (Nat.cast_nonneg I : (0 : ℝ) ≤ (I : ℝ))
    have term := mul_le_mul_of_nonneg_right cap (mul_nonneg (by norm_num) activePos.le :
      0 ≤ 2*active)
    unfold scaledPrefixMass
    calc
      _ ≤ active + (28*(c : ℝ))*(2*active) := add_le_add initial (penalty.trans term)
      _ = _ := by ring
  calc
    _ ≤ 2*(1/200 : ℝ)*((1+56*(c : ℝ))*active) :=
      mul_le_mul_of_nonneg_left mass (by norm_num)
    _ = (2*(1/200 : ℝ)*(1+56*(c : ℝ)))*active := by ring
    _ < _ := by
      change (2*(1/200 : ℝ)*(1+56*(c : ℝ)))*active < active*(c : ℝ)
      rw [mul_comm active (c : ℝ)]
      exact mul_lt_mul_of_pos_right (by linarith only [one]) activePos

theorem positive_weight_bit_bound (T r : ℕ) :
    1+T*2^r < 2^(r+Nat.log2 (T+1)+1) := by
  have powerPos := Nat.two_pow_pos r
  have logBound : T+1 < 2^(Nat.log2 (T+1)+1) :=
    (Nat.log2_lt (by omega : T+1 ≠ 0)).mp (Nat.lt_succ_self _)
  calc
    _ ≤ (T+1)*2^r := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ < 2^(Nat.log2 (T+1)+1)*2^r := Nat.mul_lt_mul_of_pos_right logBound powerPos
    _ = _ := by rw [← pow_add]; congr 1; omega

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open PerfectCover (matchingCopies copyRows)
open MonotoneReal (binary)
open BinaryWeights (PositiveIntegerWeights markedZeroProjection)

variable {k c m h : ℕ} {N : Fin k → Finset (Fin c)}

noncomputable def compactMarkWeight (B : PartiteMarkedBoard (pairs N m) h)
    (x : Test N m → Bool) (t : ↥B.board) : ℝ :=
  (markedZeroProjection B.mark t).elim id (binary x)

/-- The difference between the two legal weights at a row is fixed by its copy. -/
noncomputable def positiveSpan (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (t : ↥(matchingCopies r B.board)) : ℕ :=
  positiveCopyScale (r*B.q) ((copyRows r B.board).symm t).1

private noncomputable def positiveRowWeight (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (t : ↥(matchingCopies r B.board)) (z : ℝ) : ℝ :=
  1 + (positiveSpan B r t : ℝ)*z

/-- Scale each marked prefix weight by its copy's span and add the baseline one. -/
noncomputable def positivePrefixWeight (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin (r+1)) (t : ↥(matchingCopies r B.board)) : ℝ :=
  positiveRowWeight B r t (copyPrefixWeight B r j t)

/-- The constants use their own copy's span. Test inputs remain in the active copy. -/
noncomputable def positiveActiveWires (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin r) (t : ↥(matchingCopies r B.board)) : ℝ ⊕ Test N m :=
  (copyActiveWires B r j.castSucc j.succ t).map (positiveRowWeight B r t) id

noncomputable def positiveActiveWeight (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin r) (x : Test N m → Bool) (t : ↥(matchingCopies r B.board)) : ℝ :=
  (positiveActiveWires B r j t).elim id (fun e => 1 + (positiveCopyScale (r*B.q) j : ℝ)*binary x e)

private theorem positiveActiveWeight_scaled (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin r) (x : Test N m → Bool) (t : ↥(matchingCopies r B.board)) :
    positiveActiveWeight B r j x t = positiveRowWeight B r t (copyActiveWeight B r j.castSucc j.succ x t) := by
  cases wire : copyActiveWires B r j.castSucc j.succ t with
  | inl z =>
    simp only [positiveActiveWeight, positiveActiveWires, copyActiveWeight, wire,
      Sum.map_inl, Sum.elim_inl, id_eq]
  | inr e =>
    have atCopy : ((copyRows r B.board).symm t).1 = j := by
      have isVariable := wire
      simp only [copyActiveWires, Fin.val_castSucc, Fin.val_succ] at isVariable
      split at isVariable
      · cases isVariable
      · rename_i notEarlier
        split at isVariable
        · rename_i within
          apply Fin.ext
          omega
        · cases isVariable
    simp only [positiveActiveWeight, positiveActiveWires, copyActiveWeight, wire,
      Sum.map_inr, Sum.elim_inr, id_eq, positiveRowWeight, positiveSpan, atCopy]

theorem positiveActiveWeight_at (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin r) (x : Test N m → Bool) (i : Fin r) (t : ↥B.board) :
    positiveActiveWeight B r j x (copyRows r B.board (i,t)) =
      if i.val < j.val then 1 + (positiveCopyScale (r*B.q) i : ℝ)*compactMarkWeight B (fun _ => true) t
      else if i = j then 1 + (positiveCopyScale (r*B.q) i : ℝ)*compactMarkWeight B x t else 1 := by
  rw [positiveActiveWeight_scaled]
  simp only [positiveRowWeight, positiveSpan, copyActiveWeight, copyActiveWires,
    Equiv.symm_apply_apply, Fin.val_castSucc, Fin.val_succ]
  by_cases earlier : i.val < j.val
  · simp only [ite_eq_left earlier, Sum.elim_inl, id_eq]
    rfl
  · by_cases within : i.val < j.val+1
    · have same : i = j := Fin.ext (by omega)
      simp only [ite_eq_right earlier, ite_eq_left within, ite_eq_left same]
      rfl
    · have different : i ≠ j := fun same => within (by simpa only [same] using Nat.lt_succ_self j.val)
      simp only [ite_eq_right earlier, ite_eq_right within, ite_eq_right different,
        Sum.elim_inl, id_eq, mul_zero, add_zero]

private theorem positiveRowWeight_mono (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (t : ↥(matchingCopies r B.board)) : Monotone (positiveRowWeight B r t) :=
  fun _ _ le => add_le_add le_rfl (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))

theorem positivePrefixWeight_mono (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) :
    Monotone (positivePrefixWeight B r) := by
  intro lo hi ordered t
  exact positiveRowWeight_mono B r t (copyPrefixWeight_mono B r ordered t)

theorem positiveActiveWeight_between (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin r) (x : Test N m → Bool) :
    positivePrefixWeight B r j.castSucc ≤ positiveActiveWeight B r j x ∧
      positiveActiveWeight B r j x ≤ positivePrefixWeight B r j.succ := by
  have ordered : j.castSucc ≤ j.succ := by
    change j.val ≤ j.val+1
    omega
  obtain ⟨lower, upper⟩ := copyActiveWeight_between B r j.castSucc j.succ ordered x
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [positiveActiveWeight_scaled]
    exact positiveRowWeight_mono B r t (lower t)
  · rw [positiveActiveWeight_scaled]
    exact positiveRowWeight_mono B r t (upper t)

private theorem positiveRowWeight_levels (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (t : ↥(matchingCopies r B.board)) (z : ℝ) (bit : z = 0 ∨ z = 1) :
    positiveRowWeight B r t z = 1 ∨ positiveRowWeight B r t z = 1+(positiveSpan B r t : ℝ) := by
  rcases bit with rfl | rfl
  · exact Or.inl (by simp [positiveRowWeight])
  · exact Or.inr (by simp [positiveRowWeight])

theorem positivePrefixWeight_levels (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin (r+1)) (t : ↥(matchingCopies r B.board)) :
    positivePrefixWeight B r j t = 1 ∨ positivePrefixWeight B r j t = 1+(positiveSpan B r t : ℝ) :=
  positiveRowWeight_levels B r t _ (copyPrefixWeight_binary B r j t)

theorem positiveActiveWeight_levels (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin r) (x : Test N m → Bool) (t : ↥(matchingCopies r B.board)) :
    positiveActiveWeight B r j x t = 1 ∨ positiveActiveWeight B r j x t = 1+(positiveSpan B r t : ℝ) := by
  rw [positiveActiveWeight_scaled]
  exact positiveRowWeight_levels B r t _ (copyActiveWeight_binary B r j.castSucc j.succ x t)

private theorem positiveWeights_legal_of_levels (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (w : ↥(matchingCopies r B.board) → ℝ) (limit : ℕ) (top : 1+(r*B.q)*2^r ≤ limit)
    (levels : ∀ t, w t = 1 ∨ w t = 1+(positiveSpan B r t : ℝ)) : PositiveIntegerWeights limit w := by
  intro t
  have span : positiveSpan B r t ≤ (r*B.q)*2^r := positiveCopyScale_le (r*B.q) _
  have ceiling : 1+positiveSpan B r t ≤ limit := (Nat.add_le_add_left span 1).trans top
  rcases levels t with low | high
  · refine ⟨1, le_rfl, by omega, ?_⟩
    simpa only [Nat.cast_one] using low
  · refine ⟨1+positiveSpan B r t, by omega, ceiling, ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one] using high

theorem positivePrefixWeight_legal (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin (r+1)) (limit : ℕ) (top : 1+(r*B.q)*2^r ≤ limit) :
    PositiveIntegerWeights limit (positivePrefixWeight B r j) :=
  positiveWeights_legal_of_levels B r _ limit top (positivePrefixWeight_levels B r j)

theorem positiveActiveWeight_legal (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin r) (x : Test N m → Bool) (limit : ℕ) (top : 1+(r*B.q)*2^r ≤ limit) :
    PositiveIntegerWeights limit (positiveActiveWeight B r j x) :=
  positiveWeights_legal_of_levels B r _ limit top (positiveActiveWeight_levels B r j x)

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover
open PerfectCover (perfectCNF matchingCopies copyRows satisfies_matchingCopies_iff)
open Polytope (point weightedScore selectedCoordinates)
open BinaryWeights (PositiveRelativeApproximates markedZeroProjection)
open MonotoneReal (binary)
open scoped BigOperators

variable {k c m h : ℕ} {N : Fin k → Finset (Fin c)}

private theorem score_add_one_scale {V : Type} [Fintype V] (w v : V → ℝ) (scale : ℝ) :
    weightedScore (fun t => 1+scale*w t) v = (∑ t,v t)+scale*weightedScore w v := by
  simp only [weightedScore, add_mul, one_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private theorem compact_mark_score (B : PartiteMarkedBoard (pairs N m) h) (x : Test N m → Bool)
    (b : ↥B.board → Bool) (choice : Fin k → Fin m)
    (reads : ∀ e, b (B.mark e) = fill (pairs N m) choice (signal e)) :
    weightedScore (compactMarkWeight B x) (point b) =
      (collisionPairCount N : ℝ)-((lostTests (pairs N m) x choice).card : ℝ) := by
  change weightedScore (fun t => (markedZeroProjection B.mark t).elim id (binary x)) (point b) = _
  exact zero_projected_partite_score N m B x b choice reads

private theorem compact_full_score (B : PartiteMarkedBoard (pairs N m) h) (b : ↥B.board → Bool)
    (valid : Satisfies b (perfectCNF B.board)) :
    weightedScore (compactMarkWeight B (fun _ => true)) (point b) = (collisionPairCount N : ℝ) := by
  obtain ⟨choice, reads⟩ := B.reads b valid
  simp [compact_mark_score B (fun _ => true) b choice reads, lostTests]

theorem scaled_positive_score (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) (j : Fin r)
    (x : Test N m → Bool) (b : ↥(matchingCopies r B.board) → Bool)
    (valid : Satisfies b (perfectCNF (matchingCopies r B.board))) (choice : Fin k → Fin m)
    (reads : ∀ e, b (copyRows r B.board (j,B.mark e)) = fill (pairs N m) choice (signal e)) :
    weightedScore (positiveActiveWeight B r j x) (point b) =
      scaledPrefixMass (r*B.q) (collisionPairCount N) j -
        (positiveCopyScale (r*B.q) j : ℝ)*((lostTests (pairs N m) x choice).card : ℝ) := by
  let flags (i : Fin r) (t : ↥B.board) := b (copyRows r B.board (i,t))
  let loss : ℝ := ((lostTests (pairs N m) x choice).card : ℝ)
  let I : ℝ := (collisionPairCount N : ℝ)
  let scale (i : Fin r) : ℝ := (positiveCopyScale (r*B.q) i : ℝ)
  have validCopy (i : Fin r) : Satisfies (flags i) (perfectCNF B.board) :=
    (satisfies_matchingCopies_iff r B.board b).mp valid i
  have baseMass (i : Fin r) : (∑ t, point (flags i) t) = (B.q : ℝ) := by
    have selected : (selectedCoordinates (flags i)).card = B.q :=
      (card_selected_eq_of_perfect B.board (flags i) (validCopy i)).trans (B.balanced 0)
    rw [← selected]
    unfold point selectedCoordinates
    rw [← Finset.sum_filter]
    simp
  have perCopy (i : Fin r) :
      weightedScore (fun t => positiveActiveWeight B r j x (copyRows r B.board (i,t))) (point (flags i)) =
        (B.q : ℝ)+I*(if i.val ≤ j.val then scale i else 0)-(if i=j then scale j*loss else 0) := by
    by_cases before : i.val < j.val
    · have different : i ≠ j := by
        intro same
        subst i
        exact (lt_irrefl _) before
      simp only [positiveActiveWeight_at, ite_eq_left before, ite_eq_left before.le,
        ite_eq_right different, sub_zero, score_add_one_scale, baseMass]
      rw [compact_full_score B (flags i) (validCopy i)]
      change (B.q : ℝ)+scale i*I = (B.q : ℝ)+I*scale i
      ring
    · by_cases active : i = j
      · subst i
        simp only [positiveActiveWeight_at, lt_self_iff_false, eq_self, ite_false, ite_true, le_refl,
          score_add_one_scale, baseMass]
        rw [compact_mark_score B x (flags j) choice reads]
        change (B.q : ℝ)+scale j*(I-loss) = (B.q : ℝ)+I*scale j-scale j*loss
        ring
      · have later : ¬ i.val ≤ j.val := fun le => active (Fin.ext (le_antisymm le (le_of_not_gt before)))
        simp only [positiveActiveWeight_at, ite_eq_right before, ite_eq_right active,
          ite_eq_right later, mul_zero, add_zero, sub_zero, weightedScore, one_mul, baseMass]
  have allBase : (∑ _ : Fin r, (B.q : ℝ)) = ((r*B.q : ℕ) : ℝ) := by
    simp [nsmul_eq_mul]
  have activeLoss : (∑ i : Fin r, if i=j then scale j*loss else 0) = scale j*loss := by simp
  calc
    _ = ∑ i : Fin r, weightedScore (fun t => positiveActiveWeight B r j x (copyRows r B.board (i,t)))
        (point (flags i)) := by
      unfold weightedScore
      rw [← Equiv.sum_comp (copyRows r B.board), Fintype.sum_prod_type]
      rfl
    _ = ∑ i : Fin r, ((B.q : ℝ)+I*(if i.val ≤ j.val then scale i else 0)-(if i=j then scale j*loss else 0)) :=
      Finset.sum_congr rfl (fun i _ => perCopy i)
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, allBase, ← Finset.mul_sum, activeLoss]
      rfl

theorem scaled_positive_color_caps_at (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) (j : Fin r)
    (F : (↥(matchingCopies r B.board) → ℝ) → ℝ) (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (x : Test N m → Bool)
    (accuracy :
      (∀ b : ↥(matchingCopies r B.board) → Bool, Satisfies b (perfectCNF (matchingCopies r B.board)) →
        (1-η)*weightedScore (positiveActiveWeight B r j x) (point b) ≤ F (positiveActiveWeight B r j x)) ∧
      ∃ b : ↥(matchingCopies r B.board) → Bool, Satisfies b (perfectCNF (matchingCopies r B.board)) ∧
        F (positiveActiveWeight B r j x) ≤ (1+η)*weightedScore (positiveActiveWeight B r j x) (point b)) :
    let value := F (positiveActiveWeight B r j x)
    let mass := scaledPrefixMass (r*B.q) (collisionPairCount N) j
    (Feasible (pairs N m) x → (1-η)*mass ≤ value) ∧
    (ColorObstruction (pairs N m) c x →
      value ≤ (1+η)*(mass-(positiveCopyScale (r*B.q) j : ℝ)*CliqueValue.colorDeficit k c)) := by
  obtain ⟨lower, upper⟩ := accuracy
  constructor
  · intro yes
    obtain ⟨choice, none⟩ := feasible_lostTests_zero (pairs N m) x yes
    obtain ⟨localFlags, localValid, read⟩ := B.lifts choice
    let b : ↥(matchingCopies r B.board) → Bool := fun row => localFlags ((copyRows r B.board).symm row).2
    have copyFlag (i : Fin r) (t : ↥B.board) : b (copyRows r B.board (i,t)) = localFlags t := by simp [b]
    have valid : Satisfies b (perfectCNF (matchingCopies r B.board)) :=
      (satisfies_matchingCopies_iff r B.board b).mpr (fun i => by simpa only [copyFlag] using localValid)
    have score := scaled_positive_score B r j x b valid choice (fun e => (copyFlag j (B.mark e)).trans (read e))
    simpa only [score, none, Nat.cast_zero, mul_zero, sub_zero] using lower b valid
  · intro no
    obtain ⟨b, valid, bounded⟩ := upper
    have validActive := (satisfies_matchingCopies_iff r B.board b).mp valid j
    obtain ⟨choice, reads⟩ := B.reads _ validActive
    rw [scaled_positive_score B r j x b valid choice reads] at bounded
    have loss := color_lostTests_lower (pairs N m) x choice no cPos
    have lossScaled := mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg (positiveCopyScale (r*B.q) j))
    exact bounded.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left lossScaled _) (by linarith only [etaNonneg]))

theorem scaled_positive_color_caps (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) (j : Fin r)
    (limit : ℕ) (top : 1+(r*B.q)*2^r ≤ limit) (F : (↥(matchingCopies r B.board) → ℝ) → ℝ)
    (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (approx : PositiveRelativeApproximates (matchingCopies r B.board) limit F η) (x : Test N m → Bool) :
    let value := F (positiveActiveWeight B r j x)
    let mass := scaledPrefixMass (r*B.q) (collisionPairCount N) j
    (Feasible (pairs N m) x → (1-η)*mass ≤ value) ∧
    (ColorObstruction (pairs N m) c x →
      value ≤ (1+η)*(mass-(positiveCopyScale (r*B.q) j : ℝ)*CliqueValue.colorDeficit k c)) :=
  scaled_positive_color_caps_at B r j F η etaNonneg cPos x
    (approx _ (positiveActiveWeight_legal B r j x limit top))

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open PerfectCover (matchingCopies)
open BinaryWeights (RelativeApproximatesOn)
open MonotoneReal (binary affine_shift_input_real)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_nonlinearGates)

variable {c m r h s : ℕ} {N : Fin (2*c) → Finset (Fin c)}

/-- Scaling successive copies keeps the relative score gap at every interval. -/
theorem scaled_positive_separator (B : PartiteMarkedBoard (pairs N m) h)
    (rPos : 0 < r) (C : InternalNot.Circuit ↥(matchingCopies r B.board) s)
    (legal : (↥(matchingCopies r B.board) → ℝ) → Prop)
    (endpointLegal : ∀ t, legal (positivePrefixWeight B r t))
    (activeLegal : ∀ j x, legal (positiveActiveWeight B r j x))
    (budget : C.IntervalBudget legal r)
    (cPos : 0 < c) (small : collisionPairCount N ≤ 28*c)
    (approx : RelativeApproximatesOn (matchingCopies r B.board) legal
      (fun w => InternalNot.eval C w C.output) (1/200)) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  obtain ⟨j,D,dCount,dOutput,pinned⟩ := InternalNot.exists_pinned_legal_box C legal budget
    (positivePrefixWeight B r) (positivePrefixWeight_mono B r) endpointLegal
  let σ := positiveActiveWires B r j
  let D' := specializeAffine D σ
  let H := r*B.q
  let scale : ℝ := (positiveCopyScale H j : ℝ)
  let η : ℝ := 1/200
  have HPos : 0 < H := Nat.mul_pos rPos B.qPos
  have scaleNonneg : 0 ≤ scale := Nat.cast_nonneg _
  have etaNonneg : 0 ≤ η := by dsimp only [η]; norm_num
  obtain ⟨t,E,size,same⟩ := AffineMonotone.compress_to_monotone_real D'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card := by
    simpa only [D', specializeAffine_nonlinearGates, dCount] using size
  obtain ⟨v,R,extra,shift⟩ := affine_shift_input_real E 1 scale scaleNonneg
  have value (x : Test N m → Bool) :
      R.eval (binary x) R.output = InternalNot.eval C (positiveActiveWeight B r j x) C.output := by
    obtain ⟨below,above⟩ := positiveActiveWeight_between B r j x
    rw [shift, same]
    have proj := specializeAffine_eval D σ (fun i => 1+scale*binary x i) D.output
    change AffineMonotone.eval D' (fun i => 1+scale*binary x i) D.output = _ at proj
    change AffineMonotone.eval D' (fun i => 1+scale*binary x i) D.output = _
    rw [proj]
    change AffineMonotone.eval D (positiveActiveWeight B r j x) D.output = _
    rw [← dOutput]
    exact pinned _ below above D.output
  let mass := scaledPrefixMass H (collisionPairCount N) j
  let high := (1-η)*mass
  let low := (1+η)*(mass-scale*(c : ℝ))
  have strict : 2*η*mass < scale*(c : ℝ) := scaledPrefixMass_margin H (collisionPairCount N) c j HPos cPos small
  have margins : low < high := by
    have cNonneg : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have slack : 0 ≤ η*(scale*(c : ℝ)) := mul_nonneg etaNonneg (mul_nonneg scaleNonneg cNonneg)
    dsimp only [low, high]
    nlinarith only [strict, slack]
  let θ := (high+low)/2
  refine ⟨v+1, R.withThreshold θ, by omega, ?_, ?_⟩
  · intro x yes
    have cap := (scaled_positive_color_caps_at B r j (fun w => InternalNot.eval C w C.output) η etaNonneg cPos x
      (approx _ (activeLegal j x))).1 yes
    have accepts : θ ≤ R.eval (binary x) R.output := by
      rw [value x]
      exact (show θ ≤ high by dsimp only [θ]; linarith only [margins]).trans cap
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left accepts]
  · intro x no
    have cap := (scaled_positive_color_caps_at B r j (fun w => InternalNot.eval C w C.output) η etaNonneg cPos x
      (approx _ (activeLegal j x))).2 no
    rw [balanced_color_deficit cPos] at cap
    have rejects : R.eval (binary x) R.output < θ := by
      rw [value x]
      exact cap.trans_lt (show low < θ by dsimp only [θ]; linarith only [margins])
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt rejects)]

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies)
open BinaryWeights (TwoPositiveWeights RelativeApproximatesOn copies_satisfiable)

variable {c : ℕ}

/-- A fixed board and a known second weight for each row. The lower
bound already holds for the independent two-choice weight vectors. -/
def HasScaledPositiveBound (N : Fin (2*c) → Finset (Fin c)) (m h L r : ℕ) : Prop :=
  let u := collisionPairCount N*m*m
  ∃ (B : Finset Triple) (q : ℕ) (span : ↥B → ℕ),
    r*(4*c*m+2*c+u) ≤ B.card ∧ B.card ≤ r*(294*2^h*(22*c*m+6*c+8*u)) ∧
    NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
    0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
    (∀ t, 0 < span t ∧ 1+span t ≤ 1+B.card*2^r) ∧
    ∀ (s : ℕ) (C : InternalNot.Circuit ↥B s),
      C.IntervalBudget (TwoPositiveWeights span) r →
      RelativeApproximatesOn B (TwoPositiveWeights span) (fun w => InternalNot.eval C w C.output) (1/200) →
      L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2

theorem scaled_positive_family (N : Fin (2*c) → Finset (Fin c)) (m h L r : ℕ)
    (rPos : 0 < r) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasScaledPositiveBound N m h L r := by
  obtain ⟨B⟩ := sparse_partite_marked_board (pairs N m) (by omega) mPos h hTwo
  let copies := matchingCopies r B.board
  have source := list_lower_of_color_separator N m L lower
  have qLe : B.q ≤ B.board.card := by rw [← B.balanced 0]; exact Finset.card_image_le
  have baseLe : r*B.q ≤ copies.card := by
    change _ ≤ (matchingCopies r B.board).card
    rw [card_matchingCopies]
    exact Nat.mul_le_mul_left r qLe
  refine ⟨copies,r*B.q,positiveSpan B r,?_,?_,noShort_matchingCopies r B.girth,
    degree_matchingCopies r B.board B.degree,copies_satisfiable r B.board B.satisfiable,
    Nat.mul_pos rPos B.qPos,?_,?_,?_⟩
  · change _ ≤ (matchingCopies r B.board).card
    rw [card_matchingCopies]
    apply Nat.mul_le_mul_left
    simpa only [card_test, ← Nat.mul_assoc] using B.lower
  · change (matchingCopies r B.board).card ≤ _
    rw [card_matchingCopies]
    apply Nat.mul_le_mul_left
    simpa only [card_test, ← Nat.mul_assoc] using B.size
  · intro i
    change ((matchingCopies r B.board).image (fun t => t i)).card = r*B.q
    rw [card_matchingCopies_shore, B.balanced i]
  · intro t
    let j := ((PerfectCover.copyRows r B.board).symm t).1
    change 0 < positiveCopyScale (r*B.q) j ∧ 1+positiveCopyScale (r*B.q) j ≤ _
    exact ⟨positiveCopyScale_pos _ _ (Nat.mul_pos rPos B.qPos),
      Nat.add_le_add_left ((positiveCopyScale_le _ _).trans (Nat.mul_le_mul_right _ baseLe)) 1⟩
  · intro _ C budget approx
    have result := source _ (scaled_positive_separator B rPos C
      (TwoPositiveWeights (positiveSpan B r)) (positivePrefixWeight_levels B r)
      (positiveActiveWeight_levels B r) budget cPos small approx)
    simpa only [card_test] using result

end PEqualNP.SparsePartite.Collision
