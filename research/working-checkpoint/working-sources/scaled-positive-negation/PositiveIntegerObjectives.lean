import QuantizedNegationMatchingLowerBound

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
