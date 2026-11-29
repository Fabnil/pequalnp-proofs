import MonotoneAffineGateBounds

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

abbrev Bits (V : Type) {s : ℕ} (gates : Finset (Fin s)) (m : ℕ) :=
  V ⊕ (↥gates × Fin m)

structure Threshold (B : Type) where
  offset : ℝ
  weight : B → ℝ
  nonneg : ∀ b, 0 ≤ weight b

def Threshold.accept {B : Type} [Fintype B] (T : Threshold B) (x : B → Bool) : Prop :=
  0 ≤ T.offset + ∑ b, T.weight b * MonotoneReal.bitValue (x b)

/-- At each nonlinear position, each level is an OR of two-threshold conjunctions.
The two families of tests are shared by all levels at that position. -/
structure Program (V : Type) {s : ℕ} (gates : Finset (Fin s)) (m : ℕ) where
  left : ↥gates → Fin (m + 1) → Threshold (Bits V gates m)
  right : ↥gates → Fin (m + 1) → Threshold (Bits V gates m)
  table : ↥gates → Fin m → Fin (m + 1) → Fin (m + 1) → Bool
  output : Threshold (Bits V gates m)

namespace Program

variable {V : Type} {s m : ℕ} {gates : Finset (Fin s)}

private def earlierBits (x : V → Bool) (g : ↥gates)
    (run : (k : ↥gates) → k.val.val < g.val.val → Fin m → Bool) : Bits V gates m → Bool
  | .inl u => x u
  | .inr (k, t) => if earlier : k.val.val < g.val.val then run k earlier t else false

variable [Fintype V]

noncomputable def level (P : Program V gates m) (x : V → Bool) (g : ↥gates) (t : Fin m) : Bool := by
  classical
  let env := earlierBits x g (fun k earlier u => level P x k u)
  exact decide (∃ i j, (P.left g i).accept env ∧ (P.right g j).accept env ∧ P.table g t i j = true)
termination_by g.val.val
decreasing_by exact earlier

noncomputable def priorBits (P : Program V gates m) (x : V → Bool) (g : ↥gates) :
    Bits V gates m → Bool :=
  earlierBits x g (fun k _ t => P.level x k t)

@[simp] theorem priorBits_inl (P : Program V gates m) (x : V → Bool) (g : ↥gates) (u : V) :
    P.priorBits x g (.inl u) = x u := rfl

@[simp] theorem priorBits_inr (P : Program V gates m) (x : V → Bool) (g k : ↥gates) (t : Fin m) :
    P.priorBits x g (.inr (k, t)) = if k.val.val < g.val.val then P.level x k t else false := by
  by_cases earlier : k.val.val < g.val.val <;> simp [priorBits, earlierBits, earlier]

theorem level_true_iff (P : Program V gates m) (x : V → Bool) (g : ↥gates) (t : Fin m) :
    P.level x g t = true ↔
      ∃ i j, (P.left g i).accept (P.priorBits x g) ∧ (P.right g j).accept (P.priorBits x g) ∧
        P.table g t i j = true := by
  rw [level]
  simp only [decide_eq_true_eq, priorBits]

noncomputable def finalBits (P : Program V gates m) (x : V → Bool) : Bits V gates m → Bool
  | .inl u => x u
  | .inr (k, t) => P.level x k t

@[simp] theorem finalBits_inl (P : Program V gates m) (x : V → Bool) (u : V) :
    P.finalBits x (.inl u) = x u := rfl

@[simp] theorem finalBits_inr (P : Program V gates m) (x : V → Bool) (k : ↥gates) (t : Fin m) :
    P.finalBits x (.inr (k, t)) = P.level x k t := rfl

noncomputable def eval (P : Program V gates m) (x : V → Bool) : Bool := by
  classical
  exact decide (P.output.accept (P.finalBits x))

theorem eval_true_iff (P : Program V gates m) (x : V → Bool) :
    P.eval x = true ↔ P.output.accept (P.finalBits x) := by
  simp only [eval, decide_eq_true_eq]

end Program

variable {s : ℕ}

/-- The output test and the left and right tests at every nonlinear position. -/
abbrev ThresholdSlot (gates : Finset (Fin s)) (m : ℕ) :=
  Option (↥gates × Fin (m + 1) × Bool)

/-- Potential conjunctions; a table entry equal to false can be omitted. -/
abbrev ClauseSlot (gates : Finset (Fin s)) (m : ℕ) :=
  ↥gates × Fin m × Fin (m + 1) × Fin (m + 1)

theorem card_bits (V : Type) [Fintype V] (gates : Finset (Fin s)) (m : ℕ) :
    Fintype.card (Bits V gates m) = Fintype.card V + gates.card * m := by
  simp only [Bits, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

theorem card_thresholdSlots (gates : Finset (Fin s)) (m : ℕ) :
    Fintype.card (ThresholdSlot gates m) = 2 * gates.card * (m + 1) + 1 := by
  simp only [ThresholdSlot, Fintype.card_option, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_clauseSlots (gates : Finset (Fin s)) (m : ℕ) :
    Fintype.card (ClauseSlot gates m) = gates.card * m * (m + 1) ^ 2 := by
  simp only [ClauseSlot, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  ring

end PEqualNP.ResolutionCover.LevelCircuits
