import ScaledWeightArithmetic
import PositiveIntegerObjectives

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
