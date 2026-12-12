import Mathlib

namespace PEqualNP.Research.AsynchronousParityCredit

structure Label where
  depth : ℕ
  parity : Bool

def Rises (left right : Label) : Prop :=
  left.depth < right.depth ∨ (left.depth = right.depth ∧ left.parity ≠ right.parity)

theorem not_rises_trans {a b c : Label} (ab : ¬Rises a b) (bc : ¬Rises b c) :
    ¬Rises a c := by
  have d₁ : b.depth ≤ a.depth := by
    by_contra! h
    exact ab (Or.inl h)
  have d₂ : c.depth ≤ b.depth := by
    by_contra! h
    exact bc (Or.inl h)
  rintro (lt | ⟨eq, ne⟩)
  · omega
  · have e₁ : a.depth = b.depth := by omega
    have e₂ : b.depth = c.depth := by omega
    have p₁ : a.parity = b.parity := by
      by_contra h
      exact ab (Or.inr ⟨e₁, h⟩)
    have p₂ : b.parity = c.parity := by
      by_contra h
      exact bc (Or.inr ⟨e₂, h⟩)
    exact ne (p₁.trans p₂)

theorem no_rise_of_flat_potential {L : ℕ → Label} {R : ℕ → ℕ}
    (mono : Monotone R) (counts : ∀ j, Rises (L j) (L (j+1)) → R j < R (j+1))
    {a b : ℕ} (order : a ≤ b) (flat : R a = R b) : ¬Rises (L a) (L b) := by
  induction b, order using Nat.le_induction with
  | base => simp [Rises]
  | succ b order ih =>
    have e : R a = R b := le_antisymm (mono order) ((mono (Nat.le_succ b)).trans_eq flat.symm)
    apply not_rises_trans (ih e)
    intro rise
    exact (ne_of_lt (counts b rise)) (e.symm.trans flat)

structure Layer where
  source : ℕ → Label
  target : ℕ → Label
  child : Bool → ℕ → ℕ
  reads : ℕ → Bool
  lowerBranch : ℕ → Bool
  ordered : ∀ b, Monotone (child b)
  lower_le_upper : ∀ i, child (lowerBranch i) i ≤ child (!lowerBranch i) i
  idle : ∀ i, reads i = false → child false i = child true i
  depth : ∀ b i, (target (child b i)).depth = (source i).depth + (reads i).toNat
  parity : ∀ b i, (target (child b i)).parity = ((source i).parity ^^ (reads i && b))

def Layer.lower (S : Layer) (i : ℕ) : ℕ := S.child (S.lowerBranch i) i

def Layer.upper (S : Layer) (i : ℕ) : ℕ := S.child (!S.lowerBranch i) i

theorem Layer.lower_mono (S : Layer) : Monotone S.lower := by
  intro i j order
  have h : ∀ b, S.lower i ≤ S.child b i := by
    intro b
    by_cases eq : b = S.lowerBranch i
    · simp [Layer.lower, eq]
    · have beq : b = !S.lowerBranch i := by
        cases b <;> cases e : S.lowerBranch i <;> simp_all
      rw [beq]
      exact S.lower_le_upper i
  exact (h (S.lowerBranch j)).trans (S.ordered _ order)

theorem Layer.sibling_rises (S : Layer) {i : ℕ} (read : S.reads i = true) :
    Rises (S.target (S.lower i)) (S.target (S.upper i)) := by
  unfold Layer.lower Layer.upper Rises
  rw [S.depth, S.depth, S.parity, S.parity, read]
  cases S.lowerBranch i <;> cases (S.source i).parity <;> simp

/-- A lower representative may lose a rise. In that case its upper sibling
lies between the two lower representatives and restores the rise. -/
theorem Layer.restore_rise (S : Layer) {i j : ℕ} (order : i ≤ j)
    (sourceRise : Rises (S.source i) (S.source j))
    (lost : ¬Rises (S.target (S.lower i)) (S.target (S.lower j))) :
    S.reads i = true ∧ S.upper i ≤ S.lower j := by
  unfold Rises at sourceRise lost
  rw [Layer.lower, Layer.lower, S.depth, S.depth, S.parity, S.parity] at lost
  cases li : S.reads i <;> cases lj : S.reads j
  · simp [li, lj] at lost
    rcases sourceRise with h | h
    · exact (not_lt_of_ge lost.1 h).elim
    · exact (h.2 (lost.2 h.1)).elim
  · cases sourceRise with
    | inl h =>
      exact (lost (Or.inl (by simp [li, lj]; omega))).elim
    | inr h =>
      exact (lost (Or.inl (by simp [li, lj]; omega))).elim
  · refine ⟨rfl, ?_⟩
    have same : S.child (!S.lowerBranch i) j = S.child (S.lowerBranch j) j := by
      have idle := S.idle j lj
      cases (!S.lowerBranch i) <;> cases (S.lowerBranch j) <;> simp_all
    exact (S.ordered _ order).trans_eq same
  · refine ⟨rfl, ?_⟩
    have different : S.lowerBranch i ≠ S.lowerBranch j := by
      intro same
      rw [same] at lost
      cases sourceRise with
      | inl h =>
        exact lost (Or.inl (by simp [li, lj]; omega))
      | inr h =>
        apply lost
        right
        refine ⟨by simp [li, lj, h.1], ?_⟩
        have hp := h.2
        cases S.lowerBranch j <;> cases (S.source i).parity <;>
          cases (S.source j).parity <;> simp_all
    have beq : (!S.lowerBranch i) = S.lowerBranch j := by
      cases hi : S.lowerBranch i <;> cases hj : S.lowerBranch j <;> simp_all
    unfold Layer.upper Layer.lower
    rw [beq]
    exact S.ordered _ order

theorem Layer.lower_preserves_rise_credit (S : Layer) {R : ℕ → ℕ}
    (mono : Monotone R)
    (counts : ∀ j, Rises (S.target j) (S.target (j+1)) → R j < R (j+1))
    {i j : ℕ} (order : i ≤ j) (sourceRise : Rises (S.source i) (S.source j)) :
    R (S.lower i) < R (S.lower j) := by
  have pay {a b : ℕ} (ab : a ≤ b) (rise : Rises (S.target a) (S.target b)) : R a < R b := by
    apply lt_of_le_of_ne (mono ab)
    intro flat
    exact no_rise_of_flat_potential mono counts ab flat rise
  by_cases kept : Rises (S.target (S.lower i)) (S.target (S.lower j))
  · exact pay (S.lower_mono order) kept
  · obtain ⟨read, placement⟩ := S.restore_rise order sourceRise kept
    exact (pay (S.lower_le_upper i) (S.sibling_rises read)).trans_le (mono placement)

end PEqualNP.Research.AsynchronousParityCredit

#print axioms PEqualNP.Research.AsynchronousParityCredit.Layer.restore_rise
#print axioms PEqualNP.Research.AsynchronousParityCredit.Layer.lower_preserves_rise_credit
