import MonotoneRealBinaryMatching

namespace PEqualNP.ResolutionCover.MonotoneReal

open scoped BigOperators

variable {V U : Type} {t : ℕ}

/-- Append a gate reading existing vertices. Its output becomes the designated output. -/
def Circuit.appendGate (D : Circuit V t) (op : Gate V t) : Circuit V (t + 1) where
  gates := Fin.lastCases (motive := fun g => Gate V g.val) op D.gates
  output := Fin.last t

theorem eval_appendGate_previous (D : Circuit V t) (op : Gate V t) (w : V → ℝ) (g : Fin t) :
    (D.appendGate op).eval w g.castSucc = D.eval w g := by
  have gate : (D.appendGate op).gates g.castSucc = D.gates g := by simp [Circuit.appendGate]
  rw [(D.appendGate op).eval_step w g.castSucc, D.eval_step w g, gate]
  cases D.gates g with
  | input _ => rfl
  | constant _ => rfl
  | unary f h p =>
    change f ((D.appendGate op).eval w (child g p).castSucc) = f (D.eval w (child g p))
    rw [eval_appendGate_previous D op w (child g p)]
  | binary f h l r =>
    change f ((D.appendGate op).eval w (child g l).castSucc,
      (D.appendGate op).eval w (child g r).castSucc) = _
    rw [eval_appendGate_previous D op w (child g l), eval_appendGate_previous D op w (child g r)]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

theorem eval_appendGate (D : Circuit V t) (op : Gate V t) (w : V → ℝ) :
    (D.appendGate op).eval w (D.appendGate op).output =
      match op with
      | .input i => w i
      | .constant c => c
      | .unary f _ p => f (D.eval w p)
      | .binary f _ l r => f (D.eval w l, D.eval w r) := by
  have gate : (D.appendGate op).gates (Fin.last t) = op := by simp [Circuit.appendGate]
  change (D.appendGate op).eval w (Fin.last t) = _
  rw [(D.appendGate op).eval_step w (Fin.last t), gate]
  cases op with
  | input _ => rfl
  | constant _ => rfl
  | unary f h p =>
    change f ((D.appendGate (.unary f h p)).eval w p.castSucc) = f (D.eval w p)
    rw [eval_appendGate_previous]
  | binary f h l r =>
    change f ((D.appendGate (.binary f h l r)).eval w l.castSucc,
      (D.appendGate (.binary f h l r)).eval w r.castSucc) = _
    rw [eval_appendGate_previous, eval_appendGate_previous]

theorem appendMaximum (D : Circuit V t) (l r : Fin t) :
    ∃ (E : Circuit V (t + 1)) (lift : Fin t → Fin (t + 1)),
      (∀ w g, E.eval w (lift g) = D.eval w g) ∧
      ∀ w, E.eval w E.output = max (D.eval w l) (D.eval w r) := by
  let op : Gate V t := .binary (fun p => max p.1 p.2) (fun _ _ h => max_le_max h.1 h.2) l r
  exact ⟨D.appendGate op, Fin.castSucc, eval_appendGate_previous D op, eval_appendGate D op⟩

private theorem appendAffineOn (D : Circuit V t) (read : U → Fin t) (bias : ℝ) (a : U → ℝ)
    (nonneg : ∀ u, 0 ≤ a u) (S : Finset U) :
    ∃ (t' : ℕ) (E : Circuit V t') (lift : Fin t → Fin t'),
      t' ≤ t + S.card + 1 ∧ (∀ w g, E.eval w (lift g) = D.eval w g) ∧
      ∀ w, E.eval w E.output = bias + ∑ u ∈ S, a u * D.eval w (read u) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let op : Gate V t := .constant bias
    refine ⟨t + 1, D.appendGate op, Fin.castSucc, by simp, eval_appendGate_previous D op, ?_⟩
    intro w
    simpa [op] using eval_appendGate D op w
  | @insert u S absent ih =>
    obtain ⟨t', E, lift, size, preserves, value⟩ := ih
    have mono : Monotone (fun p : ℝ × ℝ => p.1 + a u * p.2) :=
      fun _ _ h => add_le_add h.1 (mul_le_mul_of_nonneg_left h.2 (nonneg u))
    let op : Gate V t' := .binary (fun p => p.1 + a u * p.2) mono E.output (lift (read u))
    refine ⟨t' + 1, E.appendGate op, fun g => (lift g).castSucc, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem absent]
      omega
    · intro w g
      exact (eval_appendGate_previous E op w (lift g)).trans (preserves w g)
    · intro w
      calc
        _ = E.eval w E.output + a u * E.eval w (lift (read u)) := eval_appendGate E op w
        _ = _ := by
          rw [value w, preserves w (read u), Finset.sum_insert absent]
          ring

/-- Append a signed bias and a nonnegative linear combination of existing vertices. -/
theorem appendAffine [Fintype U] (D : Circuit V t) (read : U → Fin t) (bias : ℝ) (a : U → ℝ)
    (nonneg : ∀ u, 0 ≤ a u) :
    ∃ (t' : ℕ) (E : Circuit V t') (lift : Fin t → Fin t'),
      t' ≤ t + Fintype.card U + 1 ∧ (∀ w g, E.eval w (lift g) = D.eval w g) ∧
      ∀ w, E.eval w E.output = bias + ∑ u, a u * D.eval w (read u) := by
  simpa only [Finset.card_univ] using appendAffineOn D read bias a nonneg (Finset.univ : Finset U)

end PEqualNP.ResolutionCover.MonotoneReal
