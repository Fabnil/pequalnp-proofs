import TupleBits

namespace PEqualNP.ResolutionCover.MonotoneReal

variable {U V : Type} {r p t : ℕ}

private def shiftInputGate {j : ℕ} (wires : V → Fin p) : Gate V j → Gate U (p + j)
  | .input i => .unary id monotone_id (Fin.castAdd j (wires i))
  | .constant c => .constant c
  | .unary f mono i => .unary f mono (Fin.natAdd p i)
  | .binary f mono l r => .binary f mono (Fin.natAdd p l) (Fin.natAdd p r)

/-- Run a circuit after a prefix, reading its inputs from chosen prefix vertices. -/
def Circuit.withInputPrefix (D : Circuit V t) (P : Circuit U p)
    (wires : V → Fin p) : Circuit U (p + t) where
  gates := Fin.addCases (motive := fun g => Gate U g.val) P.gates
    (fun g => shiftInputGate wires (D.gates g))
  output := Fin.natAdd p D.output

theorem eval_inputPrefix_previous (D : Circuit V t) (P : Circuit U p) (wires : V → Fin p)
    (w : U → ℝ) (g : Fin p) :
    (D.withInputPrefix P wires).eval w (Fin.castAdd t g) = P.eval w g := by
  have gate : (D.withInputPrefix P wires).gates (Fin.castAdd t g) = P.gates g := by
    simp only [Circuit.withInputPrefix, Fin.addCases_left]
  rw [(D.withInputPrefix P wires).eval_step w (Fin.castAdd t g), P.eval_step w g, gate]
  cases P.gates g with
  | input _ => rfl
  | constant _ => rfl
  | unary f mono i =>
    change f ((D.withInputPrefix P wires).eval w (Fin.castAdd t (child g i))) = _
    rw [eval_inputPrefix_previous D P wires w (child g i)]
  | binary f mono l r =>
    change f ((D.withInputPrefix P wires).eval w (Fin.castAdd t (child g l)),
      (D.withInputPrefix P wires).eval w (Fin.castAdd t (child g r))) = _
    rw [eval_inputPrefix_previous D P wires w (child g l),
      eval_inputPrefix_previous D P wires w (child g r)]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

theorem eval_withInputPrefix (D : Circuit V t) (P : Circuit U p) (wires : V → Fin p)
    (w : U → ℝ) (g : Fin t) :
    (D.withInputPrefix P wires).eval w (Fin.natAdd p g) =
      D.eval (fun i => P.eval w (wires i)) g := by
  have gate : (D.withInputPrefix P wires).gates (Fin.natAdd p g) =
      shiftInputGate (U := U) wires (D.gates g) := by
    simp only [Circuit.withInputPrefix, Fin.addCases_right]
  rw [(D.withInputPrefix P wires).eval_step w (Fin.natAdd p g), D.eval_step _ g, gate]
  cases D.gates g with
  | input i =>
    change (D.withInputPrefix P wires).eval w (Fin.castAdd t (wires i)) = P.eval w (wires i)
    exact eval_inputPrefix_previous D P wires w (wires i)
  | constant _ => rfl
  | unary f mono i =>
    change f ((D.withInputPrefix P wires).eval w (Fin.natAdd p (child g i))) = _
    rw [eval_withInputPrefix D P wires w (child g i)]
  | binary f mono l r =>
    change f ((D.withInputPrefix P wires).eval w (Fin.natAdd p (child g l)),
      (D.withInputPrefix P wires).eval w (Fin.natAdd p (child g r))) = _
    rw [eval_withInputPrefix D P wires w (child g l), eval_withInputPrefix D P wires w (child g r)]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

private noncomputable def inputAndOne [Fintype U] : Circuit U (Fintype.card U + 1) where
  gates := Fin.lastCases (motive := fun g => Gate U g.val) (.constant 1)
    (fun i => .input ((Fintype.equivFin U).symm i))
  output := Fin.last (Fintype.card U)

private theorem eval_inputAndOne [Fintype U] (w : U → ℝ) (i : U) :
    (inputAndOne (U := U)).eval w (inputNode U i) = w i := by
  have gate : (inputAndOne (U := U)).gates (inputNode U i) = .input i := by
    simp [inputAndOne, inputNode]
  rw [Circuit.eval_step, gate]

private theorem eval_inputAndOne_top [Fintype U] (w : U → ℝ) :
    (inputAndOne (U := U)).eval w (inputAndOne (U := U)).output = 1 := by
  have gate : (inputAndOne (U := U)).gates (Fin.last (Fintype.card U)) = .constant 1 := by
    simp [inputAndOne]
  change (inputAndOne (U := U)).eval w (Fin.last (Fintype.card U)) = 1
  rw [Circuit.eval_step, gate]

private noncomputable def tupleBitsOn (x : U → Bool) (u : Fin r → U) (S : Finset (Fin r)) : Bool := by
  classical
  exact decide (∀ i ∈ S, x (u i) = true)

private theorem tupleBitsOn_true (x : U → Bool) (u : Fin r → U) (S : Finset (Fin r)) :
    tupleBitsOn x u S = true ↔ ∀ i ∈ S, x (u i) = true := by
  classical
  simp [tupleBitsOn]

private theorem tupleBitsOn_insert (x : U → Bool) (u : Fin r → U) (i : Fin r) (S : Finset (Fin r)) :
    tupleBitsOn x u (insert i S) = (tupleBitsOn x u S && x (u i)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [tupleBitsOn_true, Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Finset.mem_insert_of_mem hj), h i (Finset.mem_insert_self _ _)⟩
  · rintro ⟨h, hi⟩ j member
    obtain rfl | old := Finset.mem_insert.mp member
    · exact hi
    · exact h j old

private theorem tupleBitsOn_univ (x : U → Bool) (u : Fin r → U) :
    tupleBitsOn x u Finset.univ = tupleBits x u := by
  apply Bool.eq_iff_iff.mpr
  simp only [tupleBitsOn_true, tupleBits_true, Finset.mem_univ, true_implies]

private theorem bitValue_and_min (a b : Bool) : min (bitValue a) (bitValue b) = bitValue (a && b) := by
  cases a <;> cases b <;> norm_num [bitValue]

private theorem appendTupleOn (P : Circuit U p) (raw : U → Fin p) (one : Fin p)
    (u : Fin r → U) (S : Finset (Fin r))
    (rawCorrect : ∀ w i, P.eval w (raw i) = w i) (oneCorrect : ∀ w, P.eval w one = 1) :
    ∃ (s : ℕ) (C : Circuit U s) (lift : Fin p → Fin s) (tap : Fin s),
      s ≤ p + S.card ∧ (∀ w g, C.eval w (lift g) = P.eval w g) ∧
        ∀ x : U → Bool, C.eval (binary x) tap = bitValue (tupleBitsOn x u S) := by
  induction S using Finset.induction_on with
  | empty =>
    have bits (x : U → Bool) : tupleBitsOn x u ∅ = true := by
      simp [tupleBitsOn_true]
    exact ⟨p, P, id, one, by simp, fun _ _ => rfl, fun x => by
      simp [oneCorrect, bits, bitValue]⟩
  | @insert i S new ih =>
    obtain ⟨s, C, lift, tap, size, keeps, computes⟩ := ih
    let op : Gate U s := .binary (fun z => min z.1 z.2)
      (fun _ _ h => min_le_min h.1 h.2) tap (lift (raw (u i)))
    refine ⟨s + 1, C.appendGate op, fun g => (lift g).castSucc, Fin.last s, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem new]
      omega
    · intro w g
      exact (eval_appendGate_previous C op w (lift g)).trans (keeps w g)
    · intro x
      calc
        _ = min (C.eval (binary x) tap) (C.eval (binary x) (lift (raw (u i)))) :=
          eval_appendGate C op (binary x)
        _ = _ := by rw [computes x, keeps, rawCorrect, tupleBitsOn_insert]; exact bitValue_and_min _ _

private theorem tupleInputsOn [Fintype U] (A : Finset (Fin r → U)) :
    ∃ (s : ℕ) (C : Circuit U s) (raw : U → Fin s) (one : Fin s) (tap : (Fin r → U) → Fin s),
      s ≤ Fintype.card U + 1 + r * A.card ∧
      (∀ w i, C.eval w (raw i) = w i) ∧ (∀ w, C.eval w one = 1) ∧
      ∀ u ∈ A, ∀ x : U → Bool, C.eval (binary x) (tap u) = binary (tupleBits x) u := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨_, inputAndOne, inputNode U, inputAndOne.output, fun _ => inputAndOne.output,
      by simp, eval_inputAndOne, eval_inputAndOne_top, by simp⟩
  | @insert u A new ih =>
    obtain ⟨s, C, raw, one, tap, size, rawCorrect, oneCorrect, computes⟩ := ih
    obtain ⟨s', D, lift, value, added, keeps, atTuple⟩ :=
      appendTupleOn C raw one u Finset.univ rawCorrect oneCorrect
    refine ⟨s', D, lift ∘ raw, lift one, fun y => if y = u then value else lift (tap y), ?_,
      fun w i => (keeps w (raw i)).trans (rawCorrect w i),
      fun w => (keeps w one).trans (oneCorrect w), ?_⟩
    · simp only [Finset.card_univ, Fintype.card_fin] at added
      rw [Finset.card_insert_of_notMem new, Nat.mul_add, Nat.mul_one]
      omega
    · intro y member x
      obtain rfl | old := Finset.mem_insert.mp member
      · simpa [binary, tupleBitsOn_univ] using atTuple x
      · have different : y ≠ u := fun eq => new (eq ▸ old)
        simpa only [ite_eq_right different, keeps] using computes y old x

/-- Shared Boolean tuple inputs require at most one minimum gate per tuple coordinate. -/
theorem precompose_tuple_bits [Fintype U] (D : Circuit (Fin r → U) t) :
    ∃ (v : ℕ) (E : Circuit U v), v ≤ t + 1 + Fintype.card U + r*(Fintype.card U)^r ∧
      ∀ x : U → Bool, E.eval (binary x) E.output = D.eval (binary (tupleBits x)) D.output := by
  classical
  obtain ⟨s, P, _, _, tap, size, _, _, correct⟩ := tupleInputsOn (U := U) (r := r) Finset.univ
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at size
  refine ⟨s + t, D.withInputPrefix P tap, by omega, ?_⟩
  intro x
  change (D.withInputPrefix P tap).eval (binary x) (Fin.natAdd s D.output) = _
  rw [eval_withInputPrefix]
  have weights : (fun u => P.eval (binary x) (tap u)) = binary (tupleBits x) :=
    funext (fun u => correct u (Finset.mem_univ u) x)
  rw [weights]

end PEqualNP.ResolutionCover.MonotoneReal
