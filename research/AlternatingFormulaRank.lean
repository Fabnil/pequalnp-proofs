import Std

namespace PEqualNP.ResolutionCover.SliceComparator.AlternatingFormulaRank

def gate (isOr a b : Bool) : Bool :=
  if isOr then a || b else a && b

theorem gate_neutral_right (op a : Bool) : gate op a (!op) = a := by
  cases op <;> cases a <;> rfl

theorem gate_neutral_left (op b : Bool) : gate op (!op) b = b := by
  cases op <;> cases b <;> rfl

inductive Formula where
  | leaf
  | fork (isOr : Bool) (left right : Formula)

abbrev Formula.Coord : Formula → Type
  | .leaf => Unit
  | .fork _ left right => Sum left.Coord right.Coord

def Formula.eval : (f : Formula) → (f.Coord → Bool) → Bool
  | .leaf, x => x ()
  | .fork op left right, x =>
      gate op (left.eval (fun i => x (.inl i))) (right.eval (fun i => x (.inr i)))

theorem Formula.eval_const (f : Formula) (b : Bool) :
    f.eval (fun _ => b) = b := by
  induction f with
  | leaf => rfl
  | fork op left right leftIH rightIH =>
    change gate op (left.eval (fun _ => b)) (right.eval (fun _ => b)) = b
    rw [leftIH, rightIH]
    cases op <;> cases b <;> rfl

def alternating : Bool → Nat → Formula
  | _, 0 => .leaf
  | op, depth + 1 => .fork op (alternating (!op) depth) (alternating (!op) depth)

def Formula.rank (f : Formula) (op : Bool) : Nat :=
  match f with
  | .leaf => 0
  | .fork top left right =>
      let inherited := max (left.rank op) (right.rank op)
      if top = op then max inherited (1 + min (left.rank (!op)) (right.rank (!op)))
      else inherited

inductive Restriction : Formula → Formula → Prop where
  | leaf : Restriction .leaf .leaf
  | left {top a b f} : Restriction a f → Restriction (.fork top a b) f
  | right {top a b f} : Restriction b f → Restriction (.fork top a b) f
  | fork {top a b c d} :
      Restriction a c → Restriction b d → Restriction (.fork top a b) (.fork top c d)

/-- Every depth at most the rank is obtained by keeping the indicated alternating skeleton. -/
theorem restrict_alternating (tree : Formula) (op : Bool) (depth : Nat)
    (bound : depth ≤ tree.rank op) : Restriction tree (alternating op depth) := by
  induction tree generalizing op depth with
  | leaf =>
    have zero : depth = 0 := Nat.eq_zero_of_le_zero bound
    subst depth
    exact Restriction.leaf
  | fork top a b ha hb =>
    by_cases leftEnough : depth ≤ a.rank op
    · exact .left (ha op depth leftEnough)
    by_cases rightEnough : depth ≤ b.rank op
    · exact .right (hb op depth rightEnough)
    by_cases same : top = op
    · subst top
      have increase : depth ≤ 1 + min (a.rank (!op)) (b.rank (!op)) := by
        simp only [Formula.rank, ↓reduceIte] at bound
        omega
      cases depth with
      | zero => exact False.elim (leftEnough (Nat.zero_le _))
      | succ d =>
        have aEnough : d ≤ a.rank (!op) := by omega
        have bEnough : d ≤ b.rank (!op) := by omega
        exact .fork (ha (!op) d aEnough) (hb (!op) d bEnough)
    · simp only [Formula.rank, same, ite_false] at bound
      omega

def evalSlot {α : Type} (x : α → Bool) : Sum Bool α → Bool
  | .inl bit => bit
  | .inr i => x i

structure Projection (src dst : Formula) where
  slot : src.Coord → Sum Bool dst.Coord
  eval_eq : ∀ x : dst.Coord → Bool, src.eval (fun i => evalSlot x (slot i)) = dst.eval x
  unique : ∀ i j k, slot i = .inr k → slot j = .inr k → i = j
  covers : ∀ k, ∃ i, slot i = .inr k

private theorem evalSlot_map {α β : Type}
    (x : β → Bool) (embed : α → β) (slot : Sum Bool α) :
    evalSlot x (slot.map id embed) = evalSlot (x ∘ embed) slot := by
  cases slot <;> rfl

private theorem mapped_free {α β : Type} {s : Sum Bool α} {embed : α → β} {y : β}
    (h : s.map id embed = .inr y) : ∃ x, s = .inr x ∧ embed x = y := by
  cases s with
  | inl bit => cases h
  | inr x => exact ⟨x, rfl, Sum.inr.inj h⟩

theorem Restriction.realized {src dst : Formula} (r : Restriction src dst) :
    Nonempty (Projection src dst) := by
  induction r with
  | leaf =>
    exact ⟨⟨Sum.inr, fun _ => rfl, fun _ _ _ hi hj => Sum.inr.inj (hi.trans hj.symm),
      fun k => ⟨k, rfl⟩⟩⟩
  | @left top a b f _ ih =>
    obtain ⟨pr⟩ := ih
    let slot : (Formula.fork top a b).Coord → Sum Bool f.Coord
      | .inl i => pr.slot i
      | .inr _ => .inl (!top)
    refine ⟨⟨slot, ?_, ?_, ?_⟩⟩
    · intro x
      change gate top (a.eval (fun i => evalSlot x (pr.slot i))) (b.eval (fun _ => !top)) = _
      rw [pr.eval_eq, b.eval_const, gate_neutral_right]
    · intro i j k hi hj
      cases i with
      | inr _ => cases hi
      | inl i =>
        cases j with
        | inr _ => cases hj
        | inl j => exact congrArg Sum.inl (pr.unique i j k hi hj)
    · intro k
      obtain ⟨i, hi⟩ := pr.covers k
      exact ⟨.inl i, hi⟩
  | @right top a b f _ ih =>
    obtain ⟨pr⟩ := ih
    let slot : (Formula.fork top a b).Coord → Sum Bool f.Coord
      | .inl _ => .inl (!top)
      | .inr i => pr.slot i
    refine ⟨⟨slot, ?_, ?_, ?_⟩⟩
    · intro x
      change gate top (a.eval (fun _ => !top)) (b.eval (fun i => evalSlot x (pr.slot i))) = _
      rw [pr.eval_eq, a.eval_const, gate_neutral_left]
    · intro i j k hi hj
      cases i with
      | inl _ => cases hi
      | inr i =>
        cases j with
        | inl _ => cases hj
        | inr j => exact congrArg Sum.inr (pr.unique i j k hi hj)
    · intro k
      obtain ⟨i, hi⟩ := pr.covers k
      exact ⟨.inr i, hi⟩
  | @fork top a b c d _ _ ihc ihd =>
    obtain ⟨pc⟩ := ihc
    obtain ⟨pd⟩ := ihd
    let slot : (Formula.fork top a b).Coord → Sum Bool (Formula.fork top c d).Coord
      | .inl i => (pc.slot i).map id Sum.inl
      | .inr j => (pd.slot j).map id Sum.inr
    refine ⟨⟨slot, ?_, ?_, ?_⟩⟩
    · intro x
      change gate top
        (a.eval (fun i => evalSlot x ((pc.slot i).map id Sum.inl)))
        (b.eval (fun i => evalSlot x ((pd.slot i).map id Sum.inr))) = _
      simp only [evalSlot_map, pc.eval_eq, pd.eval_eq]
      rfl
    · intro i j k hi hj
      cases i with
      | inl i =>
        obtain ⟨u, hu, rfl⟩ := mapped_free hi
        cases j with
        | inl j =>
          obtain ⟨v, hv, h⟩ := mapped_free hj
          exact congrArg Sum.inl (pc.unique i j u hu (hv.trans (congrArg Sum.inr (Sum.inl.inj h))))
        | inr j =>
          obtain ⟨v, hv, h⟩ := mapped_free hj
          cases h
      | inr i =>
        obtain ⟨u, hu, rfl⟩ := mapped_free hi
        cases j with
        | inl j =>
          obtain ⟨v, hv, h⟩ := mapped_free hj
          cases h
        | inr j =>
          obtain ⟨v, hv, h⟩ := mapped_free hj
          exact congrArg Sum.inr (pd.unique i j u hu (hv.trans (congrArg Sum.inr (Sum.inr.inj h))))
    · intro k
      cases k with
      | inl k =>
        obtain ⟨i, hi⟩ := pc.covers k
        refine ⟨.inl i, ?_⟩
        change (pc.slot i).map id Sum.inl = .inr (.inl k)
        rw [hi]
        rfl
      | inr k =>
        obtain ⟨i, hi⟩ := pd.covers k
        refine ⟨.inr i, ?_⟩
        change (pd.slot i).map id Sum.inr = .inr (.inr k)
        rw [hi]
        rfl

/-- A rank certificate yields a value-preserving restriction with distinct free source ports. -/
theorem projected_alternating (tree : Formula) (op : Bool) (depth : Nat)
    (bound : depth ≤ tree.rank op) : Nonempty (Projection tree (alternating op depth)) :=
  (restrict_alternating tree op depth bound).realized

/-- A region of an OR formula whose AND gates have only one continuing child. -/
inductive OrRegion (α : Type) where
  | input (port : α)
  | either (left right : OrRegion α)
  | require (side : α) (continuation : OrRegion α)

def OrRegion.eval {α : Type} (x : α → Bool) : OrRegion α → Bool
  | .input port => x port
  | .either left right => left.eval x || right.eval x
  | .require side continuation => x side && continuation.eval x

def OrRegion.outputs {α : Type} : OrRegion α → List (List α)
  | .input port => [[port]]
  | .either left right => left.outputs ++ right.outputs
  | .require side continuation => continuation.outputs.map (List.cons side)

def OrRegion.termCount {α : Type} : OrRegion α → Nat
  | .input _ => 1
  | .either left right => left.termCount + right.termCount
  | .require _ continuation => continuation.termCount

theorem OrRegion.outputs_length {α : Type} (r : OrRegion α) :
    r.outputs.length = r.termCount := by
  induction r with
  | input port => rfl
  | either left right leftIH rightIH =>
    simp [outputs, termCount, leftIH, rightIH]
  | require side continuation ih =>
    simp [outputs, termCount, ih]

private theorem any_test_if {α : Type} (p : α → Bool) (b : Bool) (s : List α) :
    (s.any fun a => b && p a) = (b && s.any p) := by
  cases b with
  | false => induction s <;> simp_all
  | true => simp

/-- Emitting one term per accepting input evaluates the whole region in two layers. -/
theorem OrRegion.eval_outputs {α : Type} (x : α → Bool) (r : OrRegion α) :
    r.eval x = r.outputs.any (fun term => term.all x) := by
  induction r with
  | input port => simp [eval, outputs]
  | either left right leftIH rightIH =>
    simp [eval, outputs, leftIH, rightIH]
  | require side continuation ih =>
    simp [eval, outputs, ih, List.any_map, Function.comp_def, any_test_if]

end PEqualNP.ResolutionCover.SliceComparator.AlternatingFormulaRank
