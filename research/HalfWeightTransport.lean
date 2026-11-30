import UnitAffineToSharedMinus

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

variable {V : Type} {s : ℕ}

private abbrev numeralWidth (q : ℕ) := q+3
private abbrev rawWidth (q s : ℕ) := numeralWidth q+s
private abbrev coreWidth (q s : ℕ) := rawWidth q s+s

private noncomputable def initialGate (j : ℕ) : Gate V j :=
  if zero : j = 0 then .constant 1
  else if one : j = 1 then .constant (-1)
  else if two : j = 2 then .constant 0
  else .add ⟨j-1, by omega⟩ ⟨1, by omega⟩

private noncomputable def rawGate {i : ℕ} (q : ℕ) (op : Gate V i) : Gate V (numeralWidth q+i) :=
  match op with
  | .input a => .input a
  | _ => .constant 0

private noncomputable def doubledGate (q : ℕ) (g : Fin s) (op : Gate V g.val) :
    Gate V (rawWidth q s+g.val) := by
  classical
  let plus : Fin (rawWidth q s+g.val) := ⟨0, by unfold rawWidth numeralWidth; omega⟩
  let minus : Fin (rawWidth q s+g.val) := ⟨1, by unfold rawWidth numeralWidth; omega⟩
  have before : numeralWidth q+g.val < rawWidth q s+g.val := by
    have := g.isLt
    unfold rawWidth
    omega
  exact match op with
  | .input _ => .add ⟨numeralWidth q+g.val, before⟩ plus
  | .constant c =>
    if c = 1 then .add plus plus else if c = -1 then .add minus minus else .constant 0
  | .maximum l r => .maximum (Fin.natAdd (rawWidth q s) l) (Fin.natAdd (rawWidth q s) r)
  | .add l r => .add (Fin.natAdd (rawWidth q s) l) (Fin.natAdd (rawWidth q s) r)
  | .scale .. => .constant 0

private abbrev initialWire (q s : ℕ) (g : Fin (numeralWidth q)) :
    Fin (coreWidth q s+1) := ((g.castAdd s).castAdd s).castSucc

private abbrev rawWire (q : ℕ) (g : Fin s) : Fin (coreWidth q s+1) :=
  ((Fin.natAdd (numeralWidth q) g).castAdd s).castSucc

private abbrev doubledCore (q : ℕ) (g : Fin s) : Fin (coreWidth q s) :=
  Fin.natAdd (rawWidth q s) g

private abbrev doubledWire (q : ℕ) (g : Fin s) : Fin (coreWidth q s+1) :=
  (doubledCore q g).castSucc

private abbrev subtractCore (q s : ℕ) : Fin (coreWidth q s) :=
  ((Fin.last (q+2)).castAdd s).castAdd s

private noncomputable def transport (C : Circuit V s) (q : ℕ) : Circuit V (coreWidth q s+1) where
  gates := Fin.lastCases (motive := fun g => Gate V g.val)
    (.add (doubledCore q C.output) (subtractCore q s))
    (Fin.addCases (motive := fun g => Gate V g.val)
      (Fin.addCases (motive := fun g => Gate V g.val)
        (fun j : Fin (numeralWidth q) => initialGate j.val)
        (fun g : Fin s => rawGate q (C.gates g)))
      (fun g : Fin s => doubledGate q g (C.gates g)))
  output := Fin.last (coreWidth q s)

private theorem gate_initial (C : Circuit V s) (q : ℕ) (g : Fin (numeralWidth q)) :
    (transport C q).gates (initialWire q s g) = initialGate g.val := by
  simp only [transport, Fin.lastCases_castSucc, Fin.addCases_left]

private theorem gate_raw (C : Circuit V s) (q : ℕ) (g : Fin s) :
    (transport C q).gates (rawWire q g) = rawGate q (C.gates g) := by
  simp only [transport, Fin.lastCases_castSucc, Fin.addCases_left, Fin.addCases_right]

private theorem gate_doubled (C : Circuit V s) (q : ℕ) (g : Fin s) :
    (transport C q).gates (doubledWire q g) = doubledGate q g (C.gates g) := by
  simp only [transport, Fin.lastCases_castSucc, Fin.addCases_right]

private theorem gate_output (C : Circuit V s) (q : ℕ) :
    (transport C q).gates (transport C q).output =
      .add (doubledCore q C.output) (subtractCore q s) := by
  simp only [transport, Fin.lastCases_last]

private theorem wire_cases (q : ℕ) (g : Fin (coreWidth q s+1)) :
    (∃ i, g = initialWire q s i) ∨ (∃ i, g = rawWire q i) ∨
      (∃ i, g = doubledWire q i) ∨ g = Fin.last (coreWidth q s) := by
  refine Fin.lastCases ?_ ?_ g
  · exact Or.inr (Or.inr (Or.inr rfl))
  · intro top
    refine Fin.addCases (motive := fun j =>
      (∃ i, j.castSucc = initialWire q s i) ∨ (∃ i, j.castSucc = rawWire q i) ∨
        (∃ i, j.castSucc = doubledWire q i) ∨ j.castSucc = Fin.last (coreWidth q s))
      (fun j => ?_) (fun j => Or.inr (Or.inr (Or.inl ⟨j,rfl⟩))) top
    refine Fin.addCases (motive := fun j =>
      (∃ i, (j.castAdd s).castSucc = initialWire q s i) ∨
        (∃ i, (j.castAdd s).castSucc = rawWire q i) ∨
          (∃ i, (j.castAdd s).castSucc = doubledWire q i) ∨
            (j.castAdd s).castSucc = Fin.last (coreWidth q s))
      (fun i => Or.inl ⟨i,rfl⟩) (fun i => Or.inr (Or.inl ⟨i,rfl⟩)) j

private theorem transport_shape (C : Circuit V s) (q : ℕ) :
    SharedMinusUnit (transport C q) := by
  have negativeIndex (g : Fin (coreWidth q s+1))
      (negative : (transport C q).gates g = .constant (-1)) : g.val = 1 := by
    rcases wire_cases q g with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩ | rfl
    · rw [gate_initial] at negative
      change j.val = 1
      unfold initialGate at negative
      split_ifs at negative <;> first | assumption | norm_num at negative
    · rw [gate_raw] at negative
      cases h : C.gates j <;> norm_num [rawGate, h] at negative
    · rw [gate_doubled] at negative
      cases h : C.gates j <;> simp only [doubledGate, h] at negative <;>
        (try split_ifs at negative) <;> norm_num at negative
    · change (transport C q).gates (transport C q).output = .constant (-1) at negative
      rw [gate_output] at negative
      cases negative
  refine ⟨?_,fun a b ha hb => Fin.ext ((negativeIndex a ha).trans (negativeIndex b hb).symm)⟩
  intro g
  rcases wire_cases q g with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩ | rfl
  · rw [gate_initial]
    unfold initialGate
    split_ifs <;> simp [Gate.IsUnitConstantBasis]
  · rw [gate_raw]
    cases C.gates j <;> simp [rawGate, Gate.IsUnitConstantBasis]
  · rw [gate_doubled]
    cases C.gates j <;> simp only [doubledGate] <;> (try split_ifs) <;>
      simp [Gate.IsUnitConstantBasis]
  · change ((transport C q).gates (transport C q).output).IsUnitConstantBasis
    rw [gate_output]
    trivial

private def doubledEmbedding (q : ℕ) : Fin s ↪ Fin (coreWidth q s+1) where
  toFun := doubledWire q
  inj' := by
    intro a b h
    apply Fin.ext
    have eq := congrArg Fin.val h
    change rawWidth q s+a.val = rawWidth q s+b.val at eq
    omega

private theorem isMax_doubled (C : Circuit V s) (q : ℕ) (g : Fin s) :
    (transport C q).isMaximum (doubledWire q g) = C.isMaximum g := by
  simp only [Circuit.isMaximum, gate_doubled]
  cases C.gates g <;> simp only [doubledGate]
  split_ifs <;> rfl

private theorem maximum_count (C : Circuit V s) (q : ℕ) :
    (transport C q).maximumGates.card = C.maximumGates.card := by
  have same : (transport C q).maximumGates = C.maximumGates.map (doubledEmbedding q) := by
    ext g
    simp only [Circuit.mem_maximumGates, Finset.mem_map]
    constructor
    · intro maximum
      rcases wire_cases q g with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩ | rfl
      · simp only [Circuit.isMaximum, gate_initial, initialGate] at maximum
        split_ifs at maximum
      · simp only [Circuit.isMaximum, gate_raw] at maximum
        cases h : C.gates j <;> simp [h, rawGate] at maximum
      · exact ⟨j,(isMax_doubled C q j).symm.trans maximum,rfl⟩
      · change (transport C q).isMaximum (transport C q).output = true at maximum
        simp only [Circuit.isMaximum, gate_output] at maximum
        cases maximum
    · rintro ⟨j, maximum, rfl⟩
      exact (isMax_doubled C q j).trans maximum
  rw [same, Finset.card_map]

private abbrev plusIndex (q : ℕ) : Fin (numeralWidth q) := ⟨0,by unfold numeralWidth; omega⟩
private abbrev minusIndex (q : ℕ) : Fin (numeralWidth q) := ⟨1,by unfold numeralWidth; omega⟩

private theorem eval_initial_plus (C : Circuit V s) (q : ℕ) (w : V → ℝ) :
    eval (transport C q) w (initialWire q s (plusIndex q)) = 1 := by
  rw [eval, gate_initial]
  simp [initialGate]

private theorem eval_initial_minus (C : Circuit V s) (q : ℕ) (w : V → ℝ) :
    eval (transport C q) w (initialWire q s (minusIndex q)) = -1 := by
  rw [eval, gate_initial]
  norm_num [initialGate]

private theorem eval_initial_shift (C : Circuit V s) (q : ℕ) (w : V → ℝ)
    (k : ℕ) (cap : k ≤ q) :
    eval (transport C q) w (initialWire q s ⟨k+2,by unfold numeralWidth; omega⟩) = -(k:ℝ) := by
  induction k with
  | zero =>
    rw [eval, gate_initial]
    norm_num [initialGate]
  | succ k ih =>
    let j : Fin (numeralWidth q) := ⟨k+1+2,by unfold numeralWidth; omega⟩
    have jVal : j.val = k+1+2 := rfl
    have prev : k+2 < (initialWire q s j).val := by
      change k+2 < j.val
      omega
    have minus : 1 < (initialWire q s j).val := by
      change 1 < j.val
      omega
    have gate : (transport C q).gates (initialWire q s j) =
        .add ⟨k+2,prev⟩ ⟨1,minus⟩ := by
      rw [gate_initial]
      simp [initialGate, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega,
        show j.val ≠ 2 by omega, show j.val-1 = k+2 by omega]
    change eval (transport C q) w (initialWire q s j) = _
    rw [eval, gate]
    change eval (transport C q) w (initialWire q s ⟨k+2,by unfold numeralWidth; omega⟩) +
      eval (transport C q) w (initialWire q s (minusIndex q)) = _
    rw [ih (by omega), eval_initial_minus]
    push_cast
    ring

private theorem eval_doubled (C : Circuit V s) (shape : SharedMinusUnit C) (q : ℕ)
    (w : V → ℝ) (g : Fin s) :
    eval (transport C q) w (doubledWire q g) = 2*eval C (fun i => (1+w i)/2) g := by
  rw [eval, gate_doubled]
  conv_rhs => rw [eval]
  cases gate : C.gates g with
  | input i =>
    simp only [doubledGate]
    change eval (transport C q) w (rawWire q g) +
      eval (transport C q) w (initialWire q s (plusIndex q)) = 2*((1+w i)/2)
    have raw : eval (transport C q) w (rawWire q g) = w i := by
      rw [eval, gate_raw, gate]
      rfl
    rw [raw, eval_initial_plus]
    ring
  | constant c =>
    have basis := shape.basis g
    rw [gate] at basis
    change c=0 ∨ c=1 ∨ c= -1 at basis
    rcases basis with rfl | rfl | rfl
    · norm_num [doubledGate]
    · simp only [doubledGate]
      change eval (transport C q) w (initialWire q s (plusIndex q)) +
        eval (transport C q) w (initialWire q s (plusIndex q)) = 2*1
      rw [eval_initial_plus]
      norm_num
    · simp only [doubledGate, ite_eq_right (by norm_num : (-1:ℝ)≠1)]
      change eval (transport C q) w (initialWire q s (minusIndex q)) +
        eval (transport C q) w (initialWire q s (minusIndex q)) = 2*(-1)
      rw [eval_initial_minus]
      norm_num
  | maximum a b =>
    simp only [doubledGate]
    change max (eval (transport C q) w (doubledWire q (child g a)))
      (eval (transport C q) w (doubledWire q (child g b))) = _
    rw [eval_doubled C shape q w (child g a), eval_doubled C shape q w (child g b)]
    exact (mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)).symm
  | add a b =>
    simp only [doubledGate]
    change eval (transport C q) w (doubledWire q (child g a)) +
      eval (transport C q) w (doubledWire q (child g b)) = _
    rw [eval_doubled C shape q w (child g a), eval_doubled C shape q w (child g b)]
    ring
  | scale c positive a =>
    have impossible := shape.basis g
    rw [gate] at impossible
    exact False.elim impossible
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- Double each gate after halving the shifted inputs, then subtract the fixed
rank. Only the original maximum gates contribute to the maximum count. -/
theorem exists_half_weight_transport (C : Circuit V s) (shape : SharedMinusUnit C) (q : ℕ) :
    ∃ (t : ℕ) (D : Circuit V t), t ≤ q+2*s+4 ∧ SharedMinusUnit D ∧
      D.maximumGates.card = C.maximumGates.card ∧
      ∀ w, eval D w D.output = 2*eval C (fun i => (1+w i)/2) C.output - (q:ℝ) := by
  refine ⟨coreWidth q s+1,transport C q,?_,transport_shape C q,maximum_count C q,?_⟩
  · unfold coreWidth rawWidth numeralWidth
    omega
  · intro w
    rw [eval, gate_output]
    change eval (transport C q) w (doubledWire q C.output) +
      eval (transport C q) w (initialWire q s ⟨q+2,by unfold numeralWidth; omega⟩) = _
    rw [eval_doubled C shape, eval_initial_shift C q w q (le_refl q)]
    ring

end PEqualNP.ResolutionCover.ScaledMaxPlus
