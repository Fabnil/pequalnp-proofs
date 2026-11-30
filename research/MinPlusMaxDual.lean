import MinPlusCircuit
import UnitAffineToSharedMinus

namespace PEqualNP.ResolutionCover.MinPlus

open ExplicitReal (Weight unitWeight)

variable {V : Type} {s : ℕ}

private abbrev rawIndex (g : Fin s) : Fin (s+s+1) := (g.castAdd s).castSucc
private abbrev dualIndex (g : Fin s) : Fin (s+s+1) := (Fin.natAdd s g).castSucc

private def rawGate (C : Circuit V s) (g : Fin s) : ExplicitReal.Gate V g.val :=
  match C.gates g with
  | .input v => .input v
  | _ => .affine 0 []

private def dualGate (C : Circuit V s) (g : Fin s) : ExplicitReal.Gate V (s+g.val) :=
  match C.gates g with
  | .input _ => .affine ((-2:ℤ):ℚ) [(g.castLE (Nat.le_add_right _ _),unitWeight)]
  | .constant n => .affine ((-(n:ℤ)):ℚ) []
  | .minimum l r => .maximum (Fin.natAdd s l) (Fin.natAdd s r)
  | .add l r => .affine 0 [(Fin.natAdd s l,unitWeight),(Fin.natAdd s r,unitWeight)]

private def finishGate (C : Circuit V s) (q : ℕ) : ExplicitReal.Gate V (s+s) :=
  .affine ((((2*q):ℕ):ℤ):ℚ) [(Fin.natAdd s C.output,unitWeight)]

private def explicitDual (C : Circuit V s) (q : ℕ) : ExplicitReal.Circuit V (s+s+1) where
  gates := Fin.lastCases (motive := fun g => ExplicitReal.Gate V g.val) (finishGate C q)
    (Fin.addCases (motive := fun g => ExplicitReal.Gate V g.val) (rawGate C) (dualGate C))
  output := Fin.last (s+s)

private theorem rawGate_at (C : Circuit V s) (q : ℕ) (g : Fin s) :
    (explicitDual C q).gates (rawIndex g) = rawGate C g := by
  simp [explicitDual, rawIndex, Fin.addCases_left]

private theorem dualGate_at (C : Circuit V s) (q : ℕ) (g : Fin s) :
    (explicitDual C q).gates (dualIndex g) = dualGate C g := by
  simp only [explicitDual, dualIndex, Fin.lastCases_castSucc, Fin.addCases_right]

private theorem finishGate_at (C : Circuit V s) (q : ℕ) :
    (explicitDual C q).gates (explicitDual C q).output = finishGate C q := by
  simp [explicitDual]

private theorem eval_rawGate (C : Circuit V s) (q : ℕ) (w : V → ℝ) (g : Fin s) {v : V}
    (input : C.gates g = .input v) :
    ExplicitReal.eval (explicitDual C q) w (rawIndex g) = w v := by
  rw [ExplicitReal.eval, rawGate_at, rawGate, input]

private theorem eval_dualGate (C : Circuit V s) (q : ℕ) (w : V → ℝ) (g : Fin s) :
    ExplicitReal.eval (explicitDual C q) w (dualIndex g) = -C.eval (fun i => 2-w i) g := by
  have prior (a : Fin g.val) := eval_dualGate C q w (child g a)
  rw [ExplicitReal.eval, dualGate_at, dualGate, Circuit.eval]
  cases op : C.gates g with
  | input v =>
    change (((-2:ℤ):ℚ):ℝ) + ((unitWeight.val:ℝ)*ExplicitReal.eval (explicitDual C q) w (rawIndex g)+0) =
      -(2-w v)
    rw [eval_rawGate C q w g op]
    norm_num [unitWeight]
    ring
  | constant n =>
    change (((-(n:ℤ)):ℚ):ℝ) + 0 = -(n:ℝ)
    simp
  | minimum l r =>
    change max (ExplicitReal.eval (explicitDual C q) w (dualIndex (child g l)))
      (ExplicitReal.eval (explicitDual C q) w (dualIndex (child g r))) =
        -(min (C.eval (fun i => 2-w i) (child g l)) (C.eval (fun i => 2-w i) (child g r)))
    rw [prior l, prior r]
    exact max_neg_neg _ _
  | add l r =>
    change ((0:ℚ):ℝ) + ((unitWeight.val:ℝ)*ExplicitReal.eval (explicitDual C q) w (dualIndex (child g l)) +
      ((unitWeight.val:ℝ)*ExplicitReal.eval (explicitDual C q) w (dualIndex (child g r))+0)) =
        -(C.eval (fun i => 2-w i) (child g l)+C.eval (fun i => 2-w i) (child g r))
    rw [prior l, prior r]
    simp [unitWeight, add_comm]
termination_by g.val
decreasing_by exact child_lt _ _

private theorem eval_explicitDual (C : Circuit V s) (q : ℕ) (w : V → ℝ) :
    ExplicitReal.eval (explicitDual C q) w (explicitDual C q).output =
      2*(q:ℝ)-C.eval (fun i => 2-w i) C.output := by
  rw [ExplicitReal.eval, finishGate_at]
  change (((((2*q):ℕ):ℤ):ℚ):ℝ) +
    ((unitWeight.val:ℝ)*ExplicitReal.eval (explicitDual C q) w (dualIndex C.output)+0) = _
  rw [eval_dualGate]
  simp [unitWeight, sub_eq_add_neg]

private def ValidGate {j : ℕ} (A : ℕ) (g : ExplicitReal.Gate V j) : Prop :=
  g.IsBinaryMaxAffine ∧ (∀ a ∈ g.parameters, a.den=1 ∧ a.num.natAbs ≤ A) ∧
    ∀ b refs, g=.affine b refs → ∀ r ∈ refs, r.2.val=1

private theorem valid_affine {j A : ℕ} (z : ℤ) (refs : List (Fin j × Weight))
    (small : z.natAbs ≤ A) (arity : refs.length ≤ 2) (one : 1 ≤ A)
    (units : ∀ r ∈ refs, r.2.val=1) :
    ValidGate A (ExplicitReal.Gate.affine (V:=V) (z:ℚ) refs) := by
  refine ⟨arity,?_,?_⟩
  · intro a member
    rcases List.mem_cons.mp member with rfl | inside
    · simpa using small
    · obtain ⟨r, hit, rfl⟩ := List.mem_map.mp inside
      simp [units r hit, one]
  · intro _ _ same
    cases same
    exact units

private theorem rawGate_valid (C : Circuit V s) (q : ℕ) (g : Fin s) :
    ValidGate (2*q+2) (rawGate C g) := by
  unfold rawGate
  cases C.gates g
  · simp [ValidGate, ExplicitReal.Gate.IsBinaryMaxAffine, ExplicitReal.Gate.parameters]
  all_goals exact valid_affine (V:=V) 0 [] (by simp) (by simp) (by omega) (by simp)

private theorem dualGate_valid (C : Circuit V s) {q : ℕ} (bounded : C.BoundedConstants q)
    (g : Fin s) : ValidGate (2*q+2) (dualGate C g) := by
  unfold dualGate
  cases op : C.gates g with
  | input _ => exact valid_affine (-2) _ (by simp) (by simp) (by omega) (by simp [unitWeight])
  | constant n =>
    have cap := bounded g n op
    exact valid_affine (-(n:ℤ)) [] (by simp; omega) (by simp) (by omega) (by simp)
  | minimum _ _ => simp [ValidGate, ExplicitReal.Gate.IsBinaryMaxAffine, ExplicitReal.Gate.parameters]
  | add _ _ => exact valid_affine 0 _ (by simp) (by simp) (by omega) (by simp [unitWeight])

private theorem explicitDual_valid (C : Circuit V s) {q : ℕ} (bounded : C.BoundedConstants q)
    (g : Fin (s+s+1)) : ValidGate (2*q+2) ((explicitDual C q).gates g) := by
  refine Fin.lastCases (motive := fun i => ValidGate (2*q+2) ((explicitDual C q).gates i)) ?_ ?_ g
  · change ValidGate (2*q+2) ((explicitDual C q).gates (explicitDual C q).output)
    rw [finishGate_at]
    unfold finishGate
    exact valid_affine (((2*q):ℕ):ℤ) [(Fin.natAdd s C.output,unitWeight)]
      (by rw [Int.natAbs_natCast]; omega) (by simp) (by omega) (by simp [unitWeight])
  · intro k
    refine Fin.addCases (motive := fun i => ValidGate (2*q+2) ((explicitDual C q).gates i.castSucc))
      ?_ ?_ k
    · intro i
      rw [rawGate_at]
      exact rawGate_valid C q i
    · intro i
      rw [dualGate_at]
      exact dualGate_valid C bounded i

/-- Compiling the max-plus dual preserves the affine weight complement
exactly. All negative constants in the resulting circuit share one leaf. -/
theorem exists_shared_minus_dual (C : Circuit V s) {q : ℕ} (bounded : C.BoundedConstants q) :
    ∃ (t : ℕ) (D : ScaledMaxPlus.Circuit V t), t ≤ 4*s+4*q+9 ∧ ScaledMaxPlus.SharedMinusUnit D ∧
      ∀ w, ScaledMaxPlus.eval D w D.output = 2*(q:ℝ)-C.eval (fun i => 2-w i) C.output := by
  let P := explicitDual C q
  have gates (i : Fin (s+s+1)) : ValidGate (2*q+2) (P.gates i) :=
    explicitDual_valid C bounded i
  have shape : ExplicitReal.BinaryMaxAffine P := fun i => (gates i).1
  have integral : ExplicitReal.IntegralUnitParameters P (2*q+2) := by
    refine ⟨?_, fun i => (gates i).2.2⟩
    intro a member
    obtain ⟨l, listed, inside⟩ := List.mem_flatten.mp member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp listed
    exact (gates i).2.1 a inside
  obtain ⟨t,D,cap,good,run⟩ :=
    ScaledMaxPlus.exists_shared_minus_of_binary_max_affine P (2*q+2) shape integral
  exact ⟨t,D,by omega,good,fun w => (run w).trans (eval_explicitDual C q w)⟩

end PEqualNP.ResolutionCover.MinPlus
