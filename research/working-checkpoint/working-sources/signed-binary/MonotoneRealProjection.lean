import ApproximateScaledMaxPlusMatching

namespace PEqualNP.ResolutionCover.MonotoneReal

variable {U V : Type} {s j : Nat}

/-- An arbitrary nondecreasing real operation on at most two earlier values. -/
inductive Gate (V : Type) (j : Nat) where
  | input (i : V)
  | constant (value : ℝ)
  | unary (f : ℝ → ℝ) (mono : Monotone f) (p : Fin j)
  | binary (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin j)

/-- The budget counts every vertex of the DAG, including input and constant leaves. -/
structure Circuit (V : Type) (s : Nat) where
  gates : (g : Fin s) → Gate V g.val
  output : Fin s

abbrev child (g : Fin s) (p : Fin g.val) : Fin s := ScaledMaxPlus.child g p

noncomputable def Circuit.eval (C : Circuit V s) (w : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input i => w i
  | .constant value => value
  | .unary f _ p => f (C.eval w (child g p))
  | .binary f _ l r => f (C.eval w (child g l), C.eval w (child g r))
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

theorem Circuit.eval_step (C : Circuit V s) (w : V → ℝ) (g : Fin s) :
    C.eval w g = match C.gates g with
      | .input i => w i
      | .constant value => value
      | .unary f _ p => f (C.eval w (child g p))
      | .binary f _ l r => f (C.eval w (child g l), C.eval w (child g r)) := by
  rw [Circuit.eval]

theorem Circuit.eval_mono (C : Circuit V s) {w w' : V → ℝ}
    (mono : ∀ i, w i ≤ w' i) (g : Fin s) : C.eval w g ≤ C.eval w' g := by
  rw [C.eval_step w g, C.eval_step w' g]
  cases C.gates g with
  | input i => exact mono i
  | constant _ => exact le_rfl
  | unary _ h p => exact h (eval_mono C mono (child g p))
  | binary _ h l r =>
    exact h ⟨eval_mono C mono (child g l), eval_mono C mono (child g r)⟩
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

noncomputable def bitValue (b : Bool) : ℝ := if b then 1 else 0

noncomputable def binary (x : V → Bool) : V → ℝ := fun i => bitValue (x i)

/-- The projection may duplicate coordinates or replace them with binary constants. -/
noncomputable def projectInput (wires : V → Bool ⊕ U) (x : U → ℝ) : V → ℝ :=
  fun i => (wires i).elim bitValue x

noncomputable def inputWeights (wires : V → Bool ⊕ U) (x : U → Bool) : V → ℝ :=
  projectInput wires (binary x)

private noncomputable def Gate.project (g : Gate V j) (wires : V → Bool ⊕ U) : Gate U j :=
  match g with
  | .input i => (wires i).elim (fun b => .constant (bitValue b)) Gate.input
  | .constant value => .constant value
  | .unary f h p => .unary f h p
  | .binary f h l r => .binary f h l r

noncomputable def Circuit.project (C : Circuit V s) (wires : V → Bool ⊕ U) : Circuit U s where
  gates g := (C.gates g).project wires
  output := C.output

theorem eval_project (C : Circuit V s) (wires : V → Bool ⊕ U) (x : U → ℝ) (g : Fin s) :
    (C.project wires).eval x g = C.eval (projectInput wires x) g := by
  have gate : (C.project wires).gates g = (C.gates g).project wires := rfl
  rw [(C.project wires).eval_step x g, C.eval_step (projectInput wires x) g, gate]
  cases C.gates g with
  | input i => cases image : wires i <;> simp [Gate.project, projectInput, image]
  | constant _ => rfl
  | unary f h p =>
    change f ((C.project wires).eval x (child g p)) = f (C.eval (projectInput wires x) (child g p))
    rw [eval_project C wires x (child g p)]
  | binary f h l r =>
    change f ((C.project wires).eval x (child g l), (C.project wires).eval x (child g r)) = _
    rw [eval_project C wires x (child g l), eval_project C wires x (child g r)]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

noncomputable def threshold (θ value : ℝ) : ℝ := if θ ≤ value then 1 else 0

theorem threshold_mono (θ : ℝ) : Monotone (threshold θ) := by
  intro a b hab
  by_cases ha : θ ≤ a
  · simp [threshold, ha, ha.trans hab]
  · by_cases hb : θ ≤ b <;> simp [threshold, ha, hb]

noncomputable def Circuit.withThreshold (C : Circuit V s) (θ : ℝ) : Circuit V (s + 1) where
  gates := Fin.lastCases (motive := fun g => Gate V g.val)
    (.unary (threshold θ) (threshold_mono θ) C.output) C.gates
  output := Fin.last s

private theorem eval_previous (C : Circuit V s) (θ : ℝ) (w : V → ℝ) (g : Fin s) :
    (C.withThreshold θ).eval w g.castSucc = C.eval w g := by
  have gate : (C.withThreshold θ).gates g.castSucc = C.gates g := by simp [Circuit.withThreshold]
  rw [(C.withThreshold θ).eval_step w g.castSucc, C.eval_step w g, gate]
  cases C.gates g with
  | input _ => rfl
  | constant _ => rfl
  | unary f h p =>
    change f ((C.withThreshold θ).eval w (child g p).castSucc) = f (C.eval w (child g p))
    rw [eval_previous C θ w (child g p)]
  | binary f h l r =>
    change f ((C.withThreshold θ).eval w (child g l).castSucc,
      (C.withThreshold θ).eval w (child g r).castSucc) = _
    rw [eval_previous C θ w (child g l), eval_previous C θ w (child g r)]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

theorem eval_withThreshold (C : Circuit V s) (θ : ℝ) (w : V → ℝ) :
    (C.withThreshold θ).eval w (C.withThreshold θ).output = threshold θ (C.eval w C.output) := by
  have gate : (C.withThreshold θ).gates (Fin.last s) =
      .unary (threshold θ) (threshold_mono θ) C.output := by simp [Circuit.withThreshold]
  change (C.withThreshold θ).eval w (Fin.last s) = _
  rw [(C.withThreshold θ).eval_step w (Fin.last s), gate]
  change threshold θ ((C.withThreshold θ).eval w C.output.castSucc) = _
  rw [eval_previous C θ w C.output]

private noncomputable def scaledGate : ScaledMaxPlus.Gate V j → Gate V j
  | .input i => .input i
  | .constant c => .constant c
  | .maximum l r => .binary (fun p => max p.1 p.2) (fun _ _ h => max_le_max h.1 h.2) l r
  | .add l r => .binary (fun p => p.1 + p.2) (fun _ _ h => add_le_add h.1 h.2) l r
  | .scale c positive p =>
    .unary (fun z => c * z) (fun _ _ h => mul_le_mul_of_nonneg_left h positive.le) p

noncomputable def Circuit.ofScaledMaxPlus (C : ScaledMaxPlus.Circuit V s) : Circuit V s where
  gates g := scaledGate (C.gates g)
  output := C.output

theorem eval_ofScaledMaxPlus (C : ScaledMaxPlus.Circuit V s) (w : V → ℝ) (g : Fin s) :
    (Circuit.ofScaledMaxPlus C).eval w g = ScaledMaxPlus.eval C w g := by
  have gate : (Circuit.ofScaledMaxPlus C).gates g = scaledGate (C.gates g) := rfl
  rw [(Circuit.ofScaledMaxPlus C).eval_step w g, ScaledMaxPlus.eval, gate]
  cases C.gates g with
  | input _ => rfl
  | constant _ => rfl
  | maximum l r =>
    change max ((Circuit.ofScaledMaxPlus C).eval w (child g l))
      ((Circuit.ofScaledMaxPlus C).eval w (child g r)) = _
    rw [eval_ofScaledMaxPlus C w (child g l), eval_ofScaledMaxPlus C w (child g r)]
  | add l r =>
    change (Circuit.ofScaledMaxPlus C).eval w (child g l) +
      (Circuit.ofScaledMaxPlus C).eval w (child g r) = _
    rw [eval_ofScaledMaxPlus C w (child g l), eval_ofScaledMaxPlus C w (child g r)]
  | scale c positive p =>
    change c * (Circuit.ofScaledMaxPlus C).eval w (child g p) = _
    rw [eval_ofScaledMaxPlus C w (child g p)]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

end PEqualNP.ResolutionCover.MonotoneReal

namespace PEqualNP.ResolutionCover

def MonotoneRealDecides (U : Type) (budget : ℕ) (f : (U → Bool) → Bool) : Prop :=
  ∃ (t : ℕ) (D : MonotoneReal.Circuit U t), t ≤ budget ∧
    ∀ x : U → Bool, D.eval (MonotoneReal.binary x) D.output = MonotoneReal.bitValue (f x)

namespace MonotoneReal

theorem project_threshold_decides {U V : Type} {s : ℕ} (C : Circuit V s)
    (wires : V → Bool ⊕ U) (θ : ℝ) (f : (U → Bool) → Bool)
    (correct : ∀ x, θ ≤ C.eval (inputWeights wires x) C.output ↔ f x = true) :
    MonotoneRealDecides U (s + 1) f := by
  refine ⟨s + 1, (C.project wires).withThreshold θ, le_rfl, fun x => ?_⟩
  rw [eval_withThreshold, eval_project]
  change threshold θ (C.eval (inputWeights wires x) C.output) = bitValue (f x)
  simp [threshold, bitValue, correct x]

theorem scaled_project_threshold_decides {U V : Type} {s : ℕ} (C : ScaledMaxPlus.Circuit V s)
    (wires : V → Bool ⊕ U) (θ : ℝ) (f : (U → Bool) → Bool)
    (correct : ∀ x, θ ≤ ScaledMaxPlus.eval C (inputWeights wires x) C.output ↔ f x = true) :
    MonotoneRealDecides U (s + 1) f := by
  apply project_threshold_decides (Circuit.ofScaledMaxPlus C) wires θ f
  intro x
  rw [eval_ofScaledMaxPlus]
  exact correct x

end MonotoneReal

end PEqualNP.ResolutionCover
