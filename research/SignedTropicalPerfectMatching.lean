import MonotoneCliqueMatching

/-!
# Exact binary max-plus optimization with real constants

Reaching the all-one value of a real max-plus circuit on a binary mask can be
tested by a monotone Boolean circuit. At a maximum, only branches attaining
the all-one value can certify equality. Addition requires both children to
attain their all-one values, and positive scaling preserves equality.

Flattening the conjunctions between maxima gives a budget depending only on
the input count and the number of maximum gates. The model permits real
constant leaves of either sign and positive real scaling gates.

On the sparse 3DM boards from the earlier CLIQUE projection, we specialize the
real circuit to the graph inputs before translating. The transfer requires the
threshold promise on the projected masks. Exact binary-cost optimization
satisfies that promise. The final theorem takes a CLIQUE size lower bound as a
hypothesis, for instance the published bound of Cavalar, Kumar and Rossman.
-/
namespace PEqualNP.SignedTropical

/-- The operands of a gate refer only to earlier positions. -/
inductive Gate (v j : ℕ) where
  | input (i : Fin v)
  | constant (c : ℝ)
  | maximum (l r : Fin j)
  | add (l r : Fin j)
  | scale (c : ℝ) (positive : 0 < c) (z : Fin j)

structure Circuit (v s : ℕ) where
  gates : (g : Fin s) → Gate v g.val
  output : Fin s

variable {v s : ℕ}

def child (g : Fin s) (i : Fin g.val) : Fin s :=
  ⟨i.val,i.isLt.trans g.isLt⟩

theorem child_lt (g : Fin s) (i : Fin g.val) : (child g i).val < g.val := i.isLt

noncomputable def eval (C : Circuit v s) (w : Fin v → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input i => w i
  | .constant c => c
  | .maximum l r => max (eval C w (child g l)) (eval C w (child g r))
  | .add l r => eval C w (child g l) + eval C w (child g r)
  | .scale c _ z => c * eval C w (child g z)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem eval_step (C : Circuit v s) (w : Fin v → ℝ) (g : Fin s) :
    eval C w g = match C.gates g with
      | .input i => w i
      | .constant c => c
      | .maximum l r => max (eval C w (child g l)) (eval C w (child g r))
      | .add l r => eval C w (child g l) + eval C w (child g r)
      | .scale c _ z => c * eval C w (child g z) := by
  rw [eval]

noncomputable def binary (x : Fin v → Bool) : Fin v → ℝ :=
  fun i => if x i then 1 else 0

theorem binary_le_one (x : Fin v → Bool) (i : Fin v) : binary x i ≤ 1 := by
  cases h : x i <;> norm_num [binary,h]

def Circuit.Top (C : Circuit v s) (x : Fin v → Bool) (g : Fin s) : Prop :=
  eval C (binary x) g = eval C (fun _ => 1) g

def Circuit.isMaximum (C : Circuit v s) (g : Fin s) : Bool :=
  match C.gates g with
  | .maximum _ _ => true
  | _ => false

def Circuit.maximumGates (C : Circuit v s) : Finset (Fin s) :=
  Finset.univ.filter (fun g => C.isMaximum g = true)

def Circuit.maxCount (C : Circuit v s) : ℕ := C.maximumGates.card

@[simp] theorem Circuit.mem_maximumGates (C : Circuit v s) (g : Fin s) :
    g ∈ C.maximumGates ↔ C.isMaximum g = true := by
  simp [Circuit.maximumGates]

/-- Positive scaling and the binary operations preserve the coordinatewise order. -/
theorem eval_mono (C : Circuit v s) {w w' : Fin v → ℝ}
    (h : ∀ i, w i ≤ w' i) (g : Fin s) : eval C w g ≤ eval C w' g := by
  rw [eval_step C w g,eval_step C w' g]
  cases C.gates g with
  | input i => exact h i
  | constant _ => exact le_rfl
  | maximum l r => exact max_le_max (eval_mono C h (child g l)) (eval_mono C h (child g r))
  | add l r => exact add_le_add (eval_mono C h (child g l)) (eval_mono C h (child g r))
  | scale c positive z => exact mul_le_mul_of_nonneg_left (eval_mono C h (child g z)) positive.le
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem max_eq_top_iff {a b A B : ℝ} (left : a ≤ A) (right : b ≤ B) :
    max a b = max A B ↔
      (A = max A B ∧ a = A) ∨ (B = max A B ∧ b = B) := by
  constructor
  · intro eq
    rcases le_total a b with less | less
    · have best : b = max A B := (max_eq_right less).symm.trans eq
      have tie : B = max A B := le_antisymm (le_max_right _ _) (best ▸ right)
      exact Or.inr ⟨tie,best.trans tie.symm⟩
    · have best : a = max A B := (max_eq_left less).symm.trans eq
      have tie : A = max A B := le_antisymm (le_max_left _ _) (best ▸ left)
      exact Or.inl ⟨tie,best.trans tie.symm⟩
  · rintro (⟨tie,eq⟩ | ⟨tie,eq⟩)
    · exact le_antisymm (max_le_max left right)
        ((tie.symm.trans eq.symm).le.trans (le_max_left _ _))
    · exact le_antisymm (max_le_max left right)
        ((tie.symm.trans eq.symm).le.trans (le_max_right _ _))

/-- Local rules for reaching a gate's value at the all-ones input. -/
theorem top_iff (C : Circuit v s) (x : Fin v → Bool) (g : Fin s) :
    C.Top x g ↔ match C.gates g with
      | .input i => x i = true
      | .constant _ => True
      | .maximum l r =>
          (eval C (fun _ => 1) (child g l) = eval C (fun _ => 1) g ∧ C.Top x (child g l)) ∨
          (eval C (fun _ => 1) (child g r) = eval C (fun _ => 1) g ∧ C.Top x (child g r))
      | .add l r => C.Top x (child g l) ∧ C.Top x (child g r)
      | .scale _ _ z => C.Top x (child g z) := by
  have bound (p : Fin s) : eval C (binary x) p ≤ eval C (fun _ => 1) p :=
    eval_mono C (binary_le_one x) p
  unfold Circuit.Top
  rw [eval_step C (binary x) g,eval_step C (fun _ => 1) g]
  cases C.gates g with
  | input i => cases h : x i <;> norm_num [binary,h]
  | constant _ => simp
  | maximum l r => exact max_eq_top_iff (bound (child g l)) (bound (child g r))
  | add l r =>
    have left := bound (child g l)
    have right := bound (child g r)
    constructor
    · intro eq
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨eqL,eqR⟩
      exact congrArg₂ (· + ·) eqL eqR
  | scale c positive z =>
    exact ⟨mul_left_cancel₀ positive.ne',fun eq => congrArg (c * ·) eq⟩

end PEqualNP.SignedTropical

namespace PEqualNP.SignedTropical

variable {v w s j : ℕ}

/-- Specialize inputs to Boolean constants or identify them with new inputs. -/
def projectWeights (σ : Fin v → Bool ⊕ Fin w) (x : Fin w → ℝ) : Fin v → ℝ :=
  fun i => (σ i).elim (fun b => if b then 1 else 0) x

def Gate.rewire (g : Gate v j) (σ : Fin v → Bool ⊕ Fin w) : Gate w j :=
  match g with
  | .input i => (σ i).elim (fun b => .constant (if b then 1 else 0)) .input
  | .constant c => .constant c
  | .maximum l r => .maximum l r
  | .add l r => .add l r
  | .scale c positive z => .scale c positive z

def Circuit.rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) : Circuit w s :=
  ⟨fun g => (C.gates g).rewire σ,C.output⟩

@[simp] theorem Circuit.gates_rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) (g : Fin s) :
    (C.rewire σ).gates g = (C.gates g).rewire σ := rfl

@[simp] theorem Circuit.output_rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) :
    (C.rewire σ).output = C.output := rfl

@[simp] theorem Circuit.isMaximum_rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) (g : Fin s) :
    (C.rewire σ).isMaximum g = C.isMaximum g := by
  simp only [Circuit.isMaximum,Circuit.gates_rewire]
  cases C.gates g with
  | input i => cases h : σ i <;> simp [Gate.rewire,h]
  | constant _ => rfl
  | maximum _ _ => rfl
  | add _ _ => rfl
  | scale _ _ _ => rfl

@[simp] theorem Circuit.maxCount_rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) :
    (C.rewire σ).maxCount = C.maxCount := by
  simp [Circuit.maxCount,Circuit.maximumGates]

theorem eval_rewire (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) (x : Fin w → ℝ) (g : Fin s) :
    eval (C.rewire σ) x g = eval C (projectWeights σ x) g := by
  rw [eval_step (C.rewire σ) x g,eval_step C (projectWeights σ x) g,Circuit.gates_rewire]
  cases C.gates g with
  | input i => cases h : σ i <;> simp [Gate.rewire,projectWeights,h]
  | constant _ => rfl
  | maximum l r => exact congrArg₂ max (eval_rewire C σ x (child g l)) (eval_rewire C σ x (child g r))
  | add l r => exact congrArg₂ (· + ·) (eval_rewire C σ x (child g l)) (eval_rewire C σ x (child g r))
  | scale c _ z => exact congrArg (c * ·) (eval_rewire C σ x (child g z))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem projectWeights_binary (σ : Fin v → Bool ⊕ Fin w) (x : Fin w → Bool) :
    projectWeights σ (binary x) = binary (fun i => (σ i).elim id x) := by
  funext i
  cases h : σ i <;> simp [projectWeights,binary,h]

theorem eval_rewire_binary (C : Circuit v s) (σ : Fin v → Bool ⊕ Fin w) (x : Fin w → Bool)
    (g : Fin s) : eval (C.rewire σ) (binary x) g = eval C (binary (fun i => (σ i).elim id x)) g := by
  rw [eval_rewire,projectWeights_binary]

end PEqualNP.SignedTropical

namespace PEqualNP.SignedTropical.Circuit

variable {v s : ℕ}

/-- A Boolean input or the equality test at a maximum gate. -/
abbrev Atom (v s : ℕ) := Fin v ⊕ Fin s

noncomputable def topBit (C : Circuit v s) (g : Fin s) (x : Fin v → Bool) : Bool := by
  classical
  exact decide (C.Top x g)

@[simp] theorem topBit_true (C : Circuit v s) (g : Fin s) (x : Fin v → Bool) :
    C.topBit g x = true ↔ C.Top x g := by
  classical
  simp [topBit]

noncomputable def atomValue (C : Circuit v s) (a : Atom v s) (x : Fin v → Bool) : Bool :=
  a.elim (fun i => x i) (fun g => C.topBit g x)

/-- Flatten a conjunction up to its input variables and maximum gates.
The finite set makes duplicate reads free at this step. -/
def peakTerm (C : Circuit v s) (g : Fin s) : Finset (Atom v s) :=
  match C.gates g with
  | .input i => {Sum.inl i}
  | .constant _ => ∅
  | .maximum _ _ => {Sum.inr g}
  | .add l r => C.peakTerm (child g l) ∪ C.peakTerm (child g r)
  | .scale _ _ z => C.peakTerm (child g z)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem peakTerm_spec (C : Circuit v s) (g : Fin s) (x : Fin v → Bool) :
    (∀ a ∈ C.peakTerm g, C.atomValue a x = true) ↔ C.Top x g := by
  rw [peakTerm]
  cases op : C.gates g with
  | input i => rw [top_iff C x g, op]; simp [atomValue]
  | constant c => rw [top_iff C x g, op]; simp
  | maximum l r => simp [atomValue]
  | add l r =>
    rw [top_iff C x g, op]
    change (∀ a ∈ C.peakTerm (child g l) ∪ C.peakTerm (child g r), C.atomValue a x = true) ↔
      C.Top x (child g l) ∧ C.Top x (child g r)
    rw [← peakTerm_spec C (child g l) x, ← peakTerm_spec C (child g r) x]
    simp only [Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
    · rintro ⟨hl, hr⟩ a (ha | ha)
      · exact hl a ha
      · exact hr a ha
  | scale c positive z =>
    rw [top_iff C x g, op]
    exact peakTerm_spec C (child g z) x
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem peakTerm_maximum_before (C : Circuit v s) (g : Fin s) (i : Fin s)
    (member : Sum.inr i ∈ C.peakTerm g) : i ∈ C.maximumGates ∧ i.val ≤ g.val := by
  rw [peakTerm] at member
  cases op : C.gates g with
  | input j => simp [op] at member
  | constant c => simp [op] at member
  | maximum l r =>
    have same : i = g := by simpa [op] using member
    subst i
    exact ⟨(C.mem_maximumGates g).mpr (by simp [isMaximum, op]), le_rfl⟩
  | add l r =>
    rw [op] at member
    rcases Finset.mem_union.mp member with left | right
    · obtain ⟨maximum, earlier⟩ := peakTerm_maximum_before C (child g l) i left
      exact ⟨maximum, earlier.trans (child_lt g l).le⟩
    · obtain ⟨maximum, earlier⟩ := peakTerm_maximum_before C (child g r) i right
      exact ⟨maximum, earlier.trans (child_lt g r).le⟩
  | scale c positive z =>
    rw [op] at member
    obtain ⟨maximum, earlier⟩ := peakTerm_maximum_before C (child g z) i member
    exact ⟨maximum, earlier.trans (child_lt g z).le⟩
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem peakTerm_card_le (C : Circuit v s) (g : Fin s) : (C.peakTerm g).card ≤ v + C.maxCount := by
  have sub : C.peakTerm g ⊆ (Finset.univ : Finset (Fin v)).disjSum C.maximumGates := by
    intro atom member
    cases atom with
    | inl i => exact Finset.mem_disjSum.mpr (Or.inl ⟨i, Finset.mem_univ _, rfl⟩)
    | inr j =>
      exact Finset.mem_disjSum.mpr (Or.inr ⟨j, (C.peakTerm_maximum_before g j member).1, rfl⟩)
  simpa [Finset.card_disjSum, maxCount] using Finset.card_le_card sub

end PEqualNP.SignedTropical.Circuit

/-!
The append and wire-index arguments adapt the compiler in the accepted L-meta-61135
(PR 66397), itself adapted from ovolee37's L-clb-068 (PR 38901), under Apache-2.0.
-/

namespace PEqualNP.SignedTropical

open PEqualNP.CircuitLowerBounds (GateOp)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_meta_61135

def MonotoneScheduled (v k : ℕ) (S : Set (Compiler.Sig v)) : Prop :=
  ∃ gs : List CircuitLowerBounds.Gate,
    gs.length = k ∧ ReadsBack (v+2) ⟨gs, 0⟩ ∧ Monotone2 ⟨gs, 0⟩ ∧
    ∀ f ∈ S, ∃ i : ℕ, i < v+2+k ∧ ∀ X,
      ((CircuitLowerBounds.Circuit.mk gs 0).wires (Compiler.input X)).getD i false = f X

def initial (v : ℕ) : Set (Compiler.Sig v) :=
  Set.range Inputs.raw ∪ Set.range Inputs.constSignal

theorem initialSchedule (v : ℕ) : MonotoneScheduled v 0 (initial v) := by
  refine ⟨[], rfl, by simp [ReadsBack], by simp [Monotone2], ?_⟩
  intro f hf
  rcases hf with ⟨i, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨i.val, by have := i.isLt; omega, fun X => ?_⟩
    change (List.ofFn X ++ [false, true]).getD i.val false = X i
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn]
  · have bit_lt : b.toNat < 2 := by cases b <;> decide
    refine ⟨v+b.toNat, by omega, fun X => ?_⟩
    change (List.ofFn X ++ [false, true]).getD (v+b.toNat) false = b
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
    cases b <;> rfl

theorem MonotoneScheduled.restrict {v k : ℕ} {S T : Set (Compiler.Sig v)}
    (H : MonotoneScheduled v k S) (h : T ⊆ S) : MonotoneScheduled v k T := by
  obtain ⟨gs, hgs, hback, hmono, hw⟩ := H
  exact ⟨gs, hgs, hback, hmono, fun f hf => hw f (h hf)⟩

private theorem wires_length (C : CircuitLowerBounds.Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem MonotoneScheduled.push {v k : ℕ} {S : Set (Compiler.Sig v)}
    (H : MonotoneScheduled v k S) (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {f g : Compiler.Sig v} (hf : f ∈ S) (hg : g ∈ S) (out : Compiler.Sig v)
    (hval : ∀ X, out X = op.eval [f X, g X]) : MonotoneScheduled v (k+1) (insert out S) := by
  obtain ⟨gs, hgs, hback, hmono, hw⟩ := H
  obtain ⟨a, ha, readA⟩ := hw f hf
  obtain ⟨b, hb, readB⟩ := hw g hg
  let gate : CircuitLowerBounds.Gate := ⟨op, [a, b]⟩
  let C := CircuitLowerBounds.Circuit.mk gs 0
  have hlength (X : Fin v → Bool) : (C.wires (Compiler.input X)).length = v+2+k := by
    rw [wires_length]
    simp [Compiler.input, C, hgs]
  have hsnoc (X : Fin v → Bool) :
      (CircuitLowerBounds.Circuit.mk (gs ++ [gate]) 0).wires (Compiler.input X) =
        C.wires (Compiler.input X) ++ [out X] := by
    simp only [CircuitLowerBounds.Circuit.wires, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    change (C.wires (Compiler.input X)) ++
      [op.eval [((C.wires (Compiler.input X)).getD a false),
        ((C.wires (Compiler.input X)).getD b false)]] = C.wires (Compiler.input X) ++ [out X]
    rw [readA X, readB X, hval X]
  refine ⟨gs ++ [gate], by simp [hgs], ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [gate]).length at hj
    change i ∈ ((gs ++ [gate]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases earlier : j < gs.length
    · rw [List.getD_append _ _ _ _ earlier] at hi
      exact hback j earlier i hi
    · have hj' : j = gs.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hread : i = a ∨ i = b := by simpa [gate] using hi
      rcases hread with rfl | rfl
      · simpa [hgs] using ha
      · simpa [hgs] using hb
  · intro g' hg'
    change g' ∈ gs ++ [gate] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hmono g' hg'
    · obtain rfl := List.mem_singleton.mp hg'
      exact ⟨hop, by simp [gate]⟩
  · intro w hw'
    rcases Set.mem_insert_iff.mp hw' with rfl | hw'
    · refine ⟨v+2+k, by omega, fun X => ?_⟩
      rw [hsnoc X, List.getD_append_right _ _ _ _ (by simp [hlength X])]
      simp [hlength X]
    · obtain ⟨i, hi, hread⟩ := hw w hw'
      refine ⟨i, by omega, fun X => ?_⟩
      rw [hsnoc X, List.getD_append _ _ _ _ (by simpa [hlength X] using hi), hread X]

theorem MonotoneScheduled.andGate {v k : ℕ} {S : Set (Compiler.Sig v)}
    (H : MonotoneScheduled v k S) {f g : Compiler.Sig v} (hf : f ∈ S) (hg : g ∈ S) :
    MonotoneScheduled v (k+1) (insert (Compiler.ban f g) S) :=
  H.push .and (by simp) hf hg _ (by simp [GateOp.eval, Compiler.ban])

theorem MonotoneScheduled.orGate {v k : ℕ} {S : Set (Compiler.Sig v)}
    (H : MonotoneScheduled v k S) {f g : Compiler.Sig v} (hf : f ∈ S) (hg : g ∈ S) :
    MonotoneScheduled v (k+1) (insert (Compiler.bor f g) S) :=
  H.push .or (by simp) hf hg _ (by simp [GateOp.eval, Compiler.bor])

def conjunction {v : ℕ} (ls : List (Compiler.Sig v)) : Compiler.Sig v :=
  fun X => ls.all (fun f => f X)

theorem MonotoneScheduled.conjunctionGates {v k : ℕ} {S : Set (Compiler.Sig v)}
    (H : MonotoneScheduled v k S) (ls : List (Compiler.Sig v))
    (members : ∀ f ∈ ls, f ∈ S) (htrue : Inputs.constSignal true ∈ S) :
    MonotoneScheduled v (k+ls.length) (insert (conjunction ls) S) := by
  induction ls with
  | nil =>
    change MonotoneScheduled v (k+0) (insert (Inputs.constSignal true) S)
    simpa only [Nat.add_zero, Set.insert_eq_of_mem htrue] using H
  | cons f ls ih =>
    have hf : f ∈ S := members f List.mem_cons_self
    have prepared := ih (fun g hg => members g (List.mem_cons_of_mem f hg))
    have result := prepared.andGate (f := f) (g := conjunction ls)
      (Set.mem_insert_of_mem _ hf) (Set.mem_insert _ _)
    have hcost : k+(f :: ls).length = (k+ls.length)+1 := by simp [Nat.add_assoc]
    rw [hcost]
    change MonotoneScheduled v ((k+ls.length)+1)
      (insert (Compiler.ban f (conjunction ls)) S)
    exact result.restrict (fun g hg => (Set.mem_insert_iff.mp hg).elim
      (fun hg => Set.mem_insert_iff.mpr (Or.inl hg))
      (fun hg => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)))

theorem MonotoneScheduled.realize {v k : ℕ} {S : Set (Compiler.Sig v)}
    (H : MonotoneScheduled v k S) {f : Compiler.Sig v} (hf : f ∈ S) :
    ∃ D, Admissible v k D ∧ Monotone2 D ∧ ∀ X, D.eval (Compiler.input X) = f X := by
  obtain ⟨gs, hgs, hback, hmono, hw⟩ := H
  obtain ⟨i, hi, hval⟩ := hw f hf
  let D := CircuitLowerBounds.Circuit.mk gs i
  have hfan : FanInTwo D := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hmono g hg
    refine ⟨?_, hlen⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    tauto
  refine ⟨D, ⟨hfan, hback, ?_, ?_⟩, hmono, hval⟩
  · simpa [D, CircuitLowerBounds.Circuit.size, hgs] using hi
  · simp [D, CircuitLowerBounds.Circuit.size, hgs]

end PEqualNP.SignedTropical

namespace PEqualNP.SignedTropical

open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (Sig input bor)
open PEqualNP.Outside.L_meta_61135.Inputs (raw constSignal)
open PEqualNP.MetaComplexity (Monotone2)

variable {v s : ℕ}

private noncomputable def termSignals (C : Circuit v s) (g : Fin s) : List (Sig v) :=
  (C.peakTerm g).toList.map C.atomValue

private theorem conjunction_termSignals (C : Circuit v s) (g : Fin s) :
    conjunction (termSignals C g) = C.topBit g := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [C.topBit_true, ← C.peakTerm_spec g x]
  simp only [conjunction, termSignals, List.all_eq_true, List.mem_map, Finset.mem_toList]
  constructor
  · intro h a ha
    exact h _ ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha

private def maximumPrefix (C : Circuit v s) (j : ℕ) : Finset (Fin s) :=
  C.maximumGates.filter (fun g => g.val < j)

private noncomputable def available (C : Circuit v s) (j : ℕ) : Set (Sig v) :=
  initial v ∪ C.topBit '' (↑(maximumPrefix C j) : Set (Fin s))

private theorem initial_available (C : Circuit v s) (j : ℕ) : initial v ⊆ available C j :=
  Set.subset_union_left

private theorem atom_available (C : Circuit v s) (g : Fin s) {j : ℕ} (previous : g.val < j)
    (a : Circuit.Atom v s) (member : a ∈ C.peakTerm g) : C.atomValue a ∈ available C j := by
  cases a with
  | inl i =>
    apply initial_available C j
    exact Or.inl ⟨i, rfl⟩
  | inr i =>
    obtain ⟨hm, order⟩ := C.peakTerm_maximum_before g i member
    exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨hm, order.trans_lt previous⟩, rfl⟩

private theorem schedule_term (C : Circuit v s) {j k : ℕ} {S : Set (Sig v)}
    (H : MonotoneScheduled v k S) (ready : available C j ⊆ S) (g : Fin s)
    (earlier : g.val < j) :
    MonotoneScheduled v (k + (C.peakTerm g).card) (insert (C.topBit g) S) := by
  have members : ∀ f ∈ termSignals C g, f ∈ S := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    exact ready (atom_available C g earlier a (Finset.mem_toList.mp ha))
  have htrue : constSignal true ∈ S := ready (initial_available C j (Or.inr ⟨true, rfl⟩))
  have extend := H.conjunctionGates (termSignals C g) members htrue
  rw [conjunction_termSignals] at extend
  simpa only [termSignals, List.length_map, Finset.length_toList] using extend

private noncomputable def branch (C : Circuit v s) (g i : Fin s) : Sig v := by
  classical
  exact if eval C (fun _ => 1) i = eval C (fun _ => 1) g then C.topBit i else constSignal false

private theorem schedule_branch (C : Circuit v s) {k : ℕ} {S : Set (Sig v)}
    (H : MonotoneScheduled v k S) {g i : Fin s} (order : i.val < g.val)
    (ready : available C g.val ⊆ S) :
    ∃ used ≤ v + C.maxCount, MonotoneScheduled v (k + used) (insert (branch C g i) S) := by
  classical
  by_cases tied : eval C (fun _ => 1) i = eval C (fun _ => 1) g
  · refine ⟨(C.peakTerm i).card, C.peakTerm_card_le i, ?_⟩
    simpa only [branch, ite_eq_left tied] using schedule_term C H ready i order
  · have hfalse : constSignal false ∈ S :=
      ready (initial_available C g.val (Or.inr ⟨false, rfl⟩))
    refine ⟨0, Nat.zero_le _, ?_⟩
    simpa only [branch, ite_eq_right tied, Nat.add_zero, Set.insert_eq_of_mem hfalse] using H

private theorem branch_true (C : Circuit v s) (g i : Fin s) (x : Fin v → Bool) :
    branch C g i x = true ↔ eval C (fun _ => 1) i = eval C (fun _ => 1) g ∧ C.Top x i := by
  classical
  by_cases tied : eval C (fun _ => 1) i = eval C (fun _ => 1) g <;>
    simp [branch, tied, constSignal]

private theorem schedule_maximum (C : Circuit v s) {k : ℕ} {S : Set (Sig v)}
    (H : MonotoneScheduled v k S) (g : Fin s) (hg : g ∈ C.maximumGates)
    (ready : available C g.val ⊆ S) :
    ∃ used ≤ 2*(v + C.maxCount) + 1, MonotoneScheduled v (k + used) (insert (C.topBit g) S) := by
  have isMax := (C.mem_maximumGates g).mp hg
  cases op : C.gates g with
  | input i => simp [Circuit.isMaximum, op] at isMax
  | constant c => simp [Circuit.isMaximum, op] at isMax
  | add l r => simp [Circuit.isMaximum, op] at isMax
  | scale c positive z => simp [Circuit.isMaximum, op] at isMax
  | maximum l r =>
    let left := branch C g (child g l)
    let right := branch C g (child g r)
    obtain ⟨usedL, boundL, stepL⟩ := schedule_branch C H (child_lt g l) ready
    obtain ⟨usedR, boundR, stepR⟩ := schedule_branch C stepL (child_lt g r)
      (fun _ hf => Set.mem_insert_of_mem _ (ready hf))
    have step := stepR.orGate (f := left) (g := right)
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
    have computes : bor left right = C.topBit g := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [C.topBit_true, top_iff C x g, op]
      simp [bor, left, right, branch_true]
    refine ⟨usedL + usedR + 1, by omega, ?_⟩
    rw [← computes, ← Nat.add_assoc, ← Nat.add_assoc]
    exact step.restrict (Set.insert_subset_insert fun _ hf =>
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf))

private theorem maximumPrefix_insert (C : Circuit v s) (g : Fin s) (hg : g ∈ C.maximumGates) :
    maximumPrefix C (g.val+1) = insert g (maximumPrefix C g.val) := by
  ext i
  by_cases same : i = g
  · subst i
    simp [maximumPrefix, hg]
  · have unequal : i.val ≠ g.val := fun h => same (Fin.ext h)
    simp only [maximumPrefix, Finset.mem_filter, Finset.mem_insert, same, false_or]
    constructor
    · rintro ⟨member, before⟩
      exact ⟨member, by omega⟩
    · rintro ⟨member, before⟩
      exact ⟨member, by omega⟩

private theorem maximumPrefix_unchanged (C : Circuit v s) (j : ℕ)
    (none : ¬ ∃ g ∈ C.maximumGates, g.val = j) :
    maximumPrefix C (j+1) = maximumPrefix C j := by
  ext i
  simp only [maximumPrefix, Finset.mem_filter]
  constructor
  · rintro ⟨hi, before⟩
    have different : i.val ≠ j := fun same => none ⟨i, hi, same⟩
    exact ⟨hi, by omega⟩
  · rintro ⟨hi, before⟩
    exact ⟨hi, by omega⟩

private theorem available_insert (C : Circuit v s) (g : Fin s) (hg : g ∈ C.maximumGates) :
    available C (g.val+1) = insert (C.topBit g) (available C g.val) := by
  rw [available, available, maximumPrefix_insert C g hg, Finset.coe_insert,
    Set.image_insert_eq, Set.union_insert]

private theorem schedule_prefix (C : Circuit v s) (j : ℕ) :
    ∃ used ≤ (maximumPrefix C j).card * (2*(v + C.maxCount) + 1),
      MonotoneScheduled v used (available C j) := by
  classical
  induction j with
  | zero => exact ⟨0, Nat.zero_le _, by simpa [available, maximumPrefix] using initialSchedule v⟩
  | succ j ih =>
    obtain ⟨used, bound, scheduled⟩ := ih
    by_cases active : ∃ g ∈ C.maximumGates, g.val = j
    · obtain ⟨g, hg, rfl⟩ := active
      obtain ⟨more, moreBound, next⟩ := schedule_maximum C scheduled g hg Set.Subset.rfl
      have absent : g ∉ maximumPrefix C g.val := by simp [maximumPrefix]
      refine ⟨used + more, ?_, available_insert C g hg ▸ next⟩
      rw [maximumPrefix_insert C g hg, Finset.card_insert_of_notMem absent, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add bound moreBound
    · have same := maximumPrefix_unchanged C j active
      refine ⟨used, by simpa only [same] using bound, ?_⟩
      simpa only [available, same] using scheduled

/-- The Boolean size bound depends on the number of maximum gates and inputs. -/
def booleanBudget (v a : ℕ) : ℕ := a*(2*(v+a)+1)+(v+a)

/-- Equality with the all-one value is recognized by a fan-in-two monotone
Boolean circuit. Addition and positive scaling gates do not enter the budget. -/
theorem monotone_top_test (C : Circuit v s) :
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, Admissible v (booleanBudget v C.maxCount) D ∧
      Monotone2 D ∧ ∀ X, D.eval (input X) = true ↔ C.Top X C.output := by
  obtain ⟨used, count, stage⟩ := schedule_prefix C s
  have all : maximumPrefix C s = C.maximumGates := by
    ext i
    simp [maximumPrefix]
  have limit : used ≤ C.maxCount * (2*(v + C.maxCount) + 1) := by
    simpa only [all, Circuit.maxCount] using count
  have final := schedule_term C stage Set.Subset.rfl C.output C.output.isLt
  obtain ⟨D, fit, monotone, correct⟩ := final.realize (Set.mem_insert _ _)
  have within : used + (C.peakTerm C.output).card ≤ booleanBudget v C.maxCount :=
    Nat.add_le_add limit (C.peakTerm_card_le _)
  refine ⟨D, ⟨fit.1, fit.2.1, fit.2.2.1, fit.2.2.2.trans within⟩, monotone, ?_⟩
  intro X
  rw [correct X, C.topBit_true]

end PEqualNP.SignedTropical

namespace PEqualNP.SignedTropical

open PEqualNP.MonotoneMatching
open PEqualNP.Outside.L_meta_61145 (Triple Switch IsActive BoardValid)
open scoped BigOperators

variable {n h s gates : Nat}

/-- The fixed board uses the same row indices as the clique projection. -/
theorem mem_enabledRows_at (B : Finset Triple) (X : Fin B.card → Bool) (t : ↥B) :
    t.val ∈ enabledRows B X ↔ X ((boardRows B).symm t) = true := by
  constructor
  · intro hit
    obtain ⟨i,atRow,on⟩ := mem_enabledRows.mp hit
    have same : boardRows B i = t := Subtype.ext atRow
    have index : i = (boardRows B).symm t := by
      simpa using congrArg (boardRows B).symm same
    rwa [← index]
  · intro on
    exact mem_enabledRows.mpr ⟨(boardRows B).symm t,
      congrArg Subtype.val ((boardRows B).apply_symm_apply t),on⟩

theorem enabledRows_sub_board (B : Finset Triple) (X : Fin B.card → Bool) : enabledRows B X ⊆ B := by
  intro t ht
  obtain ⟨i,rfl,_⟩ := mem_enabledRows.mp ht
  exact (boardRows B i).property

@[simp] theorem enabledRows_all (B : Finset Triple) : enabledRows B (fun _ => true) = B := by
  apply Finset.Subset.antisymm (enabledRows_sub_board B _)
  intro t ht
  exact (mem_enabledRows_at B _ ⟨t,ht⟩).mpr rfl

/-- The weight of a cover is the number of its enabled rows. -/
noncomputable def maskScore (B : Finset Triple) (X : Fin B.card → Bool) (W : Finset Triple) : ℝ :=
  ∑ t ∈ W, if t ∈ enabledRows B X then 1 else 0

theorem maskScore_eq_filter_card (B : Finset Triple) (X : Fin B.card → Bool) (W : Finset Triple) :
    maskScore B X W = ((W.filter (fun t => t ∈ enabledRows B X)).card : ℝ) := by
  unfold maskScore
  rw [← Finset.sum_filter]
  simp

theorem maskScore_le_card (B : Finset Triple) (X : Fin B.card → Bool) (W : Finset Triple) :
    maskScore B X W ≤ (W.card : ℝ) := by
  rw [maskScore_eq_filter_card]
  exact_mod_cast Finset.card_filter_le W (fun t => t ∈ enabledRows B X)

theorem maskScore_eq_card_iff (B : Finset Triple) (X : Fin B.card → Bool) (W : Finset Triple) :
    maskScore B X W = (W.card : ℝ) ↔ W ⊆ enabledRows B X := by
  rw [maskScore_eq_filter_card, Nat.cast_inj]
  exact Finset.card_filter_eq_iff

theorem maskScore_all (B W : Finset Triple) (sub : W ⊆ B) :
    maskScore B (fun _ => true) W = (W.card : ℝ) :=
  (maskScore_eq_card_iff B _ W).mpr (by simpa using sub)

/-- Perfect covers of the fixed board are the candidates for every weighted objective. -/
def cliqueCover (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) (W : Finset Triple) : Prop :=
  W ⊆ cliqueBoard hs K n k ∧ BoardValid (clauseAnnex n s k) (cliqueMenu n k) W

noncomputable def fullScore (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) : Nat :=
  ((cliqueBoard hs K n k).image (fun t => t 0)).card

/-- Exactness fixes the cardinality of every cover of the trimmed board. -/
theorem cover_card (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) {W : Finset Triple}
    (ok : cliqueCover hs K k W) : W.card = fullScore hs K k := by
  classical
  let B := cliqueBoard hs K n k
  let labels := B.image (fun t => t 0)
  have maps : (W : Set Triple).MapsTo (fun t => t 0) labels := by
    intro t ht
    exact Finset.mem_image_of_mem (fun a : Triple => a 0) (ok.1 ht)
  change W.card = labels.card
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ = ∑ _ ∈ labels, 1 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨t,ht,atLabel⟩ := Finset.mem_image.mp hj
      have active : IsActive (clauseAnnex n s k) (cliqueMenu n k) 0 j := by
        change t ∈ cliqueBoard hs K n k at ht
        unfold cliqueBoard trimBoard at ht
        have asked := (Finset.mem_filter.mp ht).2 0
        change IsActive (clauseAnnex n s k) (cliqueMenu n k) 0 (t 0) at asked
        rwa [atLabel] at asked
      have count := ok.2 0 j
      rw [ite_eq_left active] at count
      have same : (W.filter (fun a => a 0 = j)) =
          @Finset.filter Triple (fun a => a 0 = j) (fun _ => Classical.propDecidable _) W := by
        ext a
        simp only [Finset.mem_filter]
      rw [same]
      exact count
    _ = labels.card := by simp

/-- The complete graph has a clique of size `k`, yielding an unrestricted cover. -/
theorem cliqueCover_exists (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) :
    ∃ W, cliqueCover hs K k W := by
  let choose (i : Fin n) : Bool := decide (i.val < k.val)
  have cap : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  let embedding : Fin k.val ↪ Fin n :=
    ⟨Fin.castLE cap,fun _ _ same => Fin.ext (congrArg (fun i : Fin n => i.val) same)⟩
  have selected : Selected choose = Finset.univ.map embedding := by
    ext i
    constructor
    · intro hi
      have hit : i.val < k.val := of_decide_eq_true (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨⟨i.val,hit⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · intro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true j.isLt⟩
  have complete : IsClique k (fun _ => true) choose := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    rw [selected,Finset.card_map]
    simp
  let W := (clique_covers_equiv hs K k (fun _ => true)).symm ⟨choose,complete⟩
  exact ⟨W.val,W.property.1.trans (restrictBoard_subset _ _ _),W.property.2⟩

theorem matchingInput_all (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) :
    MatchingInput hs K k (fun _ => true) := by
  obtain ⟨W,ok⟩ := cliqueCover_exists hs K k
  exact ⟨W,by simpa using ok.1,ok.2⟩

/-- On each mask, the circuit returns the attained maximum weight over the full board. -/
def ExactMatchingScore (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) : Prop :=
  ∀ X, (∀ W, cliqueCover hs K k W →
      maskScore (cliqueBoard hs K n k) X W ≤ eval C (binary X) C.output) ∧
    ∃ W, cliqueCover hs K k W ∧ eval C (binary X) C.output = maskScore (cliqueBoard hs K n k) X W

/-- One-sided threshold promises suffice for extracting the matching predicate. -/
def MatchingTopAccuracy (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) : Prop :=
  eval C (fun _ => 1) C.output ≤ (fullScore hs K k : ℝ) ∧
  (∀ X, MatchingInput hs K k X → (fullScore hs K k : ℝ) ≤ eval C (binary X) C.output) ∧
  ∀ X, ¬ MatchingInput hs K k X → eval C (binary X) C.output < (fullScore hs K k : ℝ)

theorem exactMatchingScore_accuracy (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (correct : ExactMatchingScore hs K k C) :
    MatchingTopAccuracy hs K k C := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨W,ok,value⟩ := (correct (fun _ => true)).2
    change eval C (fun _ => 1) C.output = maskScore (cliqueBoard hs K n k) (fun _ => true) W at value
    simp only [value,maskScore_all _ _ ok.1,cover_card hs K k ok,le_refl]
  · rintro X ⟨W,allowed,valid⟩
    have ok : cliqueCover hs K k W :=
      ⟨allowed.trans (enabledRows_sub_board _ X),valid⟩
    have bound := (correct X).1 W ok
    rw [(maskScore_eq_card_iff _ _ _).mpr allowed,cover_card hs K k ok] at bound
    exact bound
  · intro X noCover
    obtain ⟨W,ok,value⟩ := (correct X).2
    have strict : maskScore (cliqueBoard hs K n k) X W < (W.card : ℝ) := by
      apply lt_of_le_of_ne (maskScore_le_card _ _ _)
      intro same
      exact noCover ⟨W,(maskScore_eq_card_iff _ _ _).mp same,ok.2⟩
    rwa [← value,cover_card hs K k ok] at strict

/-- Reaching the all-one output value recognizes feasibility of the enabled subboard. -/
theorem clique_top_iff_matchingInput (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (accurate : MatchingTopAccuracy hs K k C)
    (X : Fin (cliqueBoard hs K n k).card → Bool) : C.Top X C.output ↔ MatchingInput hs K k X := by
  have lower := accurate.2.1 (fun _ => true) (matchingInput_all hs K k)
  change (fullScore hs K k : ℝ) ≤ eval C (fun _ => 1) C.output at lower
  have allValue := le_antisymm accurate.1 lower
  change eval C (binary X) C.output = eval C (fun _ => 1) C.output ↔ _
  rw [allValue]
  constructor
  · intro value
    by_contra noCover
    exact (ne_of_lt (accurate.2.2 X noCover)) value
  · intro yes
    have upper := eval_mono C (binary_le_one X) C.output
    rw [allValue] at upper
    exact le_antisymm upper (accurate.2.1 X yes)

theorem clique_top_iff_of_exact (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (correct : ExactMatchingScore hs K k C)
    (X : Fin (cliqueBoard hs K n k).card → Bool) : C.Top X C.output ↔ MatchingInput hs K k X :=
  clique_top_iff_matchingInput hs K k C (exactMatchingScore_accuracy hs K k C correct) X

end PEqualNP.SignedTropical

namespace PEqualNP.SignedTropical

open PEqualNP.MonotoneMatching
open PEqualNP.Outside.L_meta_61145 (Switch NoShort)

variable {n h s gates : ℕ}

private theorem project_all (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) :
    project (cliqueProjection hs K k) (fun _ => true) = fun _ => true := by
  classical
  funext i
  simp only [cliqueProjection, rowProjection, project]
  split <;> rfl

/-- The weight conditions are imposed only at projections of input graphs.
The complete graph projects to the all-one mask. -/
def ProjectedMatchingAccuracy (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) : Prop :=
  eval C (fun _ => 1) C.output ≤ (fullScore hs K k : ℝ) ∧
  ∀ X : Fin (Fintype.card (Edge n)) → Bool,
    let Z := project (cliqueProjection hs K k) X
    (MatchingInput hs K k Z → (fullScore hs K k : ℝ) ≤ eval C (binary Z) C.output) ∧
    (¬ MatchingInput hs K k Z → eval C (binary Z) C.output < (fullScore hs K k : ℝ))

theorem projectedMatchingAccuracy_of_full (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (accurate : MatchingTopAccuracy hs K k C) :
    ProjectedMatchingAccuracy hs K k C :=
  ⟨accurate.1, fun _X => ⟨accurate.2.1 _, accurate.2.2 _⟩⟩

private theorem projected_top_iff (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (accurate : ProjectedMatchingAccuracy hs K k C)
    (X : Fin (Fintype.card (Edge n)) → Bool) :
    C.Top (project (cliqueProjection hs K k) X) C.output ↔ CliqueInput k X := by
  have complete := (accurate.2 (fun _ => true)).1
  rw [project_all hs K k] at complete
  have lower := complete (matchingInput_all hs K k)
  change (fullScore hs K k : ℝ) ≤ eval C (fun _ => 1) C.output at lower
  have top := le_antisymm accurate.1 lower
  rw [← clique_projected_covers hs K k X]
  unfold Circuit.Top
  rw [top]
  constructor
  · intro value
    by_contra noCover
    exact (ne_of_lt ((accurate.2 X).2 noCover)) value
  · intro witness
    have upper := eval_mono C (binary_le_one (project (cliqueProjection hs K k) X)) C.output
    rw [top] at upper
    exact le_antisymm upper ((accurate.2 X).1 witness)

/-- Specialize the real circuit to the projected edge variables before compiling
its all-one equality test. The budget depends on the graph input count. -/
theorem projected_matching_clique_transfer (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (accurate : ProjectedMatchingAccuracy hs K k C) :
    MonotoneDecides (booleanBudget (Fintype.card (Edge n)) C.maxCount) (CliqueInput k) := by
  let σ := cliqueProjection hs K k
  have allWeights : projectWeights σ (fun _ => 1) = fun _ => 1 := by
    change projectWeights σ (binary (fun _ => true)) = binary (fun _ => true)
    rw [projectWeights_binary]
    change binary (project σ (fun _ => true)) = binary (fun _ => true)
    rw [project_all hs K k]
  obtain ⟨D, fit, monotone, correct⟩ := monotone_top_test (C.rewire σ)
  refine ⟨D, by simpa only [Circuit.maxCount_rewire] using fit, monotone, fun X => ?_⟩
  rw [correct X]
  change eval (C.rewire σ) (binary X) C.output = eval (C.rewire σ) (fun _ => 1) C.output ↔ _
  rw [eval_rewire_binary C σ X C.output, eval_rewire C σ (fun _ => 1) C.output, allWeights]
  exact projected_top_iff hs K k C accurate X

theorem exact_matching_clique_transfer (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (correct : ExactMatchingScore hs K k C) :
    MonotoneDecides (booleanBudget (Fintype.card (Edge n)) C.maxCount) (CliqueInput k) :=
  projected_matching_clique_transfer hs K k C
    (projectedMatchingAccuracy_of_full hs K k C (exactMatchingScore_accuracy hs K k C correct))

/-- A CLIQUE size bound transfers to maximum gates on a satisfiable, degree-three
3DM board even with arbitrary real constants and positive real scaling. -/
theorem signed_matching_clique_lower_bound (k : Fin (n+1)) (L : ℕ)
    (hard : ∀ g, MonotoneDecides g (CliqueInput k) → L ≤ g) :
    let N := max 4 (n+1)
    ∃ (s : ℕ) (hs : 0 < s) (K : Switch (Nat.log2 N) s),
      let B := cliqueBoard hs K n k
      B.card ≤ 5880*N^3 ∧ NoShort (Nat.log2 N) B ∧
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
        ∀ i j, (B.filter (fun t => t i = j)).card ≤ 3) ∧
      MatchingInput hs K k (fun _ => true) ∧
      ∀ gates (C : Circuit B.card gates), ProjectedMatchingAccuracy hs K k C →
        L ≤ booleanBudget (Fintype.card (Edge n)) C.maxCount := by
  classical
  obtain ⟨s, hs, K, size, girth, degree, _, _⟩ := clique_matching_logarithmic_girth k
  refine ⟨s, hs, K, size, girth, degree, matchingInput_all hs K k, ?_⟩
  intro gates C accuracy
  exact hard _ (projected_matching_clique_transfer hs K k C accuracy)

end PEqualNP.SignedTropical
