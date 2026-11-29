import SparseBase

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
