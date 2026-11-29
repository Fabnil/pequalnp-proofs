import PEqualNP.Defs

-- The scheduling and gate composition proofs adapt ovolee37’s L-clb-068 from pull request 38901.
-- The schedule here includes the promised constant wires.

namespace PEqualNP.Outside.L_meta_61135.Compiler

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

abbrev Sig (v : Nat) := (Fin v → Bool) → Bool

def input {v : Nat} (X : Fin v → Bool) : List Bool := List.ofFn X ++ [false, true]

def Scheduled (v k : Nat) (S : Set (Sig v)) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ ReadsBack (v+2) ⟨gs,0⟩ ∧ FanInTwo ⟨gs,0⟩ ∧
    ∀ f ∈ S, ∃ i : Nat, i < v+2+k ∧
      ∀ X, ((Circuit.mk gs 0).wires (input X)).getD i false = f X

private theorem wireLength (C : Circuit) (w : List Bool) :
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

private theorem restrict {v k : Nat} {S T : Set (Sig v)} (h : Scheduled v k S)
    (sub : T ⊆ S) : Scheduled v k T := by
  obtain ⟨gs, hg, hr, hf, hw⟩ := h
  exact ⟨gs, hg, hr, hf, fun a ha => hw a (sub ha)⟩

private theorem realizeDeps {v k : Nat} {S : Set (Sig v)} {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : Nat, i < v+2+k ∧
      ∀ X, ((Circuit.mk gs 0).wires (input X)).getD i false = a X)
    (deps : List (Sig v)) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List Nat, is.length = deps.length ∧ (∀ i ∈ is, i < v+2+k) ∧
      ∀ X : Fin v → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (input X)).getD i false) =
          deps.map (fun a => a X) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun X => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval X, hvals X]

private theorem push {v k : Nat} {S : Set (Sig v)}
    (h : Scheduled v k S) (op : GateOp) (deps : List (Sig v)) (out : Sig v)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ X, out X = op.eval (deps.map fun a => a X)) :
    Scheduled v (k + 1) (insert out S) := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (X : Fin v → Bool) :
      ((Circuit.mk gs 0).wires (input X)).length = v+2+k := by
    rw [wireLength]
    simp [input, hgs]
  have hsnoc (X : Fin v → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (input X) =
        (Circuit.mk gs 0).wires (input X) ++ [out X] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (input X) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (input X)).getD i false)] =
        (Circuit.mk gs 0).wires (input X) ++ [out X]
    rw [hvalues X, hval X]
  refine ⟨gs ++ [g], by simp [hgs], ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases earlier : j < gs.length
    · rw [List.getD_append _ _ _ _ earlier] at hi
      exact hr j earlier i hi
    · have heq : j = gs.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    change g' ∈ gs ++ [g] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · have heq : g' = g := List.mem_singleton.mp hg'
      subst g'
      refine ⟨hop, ?_⟩
      change is.length ≤ 2
      simpa only [his] using hlen
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨v+2+k, by omega, fun X => ?_⟩
      rw [hsnoc X, List.getD_append_right _ _ _ _ (by simp [hlength X])]
      simp [hlength X]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun X => ?_⟩
      rw [hsnoc X, List.getD_append _ _ _ _ (by simpa [hlength X] using hi), hval' X]

def Build {v : Nat} (A B : Set (Sig v)) (cost : Nat) : Prop :=
  True ∧ (∀ {k S}, Scheduled v k S → A ⊆ S → ∃ c ≤ cost, Scheduled v (k+c) (S ∪ B))

theorem Build.run {v : Nat} {A B : Set (Sig v)} {b k S} (H : Build A B b)
    (HS : Scheduled v k S) (hA : A ⊆ S) : ∃ c ≤ b, Scheduled v (k+c) (S ∪ B) :=
  H.2 HS hA

theorem idle {v : Nat} {A B : Set (Sig v)} (h : B ⊆ A) : Build A B 0 := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  refine ⟨0, Nat.le_refl _, ?_⟩
  simpa [Set.union_eq_left.mpr (h.trans hA)] using HS

theorem relax {v : Nat} {A B C D : Set (Sig v)} {b d : Nat}
    (H : Build A B b) (hA : A ⊆ C) (hB : D ⊆ B) (h : b ≤ d) : Build C D d := by
  refine ⟨trivial, ?_⟩
  intro k S HS hC
  obtain ⟨c, hc, HS'⟩ := H.run HS (hA.trans hC)
  exact ⟨c, hc.trans h, restrict HS' (Set.union_subset_union le_rfl hB)⟩

theorem seq {v : Nat} {A B C : Set (Sig v)} {b c : Nat}
    (H : Build A B b) (J : Build (A ∪ B) C c) : Build A (B ∪ C) (b+c) := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  obtain ⟨d, hd, K⟩ := H.run HS hA
  obtain ⟨e, he, K'⟩ := J.run K (Set.union_subset_union hA le_rfl)
  exact ⟨d+e, Nat.add_le_add hd he, by simpa [Nat.add_assoc, Set.union_assoc] using K'⟩

private theorem one {v : Nat} {A : Set (Sig v)} (op : GateOp) (deps : List (Sig v))
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : deps.length ≤ 2)
    (hd : ∀ g ∈ deps, g ∈ A) (f : Sig v)
    (hv : ∀ X, f X = op.eval (deps.map fun g => g X)) : Build A {f} 1 := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  refine ⟨1, le_rfl, ?_⟩
  have h := push HS op deps f hop hlen (fun g hg => hA (hd g hg)) hv
  rw [Set.insert_eq] at h
  exact restrict h (fun g hg => hg.elim Or.inr Or.inl)

def ban {v : Nat} (f g : Sig v) : Sig v := fun X => f X && g X

def bor {v : Nat} (f g : Sig v) : Sig v := fun X => f X || g X

def bnt {v : Nat} (f : Sig v) : Sig v := fun X => !f X

theorem andG {v : Nat} {A : Set (Sig v)} {f g : Sig v} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {ban f g} 1 :=
  one .and [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (ban f g)
    (by simp [GateOp.eval, ban])

theorem orG {v : Nat} {A : Set (Sig v)} {f g : Sig v} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {bor f g} 1 :=
  one .or [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (bor f g)
    (by simp [GateOp.eval, bor])

theorem notG {v : Nat} {A : Set (Sig v)} {f : Sig v} (hf : f ∈ A) :
    Build A {bnt f} 1 :=
  one .not [f] (by simp) (by simp) (by simpa using hf) (bnt f) (by simp [GateOp.eval, bnt])

private theorem listSets {v : Nat} {ι : Type*} {A : Set (Sig v)} (xs : List ι)
    (F : ι → Set (Sig v)) (c : Nat) (H : ∀ a ∈ xs, Build A (F a) c) :
    Build A {f | ∃ a ∈ xs, f ∈ F a} (xs.length * c) := by
  induction xs with
  | nil =>
    exact relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by simp) (by simp)
  | cons a xs ih =>
    have h1 := H a List.mem_cons_self
    have h2 := ih (fun b hb => H b (List.mem_cons_of_mem a hb))
    have h2' := relax h2 (C := A ∪ F a) Set.subset_union_left le_rfl le_rfl
    refine relax (seq h1 h2') le_rfl ?_ ?_
    · rintro f ⟨b, hb, hf⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl hf
      · exact Or.inr ⟨b, hb, hf⟩
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]

theorem finSets {v k : Nat} {A : Set (Sig v)} (F : Fin k → Set (Sig v)) (c : Nat)
    (H : ∀ i, Build A (F i) c) : Build A (⋃ i, F i) (k * c) := by
  have h := listSets (List.finRange k) F c (fun i _ => H i)
  rw [List.length_finRange] at h
  refine relax h le_rfl ?_ le_rfl
  intro f hf
  obtain ⟨i, hfi⟩ := Set.mem_iUnion.mp hf
  exact ⟨i, List.mem_finRange i, hfi⟩

theorem finG {v k : Nat} {A : Set (Sig v)} (F : Fin k → Sig v) (c : Nat)
    (H : ∀ i, Build A {F i} c) : Build A (Set.range F) (k * c) := by
  refine relax (finSets (fun i => {F i}) c H) le_rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact Set.mem_iUnion.mpr ⟨i, rfl⟩

end PEqualNP.Outside.L_meta_61135.Compiler
