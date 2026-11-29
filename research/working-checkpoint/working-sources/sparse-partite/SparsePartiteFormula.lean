import PartiteOneHot

namespace PEqualNP.SparsePartite

open PEqualNP.MonotoneMatching.Cardinality (Holds holds_append holds_cons literal_exists_cons)
open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover (sourceCNF source_satisfies)
open PEqualNP.SparseTriples (Formula occurrences)

variable {k m : ℕ} {U : Type}

abbrev Vertex (k m : ℕ) := Fin k × Fin m
abbrev TestPairs (k m : ℕ) (U : Type) := U → Vertex k m × Vertex k m
abbrev Var (k m : ℕ) (U : Type) := Vertex k m ⊕ ((Fin k × Fin (m+1)) ⊕ U)

/-- Choose one vertex in each part and require every test edge between chosen
vertices to be present. All other cross-part edges are fixed to present. -/
def Feasible (pairs : TestPairs k m U) (x : U → Bool) : Prop :=
  ∃ choose : Fin k → Fin m, ∀ e,
    (pairs e).1.2 = choose (pairs e).1.1 → (pairs e).2.2 = choose (pairs e).2.1 → x e = true

noncomputable def decision (pairs : TestPairs k m U) (x : U → Bool) : Bool := by
  classical
  exact decide (Feasible pairs x)

@[simp] theorem decision_true (pairs : TestPairs k m U) (x : U → Bool) :
    decision pairs x = true ↔ Feasible pairs x := by
  classical
  simp [decision]

def pick (p : Fin k) (i : Fin m) : Var k m U := .inl (p,i)
def seen (p : Fin k) (j : Fin (m+1)) : Var k m U := .inr (.inl (p,j))
def signal (e : U) : Var k m U := .inr (.inr e)

private def testClauses (pairs : TestPairs k m U) (e : U) : List (List (Var k m U × Bool)) :=
  let l := pick (pairs e).1.1 (pairs e).1.2
  let r := pick (pairs e).2.1 (pairs e).2.2
  [[(signal e,false),(l,true)], [(signal e,false),(r,true)], [(l,false),(r,false),(signal e,true)]]

private theorem holds_testClauses (pairs : TestPairs k m U) (Y : Var k m U → Bool) (e : U) :
    Holds Y (testClauses pairs e) ↔
      Y (signal e) = (Y (pick (pairs e).1.1 (pairs e).1.2) && Y (pick (pairs e).2.1 (pairs e).2.2)) := by
  simp only [testClauses, holds_cons, literal_exists_cons]
  cases l : Y (pick (pairs e).1.1 (pairs e).1.2) <;>
    cases r : Y (pick (pairs e).2.1 (pairs e).2.2) <;> cases b : Y (signal e) <;> simp_all [Holds]

private def partClauses (p : Fin k) : List (List (Var k m U × Bool)) :=
  OneHot.clauses (pick p) (seen p)

private noncomputable def tests (U : Type) [Fintype U] : List U :=
  List.ofFn (fun i : Fin (Fintype.card U) => (Fintype.equivFin U).symm i)

private theorem mem_tests [Fintype U] (e : U) : e ∈ tests U := by
  apply List.mem_ofFn.mpr
  exact ⟨Fintype.equivFin U e, (Fintype.equivFin U).symm_apply_apply e⟩

noncomputable def clauses [Fintype U] (pairs : TestPairs k m U) : List (List (Var k m U × Bool)) :=
  (List.finRange k).flatMap partClauses ++ (tests U).flatMap (testClauses pairs)

private theorem holds_flatMap {X A : Type} (Y : A → Bool) (xs : List X)
    (f : X → List (List (A × Bool))) : Holds Y (xs.flatMap f) ↔ ∀ x ∈ xs, Holds Y (f x) := by
  constructor
  · intro holds x hx C hc
    exact holds C (List.mem_flatMap.mpr ⟨x,hx,hc⟩)
  · intro holds C hc
    obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
    exact holds x hx C hc

/-- The selected vertices determine all prefix and test bits uniquely. -/
def fill (pairs : TestPairs k m U) (choose : Fin k → Fin m) : Var k m U → Bool
  | .inl (p,i) => decide (i = choose p)
  | .inr (.inl (p,j)) => decide ((choose p).val < j.val)
  | .inr (.inr e) => decide ((pairs e).1.2 = choose (pairs e).1.1) &&
      decide ((pairs e).2.2 = choose (pairs e).2.1)

theorem holds_iff_fill [Fintype U] (pairs : TestPairs k m U) (Y : Var k m U → Bool) :
    Holds Y (clauses pairs) ↔ ∃ choose : Fin k → Fin m, Y = fill pairs choose := by
  simp only [clauses, holds_append, holds_flatMap]
  constructor
  · rintro ⟨parts, edges⟩
    have choices (p : Fin k) := (OneHot.holds_iff Y (pick p) (seen p)).mp (parts p (by simp))
    choose choose config using choices
    refine ⟨choose, funext ?_⟩
    rintro (⟨p,i⟩ | (⟨p,j⟩ | e))
    · exact (config p).1 i
    · exact (config p).2 j
    · change Y (signal e) = _
      rw [(holds_testClauses pairs Y e).mp (edges e (mem_tests e)),
        (config (pairs e).1.1).1 (pairs e).1.2, (config (pairs e).2.1).1 (pairs e).2.2]
      rfl
  · rintro ⟨choose,rfl⟩
    refine ⟨?_, ?_⟩
    · intro p _
      exact (OneHot.holds_iff (fill pairs choose) (pick p) (seen p)).mpr
        ⟨choose p, fun _ => rfl, fun _ => rfl⟩
    · intro e _
      exact (holds_testClauses pairs _ e).mpr rfl

noncomputable def lengths [Fintype U] (pairs : TestPairs k m U) (i : Fin (clauses pairs).length) :
    ℕ := ((clauses pairs).get i).length

noncomputable def encode (k m : ℕ) (U : Type) [Fintype U] :
    Var k m U ≃ Fin (Fintype.card (Var k m U)) := Fintype.equivFin _

noncomputable def formula [Fintype U] (pairs : TestPairs k m U) :
    Formula (Fintype.card (Var k m U)) (clauses pairs).length (lengths pairs) :=
  fun i j =>
    let x := ((clauses pairs).get i).get j
    (encode k m U x.1, x.2)

noncomputable def markedVariable (k m : ℕ) (U : Type) [Fintype U] :
    U ↪ Fin (Fintype.card (Var k m U)) where
  toFun e := encode k m U (signal e)
  inj' := by
    intro e e' eq
    have same := (encode k m U).injective eq
    simpa [signal] using same

theorem source_holds_iff [Fintype U] (pairs : TestPairs k m U)
    (α : Fin (Fintype.card (Var k m U)) → Bool) :
    Satisfies α (sourceCNF (formula pairs)) ↔ Holds (α ∘ encode k m U) (clauses pairs) := by
  rw [source_satisfies]
  constructor
  · intro sat C hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j,hj⟩ := sat ⟨i,hi⟩
    exact ⟨_, List.getElem_mem j.isLt, hj⟩
  · intro sat i
    obtain ⟨x,hx,lit⟩ := sat ((clauses pairs).get i) (List.getElem_mem i.isLt)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨j,hj⟩,lit⟩

/-- Reading just the marked test variables recovers the restricted clique input. -/
theorem source_with_marks_iff [Fintype U] (pairs : TestPairs k m U) (x : U → Bool) :
    (∃ α, Satisfies α (sourceCNF (formula pairs)) ∧
      ∀ e, α (markedVariable k m U e) = true → x e = true) ↔ Feasible pairs x := by
  constructor
  · rintro ⟨α,sat,mark⟩
    obtain ⟨choose,fill_of⟩ := (holds_iff_fill pairs _).mp ((source_holds_iff pairs α).mp sat)
    refine ⟨choose, fun e hl hr => mark e ?_⟩
    change (α ∘ encode k m U) (signal e) = true
    rw [fill_of]
    simp [fill, signal, hl, hr]
  · rintro ⟨choose,accept⟩
    let α := fill pairs choose ∘ (encode k m U).symm
    have filled : α ∘ encode k m U = fill pairs choose := by
      funext v
      simp [α]
    refine ⟨α, (source_holds_iff pairs α).mpr ((holds_iff_fill pairs _).mpr ⟨choose, filled⟩), ?_⟩
    intro e mark
    change (α ∘ encode k m U) (signal e) = true at mark
    rw [filled] at mark
    have tests := Bool.and_eq_true_iff.mp mark
    exact accept e (of_decide_eq_true tests.1) (of_decide_eq_true tests.2)

private theorem flatMap_literal_count {X A : Type} (xs : List X) (f : X → List (List A))
    (n : ℕ) (count : ∀ x, ((f x).map List.length).sum = n) :
    ((xs.flatMap f).map List.length).sum = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, count x, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem occurrence_count [Fintype U] (pairs : TestPairs k m U) :
    occurrences (lengths pairs) = k*(9*m+2)+7*Fintype.card U := by
  have sum_length : occurrences (lengths pairs) = ((clauses pairs).map List.length).sum := by
    unfold occurrences
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map (clauses pairs) List.length
  rw [sum_length, clauses, List.map_append, List.sum_append,
    flatMap_literal_count _ (partClauses (m := m) (U := U)) _ (fun _ => OneHot.literal_count _ _),
    flatMap_literal_count _ (testClauses pairs) 7 (fun _ => rfl)]
  simp [tests, Nat.mul_comm]

theorem clause_width_bounds [Fintype U] (pairs : TestPairs k m U) (i : Fin (clauses pairs).length) :
    0 < lengths pairs i ∧ lengths pairs i ≤ 3 := by
  let C := (clauses pairs).get i
  have member : C ∈ clauses pairs := List.getElem_mem i.isLt
  change 0 < C.length ∧ C.length ≤ 3
  unfold clauses at member
  rcases List.mem_append.mp member with inPart | inTest
  · obtain ⟨p, _, row⟩ := List.mem_flatMap.mp inPart
    exact OneHot.clause_length_bounds (pick p) (seen p) C row
  · obtain ⟨e, _, row⟩ := List.mem_flatMap.mp inTest
    simp only [testClauses, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with eq | eq | eq <;> rw [eq] <;> norm_num

theorem variable_count (k m : ℕ) (U : Type) [Fintype U] :
    Fintype.card (Var k m U) = 2*k*m+k+Fintype.card U := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem slot_count [Fintype U] (pairs : TestPairs k m U) :
    Fintype.card (Var k m U)+occurrences (lengths pairs) = 11*k*m+3*k+8*Fintype.card U := by
  rw [variable_count, occurrence_count]
  ring

end PEqualNP.SparsePartite
