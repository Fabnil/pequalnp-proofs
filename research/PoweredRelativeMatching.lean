import RelativeColorRobustMatching
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Raising the projected perfect-cover score to a power

Extend the sparse source formula by one bit for every ordered tuple of
tests. Its value is the conjunction of the selected-test bits. Assign
the corresponding marked triple the conjunction of the input test
bits, with all other weights zero. Distributivity gives the power of
the original selected score, including tuples with repeated tests.

Input conjunctions share raw inputs and cost at most one constant plus
one chain per tuple. After affine compression, one threshold separates
the original list-coloring promises. The marked board retains degree
three and any prescribed incidence girth. A power depending only on
the tolerance works for every relative error less than one. The final
theorem gives a logarithmic power for an integer approximation factor.
-/

namespace PEqualNP.ResolutionCover.MonotoneReal

open scoped BigOperators

variable {U : Type} {r : ℕ}

/-- The conjunction of the input bits read by an ordered tuple. -/
def tupleBits (x : U → Bool) (u : Fin r → U) : Bool :=
  decide (∀ i, x (u i) = true)

@[simp] theorem tupleBits_true (x : U → Bool) (u : Fin r → U) :
    tupleBits x u = true ↔ ∀ i, x (u i) = true := by
  simp [tupleBits]

theorem bitValue_tupleBits (x : U → Bool) (u : Fin r → U) :
    bitValue (tupleBits x u) = ∏ i, bitValue (x (u i)) := by
  classical
  by_cases all : ∀ i, x (u i) = true
  · simp [tupleBits, all, bitValue]
  · obtain ⟨i, bit⟩ := not_forall.mp all
    have off : x (u i) = false := Bool.eq_false_iff.mpr bit
    have zero : (∏ j, bitValue (x (u j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bitValue, off])
    rw [zero]
    simp [tupleBits, bitValue, all]

end PEqualNP.ResolutionCover.MonotoneReal

namespace PEqualNP.SparsePartite.Power

open PEqualNP.MonotoneMatching.Cardinality (Holds holds_append holds_cons literal_exists_cons)
open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover (sourceCNF source_satisfies)
open PEqualNP.ResolutionCover.MonotoneReal (tupleBits tupleBits_true)
open PEqualNP.SparseTriples (Formula occurrences)
open scoped BigOperators

variable {k m r : ℕ} {U : Type}

abbrev Tuple (r : ℕ) (U : Type) := Fin r → U
abbrev Var (k m r : ℕ) (U : Type) := SparsePartite.Var k m U ⊕ Tuple r U

private def oldLiteral {A T : Type} (l : A × Bool) : (A ⊕ T) × Bool :=
  (.inl l.1, l.2)

private theorem holds_map_old {A T : Type} (Y : A ⊕ T → Bool) (F : List (List (A × Bool))) :
    Holds Y (F.map (List.map oldLiteral)) ↔ Holds (Y ∘ Sum.inl) F := by
  constructor
  · intro holds C member
    obtain ⟨l, hit, valid⟩ := holds (C.map oldLiteral) (List.mem_map.mpr ⟨C,member,rfl⟩)
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp hit
    exact ⟨x, inside, valid⟩
  · intro holds C member
    obtain ⟨R, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨l, hit, valid⟩ := holds R inside
    exact ⟨oldLiteral l, List.mem_map.mpr ⟨l,hit,rfl⟩, valid⟩

private def tupleClauses (t : Tuple r U) : List (List (Var k m r U × Bool)) :=
  ((.inr t,true) :: List.ofFn (fun i : Fin r => (.inl (signal (t i)),false))) ::
    List.ofFn (fun i : Fin r => [(.inr t,false),(.inl (signal (t i)),true)])

private theorem holds_tupleClauses (Y : Var k m r U → Bool) (t : Tuple r U) :
    Holds Y (tupleClauses t) ↔ Y (.inr t) = tupleBits (fun e => Y (.inl (signal e))) t := by
  classical
  rw [tupleClauses, holds_cons, literal_exists_cons]
  constructor
  · rintro ⟨reverse, forward⟩
    apply Bool.eq_iff_iff.mpr
    rw [tupleBits_true]
    constructor
    · intro on i
      obtain ⟨l, hit, valid⟩ := forward _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · simp [on] at valid
      · exact valid
    · intro all
      rcases reverse with on | ⟨l, hit, valid⟩
      · exact on
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
        simp [all i] at valid
  · intro equal
    have reads : Y (.inr t) = true ↔ ∀ i : Fin r, Y (.inl (signal (t i))) = true :=
      (Bool.eq_iff_iff.mp equal).trans (tupleBits_true _ _)
    refine ⟨?_, ?_⟩
    · by_cases on : Y (.inr t) = true
      · exact Or.inl on
      · obtain ⟨i, off⟩ := not_forall.mp (fun all => on (reads.mpr all))
        exact Or.inr ⟨(.inl (signal (t i)),false), List.mem_ofFn.mpr ⟨i,rfl⟩,
          Bool.eq_false_of_not_eq_true off⟩
    · intro C member
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
      cases bit : Y (.inr t)
      · exact ⟨(.inr t,false), by simp, bit⟩
      · exact ⟨(.inl (signal (t i)),true), by simp, reads.mp bit i⟩

private noncomputable def tupleList (r : ℕ) (U : Type) [Fintype U] : List (Tuple r U) :=
  List.ofFn (fun i : Fin (Fintype.card (Tuple r U)) => (Fintype.equivFin (Tuple r U)).symm i)

private theorem mem_tupleList [Fintype U] (t : Tuple r U) : t ∈ tupleList r U := by
  apply List.mem_ofFn.mpr
  exact ⟨Fintype.equivFin _ t, (Fintype.equivFin _).symm_apply_apply t⟩

private theorem holds_tupleList [Fintype U] (Y : Var k m r U → Bool) :
    Holds Y ((tupleList r U).flatMap tupleClauses) ↔
      ∀ t : Tuple r U, Y (.inr t) = tupleBits (fun e => Y (.inl (signal e))) t := by
  constructor
  · intro holds t
    apply (holds_tupleClauses Y t).mp
    intro C member
    exact holds C (List.mem_flatMap.mpr ⟨t,mem_tupleList t,member⟩)
  · intro all C member
    obtain ⟨t, _, hit⟩ := List.mem_flatMap.mp member
    exact (holds_tupleClauses Y t).mpr (all t) C hit

noncomputable def clauses [Fintype U] (pairs : TestPairs k m U) (r : ℕ) :
    List (List (Var k m r U × Bool)) :=
  (SparsePartite.clauses pairs).map (List.map oldLiteral) ++
    (tupleList r U).flatMap tupleClauses

def fill (pairs : TestPairs k m U) (choose : Fin k → Fin m) : Var k m r U → Bool
  | .inl x => SparsePartite.fill pairs choose x
  | .inr t => tupleBits (fun e => SparsePartite.fill pairs choose (signal e)) t

theorem holds_iff_fill [Fintype U] (pairs : TestPairs k m U) (r : ℕ) (Y : Var k m r U → Bool) :
    Holds Y (clauses pairs r) ↔ ∃ choose : Fin k → Fin m, Y = fill pairs choose := by
  rw [clauses, holds_append, holds_map_old, holds_tupleList]
  constructor
  · rintro ⟨old, tuples⟩
    obtain ⟨choose, base⟩ := (SparsePartite.holds_iff_fill pairs _).mp old
    refine ⟨choose, funext ?_⟩
    intro v
    cases v with
    | inl x => exact congrFun base x
    | inr t =>
      change Y (.inr t) = tupleBits (fun e => SparsePartite.fill pairs choose (signal e)) t
      rw [tuples t, ← base]
      rfl
  · rintro ⟨choose, rfl⟩
    exact ⟨(SparsePartite.holds_iff_fill pairs _).mpr ⟨choose,rfl⟩, fun _ => rfl⟩

noncomputable def lengths [Fintype U] (pairs : TestPairs k m U) (r : ℕ)
    (i : Fin (clauses pairs r).length) : ℕ :=
  ((clauses pairs r).get i).length

noncomputable def encode (k m r : ℕ) (U : Type) [Fintype U] :
    Var k m r U ≃ Fin (Fintype.card (Var k m r U)) :=
  Fintype.equivFin _

noncomputable def formula [Fintype U] (pairs : TestPairs k m U) (r : ℕ) :
    Formula (Fintype.card (Var k m r U)) (clauses pairs r).length (lengths pairs r) :=
  fun i j =>
    let l := ((clauses pairs r).get i).get j
    (encode k m r U l.1, l.2)

noncomputable def markedVariable (k m r : ℕ) (U : Type) [Fintype U] :
    Tuple r U ↪ Fin (Fintype.card (Var k m r U)) where
  toFun t := encode k m r U (.inr t)
  inj' := fun _ _ h => Sum.inr.inj ((encode k m r U).injective h)

noncomputable def assignment [Fintype U] (pairs : TestPairs k m U) (r : ℕ) (choose : Fin k → Fin m) :
    Fin (Fintype.card (Var k m r U)) → Bool :=
  fill pairs choose ∘ (encode k m r U).symm

@[simp] theorem assignment_markedVariable [Fintype U] (pairs : TestPairs k m U) (r : ℕ)
    (choose : Fin k → Fin m) (t : Tuple r U) :
    assignment pairs r choose (markedVariable k m r U t) =
      tupleBits (fun e => SparsePartite.fill pairs choose (signal e)) t := by
  change fill pairs choose ((encode k m r U).symm (encode k m r U (.inr t))) = _
  simp only [Equiv.symm_apply_apply, fill]

theorem source_holds_iff [Fintype U] (pairs : TestPairs k m U) (r : ℕ)
    (α : Fin (Fintype.card (Var k m r U)) → Bool) :
    Satisfies α (sourceCNF (formula pairs r)) ↔
      Holds (α ∘ encode k m r U) (clauses pairs r) := by
  rw [source_satisfies]
  constructor
  · intro sat C member
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp member
    obtain ⟨j,valid⟩ := sat ⟨i,hi⟩
    exact ⟨_, List.getElem_mem j.isLt, valid⟩
  · intro holds i
    obtain ⟨l,hit,valid⟩ := holds ((clauses pairs r).get i) (List.getElem_mem i.isLt)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hit
    exact ⟨⟨j,hj⟩,valid⟩

/-- The old variables and every tuple flag are determined by the chosen vertices. -/
theorem source_satisfies_iff_fill [Fintype U] (pairs : TestPairs k m U) (r : ℕ)
    (α : Fin (Fintype.card (Var k m r U)) → Bool) :
    Satisfies α (sourceCNF (formula pairs r)) ↔
      ∃ choose : Fin k → Fin m, α = assignment pairs r choose := by
  rw [source_holds_iff, holds_iff_fill]
  constructor
  · rintro ⟨choose, equal⟩
    refine ⟨choose, funext fun v => ?_⟩
    simpa [assignment] using congrFun equal ((encode k m r U).symm v)
  · rintro ⟨choose, rfl⟩
    exact ⟨choose, funext fun v => by simp [assignment]⟩

theorem card_tuple (r : ℕ) (U : Type) [Fintype U] :
    Fintype.card (Tuple r U) = (Fintype.card U)^r := by
  change Fintype.card (Fin r → U) = _
  rw [Fintype.card_fun, Fintype.card_fin]

theorem variable_count (k m r : ℕ) (U : Type) [Fintype U] :
    Fintype.card (Var k m r U) = 2*k*m+k+Fintype.card U+(Fintype.card U)^r := by
  change Fintype.card (SparsePartite.Var k m U ⊕ Tuple r U) = _
  rw [Fintype.card_sum, SparsePartite.variable_count, card_tuple]

private theorem tuple_literal_count (t : Tuple r U) :
    ((tupleClauses (k := k) (m := m) t).map List.length).sum = 3*r+1 := by
  rw [tupleClauses, List.map_cons, List.sum_cons, List.length_cons,
    List.length_ofFn, List.map_ofFn]
  change r+1+(List.ofFn (fun _ : Fin r => (2 : ℕ))).sum = _
  rw [List.ofFn_const, List.sum_replicate_nat]
  omega

private theorem flatMap_literal_count {X A : Type} (xs : List X) (f : X → List (List A))
    (number : ℕ) (count : ∀ x, ((f x).map List.length).sum = number) :
    ((xs.flatMap f).map List.length).sum = xs.length*number := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, count x, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

private theorem lengths_sum {A : Type} (F : List (List A)) :
    (∑ i : Fin F.length, (F.get i).length) = (F.map List.length).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map F List.length

theorem occurrence_count [Fintype U] (pairs : TestPairs k m U) (r : ℕ) :
    occurrences (lengths pairs r) = k*(9*m+2)+7*Fintype.card U+(3*r+1)*(Fintype.card U)^r := by
  have old : ((SparsePartite.clauses pairs).map List.length).sum = k*(9*m+2)+7*Fintype.card U :=
    (lengths_sum _).symm.trans (SparsePartite.occurrence_count pairs)
  have mapped : (((SparsePartite.clauses pairs).map (List.map (oldLiteral (T := Tuple r U)))).map
      List.length).sum = ((SparsePartite.clauses pairs).map List.length).sum := by
    simp [List.map_map, Function.comp_def]
  change (∑ i : Fin (clauses pairs r).length, ((clauses pairs r).get i).length) = _
  rw [lengths_sum, clauses, List.map_append, List.sum_append, mapped, old,
    flatMap_literal_count _ tupleClauses _ (fun t => tuple_literal_count t)]
  simp only [tupleList, List.length_ofFn, card_tuple, Nat.mul_comm]

theorem slot_count [Fintype U] (pairs : TestPairs k m U) (r : ℕ) :
    Fintype.card (Var k m r U)+occurrences (lengths pairs r) =
      11*k*m+3*k+8*Fintype.card U+(3*r+2)*(Fintype.card U)^r := by
  rw [variable_count, occurrence_count]
  ring

theorem clause_width_bounds [Fintype U] (pairs : TestPairs k m U) (r : ℕ)
    (i : Fin (clauses pairs r).length) :
    0 < lengths pairs r i ∧ lengths pairs r i ≤ max 3 (r+1) := by
  let C := (clauses pairs r).get i
  have member : C ∈ clauses pairs r := List.getElem_mem i.isLt
  change 0 < C.length ∧ C.length ≤ max 3 (r+1)
  unfold clauses at member
  rcases List.mem_append.mp member with old | tuples
  · obtain ⟨D, hit, equal⟩ := List.mem_map.mp old
    rw [← equal, List.length_map]
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hit
    have bound := SparsePartite.clause_width_bounds pairs ⟨j,hj⟩
    exact ⟨bound.1, bound.2.trans (le_max_left _ _)⟩
  · obtain ⟨t, _, hit⟩ := List.mem_flatMap.mp tuples
    unfold tupleClauses at hit
    rcases List.mem_cons.mp hit with equal | short
    · rw [equal, List.length_cons, List.length_ofFn]
      exact ⟨Nat.succ_pos _, le_max_right _ _⟩
    · obtain ⟨j,equal⟩ := List.mem_ofFn.mp short
      rw [← equal]
      change 0 < 2 ∧ 2 ≤ max 3 (r+1)
      exact ⟨by decide, le_trans (by decide : 2 ≤ 3) (le_max_left _ _)⟩

end PEqualNP.SparsePartite.Power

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

namespace PEqualNP.SparsePartite.Power

open PEqualNP.ResolutionCover
open MonotoneReal (bitValue tupleBits bitValue_tupleBits)
open scoped BigOperators

variable {U : Type} [Fintype U] {r : ℕ}

noncomputable def selectedScore (x selected : U → Bool) : ℝ :=
  ∑ e, bitValue (x e)*bitValue (selected e)

theorem selectedScore_nonneg (x selected : U → Bool) : 0 ≤ selectedScore x selected := by
  apply Finset.sum_nonneg
  intro e _
  simp only [bitValue]
  positivity

/-- Taking all ordered tuples multiplies the selected weight exactly. -/
theorem tuple_score_power (x selected : U → Bool) :
    (∑ u : Fin r → U, bitValue (tupleBits x u)*bitValue (tupleBits selected u)) =
      (selectedScore x selected)^r := by
  classical
  calc
    _ = ∑ u : Fin r → U, ∏ i, bitValue (x (u i))*bitValue (selected (u i)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [bitValue_tupleBits, bitValue_tupleBits, Finset.prod_mul_distrib]
    _ = _ := by
      simpa only [selectedScore, Fintype.piFinset_univ] using
        (Finset.sum_pow' (Finset.univ : Finset U) (fun e => bitValue (x e)*bitValue (selected e)) r).symm

end PEqualNP.SparsePartite.Power

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open MonotoneReal (bitValue binary)
open PEqualNP.SparsePartite.Power (selectedScore)
open scoped BigOperators

variable {k c : ℕ}

theorem selected_score_eq (N : Fin k → Finset (Fin c)) (m : ℕ)
    (x : Test N m → Bool) (choose : Fin k → Fin m) :
    selectedScore x (positive N m choose) =
      (collisionPairCount N : ℝ) - ((lostTests (pairs N m) x choose).card : ℝ) := by
  have count : (∑ e, if positive N m choose e then (1 : ℝ) else 0) = collisionPairCount N := by
    rw [← Finset.sum_filter]
    simp [card_positive_tests N m choose]
  have split : selectedScore x (positive N m choose) +
      (∑ e, if fill (pairs N m) choose (signal e) then 1 - binary x e else 0) =
        ∑ e, if positive N m choose e then (1 : ℝ) else 0 := by
    unfold selectedScore
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases picked : fill (pairs N m) choose (signal e) <;> simp [bitValue, binary, positive, picked]
  rw [sum_lostTests, count] at split
  linarith only [split]

/-- A power depending only on the target relative error separates the
two scaled score levels. -/
theorem exists_power_relative_gap (η : ℝ) (etaNonneg : 0 ≤ η) (etaSmall : η < 1) :
    ∃ r : ℕ, 0 < r ∧ (1+η)*(63/64 : ℝ)^r < 1-η := by
  have larger : 0 < 1+η := by linarith only [etaNonneg]
  have smaller : 0 < 1-η := sub_pos.mpr etaSmall
  obtain ⟨r, shrink⟩ := exists_pow_lt_of_lt_one (div_pos smaller larger)
    (by norm_num : (63/64 : ℝ) < 1)
  have gap : (1+η)*(63/64 : ℝ)^r < 1-η := by
    rw [mul_comm, ← lt_div_iff₀ larger]
    exact shrink
  refine ⟨r, Nat.pos_of_ne_zero ?_, gap⟩
  intro rZero
  simp [rZero] at gap
  linarith only [gap, etaNonneg]

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.SparseTriples (Formula occurrences slots budget)
open PEqualNP.SparseDegree (count)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PerfectCover (Triple perfectCNF trimBoard trim_subset noShort_trim degree_trim incident
  requiredLabels mem_requiredLabels card_requiredLabels tap tap_injective trim_full_of_source_sat
  perfect_reads_source_of_sat source_lifts_perfect)
open HighGirth (coverBoard coverDemand coverBoard_card coverBoard_long coverBoard_degree)

variable {v m : ℕ} {len : Fin m → ℕ} {W : Type}

/-- Designated source variables read distinct triples in perfect covers. -/
structure MarkedSourceBoard (F : Formula v m len) (sourceMark : W ↪ Fin v) (h : ℕ) where
  board : Finset Triple
  mark : W ↪ ↥board
  q : ℕ
  lower : v ≤ board.card
  size : board.card ≤ 294*2^h*(v+occurrences len)
  girth : NoShort h board
  degree : ∀ i j, (degreeFiber board i j).card ≤ 3
  satisfiable : Satisfiable (perfectCNF board)
  qPos : 0 < q
  balanced : ∀ i : Fin 3, (board.image (fun t => t i)).card = q
  reads : ∀ flags, Satisfies flags (perfectCNF board) →
    ∃ α, Satisfies α (sourceCNF F) ∧ ∀ e, flags (mark e) = α (sourceMark e)
  lifts : ∀ α, Satisfies α (sourceCNF F) →
    ∃ flags, Satisfies flags (perfectCNF board) ∧ ∀ e, flags (mark e) = α (sourceMark e)

theorem marked_source_board (F : Formula v m len) (sourceMark : W ↪ Fin v) (vPos : 0 < v)
    (sat : Satisfiable (sourceCNF F)) (h : ℕ) (hTwo : 2 ≤ h) :
    Nonempty (MarkedSourceBoard F sourceMark h) := by
  obtain ⟨α, satα⟩ := sat
  have feasible : Satisfiable (sourceCNF F) := ⟨α, satα⟩
  have widths (j : Fin m) : 0 < len j := by
    obtain ⟨a, _⟩ := (source_satisfies F α).mp satα j
    exact Nat.zero_lt_of_lt a.isLt
  obtain ⟨s, hs, switchSize, ⟨K⟩⟩ := switch_exists h hTwo
  let B := trimBoard (coverBoard hs K F) (coverDemand s F)
  let q := budget v len + 3*s*count ∅ F
  have qPos : 0 < q := by
    unfold q budget slots
    omega
  have full : ∀ p, incident B p ↔ coverDemand s F p := trim_full_of_source_sat hs K F feasible
  have balanced (i : Fin 3) : (B.image (fun t => t i)).card = q := by
    have same : B.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F widths i
  have size : B.card ≤ 294*2^h*(v+occurrences len) := by
    have switchBound : 6*s+1 ≤ 49*2^h := by
      have powPos : 0 < (2 : ℕ)^h := by positivity
      omega
    have raw : count ∅ F ≤ 6*(v+occurrences len) := PEqualNP.SparseTriples.board_card ∅ F
    calc
      _ ≤ (coverBoard hs K F).card := Finset.card_le_card (trim_subset _ _)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs K F
      _ ≤ (49*2^h)*(6*(v+occurrences len)) := Nat.mul_le_mul switchBound raw
      _ = _ := by ring
  have lower : v ≤ B.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective (tap hs K F) (tap_injective hs K F)
  let mark : W ↪ ↥B := ⟨fun e => tap hs K F (sourceMark e),
    (tap_injective hs K F).comp sourceMark.injective⟩
  obtain ⟨someFlags, valid, _⟩ := source_lifts_perfect hs K F α satα
  refine ⟨{ board := B, q := q, mark := mark, lower := lower, size := size
            girth := noShort_trim (coverBoard_long hs K F) (coverDemand s F)
            degree := degree_trim _ _ (coverBoard_degree hs K F)
            satisfiable := ⟨someFlags, valid⟩, qPos := qPos, balanced := balanced
            reads := ?_, lifts := ?_ }⟩
  · intro flags cover
    exact ⟨fun j => flags (tap hs K F j),
      perfect_reads_source_of_sat hs K F feasible flags cover, fun _ => rfl⟩
  · intro β satisfies
    obtain ⟨flags, valid, read⟩ := source_lifts_perfect hs K F β satisfies
    exact ⟨flags, valid, fun e => read (sourceMark e)⟩

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite.Power

open PEqualNP.ResolutionCover
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (perfectCNF)
open Polytope (point weightedScore)
open MonotoneReal (binary bitValue tupleBits)
open BinaryWeights (MarkedSourceBoard marked_source_board markedZeroProjection projected_zero_marked_score)
open scoped BigOperators

variable {k m r h : ℕ} {U : Type} [Fintype U]

abbrev MarkedPowerBoard (pairs : TestPairs k m U) (r h : ℕ) :=
  MarkedSourceBoard (formula pairs r) (markedVariable k m r U) h

theorem powered_partite_board (pairs : TestPairs k m U) (r h : ℕ)
    (kPos : 0 < k) (mPos : 0 < m) (hTwo : 2 ≤ h) : Nonempty (MarkedPowerBoard pairs r h) := by
  have vPos : 0 < Fintype.card (Var k m r U) := by
    rw [variable_count]
    omega
  let choice : Fin k → Fin m := fun _ => ⟨0,mPos⟩
  have sat : Satisfies (assignment pairs r choice) (sourceCNF (formula pairs r)) :=
    (source_satisfies_iff_fill pairs r _).mpr ⟨choice, rfl⟩
  exact marked_source_board (formula pairs r) (markedVariable k m r U) vPos ⟨_,sat⟩ h hTwo

variable {pairs : TestPairs k m U}

/-- The weighted perfect cover reads the power of its source score. -/
theorem powered_cover_score (M : MarkedPowerBoard pairs r h) (x : U → Bool) (b : ↥M.board → Bool)
    (choice : Fin k → Fin m)
    (used : ∀ t, b (M.mark t) = tupleBits (fun e => SparsePartite.fill pairs choice (signal e)) t) :
    weightedScore (fun i => (markedZeroProjection M.mark i).elim id (binary (tupleBits x))) (point b) =
      (selectedScore x (fun e => SparsePartite.fill pairs choice (signal e)))^r := by
  rw [projected_zero_marked_score]
  change (∑ t : Tuple r U, bitValue (tupleBits x t)*bitValue (b (M.mark t))) = _
  simp only [used]
  exact tuple_score_power x (fun e => SparsePartite.fill pairs choice (signal e))

theorem powered_cover_reads (M : MarkedPowerBoard pairs r h) (x : U → Bool) (b : ↥M.board → Bool)
    (valid : Satisfies b (perfectCNF M.board)) :
    ∃ choice : Fin k → Fin m,
      weightedScore (fun i => (markedZeroProjection M.mark i).elim id (binary (tupleBits x))) (point b) =
        (selectedScore x (fun e => SparsePartite.fill pairs choice (signal e)))^r := by
  obtain ⟨α, sat, reads⟩ := M.reads b valid
  obtain ⟨choice, same⟩ := (source_satisfies_iff_fill pairs r α).mp sat
  refine ⟨choice, powered_cover_score M x b choice ?_⟩
  intro t
  rw [reads t, same, assignment_markedVariable]

theorem powered_cover_lifts (M : MarkedPowerBoard pairs r h) (x : U → Bool) (choice : Fin k → Fin m) :
    ∃ b : ↥M.board → Bool, Satisfies b (perfectCNF M.board) ∧
      weightedScore (fun i => (markedZeroProjection M.mark i).elim id (binary (tupleBits x))) (point b) =
        (selectedScore x (fun e => SparsePartite.fill pairs choice (signal e)))^r := by
  have sat : Satisfies (assignment pairs r choice) (sourceCNF (formula pairs r)) :=
    (source_satisfies_iff_fill pairs r _).mpr ⟨choice, rfl⟩
  obtain ⟨b, valid, reads⟩ := M.lifts (assignment pairs r choice) sat
  refine ⟨b, valid, powered_cover_score M x b choice ?_⟩
  intro t
  rw [reads t, assignment_markedVariable]

end PEqualNP.SparsePartite.Power

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open Power (MarkedPowerBoard selectedScore selectedScore_nonneg powered_cover_reads powered_cover_lifts)
open MonotoneReal (binary bitValue tupleBits precompose_tuple_bits)
open BinaryWeights (RelativeApproximates markedZeroProjection markedZeroProjection_binary)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)
open Polytope (point weightedScore)

variable {k m c h r s : ℕ} {N : Fin k → Finset (Fin c)}

theorem powered_projected_color_caps (M : MarkedPowerBoard (pairs N m) r h)
    (F : (↥M.board → ℝ) → ℝ) (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (approx : RelativeApproximates M.board F η) (x : Test N m → Bool) :
    let value := F (fun t => (markedZeroProjection M.mark t).elim id (binary (tupleBits x)))
    let I := (collisionPairCount N : ℝ)
    (Feasible (pairs N m) x → (1-η)*I^r ≤ value) ∧
    (ColorObstruction (pairs N m) c x →
      value ≤ (1+η)*(max 0 (I-CliqueValue.colorDeficit k c))^r) := by
  let y := binary (tupleBits (r := r) x)
  let w : ↥M.board → ℝ := fun t => (markedZeroProjection M.mark t).elim id y
  have bits (t : Fin r → Test N m) : y t = 0 ∨ y t = 1 := by
    change bitValue (tupleBits x t) = 0 ∨ bitValue (tupleBits x t) = 1
    cases tupleBits x t <;> simp [bitValue]
  obtain ⟨lower, upper⟩ := approx w (markedZeroProjection_binary M.mark y bits)
  constructor
  · intro yes
    obtain ⟨choice, zero⟩ := feasible_lostTests_zero (pairs N m) x yes
    obtain ⟨b, valid, score⟩ := powered_cover_lifts M x choice
    change weightedScore w (point b) = (selectedScore x (positive N m choice))^r at score
    have bound := lower b valid
    rw [score, selected_score_eq, zero, Nat.cast_zero, sub_zero] at bound
    exact bound
  · intro no
    obtain ⟨b, valid, bound⟩ := upper
    obtain ⟨choice, score⟩ := powered_cover_reads M x b valid
    change weightedScore w (point b) = (selectedScore x (positive N m choice))^r at score
    rw [score] at bound
    have cap : selectedScore x (positive N m choice) ≤
        max 0 ((collisionPairCount N : ℝ) - CliqueValue.colorDeficit k c) := by
      rw [selected_score_eq]
      exact (sub_le_sub_left (color_lostTests_lower (pairs N m) x choice no cPos) _).trans
        (le_max_right _ _)
    exact bound.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (selectedScore_nonneg x (positive N m choice)) cap r)
      (by linarith only [etaNonneg]))

/-- The source bit conjunctions contribute only the shared tuple-input prefix. -/
theorem powered_color_separator (M : MarkedPowerBoard (pairs N m) r h)
    (C : AffineMonotone.Circuit ↥M.board s) (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (gap : (1+η)*(max 0 ((collisionPairCount N : ℝ)-CliqueValue.colorDeficit k c))^r <
      (1-η)*(collisionPairCount N : ℝ)^r)
    (approx : RelativeApproximates M.board (fun w => AffineMonotone.eval C w C.output) η) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c
      (ScaledMaxPlus.compressionBudget (u^r) C.nonlinearGates.card+2+u+r*u^r) := by
  let low := (1+η)*(max 0 ((collisionPairCount N : ℝ)-CliqueValue.colorDeficit k c))^r
  let high := (1-η)*(collisionPairCount N : ℝ)^r
  let θ := (low+high)/2
  let σ := markedZeroProjection M.mark
  let C' := specializeAffine C σ
  obtain ⟨t, D, size, same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget ((Fintype.card (Test N m))^r) C.nonlinearGates.card := by
    simpa only [C', Power.card_tuple, specializeAffine_nonlinearGates] using size
  have projection (w : Power.Tuple r (Test N m) → ℝ) :
      D.eval w D.output = AffineMonotone.eval C (fun j => (σ j).elim id w) C.output := by
    rw [same]
    simpa only [C', specializeAffine_output] using specializeAffine_eval C σ w C.output
  obtain ⟨v, E, preSize, preEval⟩ := precompose_tuple_bits (D.withThreshold θ)
  refine ⟨v, E, by omega, ?_, ?_⟩
  · intro x feasible
    rw [preEval x, MonotoneReal.eval_withThreshold, projection]
    have bound := (powered_projected_color_caps M _ η etaNonneg cPos approx x).1 feasible
    have above : θ ≤ AffineMonotone.eval C
        (fun j => (σ j).elim id (binary (tupleBits x))) C.output :=
      (show θ ≤ high by change low < high at gap; dsimp only [θ]; linarith only [gap]).trans bound
    simp only [MonotoneReal.threshold, ite_eq_left above]
  · intro x colored
    rw [preEval x, MonotoneReal.eval_withThreshold, projection]
    have bound := (powered_projected_color_caps M _ η etaNonneg cPos approx x).2 colored
    have below : AffineMonotone.eval C
        (fun j => (σ j).elim id (binary (tupleBits x))) C.output < θ :=
      bound.trans_lt (show low < θ by change low < high at gap; dsimp only [θ]; linarith only [gap])
    simp only [MonotoneReal.threshold, ite_eq_right (not_le_of_gt below)]

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open BinaryWeights (RelativeApproximates)

variable {k c : ℕ}

theorem powered_color_family (N : Fin k → Finset (Fin c)) (m r h L : ℕ)
    (kPos : 0 < k) (mPos : 0 < m) (hTwo : 2 ≤ h) (cPos : 0 < c)
    (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      2*k*m+k+u+u^r ≤ B.card ∧ B.card ≤ 294*2^h*(11*k*m+3*k+8*u+(3*r+2)*u^r) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (η : ℝ),
        0 ≤ η →
        (1+η)*(max 0 ((collisionPairCount N : ℝ)-CliqueValue.colorDeficit k c))^r <
          (1-η)*(collisionPairCount N : ℝ)^r →
        RelativeApproximates B (fun w => AffineMonotone.eval C w C.output) η →
        L ≤ ScaledMaxPlus.compressionBudget (u^r) C.nonlinearGates.card+2+u+r*u^r := by
  obtain ⟨M⟩ := Power.powered_partite_board (pairs N m) r h kPos mPos hTwo
  have source := list_lower_of_color_separator N m L lower
  refine ⟨M.board, M.q, ?_, ?_, M.girth, M.degree, M.satisfiable, M.qPos, M.balanced, ?_⟩
  · simpa only [Power.variable_count, card_test] using M.lower
  · simpa only [Power.slot_count, card_test] using M.size
  · intro _ C η nonneg gap approx
    have bound := source _ (powered_color_separator M C η nonneg cPos gap approx)
    simpa only [card_test] using bound

theorem balanced_power_gap (N : Fin (2*c) → Finset (Fin c)) (cPos : 0 < c)
    (somePair : 0 < collisionPairCount N) (few : collisionPairCount N ≤ 64*c)
    (r : ℕ) (η : ℝ) (etaNonneg : 0 ≤ η)
    (powerGap : (1+η)*(63/64 : ℝ)^r < 1-η) :
    (1+η)*(max 0 ((collisionPairCount N : ℝ)-CliqueValue.colorDeficit (2*c) c))^r <
      (1-η)*(collisionPairCount N : ℝ)^r := by
  have positive : (0 : ℝ) < c := by exact_mod_cast cPos
  have deficit : CliqueValue.colorDeficit (2*c) c = (c : ℝ) := by
    unfold CliqueValue.colorDeficit
    push_cast
    field_simp [ne_of_gt positive]
    ring
  let I := (collisionPairCount N : ℝ)
  have iPos : 0 < I := by dsimp only [I]; exact_mod_cast somePair
  have small : I ≤ 64*(c : ℝ) := by dsimp only [I]; exact_mod_cast few
  have cap : max 0 (I-(c : ℝ)) ≤ (63/64 : ℝ)*I := by
    exact max_le (by positivity) (by linarith only [small])
  rw [deficit]
  change (1+η)*(max 0 (I-(c : ℝ)))^r < (1-η)*I^r
  calc
    _ ≤ (1+η)*((63/64 : ℝ)*I)^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) cap r)
        (by linarith only [etaNonneg])
    _ = ((1+η)*(63/64 : ℝ)^r)*I^r := by rw [mul_pow]; ring
    _ < _ := mul_lt_mul_of_pos_right powerGap (pow_pos iPos _)

/-- The amplification power can be fixed before choosing the list system. -/
theorem uniform_power_gap (η : ℝ) (etaNonneg : 0 ≤ η) (etaSmall : η < 1) :
    ∃ r : ℕ, 0 < r ∧ ∀ (c : ℕ) (N : Fin (2*c) → Finset (Fin c)),
      0 < c → 0 < collisionPairCount N → collisionPairCount N ≤ 64*c →
      (1+η)*(max 0 ((collisionPairCount N : ℝ)-CliqueValue.colorDeficit (2*c) c))^r <
        (1-η)*(collisionPairCount N : ℝ)^r := by
  obtain ⟨r, positive, gap⟩ := exists_power_relative_gap η etaNonneg etaSmall
  exact ⟨r, positive, fun _ N cPos somePair few => balanced_power_gap N cPos somePair few r η etaNonneg gap⟩

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)

/-- A one-sided maximization factor gives the corresponding two-sided
relative guarantee. -/
theorem factor_implies_relative (B : Finset Triple) (F : (↥B → ℝ) → ℝ)
    (R : ℝ) (factor : 1 ≤ R)
    (approx : ∀ w, (∀ t, w t = 0 ∨ w t = 1) →
      (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ R*F w) ∧
      ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b)) :
    RelativeApproximates B F (1-1/R) := by
  have rPos : 0 < R := by linarith only [factor]
  have small : 1/R ≤ 1 := (div_le_iff₀ rPos).mpr (by simpa only [one_mul] using factor)
  intro w binaryWeights
  obtain ⟨lower, b, valid, upper⟩ := approx w binaryWeights
  constructor
  · intro f covers
    calc
      _ = weightedScore w (point f)/R := by ring
      _ ≤ F w := (div_le_iff₀ rPos).mpr (by simpa only [mul_comm] using lower f covers)
  · have zero : 0 ≤ weightedScore w (point b) := by
      unfold weightedScore
      apply Finset.sum_nonneg
      intro t _
      have wNonneg : 0 ≤ w t := (binaryWeights t).elim (fun e => by simp [e]) (fun e => by simp [e])
      exact mul_nonneg wNonneg (by unfold point; positivity)
    refine ⟨b, valid, upper.trans ?_⟩
    calc
      weightedScore w (point b) = 1*weightedScore w (point b) := by rw [one_mul]
      _ ≤ (1+(1-1/R))*weightedScore w (point b) :=
        mul_le_mul_of_nonneg_right (by linarith only [small]) zero

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite.Collision

/-- An explicit logarithmic power for an integer approximation factor. -/
theorem integer_factor_power_gap (c : ℕ) (cLarge : 2 ≤ c) :
    let r := 64*(Nat.log 2 c+2)
    let η := (1 : ℝ)-1/(c : ℝ)
    0 ≤ η ∧ η < 1 ∧ (1+η)*(63/64 : ℝ)^r < 1-η := by
  let p := Nat.log 2 c+2
  let η := (1 : ℝ)-1/(c : ℝ)
  have cReal : (2 : ℝ) ≤ c := by exact_mod_cast cLarge
  have cPos : (0 : ℝ) < c := by linarith only [cReal]
  have frac : 1/(c : ℝ) ≤ 1 := (div_le_iff₀ cPos).mpr (by linarith only [cReal])
  have fracPos : 0 < 1/(c : ℝ) := by positivity
  have good : 0 ≤ η := sub_nonneg.mpr frac
  have small : η < 1 := by dsimp only [η]; linarith only [fracPos]
  have block : (63/64 : ℝ)^64 ≤ (1/2 : ℝ) := by norm_num
  have estimate : (63/64 : ℝ)^(64*p) ≤ (1/2 : ℝ)^p := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) block p
  have width : 2*c < 2^p := by
    have lc := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
    calc
      2*c < 2*2^(Nat.log 2 c+1) := Nat.mul_lt_mul_of_pos_left lc (by decide)
      _ = 2^p := (Nat.mul_comm 2 _).trans (pow_succ 2 (Nat.log 2 c+1)).symm
  have widthReal : 2*(c : ℝ) < (2 : ℝ)^p := by exact_mod_cast width
  have tiny : (1/2 : ℝ)^p < 1/(2*(c : ℝ)) := by
    rw [div_pow, one_pow]
    exact one_div_lt_one_div_of_lt (by positivity) widthReal
  refine ⟨good,small,?_⟩
  change (1+η)*(63/64 : ℝ)^(64*p) < 1-η
  calc
    _ ≤ (1+η)*(1/2 : ℝ)^p := mul_le_mul_of_nonneg_left estimate (by linarith only [good])
    _ ≤ 2*(1/2 : ℝ)^p := mul_le_mul_of_nonneg_right (by linarith only [small]) (by positivity)
    _ < 2*(1/(2*(c : ℝ))) := mul_lt_mul_of_pos_left tiny (by norm_num)
    _ = 1-η := by
      dsimp only [η]
      field_simp [ne_of_gt cPos]
      ring

end PEqualNP.SparsePartite.Collision
