import TupleBits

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
