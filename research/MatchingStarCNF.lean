import SparsePartiteBinaryMatching

/-!
The matching CNF uses one shared bit per unordered edge and one sequential
exact-one constraint at each vertex.  The prefix bits are determined locally
by the selected incident edge.
-/
namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.SparseTriples (Formula occurrences)
open PEqualNP.MonotoneMatching.Cardinality (Holds holds_append)

abbrev Edge (n : ℕ) := PEqualNP.MonotoneMatching.Edge n

def Incident {n : ℕ} (v : Fin n) (e : Edge n) : Prop :=
  e.val.1 = v ∨ e.val.2 = v

def joinEdge {n : ℕ} (u v : Fin n) (different : u ≠ v) : Edge n :=
  if order : u < v then ⟨(u, v), order⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt order) different.symm⟩

@[simp] theorem joinEdge_incident_left {n : ℕ} (u v : Fin n) (different : u ≠ v) :
    Incident u (joinEdge u v different) := by
  by_cases order : u < v <;> simp [Incident, joinEdge, order]

@[simp] theorem joinEdge_incident_right {n : ℕ} (u v : Fin n) (different : u ≠ v) :
    Incident v (joinEdge u v different) := by
  by_cases order : u < v <;> simp [Incident, joinEdge, order]

/-- The star at a vertex consists of all edges to the other vertices. -/
def starEdge {m : ℕ} (v : Fin (m+1)) (j : Fin m) : Edge (m+1) :=
  joinEdge v (v.succAbove j) (Fin.ne_succAbove _ _)

@[simp] theorem starEdge_incident {m : ℕ} (v : Fin (m+1)) (j : Fin m) :
    Incident v (starEdge v j) :=
  joinEdge_incident_left _ _ _

private def otherEndpoint {n : ℕ} (v : Fin n) (e : Edge n) : Fin n :=
  if e.val.1 = v then e.val.2 else e.val.1

@[simp] private theorem otherEndpoint_joinEdge {n : ℕ} (u v : Fin n)
    (different : u ≠ v) :
    otherEndpoint u (joinEdge u v different) = v := by
  by_cases order : u < v <;> simp [otherEndpoint, joinEdge, order, different.symm]

theorem starEdge_injective {m : ℕ} (v : Fin (m+1)) :
    Function.Injective (starEdge v) := by
  intro i j same
  apply Fin.succAbove_right_injective
  simpa only [starEdge, otherEndpoint_joinEdge] using congrArg (otherEndpoint v) same

theorem starEdge_range {m : ℕ} (v : Fin (m+1)) (e : Edge (m+1)) :
    (∃ j, starEdge v j = e) ↔ Incident v e := by
  constructor
  · rintro ⟨j, rfl⟩
    exact starEdge_incident v j
  · rcases e with ⟨⟨a, b⟩, order⟩
    intro hit
    change a = v ∨ b = v at hit
    change a < b at order
    rcases hit with first | second
    · subst v
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (ne_of_gt order)
      exact ⟨j, Subtype.ext (by simp [starEdge, joinEdge, hj, order])⟩
    · subst v
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (ne_of_lt order)
      exact ⟨j, Subtype.ext (by simp [starEdge, joinEdge, hj, not_lt_of_ge order.le])⟩

def PerfectFlag {n : ℕ} (x : Edge n → Bool) : Prop :=
  ∀ v, ∃! e, Incident v e ∧ x e = true

theorem perfectFlag_exists_even {n : ℕ} (even : Even n) :
    ∃ x : Edge n → Bool, PerfectFlag x := by
  have width : n % 2 = 0 := by
    obtain ⟨k, count⟩ := even
    omega
  let x : Edge n → Bool := fun e =>
    decide (e.val.1.val % 2 = 0 ∧ e.val.2.val = e.val.1.val + 1)
  refine ⟨x, fun v => ?_⟩
  have bound := v.isLt
  let a : Fin n := ⟨2*(v.val/2), by omega⟩
  let b : Fin n := ⟨2*(v.val/2)+1, by omega⟩
  let e : Edge n := ⟨(a,b), by
    change 2*(v.val/2) < 2*(v.val/2)+1
    omega⟩
  refine ⟨e, ⟨?_, ?_⟩, ?_⟩
  · change a = v ∨ b = v
    have within : 2*(v.val/2) = v.val ∨ 2*(v.val/2)+1 = v.val := by omega
    exact within.imp Fin.ext Fin.ext
  · change decide (a.val % 2 = 0 ∧ b.val = a.val + 1) = true
    apply decide_eq_true
    dsimp [a, b]
    omega
  · rintro f ⟨incident, selected⟩
    have adjacent : f.val.1.val % 2 = 0 ∧ f.val.2.val = f.val.1.val + 1 :=
      of_decide_eq_true selected
    have atEnd : f.val.1.val = v.val ∨ f.val.2.val = v.val :=
      incident.imp (congrArg Fin.val) (congrArg Fin.val)
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      change f.val.1.val = 2*(v.val/2)
      rcases atEnd with left | right <;> omega
    · apply Fin.ext
      change f.val.2.val = 2*(v.val/2)+1
      rcases atEnd with left | right <;> omega

theorem perfectFlag_iff_slots {m : ℕ} (x : Edge (m+1) → Bool) :
    PerfectFlag x ↔ ∀ v : Fin (m+1), ∃ j : Fin m,
      ∀ i : Fin m, x (starEdge v i) = decide (i = j) := by
  constructor
  · intro perfect v
    obtain ⟨e, ⟨incident, selected⟩, unique⟩ := perfect v
    obtain ⟨j, identifies⟩ := (starEdge_range v e).mpr incident
    refine ⟨j, fun i => Bool.eq_iff_iff.mpr ?_⟩
    rw [decide_eq_true_eq]
    constructor
    · intro yes
      apply starEdge_injective v
      exact (unique _ ⟨starEdge_incident v i, yes⟩).trans identifies.symm
    · rintro rfl
      rw [identifies, selected]
  · intro all v
    obtain ⟨j, configured⟩ := all v
    refine ⟨starEdge v j, ⟨starEdge_incident v j, ?_⟩, ?_⟩
    · simp [configured j]
    · rintro e ⟨incident, selected⟩
      obtain ⟨i, rfl⟩ := (starEdge_range v e).mpr incident
      rw [configured i, decide_eq_true_eq] at selected
      rw [selected]

abbrev Var (m : ℕ) := Edge (m+1) ⊕ (Fin (m+1) × Fin (m+1))

def pick {m : ℕ} (v : Fin (m+1)) (j : Fin m) : Var m := .inl (starEdge v j)

def seen {m : ℕ} (v p : Fin (m+1)) : Var m := .inr (v, p)

def Local {m : ℕ} (v : Fin (m+1)) : Var m → Prop
  | .inl e => Incident v e
  | .inr (center, _) => center = v

@[simp] theorem pick_local {m : ℕ} (v : Fin (m+1)) (j : Fin m) : Local v (pick v j) :=
  starEdge_incident v j

@[simp] theorem seen_local {m : ℕ} (v p : Fin (m+1)) : Local v (seen v p) := rfl

private def stepClauses {m : ℕ} (v : Fin (m+1)) (j : Fin m) :
    List (List (Var m × Bool)) :=
  let a := seen v j.castSucc
  let b := pick v j
  let c := seen v j.succ
  [[(a, false), (c, true)], [(b, false), (c, true)],
    [(c, false), (a, true), (b, true)], [(a, false), (b, false)]]

private def starTail {m : ℕ} (v : Fin (m+1)) : List (List (Var m × Bool)) :=
  (List.finRange m).flatMap (stepClauses v)

private theorem oneHot_expanded {m : ℕ} (v : Fin (m+1)) :
    PEqualNP.SparsePartite.OneHot.clauses (pick v) (seen v) =
      [[(seen v 0, false)], [(seen v (Fin.last m), true)]] ++ starTail v :=
  rfl

/-- The doubled boundary literals make every clause length at least two. -/
def starClauses {m : ℕ} (v : Fin (m+1)) : List (List (Var m × Bool)) :=
  [[(seen v 0, false), (seen v 0, false)],
    [(seen v (Fin.last m), true), (seen v (Fin.last m), true)]] ++ starTail v

theorem holds_star {m : ℕ} (Y : Var m → Bool) (v : Fin (m+1)) :
    Holds Y (starClauses v) ↔ ∃ j : Fin m,
      (∀ i : Fin m, Y (pick v i) = decide (i = j)) ∧
      (∀ p : Fin (m+1), Y (seen v p) = decide (j.val < p.val)) := by
  rw [← PEqualNP.SparsePartite.OneHot.holds_iff Y (pick v) (seen v), starClauses, oneHot_expanded,
    holds_append, holds_append]
  simp [Holds]

def clauses (m : ℕ) : List (List (Var m × Bool)) :=
  (List.finRange (m+1)).flatMap starClauses

private theorem holds_clauses {m : ℕ} (Y : Var m → Bool) :
    Holds Y (clauses m) ↔ ∀ v : Fin (m+1), Holds Y (starClauses v) := by
  constructor
  · intro holds v C hc
    exact holds C (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩)
  · intro holds C hc
    obtain ⟨v, _, mem⟩ := List.mem_flatMap.mp hc
    exact holds v C mem

noncomputable def fill {m : ℕ} (x : Edge (m+1) → Bool) : Var m → Bool := by
  classical
  exact fun
    | .inl e => x e
    | .inr (v, p) => decide (∃ i : Fin m, i.val < p.val ∧ x (starEdge v i) = true)

@[simp] theorem fill_pick {m : ℕ} (x : Edge (m+1) → Bool)
    (v : Fin (m+1)) (i : Fin m) : fill x (pick v i) = x (starEdge v i) := rfl

theorem fill_seen {m : ℕ} (x : Edge (m+1) → Bool) (v p : Fin (m+1)) (j : Fin m)
    (configured : ∀ i, x (starEdge v i) = decide (i = j)) :
    fill x (seen v p) = decide (j.val < p.val) := by
  apply Bool.eq_iff_iff.mpr
  simp [fill, seen, configured]

theorem fill_local {m : ℕ} (v : Fin (m+1)) {x y : Edge (m+1) → Bool}
    (agree : ∀ e, Incident v e → x e = y e) {a : Var m} (locality : Local v a) :
    fill x a = fill y a := by
  rcases a with e | ⟨w, p⟩
  · exact agree e locality
  · change w = v at locality
    subst w
    have agrees (i : Fin m) := agree (starEdge v i) (starEdge_incident v i)
    simp [fill, agrees]

def readBits {m : ℕ} (Y : Var m → Bool) (e : Edge (m+1)) : Bool := Y (.inl e)

theorem holds_iff_perfect_fill {m : ℕ} (Y : Var m → Bool) :
    Holds Y (clauses m) ↔ PerfectFlag (readBits Y) ∧ Y = fill (readBits Y) := by
  rw [holds_clauses]
  constructor
  · intro holds
    have configured (v : Fin (m+1)) := (holds_star Y v).mp (holds v)
    choose chosen facts using configured
    refine ⟨(perfectFlag_iff_slots _).mpr (fun v => ⟨chosen v, (facts v).1⟩), ?_⟩
    funext a
    rcases a with e | ⟨v, p⟩
    · rfl
    · exact ((facts v).2 p).trans (fill_seen _ v p (chosen v) (facts v).1).symm
  · rintro ⟨perfect, filled⟩ v
    obtain ⟨j, config⟩ := (perfectFlag_iff_slots _).mp perfect v
    refine (holds_star Y v).mpr ⟨j, config, fun p => ?_⟩
    exact (congrFun filled (seen v p)).trans (fill_seen _ v p j config)

noncomputable def encode (m : ℕ) : Var m ≃ Fin (Fintype.card (Var m)) :=
  Fintype.equivFin _

noncomputable def edgeIndex (m : ℕ) : Edge (m+1) ↪ Fin (Fintype.card (Var m)) :=
  ⟨fun e => encode m (.inl e), fun _ _ same => Sum.inl.inj ((encode m).injective same)⟩

def lengths (m : ℕ) (i : Fin (clauses m).length) : ℕ := ((clauses m).get i).length

noncomputable def formula (m : ℕ) :
    Formula (Fintype.card (Var m)) (clauses m).length (lengths m) :=
  fun i j =>
    let x := ((clauses m).get i).get j
    (encode m x.1, x.2)

noncomputable def read (m : ℕ) (α : Fin (Fintype.card (Var m)) → Bool) :
    Edge (m+1) → Bool := α ∘ edgeIndex m

noncomputable def fillEncoded (m : ℕ) (x : Edge (m+1) → Bool) :
    Fin (Fintype.card (Var m)) → Bool :=
  fill x ∘ (encode m).symm

@[simp] theorem read_fillEncoded (m : ℕ) (x : Edge (m+1) → Bool) :
    read m (fillEncoded m x) = x := by
  funext e
  change fill x ((encode m).symm (encode m (.inl e))) = x e
  rw [Equiv.symm_apply_apply]
  rfl

theorem source_holds_iff (m : ℕ) (α : Fin (Fintype.card (Var m)) → Bool) :
    Satisfies α (sourceCNF (formula m)) ↔ Holds (α ∘ encode m) (clauses m) := by
  rw [source_satisfies]
  constructor
  · intro sat C hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj⟩ := sat ⟨i, hi⟩
    exact ⟨_, List.getElem_mem j.isLt, hj⟩
  · intro sat i
    obtain ⟨x, hx, lit⟩ := sat ((clauses m).get i) (List.getElem_mem i.isLt)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨j, hj⟩, lit⟩

theorem source_satisfies_iff (m : ℕ) (α : Fin (Fintype.card (Var m)) → Bool) :
    Satisfies α (sourceCNF (formula m)) ↔
      PerfectFlag (read m α) ∧ α = fillEncoded m (read m α) := by
  rw [source_holds_iff, holds_iff_perfect_fill]
  change (PerfectFlag (read m α) ∧ α ∘ encode m = fill (read m α)) ↔ _
  constructor
  · rintro ⟨perfect, filled⟩
    refine ⟨perfect, funext fun i => ?_⟩
    simpa [fillEncoded, Function.comp_def] using congrFun filled ((encode m).symm i)
  · rintro ⟨perfect, filled⟩
    refine ⟨perfect, funext fun a => ?_⟩
    simpa [fillEncoded, Function.comp_def] using congrFun filled (encode m a)

theorem fillEncoded_satisfies {m : ℕ} {x : Edge (m+1) → Bool} (perfect : PerfectFlag x) :
    Satisfies (fillEncoded m x) (sourceCNF (formula m)) :=
  (source_satisfies_iff m _).mpr (by simpa using perfect)

theorem source_satisfiable_even (m : ℕ) (even : Even (m+1)) :
    Satisfiable (sourceCNF (formula m)) := by
  obtain ⟨x, perfect⟩ := perfectFlag_exists_even even
  exact ⟨fillEncoded m x, fillEncoded_satisfies perfect⟩

private theorem starClause_valid {m : ℕ} (v : Fin (m+1)) (C : List (Var m × Bool))
    (member : C ∈ starClauses v) :
    2 ≤ C.length ∧ C.length ≤ 3 ∧ ∀ l ∈ C, Local v l.1 := by
  rcases List.mem_append.mp member with endMem | stepMem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at endMem
    rcases endMem with same | same <;> subst C <;> simp
  · obtain ⟨j, _, hit⟩ := List.mem_flatMap.mp stepMem
    simp only [stepClauses, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with same | same | same | same <;> subst C <;> simp

private theorem clause_data (m : ℕ) (i : Fin (clauses m).length) :
    ∃ v : Fin (m+1), 2 ≤ lengths m i ∧ lengths m i ≤ 3 ∧
      ∀ l ∈ (clauses m).get i, Local v l.1 := by
  have member : (clauses m).get i ∈ clauses m := List.getElem_mem i.isLt
  obtain ⟨v, _, h⟩ := List.mem_flatMap.mp member
  exact ⟨v, starClause_valid v _ h⟩

theorem clause_width (m : ℕ) (i : Fin (clauses m).length) :
    2 ≤ lengths m i ∧ lengths m i ≤ 3 := by
  obtain ⟨_, lo, hi, _⟩ := clause_data m i
  exact ⟨lo, hi⟩

theorem clause_local (m : ℕ) (i : Fin (clauses m).length) :
    ∃ v : Fin (m+1), ∀ j : Fin (lengths m i),
      Local v ((encode m).symm ((formula m i j).1)) := by
  obtain ⟨v, _, _, locality⟩ := clause_data m i
  refine ⟨v, fun j => ?_⟩
  simpa [formula] using locality (((clauses m).get i).get j) (List.getElem_mem j.isLt)

private theorem star_literal_count {m : ℕ} (v : Fin (m+1)) :
    ((starClauses v).map List.length).sum = 9*m+4 := by
  have count := PEqualNP.SparsePartite.OneHot.literal_count (pick v) (seen v)
  rw [oneHot_expanded, List.map_append, List.sum_append] at count
  rw [starClauses, List.map_append, List.sum_append]
  change 2 + ((starTail v).map List.length).sum = 9*m+2 at count
  change 4 + ((starTail v).map List.length).sum = 9*m+4
  omega

private theorem flatMap_literal_count {X A : Type} (xs : List X) (f : X → List (List A))
    (n : ℕ) (count : ∀ x, ((f x).map List.length).sum = n) :
    ((xs.flatMap f).map List.length).sum = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, count x, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem occurrence_count (m : ℕ) : occurrences (lengths m) = (m+1)*(9*m+4) := by
  have sum_length : occurrences (lengths m) = ((clauses m).map List.length).sum := by
    unfold occurrences
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map (clauses m) List.length
  rw [sum_length, clauses, flatMap_literal_count _ _ _ star_literal_count, List.length_finRange]

theorem variable_count (m : ℕ) :
    Fintype.card (Var m) = Fintype.card (Edge (m+1)) + (m+1)^2 := by
  simp [pow_two]

theorem slot_count_le (m : ℕ) :
    Fintype.card (Var m)+occurrences (lengths m) ≤ 11*(m+1)^2 := by
  have edges : Fintype.card (Edge (m+1)) ≤ (m+1)^2 := by
    simpa [pow_two] using (Fintype.card_le_of_injective
      (Subtype.val : Edge (m+1) → Fin (m+1) × Fin (m+1)) Subtype.val_injective)
  have literals : (m+1)*(9*m+4) ≤ 9*(m+1)^2 := by
    calc
      _ ≤ (m+1)*(9*(m+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  rw [variable_count, occurrence_count]
  omega

end PEqualNP.ResolutionCover.MatchingStarCNF
