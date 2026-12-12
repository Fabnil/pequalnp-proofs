import Mathlib

/-! Three-bit XOR clause semantics with one private head for each binary constraint. -/

namespace XorPebbleColor

abbrev Bits := Fin 3 → Bool
abbrev Color := Option (Fin 3)

def parity (x : Bits) : Bool := (x 0 ^^ x 1) ^^ x 2

private def pair : Color → Bool × Bool
  | none => (false, false)
  | some c => if c = 0 then (true, false) else if c = 1 then (false, true) else (true, true)

def encode (p : Bool) (c : Color) : Bits :=
  let a := (pair c).1
  let b := (pair c).2
  ![a, b, (a ^^ b) ^^ p]

def decode (x : Bits) : Color :=
  match x 0, x 1 with
  | false, false => none
  | true, false => some 0
  | false, true => some 1
  | true, true => some 2

@[simp] theorem parity_encode (p : Bool) (c : Color) : parity (encode p c) = p := by
  cases c with
  | none => cases p <;> decide
  | some c => fin_cases c <;> cases p <;> decide

@[simp] theorem decode_encode (p : Bool) (c : Color) : decode (encode p c) = c := by
  cases c with
  | none => cases p <;> decide
  | some c => fin_cases c <;> cases p <;> decide

theorem encode_decode_self (x : Bits) : encode (parity x) (decode x) = x := by
  funext j
  fin_cases j <;>
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [parity, decode, encode, pair, h0, h1, h2]

theorem encode_decode {x : Bits} {p : Bool} (h : parity x = p) : encode p (decode x) = x := by
  rw [← h]
  exact encode_decode_self x

theorem encode_injective (p : Bool) : Function.Injective (encode p) := by
  intro a b h
  simpa only [decode_encode] using congrArg decode h

/-- One of the three bit literals of a forbidden tuple holds. -/
def differs (x forbidden : Bits) : Prop := ∃ j, x j ≠ forbidden j

theorem differs_iff (x forbidden : Bits) : differs x forbidden ↔ x ≠ forbidden := by
  constructor
  · rintro ⟨j, hj⟩ heq
    exact hj (congrFun heq j)
  · intro h
    by_contra no
    apply h
    funext j
    by_contra hj
    exact no ⟨j, hj⟩

/-- The nine-literal clause forbids exactly the displayed triple of bit patterns. -/
def TupleClause (x y h a b c : Bits) : Prop := differs x a ∨ differs y b ∨ differs h c

theorem tupleClause_iff (x y h a b c : Bits) :
    TupleClause x y h a b c ↔ ¬ (x = a ∧ y = b ∧ h = c) := by
  simp only [TupleClause, differs_iff]
  tauto

/-- A violating tuple of the internal axiom `¬left ∨ ¬right ∨ head`. -/
def InternalPattern (a b c : Bits) : Prop := parity a = true ∧ parity b = true ∧ parity c = false

theorem internal_pattern_iff (a b c : Bits) : InternalPattern a b c ↔
    ∃ x y h : Color, a = encode true x ∧ b = encode true y ∧ c = encode false h := by
  constructor
  · rintro ⟨ha, hb, hc⟩
    exact ⟨decode a, decode b, decode c, (encode_decode ha).symm, (encode_decode hb).symm,
      (encode_decode hc).symm⟩
  · rintro ⟨x, y, h, rfl, rfl, rfl⟩
    simp [InternalPattern]

theorem tuple_clause_decodes {x y h : Bits} (hx : parity x = true) (hy : parity y = true)
    (hh : parity h = false) (a b c : Color) :
    TupleClause x y h (encode true a) (encode true b) (encode false c) ↔
      ¬ (decode x = a ∧ decode y = b ∧ decode h = c) := by
  rw [tupleClause_iff]
  constructor
  · rintro hn ⟨ha, hb, hc⟩
    exact hn ⟨by rw [← ha, encode_decode hx], by rw [← hb, encode_decode hy],
      by rw [← hc, encode_decode hh]⟩
  · rintro hn ⟨rfl, rfl, rfl⟩
    exact hn ⟨decode_encode _ _, decode_encode _ _, decode_encode _ _⟩

/-- All head colors are forbidden for each disallowed pair of parent colors. -/
def PrivatePair (R : Color → Color → Prop) (x y h : Bits) : Prop :=
  ∀ a b c : Color, ¬ R a b → TupleClause x y h (encode true a) (encode true b) (encode false c)

theorem private_pair_iff (R : Color → Color → Prop) {x y h : Bits}
    (hx : parity x = true) (hy : parity y = true) (hh : parity h = false) :
    PrivatePair R x y h ↔ R (decode x) (decode y) := by
  constructor
  · intro bans
    by_contra fail
    have hb := bans (decode x) (decode y) (decode h) fail
    exact (tuple_clause_decodes hx hy hh _ _ _).mp hb ⟨rfl, rfl, rfl⟩
  · intro ok a b c fail
    apply (tuple_clause_decodes hx hy hh a b c).mpr
    rintro ⟨ha, hb, _⟩
    exact fail (ha ▸ hb ▸ ok)

theorem private_pair_exists_iff (R : Color → Color → Prop) {x y : Bits}
    (hx : parity x = true) (hy : parity y = true) :
    (∃ h, parity h = false ∧ PrivatePair R x y h) ↔ R (decode x) (decode y) := by
  constructor
  · rintro ⟨h, hh, hp⟩
    exact (private_pair_iff R hx hy hh).mp hp
  · intro ok
    exact ⟨encode false none, parity_encode _ _,
      (private_pair_iff R hx hy (parity_encode _ _)).mpr ok⟩

/-- Under the old probe only the designated head color may accompany the dummy-marker pair. -/
def OldProbe (marker survivor : Color) (x y h : Bits) : Prop :=
  ∀ c : Color, c ≠ survivor → TupleClause x y h (encode true none) (encode true marker) (encode false c)

def FreshProbe (marker survivor : Color) (x y h : Bits) : Prop :=
  TupleClause x y h (encode true none) (encode true marker) (encode false survivor)

theorem old_probe_iff (marker survivor : Color) {x y h : Bits}
    (hx : parity x = true) (hy : parity y = true) (hh : parity h = false) :
    OldProbe marker survivor x y h ↔ (decode x = none ∧ decode y = marker → decode h = survivor) := by
  constructor
  · rintro hold ⟨ha, hb⟩
    by_contra hc
    exact (tuple_clause_decodes hx hy hh _ _ _).mp (hold (decode h) hc) ⟨ha, hb, rfl⟩
  · intro hold c hne
    apply (tuple_clause_decodes hx hy hh _ _ _).mpr
    rintro ⟨ha, hb, hc⟩
    exact hne (hc.symm.trans (hold ⟨ha, hb⟩))

theorem old_probe_unique_head (marker survivor : Color) :
    ∃! h, parity h = false ∧ OldProbe marker survivor (encode true none) (encode true marker) h := by
  refine ⟨encode false survivor, ⟨parity_encode _ _, ?_⟩, ?_⟩
  · exact (old_probe_iff marker survivor (parity_encode _ _) (parity_encode _ _)
      (parity_encode _ _)).mpr (fun _ => decode_encode _ _)
  · rintro h ⟨hp, hold⟩
    have hh := (old_probe_iff marker survivor (parity_encode _ _) (parity_encode _ _) hp).mp hold
      ⟨decode_encode _ _, decode_encode _ _⟩
    rw [← hh, encode_decode hp]

theorem probe_with_fresh_iff (marker survivor : Color) {x y h : Bits}
    (hx : parity x = true) (hy : parity y = true) (hh : parity h = false) :
    (OldProbe marker survivor x y h ∧ FreshProbe marker survivor x y h) ↔
      ¬ (decode x = none ∧ decode y = marker) := by
  constructor
  · rintro ⟨hold, fresh⟩ hpair
    have hs := (old_probe_iff marker survivor hx hy hh).mp hold hpair
    exact (tuple_clause_decodes hx hy hh _ _ _).mp fresh ⟨hpair.1, hpair.2, hs⟩
  · intro hpair
    refine ⟨(old_probe_iff marker survivor hx hy hh).mpr (fun h' => (hpair h').elim), ?_⟩
    exact (tuple_clause_decodes hx hy hh _ _ _).mpr (fun h' => hpair ⟨h'.1, h'.2.1⟩)

/-- Mixed dummy and real endpoints are forbidden. Two real endpoints must differ. -/
def EdgeAllowed : Color → Color → Prop
  | none, none => True
  | some a, some b => a ≠ b
  | _, _ => False

theorem edge_dummy_iff {l r : Color} (h : EdgeAllowed l r) : l = none ↔ r = none := by
  cases l <;> cases r <;> simp_all [EdgeAllowed]

theorem real_propagates {V : Type} {E : V → V → Prop} {c : V → Color} {root v : V}
    (hEdge : ∀ {u v}, E u v → EdgeAllowed (c u) (c v)) (hRoot : c root ≠ none)
    (path : Relation.ReflTransGen E root v) : c v ≠ none := by
  induction path with
  | refl => exact hRoot
  | tail _ edge ih => exact fun h => ih ((edge_dummy_iff (hEdge edge)).mpr h)

structure Clause (V : Type) where
  left : V
  right : V
  head : V
  badLeft : Bits
  badRight : Bits
  badHead : Bits

def Clause.Holds {V : Type} (σ : V → Bits) (C : Clause V) : Prop :=
  TupleClause (σ C.left) (σ C.right) (σ C.head) C.badLeft C.badRight C.badHead

def internalClause {V : Type} (u v h : V) (a b c : Color) : Clause V :=
  ⟨u, v, h, encode true a, encode true b, encode false c⟩

theorem internal_clause_pattern {V : Type} (u v h : V) (a b c : Color) :
    let C := internalClause u v h a b c
    InternalPattern C.badLeft C.badRight C.badHead := by
  simp [internalClause, InternalPattern]

abbrev Edge {V : Type} (E : V → V → Prop) := {p : V × V // E p.1 p.2}

/-- Each constraint has its own head. Only the old and fresh probe share a head. -/
inductive Var {V : Type} (E : V → V → Prop) where
  | graph : V → Var E
  | marker : Var E
  | pinOther : Var E
  | edgeHead : Edge E → Var E
  | pinHead : Var E
  | probeHead : Var E

def fixedParity {V : Type} {E : V → V → Prop} : Var E → Bool
  | .graph _ | .marker | .pinOther => true
  | .edgeHead _ | .pinHead | .probeHead => false

def markerColor : Color := some 0
def survivor : Color := none

def edgeClause {V : Type} {E : V → V → Prop} (e : Edge E) (a b c : Color) : Clause (Var E) :=
  internalClause (.graph e.val.1) (.graph e.val.2) (.edgeHead e) a b c

def markerClause {V : Type} (E : V → V → Prop) (a b c : Color) : Clause (Var E) :=
  internalClause .marker .pinOther .pinHead a b c

def probeClause {V : Type} (E : V → V → Prop) (root : V) (c : Color) : Clause (Var E) :=
  internalClause (.graph root) .marker .probeHead none markerColor c

def oldAxioms {V : Type} (E : V → V → Prop) (root : V) : Set (Clause (Var E)) :=
  { C | (∃ e a b c, ¬ EdgeAllowed a b ∧ C = edgeClause e a b c) ∨
    (∃ a b c, a ≠ markerColor ∧ C = markerClause E a b c) ∨
    (∃ c, c ≠ survivor ∧ C = probeClause E root c) }

def freshClause {V : Type} (E : V → V → Prop) (root : V) : Clause (Var E) :=
  probeClause E root survivor

theorem old_axioms_are_internal {V : Type} {E : V → V → Prop} (root : V)
    {C : Clause (Var E)} (hC : C ∈ oldAxioms E root) :
    InternalPattern C.badLeft C.badRight C.badHead := by
  rcases hC with ⟨e, a, b, c, _, rfl⟩ | ⟨a, b, c, _, rfl⟩ | ⟨c, _, rfl⟩ <;>
    simp [edgeClause, markerClause, probeClause, internalClause, InternalPattern]

theorem fresh_is_internal {V : Type} (E : V → V → Prop) (root : V) :
    let C := freshClause E root
    InternalPattern C.badLeft C.badRight C.badHead := by
  simp [freshClause, probeClause, internalClause, InternalPattern]

theorem fresh_not_old {V : Type} (E : V → V → Prop) (root : V) :
    freshClause E root ∉ oldAxioms E root := by
  rintro (⟨e, a, b, c, _, h⟩ | ⟨a, b, c, _, h⟩ | ⟨c, hc, h⟩)
  · have hh : (Var.probeHead : Var E) = Var.edgeHead e := congrArg Clause.head h
    cases hh
  · have hh : (Var.probeHead : Var E) = Var.pinHead := congrArg Clause.head h
    cases hh
  · have he : encode false survivor = encode false c := congrArg Clause.badHead h
    exact hc ((encode_injective false) he.symm)

def Feasible {V : Type} {E : V → V → Prop} (axioms : Set (Clause (Var E)))
    (σ : Var E → Bits) : Prop :=
  (∀ v, parity (σ v) = fixedParity v) ∧ ∀ C ∈ axioms, C.Holds σ

theorem feasible_insert_iff {V : Type} {E : V → V → Prop} (axioms : Set (Clause (Var E)))
    (C : Clause (Var E)) (σ : Var E → Bits) :
    Feasible (insert C axioms) σ ↔ Feasible axioms σ ∧ C.Holds σ := by
  constructor
  · rintro ⟨p, clauses⟩
    exact ⟨⟨p, fun A h => clauses A (Set.mem_insert_of_mem _ h)⟩, clauses C (Set.mem_insert _ _)⟩
  · rintro ⟨⟨p, clauses⟩, fresh⟩
    refine ⟨p, ?_⟩
    intro A h
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact fresh
    · exact clauses A h

def colors {V : Type} {E : V → V → Prop} (σ : Var E → Bits) (v : V) : Color :=
  decode (σ (.graph v))

theorem old_semantics {V : Type} {E : V → V → Prop} (root : V) (σ : Var E → Bits) :
    Feasible (oldAxioms E root) σ ↔
      (∀ v, parity (σ v) = fixedParity v) ∧
      (∀ e : Edge E, EdgeAllowed (colors σ e.val.1) (colors σ e.val.2)) ∧
      decode (σ .marker) = markerColor ∧
      OldProbe markerColor survivor (σ (.graph root)) (σ .marker) (σ .probeHead) := by
  constructor
  · rintro ⟨fixed, clauses⟩
    refine ⟨fixed, ?_, ?_, ?_⟩
    · intro e
      apply (private_pair_iff EdgeAllowed (fixed (.graph e.val.1)) (fixed (.graph e.val.2))
        (fixed (.edgeHead e))).mp
      intro a b c hn
      exact clauses _ (Or.inl ⟨e, a, b, c, hn, rfl⟩)
    · apply (private_pair_iff (fun a _ => a = markerColor) (fixed .marker) (fixed .pinOther)
        (fixed .pinHead)).mp
      intro a b c hn
      exact clauses _ (Or.inr (Or.inl ⟨a, b, c, hn, rfl⟩))
    · intro c hc
      exact clauses _ (Or.inr (Or.inr ⟨c, hc, rfl⟩))
  · rintro ⟨fixed, edges, marked, probe⟩
    refine ⟨fixed, ?_⟩
    intro C hC
    rcases hC with ⟨e, a, b, c, hn, rfl⟩ | ⟨a, b, c, hn, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ((private_pair_iff EdgeAllowed (fixed (.graph e.val.1)) (fixed (.graph e.val.2))
        (fixed (.edgeHead e))).mpr (edges e)) a b c hn
    · exact ((private_pair_iff (fun a _ => a = markerColor) (fixed .marker) (fixed .pinOther)
        (fixed .pinHead)).mpr marked) a b c hn
    · exact probe c hc

theorem fresh_iff_root_real {V : Type} {E : V → V → Prop} (root : V) (σ : Var E → Bits)
    (hold : Feasible (oldAxioms E root) σ) :
    (freshClause E root).Holds σ ↔ colors σ root ≠ none := by
  obtain ⟨fixed, _, marker, probe⟩ := (old_semantics root σ).mp hold
  have hp := probe_with_fresh_iff markerColor survivor (fixed (.graph root))
    (fixed .marker) (fixed .probeHead)
  constructor
  · intro fresh dummy
    exact hp.mp ⟨probe, fresh⟩ ⟨dummy, marker⟩
  · intro real
    exact (hp.mpr (fun h => real h.1)).2

def assignmentOf {V : Type} {E : V → V → Prop} (c : V → Color) : Var E → Bits
  | .graph v => encode true (c v)
  | .marker => encode true markerColor
  | .pinOther => encode true none
  | .edgeHead _ | .pinHead | .probeHead => encode false survivor

theorem assignmentOf_old {V : Type} {E : V → V → Prop} (root : V) (c : V → Color)
    (edges : ∀ u v, E u v → EdgeAllowed (c u) (c v)) :
    Feasible (oldAxioms E root) (assignmentOf c) := by
  have hp (v : Var E) : parity (assignmentOf c v) = fixedParity v := by
    cases v <;> simp [assignmentOf, fixedParity]
  apply (old_semantics root (assignmentOf c)).mpr
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro e
    simpa only [colors, assignmentOf, decode_encode] using edges e.val.1 e.val.2 e.property
  · exact decode_encode _ _
  · apply (old_probe_iff markerColor survivor (hp (.graph root)) (hp .marker) (hp .probeHead)).mpr
    intro _
    exact decode_encode _ _

theorem old_feasible_all_dummy {V : Type} (E : V → V → Prop) (root : V) :
    Feasible (oldAxioms E root) (assignmentOf (fun _ => none)) :=
  assignmentOf_old root (fun _ => none) (fun _ _ _ => True.intro)

/-- Downloading the one fresh probe in a connected graph is equivalent to proper 3-colorability. -/
theorem one_download_iff_three_colors {V : Type} (E : V → V → Prop) (root : V)
    (connected : ∀ v, Relation.ReflTransGen E root v) :
    (∃ σ, Feasible (insert (freshClause E root) (oldAxioms E root)) σ) ↔
      ∃ c : V → Fin 3, ∀ u v, E u v → c u ≠ c v := by
  constructor
  · rintro ⟨σ, hσ⟩
    have ⟨hold, fresh⟩ := (feasible_insert_iff _ _ _).mp hσ
    have he := ((old_semantics root σ).mp hold).2.1
    have edges (u v : V) (h : E u v) := he ⟨(u, v), h⟩
    have realRoot := (fresh_iff_root_real root σ hold).mp fresh
    have real (v : V) := real_propagates (fun {u v} h => edges u v h) realRoot (connected v)
    let c (v : V) := (colors σ v).getD 0
    have hc (v : V) : colors σ v = some (c v) := by
      cases hz : colors σ v with
      | none => exact (real v hz).elim
      | some j => simp [c, hz]
    refine ⟨c, ?_⟩
    intro u v huv
    simpa only [hc u, hc v, EdgeAllowed] using edges u v huv
  · rintro ⟨c, hc⟩
    let σ : Var E → Bits := assignmentOf (fun v => some (c v))
    have hold : Feasible (oldAxioms E root) σ := assignmentOf_old root _ hc
    have fresh := (fresh_iff_root_real root σ hold).mpr (by simp [colors, σ, assignmentOf])
    exact ⟨σ, (feasible_insert_iff _ _ _).mpr ⟨hold, fresh⟩⟩

/-- Truth of the internal clause after substituting XOR on three bits at each vertex. -/
def xorInternal (x y h : Bits) : Bool := !(parity x) || !(parity y) || parity h

theorem xor_internal_false_iff (x y h : Bits) :
    xorInternal x y h = false ↔ InternalPattern x y h := by
  simp [xorInternal, InternalPattern, Bool.or_eq_false_iff, and_assoc]

theorem xor_internal_expansion (x y h : Bits) :
    xorInternal x y h = true ↔ ∀ a b c, InternalPattern a b c → TupleClause x y h a b c := by
  constructor
  · intro holds a b c pattern
    apply (tupleClause_iff _ _ _ _ _ _).mpr
    rintro ⟨rfl, rfl, rfl⟩
    rw [(xor_internal_false_iff _ _ _).mpr pattern] at holds
    contradiction
  · intro clauses
    cases ht : xorInternal x y h with
    | true => rfl
    | false =>
      have hc := clauses x y h ((xor_internal_false_iff _ _ _).mp ht)
      exact ((tupleClause_iff _ _ _ _ _ _).mp hc ⟨rfl, rfl, rfl⟩).elim

/-- Condition ensuring that the three vertices of each internal axiom are distinct. -/
theorem old_axioms_distinct {V : Type} {E : V → V → Prop} (loopless : ∀ v, ¬ E v v) (root : V)
    {C : Clause (Var E)} (hC : C ∈ oldAxioms E root) :
    C.left ≠ C.right ∧ C.left ≠ C.head ∧ C.right ≠ C.head := by
  rcases hC with ⟨e, a, b, c, _, rfl⟩ | ⟨a, b, c, _, rfl⟩ | ⟨c, _, rfl⟩
  · have endpoints : e.val.1 ≠ e.val.2 := by
      intro h
      apply loopless e.val.1
      simpa only [← h] using e.property
    simp [edgeClause, internalClause, endpoints]
  · simp [markerClause, internalClause]
  · simp [probeClause, internalClause]

theorem fresh_vertices_distinct {V : Type} (E : V → V → Prop) (root : V) :
    let C := freshClause E root
    C.left ≠ C.right ∧ C.left ≠ C.head ∧ C.right ≠ C.head := by
  simp [freshClause, probeClause, internalClause]

/-- The forbidden tuple has the designated parity at each of its three vertices. -/
def Clause.Compatible {V : Type} (C : Clause V) (p : V → Bool) : Prop :=
  parity C.badLeft = p C.left ∧ parity C.badRight = p C.right ∧ parity C.badHead = p C.head

def rephase {V : Type} (p : V → Bool) (σ : V → Bits) : V → Bits :=
  fun v => encode (p v) (decode (σ v))

/-- Re-encoding the colors at an arbitrary parity preserves compatible clauses. -/
theorem rephase_preserves {V : Type} (fixed p : V → Bool) {σ : V → Bits}
    (hσ : ∀ v, parity (σ v) = fixed v) {C : Clause V}
    (hC : C.Compatible fixed) (holds : C.Holds σ) : C.Holds (rephase p σ) := by
  have recover (v : V) (bad : Bits) (hp : parity bad = fixed v) (h : rephase p σ v = bad) :
      σ v = bad := by
    have hcolor : decode (σ v) = decode bad := by
      simpa only [rephase, decode_encode] using congrArg decode h
    calc
      σ v = encode (fixed v) (decode (σ v)) := (encode_decode (hσ v)).symm
      _ = encode (fixed v) (decode bad) := congrArg (encode (fixed v)) hcolor
      _ = bad := encode_decode hp
  apply (tupleClause_iff _ _ _ _ _ _).mpr
  rintro ⟨hl, hr, hh⟩
  exact (tupleClause_iff _ _ _ _ _ _).mp holds
    ⟨recover _ _ hC.1 hl, recover _ _ hC.2.1 hr, recover _ _ hC.2.2 hh⟩

def FeasibleAt {V : Type} (axioms : Set (Clause V)) (p : V → Bool) (σ : V → Bits) : Prop :=
  (∀ v, parity (σ v) = p v) ∧ ∀ C ∈ axioms, C.Holds σ

/-- One designated parity snapshot suffices for families of compatible tuple clauses. -/
theorem all_phases_iff_designated {V : Type} (axioms : Set (Clause V)) (fixed : V → Bool)
    (compatible : ∀ C ∈ axioms, C.Compatible fixed) :
    (∀ p, ∃ σ, FeasibleAt axioms p σ) ↔ ∃ σ, FeasibleAt axioms fixed σ := by
  constructor
  · intro all
    exact all fixed
  · rintro ⟨σ, hσ, hs⟩ p
    refine ⟨rephase p σ, fun v => parity_encode _ _, ?_⟩
    intro C hC
    exact rephase_preserves fixed p hσ (compatible C hC) (hs C hC)

theorem old_axioms_compatible {V : Type} {E : V → V → Prop} (root : V)
    {C : Clause (Var E)} (hC : C ∈ oldAxioms E root) : C.Compatible fixedParity := by
  rcases hC with ⟨e, a, b, c, _, rfl⟩ | ⟨a, b, c, _, rfl⟩ | ⟨c, _, rfl⟩ <;>
    simp [Clause.Compatible, edgeClause, markerClause, probeClause, internalClause, fixedParity]

theorem fresh_compatible {V : Type} (E : V → V → Prop) (root : V) :
    (freshClause E root).Compatible fixedParity := by
  simp [Clause.Compatible, freshClause, probeClause, internalClause, fixedParity]

theorem old_feasible_at_every_parity {V : Type} (E : V → V → Prop) (root : V) :
    ∀ p, ∃ σ, FeasibleAt (oldAxioms E root) p σ :=
  (all_phases_iff_designated _ _ (fun _ h => old_axioms_compatible root h)).mpr
    ⟨_, old_feasible_all_dummy E root⟩

/-- The old clause set covers the whole parity cube. After the download, the whole cube
is still covered exactly when the connected input graph has a proper three-coloring. -/
theorem one_download_all_parities_iff_three_colors {V : Type} (E : V → V → Prop) (root : V)
    (connected : ∀ v, Relation.ReflTransGen E root v) :
    (∀ p, ∃ σ, FeasibleAt (insert (freshClause E root) (oldAxioms E root)) p σ) ↔
      ∃ c : V → Fin 3, ∀ u v, E u v → c u ≠ c v := by
  have compatible (C : Clause (Var E)) (h : C ∈ insert (freshClause E root) (oldAxioms E root)) :
      C.Compatible fixedParity := by
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact fresh_compatible E root
    · exact old_axioms_compatible root h
  exact (all_phases_iff_designated _ _ compatible).trans (one_download_iff_three_colors E root connected)

end XorPebbleColor
