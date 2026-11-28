import Mathlib.Data.Finset.Card

namespace SoleOrNeighborSupport

variable {V : Type} [DecidableEq V]

def ContainsEdge (E : V → V → Prop) (S : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, E u v

def Fits (E : V → V → Prop) (N : Finset V) (h : Finset V → Bool)
    (suffix : Bool → Finset V → Bool) : Prop :=
  ∀ b S, suffix (b || h S) S = true ↔ ContainsEdge E S ∨ (b = true ∧ ¬Disjoint N S)

private theorem separate {E : V → V → Prop} {N S : Finset V} {h : Finset V → Bool}
    {suffix : Bool → Finset V → Bool} (fit : Fits E N h suffix)
    (active : h S = true) (independent : ¬ContainsEdge E S) : Disjoint N S := by
  classical
  by_contra overlap
  have yes : suffix true S = true := (fit true S).2 (Or.inr ⟨rfl, overlap⟩)
  have falseCase : suffix (false || h S) S = true := by
    simpa only [Bool.false_or, active] using yes
  rcases (fit false S).1 falseCase with hit | ⟨bad, _⟩
  · exact independent hit
  · exact Bool.false_ne_true bad

theorem covers_neighbors {E : V → V → Prop} {N S : Finset V} {h : Finset V → Bool}
    {suffix : Bool → Finset V → Bool} (fit : Fits E N h suffix)
    (symm : ∀ {a b}, E a b → E b a) (loopless : ∀ a, ¬E a a)
    (increasing : ∀ {A B}, A ⊆ B → h A = true → h B = true)
    (active : h S = true) (independent : ¬ContainsEdge E S) :
    ∀ w ∈ N, ∃ u ∈ S, E u w := by
  classical
  intro w neighbor
  by_contra noNeighbor
  have absent (a : V) (mem : a ∈ S) : ¬E a w :=
    fun edge => noNeighbor ⟨a, mem, edge⟩
  have stillIndependent : ¬ContainsEdge E (insert w S) := by
    rintro ⟨a, ha, b, hb, edge⟩
    rcases Finset.mem_insert.mp ha with equalA | inA
    · subst a
      rcases Finset.mem_insert.mp hb with equalB | inB
      · subst b
        exact loopless w edge
      · exact absent b inB (symm edge)
    · rcases Finset.mem_insert.mp hb with equalB | inB
      · subst b
        exact absent a inA edge
      · exact independent ⟨a, inA, b, inB, edge⟩
  have stillActive := increasing (Finset.subset_insert w S) active
  exact (Finset.disjoint_left.mp (separate fit stillActive stillIndependent))
    neighbor (Finset.mem_insert_self _ _)

theorem neighbor_card_le {E : V → V → Prop} {N S : Finset V} {h : Finset V → Bool}
    {suffix : Bool → Finset V → Bool} (fit : Fits E N h suffix)
    (symm : ∀ {a b}, E a b → E b a) (loopless : ∀ a, ¬E a a)
    (increasing : ∀ {A B}, A ⊆ B → h A = true → h B = true)
    (one : ∀ u v w, v ∈ N → w ∈ N → E u v → E u w → v = w)
    (active : h S = true) (independent : ¬ContainsEdge E S) :
    N.card ≤ S.card := by
  classical
  have witnesses := covers_neighbors fit symm loopless increasing active independent
  let mate (i : ↥N) : ↥S :=
    ⟨(witnesses i.val i.property).choose, (witnesses i.val i.property).choose_spec.1⟩
  apply Finset.card_le_card_of_injective (f := mate)
  intro i j same
  have ei : E (mate i).val i.val := (witnesses i.val i.property).choose_spec.2
  have ej : E (mate j).val j.val := (witnesses j.val j.property).choose_spec.2
  rw [← same] at ej
  exact Subtype.ext (one _ _ _ i.property j.property ei ej)

theorem movable_companion {E : V → V → Prop} {N : Finset V} {h : Finset V → Bool}
    {suffix : Bool → Finset V → Bool} (fit : Fits E N h suffix)
    (symm : ∀ {a b}, E a b → E b a) (loopless : ∀ a, ¬E a a)
    (increasing : ∀ {A B}, A ⊆ B → h A = true → h B = true)
    (one : ∀ u v w, v ∈ N → w ∈ N → E u v → E u w → v = w)
    (small : ∀ S, h S = true → ∃ T ⊆ S, h T = true ∧ T.card < N.card) :
    ∀ b S, suffix (b || h S) S = (suffix b S || h S) := by
  intro b S
  cases active : h S with
  | false => simp only [Bool.or_false]
  | true =>
    classical
    have edge : ContainsEdge E S := by
      by_contra independent
      obtain ⟨T, sub, ht, size⟩ := small S active
      have free : ¬ContainsEdge E T := by
        rintro ⟨u, hu, v, hv, uv⟩
        exact independent ⟨u, sub hu, v, sub hv, uv⟩
      exact (Nat.not_le_of_lt size) (neighbor_card_le fit symm loopless increasing one ht free)
    have yes : suffix true S = true := (fit true S).2 (Or.inl edge)
    simp only [Bool.or_true, yes]

end SoleOrNeighborSupport


namespace SoleOrNeighborSupport.ListedPlane

-- The inputs other than point 0 use their original indices minus one.
def incidences : List (ℕ × ℕ) :=
  [(0, 20), (0, 21), (0, 26), (0, 28), (0, 38), (1, 21), (1, 22), (1, 27),
   (1, 29), (1, 39), (2, 22), (2, 23), (2, 28), (2, 30), (2, 40), (3, 20),
   (3, 23), (3, 24), (3, 29), (3, 31), (4, 21), (4, 24), (4, 25), (4, 30),
   (4, 32), (5, 22), (5, 25), (5, 26), (5, 31), (5, 33), (6, 23), (6, 26),
   (6, 27), (6, 32), (6, 34), (7, 24), (7, 27), (7, 28), (7, 33), (7, 35),
   (8, 25), (8, 28), (8, 29), (8, 34), (8, 36), (9, 26), (9, 29), (9, 30),
   (9, 35), (9, 37), (10, 27), (10, 30), (10, 31), (10, 36), (10, 38), (11, 28),
   (11, 31), (11, 32), (11, 37), (11, 39), (12, 29), (12, 32), (12, 33), (12, 38),
   (12, 40), (13, 20), (13, 30), (13, 33), (13, 34), (13, 39), (14, 21), (14, 31),
   (14, 34), (14, 35), (14, 40), (15, 20), (15, 22), (15, 32), (15, 35), (15, 36),
   (16, 21), (16, 23), (16, 33), (16, 36), (16, 37), (17, 22), (17, 24), (17, 34),
   (17, 37), (17, 38), (18, 23), (18, 25), (18, 35), (18, 38), (18, 39), (19, 24),
   (19, 26), (19, 36), (19, 39), (19, 40)]

def incident (a b : Fin 41) : Bool :=
  incidences.contains (a.val, b.val) || incidences.contains (b.val, a.val)

def neighbors : Finset (Fin 41) := {25, 27, 37, 40}

private theorem bankCheck :
    incidences.all (fun e => decide (e.1 < 20 ∧ 20 ≤ e.2)) = true := rfl

private theorem allDecided {A : Type} (q : A → Prop) [DecidablePred q] (rows : List A)
    (ok : rows.all (fun e => decide (q e)) = true) {entry : A} (mem : entry ∈ rows) : q entry :=
  of_decide_eq_true (List.all_eq_true.mp ok entry mem)

private theorem ordered {a b : ℕ} (m : (a, b) ∈ incidences) : a < 20 ∧ 20 ≤ b :=
  allDecided (fun p : ℕ × ℕ => p.1 < 20 ∧ 20 ≤ p.2) incidences bankCheck m

private theorem loopless (a : Fin 41) : ¬incident a a = true := by
  intro h
  have membership : (a.val, a.val) ∈ incidences := by
    simpa only [incident, Bool.or_self, List.contains_iff_mem] using h
  have bounds := ordered membership
  omega

private def near (b : ℕ) : Bool := b == 25 || b == 27 || b == 37 || b == 40

private def selected : List (ℕ × ℕ) := incidences.filter fun e => near e.2

private theorem leftKeys : (selected.map Prod.fst).Nodup := by
  change ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19] : List ℕ).Nodup
  decide

private theorem lineFacts {b : Fin 41} (hb : b ∈ neighbors) : 20 ≤ b.val ∧ near b.val = true := by
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with hb | hb | hb | hb <;> rw [hb] <;> decide

private theorem selected_of_incident {a b : Fin 41} (hb : b ∈ neighbors)
    (edge : incident a b = true) : (a.val, b.val) ∈ selected := by
  have options : (a.val, b.val) ∈ incidences ∨ (b.val, a.val) ∈ incidences := by
    simpa only [incident, Bool.or_eq_true, List.contains_iff_mem] using edge
  have forward : (a.val, b.val) ∈ incidences := options.resolve_right (fun reverse =>
    (Nat.not_lt_of_ge (lineFacts hb).1) (ordered reverse).1)
  exact List.mem_filter.mpr ⟨forward, (lineFacts hb).2⟩

private theorem uniqueNeighbor (a b c : Fin 41) (hb : b ∈ neighbors) (hc : c ∈ neighbors)
    (eb : incident a b = true) (ec : incident a c = true) : b = c := by
  have pair := List.inj_on_of_nodup_map leftKeys
    (selected_of_incident hb eb) (selected_of_incident hc ec) rfl
  exact Fin.ext (congrArg Prod.snd pair)

private theorem symmetric {a b : Fin 41} (h : incident a b = true) :
    incident b a = true := by
  simpa only [incident, Bool.or_comm] using h

theorem at_least_four {S : Finset (Fin 41)} {h : Finset (Fin 41) → Bool}
    {suffix : Bool → Finset (Fin 41) → Bool}
    (fit : Fits (fun a b => incident a b = true) neighbors h suffix)
    (increasing : ∀ {A B}, A ⊆ B → h A = true → h B = true)
    (on : h S = true) (independent : ¬ContainsEdge (fun a b => incident a b = true) S) :
    4 ≤ S.card :=
  (show 4 ≤ neighbors.card by decide).trans
    (neighbor_card_le fit symmetric loopless increasing uniqueNeighbor on independent)

theorem move_small_branch {h : Finset (Fin 41) → Bool} {suffix : Bool → Finset (Fin 41) → Bool}
    (fit : Fits (fun a b => incident a b = true) neighbors h suffix)
    (increasing : ∀ {A B}, A ⊆ B → h A = true → h B = true)
    (small : ∀ S, h S = true → ∃ T ⊆ S, h T = true ∧ T.card ≤ 3) :
    ∀ b S, suffix (b || h S) S = (suffix b S || h S) := by
  apply movable_companion fit symmetric loopless increasing uniqueNeighbor
  intro S on
  obtain ⟨T, sub, hit, size⟩ := small S on
  exact ⟨T, sub, hit, size.trans_lt (by decide)⟩

end SoleOrNeighborSupport.ListedPlane
