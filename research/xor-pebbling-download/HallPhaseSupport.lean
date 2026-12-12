import Mathlib
import PEqualNP.Defs.ProofComplexity

namespace HallPhaseSupport

open PEqualNP.ProofComplexity

private noncomputable def neighbors {I J : Type} [Fintype J]
    (edge : I → J → Prop) (S : Finset I) : Finset J :=
  @Finset.filter J (fun j => ∃ i ∈ S, edge i j) (Classical.decPred _) Finset.univ

private theorem mem_neighbors {I J : Type} [Fintype J]
    (edge : I → J → Prop) (S : Finset I) (j : J) :
    j ∈ neighbors edge S ↔ ∃ i ∈ S, edge i j := by
  classical
  simp [neighbors]

private theorem hall_iff {I J : Type} [Fintype J] (edge : I → J → Prop) :
    (∀ S : Finset I, S.card ≤ (neighbors edge S).card) ↔
      ∃ f : I → J, Function.Injective f ∧ ∀ i, edge i (f i) := by
  classical
  have eq (S : Finset I) : neighbors edge S =
      Finset.univ.filter (fun j => ∃ i ∈ S, edge i j) := by
    ext j
    simp [mem_neighbors]
  simp_rw [eq]
  exact Fintype.all_card_le_filter_rel_iff_exists_injective edge

/-- A minimal Hall deficiency has a reverse matching missing any one protected vertex. -/
private theorem repair_matching {I J : Type} [Fintype I] [Fintype J]
    (edge : I → J → Prop) (protect : I → Prop)
    (unique : ∀ i k, protect i → protect k → i = k)
    (noMatching : ¬ ∃ f : I → J, Function.Injective f ∧ ∀ i, edge i (f i)) :
    ∃ S : Finset I, S.Nonempty ∧
      ∃ g : {j // j ∈ neighbors edge S} → I,
        Function.Injective g ∧
          ∀ j, g j ∈ S ∧ ¬ protect (g j) ∧ edge (g j) j := by
  classical
  have hdef : ∃ S : Finset I, (neighbors edge S).card < S.card := by
    by_contra h
    push Not at h
    exact noMatching ((hall_iff edge).1 h)
  let bad : Set (Finset I) := {S | (neighbors edge S).card < S.card}
  obtain ⟨S, hS, minimal⟩ := Set.exists_min_image bad Finset.card
    (Set.toFinite bad) hdef
  change (neighbors edge S).card < S.card at hS
  have hNon : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨z, hzS, hz⟩ : ∃ z ∈ S, ∀ i ∈ S, protect i → i = z := by
    by_cases hp : ∃ i ∈ S, protect i
    · obtain ⟨i, hi, hpi⟩ := hp
      exact ⟨i, hi, fun k _ hpk => unique k i hpk hpi⟩
    · obtain ⟨i, hi⟩ := hNon
      exact ⟨i, hi, fun k hk hpk => (hp ⟨k, hk, hpk⟩).elim⟩
  let T := S.erase z
  have hT : T.card < S.card := Finset.card_erase_lt_of_mem hzS
  let rel : {i // i ∈ T} → J → Prop := fun i j => edge i j
  have hall : ∀ W : Finset {i // i ∈ T}, W.card ≤ (neighbors rel W).card := by
    intro W
    let W' := W.image Subtype.val
    have wCard : W'.card = W.card := Finset.card_image_of_injective W Subtype.val_injective
    have wSub : W' ⊆ T := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
      exact j.property
    have wLt : W'.card < S.card := lt_of_le_of_lt (Finset.card_le_card wSub) hT
    have wGood : W'.card ≤ (neighbors edge W').card := by
      by_contra n
      have := minimal W' (Nat.lt_of_not_ge n)
      omega
    have wNeighbors : neighbors rel W = neighbors edge W' := by
      ext j
      simp only [mem_neighbors, W', Finset.mem_image, rel]
      constructor
      · rintro ⟨i, hi, hij⟩
        exact ⟨i, ⟨i, hi, rfl⟩, hij⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, hij⟩
        exact ⟨i, hi, hij⟩
    rwa [wNeighbors, ← wCard]
  obtain ⟨f, hf, hEdge⟩ := (hall_iff rel).1 hall
  let forward : {i // i ∈ T} → {j // j ∈ neighbors edge S} := fun i =>
    ⟨f i, (mem_neighbors edge S (f i)).2
      ⟨i, Finset.mem_of_mem_erase i.property, hEdge i⟩⟩
  have hInj : Function.Injective forward := fun _ _ eq => hf (congrArg Subtype.val eq)
  have hCard : Fintype.card {i // i ∈ T} = Fintype.card {j // j ∈ neighbors edge S} := by
    have lb := Fintype.card_le_of_injective forward hInj
    simp only [Fintype.card_coe, T, Finset.card_erase_of_mem hzS] at lb ⊢
    omega
  have surj := ((Fintype.bijective_iff_injective_and_card forward).2 ⟨hInj, hCard⟩).2
  let back := Function.surjInv surj
  have hBack : Function.RightInverse back forward := Function.rightInverse_surjInv surj
  refine ⟨S, hNon, fun j => (back j).val, Subtype.val_injective.comp hBack.injective, ?_⟩
  intro j
  have hmem := (back j).property
  have hin := Finset.mem_of_mem_erase hmem
  refine ⟨hin, fun hp => (Finset.ne_of_mem_erase hmem) (hz _ hin hp), ?_⟩
  have eq : f (back j) = j.val := congrArg Subtype.val (hBack j)
  simpa [rel, eq] using hEdge (back j)

/-- Variables of the parity blocks, followed by unpaired raw variables. -/
abbrev Var (I U : Type) := (I × Bool) ⊕ U

def phase {I U : Type} (a : Var I U → Bool) (i : I) : Bool :=
  a (.inl (i, false)) ^^ a (.inl (i, true))

def touches {I U : Type} (C : Clause (Var I U)) (i : I) : Prop :=
  ∃ b s, (Sum.inl (i, b), s) ∈ C

def block {I U : Type} : Var I U → Option I
  | .inl (i, _) => some i
  | .inr _ => none

private def coordinate {I U : Type} : Var I U → Bool
  | .inl (_, b) => b
  | .inr _ => false

def admits {I U J : Type} (F : J → Clause (Var I U)) (D : Set J) (q : Var I U)
    (p : I → Bool) (v : Bool) : Prop :=
  ∃ a : Var I U → Bool, (∀ j ∈ D, ClauseSat a (F j)) ∧ phase a = p ∧ a q = v

/-- Some subconfiguration has a different feasible value set after changing just this phase. -/
def essential {I U J : Type} (F : J → Clause (Var I U)) (q : Var I U) (i : I) : Prop :=
  ∃ (D : Set J) (p p' : I → Bool) (v : Bool),
    (∀ k ≠ i, p k = p' k) ∧ admits F D q p v ∧ ¬ admits F D q p' v

private def writePair (p pos value b : Bool) : Bool :=
  if b = pos then value else value ^^ p

private theorem writePair_at (p pos value : Bool) : writePair p pos value pos = value := by
  simp [writePair]

private theorem writePair_phase (p pos value : Bool) :
    (writePair p pos value false ^^ writePair p pos value true) = p := by
  cases p <;> cases pos <;> cases value <;> decide

private theorem repair_fiber {I U J : Type} (F : J → Clause (Var I U))
    (D : Set J) (q : Var I U) (B : Set I)
    (g : {j // ∃ i ∈ B, touches (F j) i} → I)
    (inj : Function.Injective g)
    (route : ∀ j, g j ∈ B ∧ block q ≠ some (g j) ∧ touches (F j) (g j))
    {p p' : I → Bool} (outside : ∀ i ∉ B, p i = p' i)
    {v : Bool} (a : Var I U → Bool)
    (sat : ∀ j ∈ D, (¬ ∃ i ∈ B, touches (F j) i) → ClauseSat a (F j))
    (oldPhase : phase a = p) (oldValue : a q = v) : admits F D q p' v := by
  classical
  let Neighbor := {j // ∃ i ∈ B, touches (F j) i}
  let pos (j : Neighbor) := Classical.choose (route j).2.2
  let sign (j : Neighbor) := Classical.choose (Classical.choose_spec (route j).2.2)
  have literal (j : Neighbor) : (Sum.inl (g j, pos j), sign j) ∈ F j :=
    Classical.choose_spec (Classical.choose_spec (route j).2.2)
  let used (i : I) := ∃ j : Neighbor, g j = i
  let chooseRoute (i : I) (h : used i) : Neighbor := Classical.choose h
  let assign : Var I U → Bool := fun x =>
    match x with
    | .inr w => a (.inr w)
    | .inl (i, b) =>
        if h : used i then
          writePair (p' i) (pos (chooseRoute i h)) (sign (chooseRoute i h)) b
        else if i ∈ B then
          writePair (p' i) (coordinate q) (a (.inl (i, coordinate q))) b
        else a (.inl (i, b))
  have routeLit (j : Neighbor) : assign (.inl (g j, pos j)) = sign j := by
    have h : used (g j) := ⟨j, rfl⟩
    have same : chooseRoute (g j) h = j := inj (Classical.choose_spec h)
    simp [assign, dite_eq_left h, same, writePair_at]
  refine ⟨assign, ?_, funext ?_, ?_⟩
  · intro j hj
    by_cases h : ∃ i ∈ B, touches (F j) i
    · exact ⟨_, literal ⟨j, h⟩, routeLit ⟨j, h⟩⟩
    · obtain ⟨⟨x, s⟩, mem, hSat⟩ := sat j hj h
      refine ⟨(x, s), mem, ?_⟩
      cases x with
      | inr w => exact hSat
      | inl pair =>
        obtain ⟨i, b⟩ := pair
        have hi : i ∉ B := fun hB => h ⟨i, hB, b, s, mem⟩
        have hu : ¬ used i := by
          rintro ⟨k, rfl⟩
          exact hi (route k).1
        simpa [assign, hu, hi] using hSat
  · intro i
    by_cases hu : used i
    · simp [phase, assign, dite_eq_left hu, writePair_phase]
    · by_cases hi : i ∈ B
      · simp [phase, assign, hu, hi, writePair_phase]
      · simpa [phase, assign, hu, hi] using
          (congrFun oldPhase i).trans (outside i hi)
  · have heq : assign q = a q := by
      cases q with
      | inr w => rfl
      | inl pair =>
        obtain ⟨i, b⟩ := pair
        have hu : ¬ used i := by
          rintro ⟨j, hj⟩
          exact (route j).2.1 (by simp [block, hj])
        by_cases hi : i ∈ B <;> simp [assign, hu, hi, coordinate, writePair_at]
    exact heq.trans oldValue

/-- Across all subconfigurations, essential phases of a protected-bit fiber
    have distinct incident clause representatives. -/
theorem essential_matching {I U J : Type} [Fintype I] [Fintype J]
    (F : J → Clause (Var I U)) (q : Var I U) :
    ∃ g : {i // essential F q i} ↪ J, ∀ i, touches (F (g i)) i := by
  classical
  let E := {i // essential F q i}
  let edge : E → J → Prop := fun i j => touches (F j) i
  by_contra h
  have noMatch : ¬ ∃ f : E → J, Function.Injective f ∧ ∀ i, edge i (f i) := by
    rintro ⟨f, hInj, hf⟩
    exact h ⟨⟨f, hInj⟩, hf⟩
  let protect : E → Prop := fun i => block q = some i.val
  have unique : ∀ i k : E, protect i → protect k → i = k := by
    intro i k hi hk
    exact Subtype.val_injective (Option.some.inj (hi.symm.trans hk))
  obtain ⟨S, ne, g, gInj, hRoute⟩ := repair_matching edge protect unique noMatch
  let B : Set I := {i | ∃ k ∈ S, (k : E).val = i}
  let Neighbor := {j // ∃ i ∈ B, touches (F j) i}
  let lift (j : Neighbor) : {j // j ∈ neighbors edge S} :=
    ⟨j.val, (mem_neighbors edge S j).2 (by
      obtain ⟨_, ⟨i, hi, rfl⟩, hit⟩ := j.property
      exact ⟨i, hi, hit⟩)⟩
  have lInj : Function.Injective lift := fun _ _ eq => Subtype.val_injective
    (congrArg (fun j : {j // j ∈ neighbors edge S} => j.val) eq)
  let matchClause (j : Neighbor) : I := (g (lift j)).val
  have mInj : Function.Injective matchClause := Subtype.val_injective.comp (gInj.comp lInj)
  have mRoute (j : Neighbor) : matchClause j ∈ B ∧
      block q ≠ some (matchClause j) ∧ touches (F j) (matchClause j) := by
    have hg := hRoute (lift j)
    exact ⟨⟨_, hg.1, rfl⟩, hg.2.1, hg.2.2⟩
  obtain ⟨i, hi⟩ := ne
  obtain ⟨D, p, p', v, differs, ⟨a, sat, hPhase, value⟩, noNew⟩ := i.property
  have ho : ∀ k ∉ B, p k = p' k := fun k hk =>
    differs k (fun eq => hk ⟨i, hi, eq.symm⟩)
  exact noNew (repair_fiber F D q B matchClause mInj mRoute ho
    a (fun j hj _ => sat j hj) hPhase value)

theorem essential_card_le {I U J : Type} [Fintype I] [Fintype J]
    (F : J → Clause (Var I U)) (q : Var I U) [Fintype {i // essential F q i}] :
    Fintype.card {i // essential F q i} ≤ Fintype.card J := by
  obtain ⟨g, _⟩ := essential_matching F q
  exact Fintype.card_le_of_injective g g.injective

/-- A nonempty support for an unpaired output leaves at least one clause
    outside the matching. An unused unpaired variable gives ordinary phase projection. -/
theorem unpaired_essential_card_lt {I U J : Type} [Fintype I] [Fintype J]
    (F : J → Clause (Var I U)) (u : U)
    [Fintype {i // essential F (.inr u) i}]
    (hne : Nonempty {i // essential F (.inr u) i}) :
    Fintype.card {i // essential F (.inr u) i} < Fintype.card J := by
  classical
  let E := {i // essential F (.inr u) i}
  obtain ⟨f, incident⟩ := essential_matching F (.inr u)
  by_contra noLt
  have eq : Fintype.card E = Fintype.card J := le_antisymm
    (Fintype.card_le_of_injective f f.injective) (Nat.le_of_not_gt noLt)
  have onto := ((Fintype.bijective_iff_injective_and_card (f : E → J)).2
    ⟨f.injective, eq⟩).2
  let back := Function.surjInv onto
  have inv : Function.RightInverse back (f : E → J) := Function.rightInverse_surjInv onto
  have hit (j : J) : ∃ i ∈ (Set.univ : Set I), touches (F j) i :=
    ⟨(back j).val, Set.mem_univ _, by simpa only [inv j] using incident (back j)⟩
  let repair (j : {j // ∃ i ∈ (Set.univ : Set I), touches (F j) i}) := (back j.val).val
  have injective : Function.Injective repair :=
    Subtype.val_injective.comp (inv.injective.comp Subtype.val_injective)
  obtain ⟨i⟩ := hne
  obtain ⟨D, _, p', v, _, _, bad⟩ := i.property
  apply bad
  apply repair_fiber F D (.inr u) Set.univ repair injective
    (fun j => ⟨Set.mem_univ _, by simp [block],
      by simpa only [inv j.val] using incident (back j.val)⟩)
    (fun k hk => (hk (Set.mem_univ k)).elim) (fun _ => v)
    (fun j _ hj => (hj (hit j)).elim) rfl rfl

#print axioms HallPhaseSupport.essential_matching
#print axioms HallPhaseSupport.unpaired_essential_card_lt

end HallPhaseSupport
