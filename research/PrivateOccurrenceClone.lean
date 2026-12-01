import OccurrenceEquality

namespace PEqualNP.ResolutionCover.SliceComparator.OccurrenceCnf

open ParityWitnessGraph (CNF Holds)

variable {D W : Type}

abbrev Position (F : CNF (D ⊕ W)) :=
  Σ i : Fin F.length, Fin (F.get i).length

variable (F : CNF (D ⊕ W))

def oldLiteral (p : Position F) : (D ⊕ W) × Bool :=
  (F.get p.1).get p.2

private def row (i : Fin F.length) : List (Position F) :=
  (List.finRange (F.get i).length).map (Sigma.mk i)

def positions : List (Position F) := (List.finRange F.length).flatMap (row F)

@[simp] theorem mem_positions (p : Position F) : p ∈ positions F := by
  rcases p with ⟨i,j⟩
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr
    ⟨j, List.mem_finRange j, rfl⟩⟩

theorem positions_nodup : (positions F).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => (List.nodup_finRange _).map (fun a b h => heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2), ?_⟩
  refine (List.nodup_finRange F.length).imp fun {i j} differ => ?_
  intro p pi pj
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp pi
  obtain ⟨b, _, h⟩ := List.mem_map.mp pj
  exact differ (congrArg Sigma.fst h).symm

abbrev NewPort := D ⊕ (W ⊕ Position F)

def fresh (p : Position F) : NewPort F :=
  match (oldLiteral F p).1 with
  | .inl d => .inl d
  | .inr _ => .inr (.inr p)

private def newLiteral (p : Position F) : NewPort F × Bool :=
  (fresh F p, (oldLiteral F p).2)

def core : CNF (NewPort F) :=
  (List.finRange F.length).map fun i => (row F i).map (newLiteral F)

private theorem flatten_core : (core F).flatten = (positions F).map (newLiteral F) := by
  simp only [core, positions, List.flatten_eq_flatMap, List.flatMap_map, List.map_flatMap,
    id_eq]

private theorem rebuild {A : Type} (l : List A) : (List.finRange l.length).map l.get = l := by
  rw [← List.ofFn_eq_map, List.ofFn_get]

private theorem flatten_old : (positions F).map (oldLiteral F) = F.flatten := by
  simp only [positions, List.map_flatMap, row, List.map_map, Function.comp_def]
  have each (i : Fin F.length) :
      (List.finRange (F.get i).length).map (fun j => oldLiteral F (Sigma.mk i j)) = F.get i :=
    rebuild (F.get i)
  simp only [each]
  rw [show (List.finRange F.length).flatMap F.get = ((List.finRange F.length).map F.get).flatten
    by simp only [List.flatten_eq_flatMap, List.flatMap_map, id_eq]]
  rw [rebuild]

private theorem holds_core_iff (x : NewPort F → Bool) :
    Holds x (core F) ↔ ∀ i : Fin F.length, ∃ j : Fin (F.get i).length,
      x (fresh F ⟨i,j⟩) = (oldLiteral F ⟨i,j⟩).2 := by
  constructor
  · intro valid i
    obtain ⟨l, hit, yes⟩ := valid _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨j, yes⟩
  · intro check C hC
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
    obtain ⟨j, yes⟩ := check i
    exact ⟨newLiteral F ⟨i,j⟩, List.mem_map.mpr
      ⟨⟨i,j⟩, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, rfl⟩, yes⟩

variable [DecidableEq W]

def owner : NewPort F → Option W
  | .inl _ => none
  | .inr (.inl j) => some j
  | .inr (.inr p) => Sum.elim (fun _ => none) some (oldLiteral F p).1

def copies (w : W) : List (NewPort F) :=
  ((positions F).filter fun p => decide (owner F (.inr (.inr p)) = some w)).map
    (fun p => Sum.inr (Sum.inr p))

@[simp] theorem mem_copies (p : Position F) (w : W) :
    (Sum.inr (Sum.inr p) : NewPort F) ∈ copies F w ↔ (oldLiteral F p).1 = Sum.inr w := by
  cases eq : (oldLiteral F p).1 <;> simp [copies, owner, eq]

private theorem cycles_nodup (w : W) :
    ((Sum.inr (Sum.inl w) : NewPort F) :: copies F w).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp [copies], ?_⟩
  exact ((positions_nodup F).filter _).map (fun a b h => Sum.inr.inj (Sum.inr.inj h))

private theorem owner_of_cycle_member (w : W) {p : NewPort F}
    (inside : p ∈ Sum.inr (Sum.inl w) :: copies F w) : owner F p = some w := by
  rcases List.mem_cons.mp inside with rfl | later
  · rfl
  · obtain ⟨q, hq,rfl⟩ := List.mem_map.mp later
    exact of_decide_eq_true (List.mem_filter.mp hq).2

variable [Fintype W]

noncomputable def loops : CNF (NewPort F) :=
  (Finset.univ : Finset W).toList.flatMap (fun w => equalityCycle (.inr (.inl w)) (copies F w))

noncomputable def clone : CNF (NewPort F) := core F ++ loops F

theorem projected_clone (x : D → Bool) :
    (∃ y : W ⊕ Position F → Bool, Holds (Sum.elim x y) (clone F)) ↔
      ∃ y : W → Bool, Holds (Sum.elim x y) F := by
  constructor
  · rintro ⟨y, valid⟩
    let v := Sum.elim x y
    obtain ⟨base, glue⟩ := (holds_append v _ _).mp valid
    have reads (p : Position F) :
        v (fresh F p) = Sum.elim x (fun w => y (.inl w)) (oldLiteral F p).1 := by
      cases eq : (oldLiteral F p).1 with
      | inl d => simp [fresh,eq,v]
      | inr w =>
        have thisLoop := (holds_flatMap v _ _).mp glue w (by simp)
        have equal := (holds_equalityCycle_iff v _ _).mp thisLoop _
          ((mem_copies F p w).mpr eq)
        simpa [fresh,eq,v] using equal
    refine ⟨fun w => y (.inl w), ?_⟩
    intro C hC
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hC
    obtain ⟨j, correct⟩ := (holds_core_iff F v).mp base i
    exact ⟨(F.get i).get j, List.get_mem _ _, (reads ⟨i,j⟩).symm.trans correct⟩
  · rintro ⟨y, valid⟩
    let f := Sum.elim x y
    let v : NewPort F → Bool := Sum.elim x (Sum.elim y (fun p => f (oldLiteral F p).1))
    have reads (p : Position F) : v (fresh F p) = f (oldLiteral F p).1 := by
      cases eq : (oldLiteral F p).1 <;> simp [fresh,eq,v,f]
    refine ⟨Sum.elim y (fun p => f (oldLiteral F p).1), (holds_append v _ _).mpr ⟨?_,?_⟩⟩
    · apply (holds_core_iff F v).mpr
      intro i
      obtain ⟨l, hl, good⟩ := valid _ (List.get_mem F i)
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hl
      exact ⟨j, (reads ⟨i,j⟩).trans good⟩
    · apply (holds_flatMap v _ _).mpr
      intro w _
      apply (holds_equalityCycle_iff v _ _).mpr
      intro p h
      obtain ⟨q, _,rfl⟩ := List.mem_map.mp h
      have orig := (mem_copies F q w).mp h
      simp [v, f, orig]

theorem clause_width_clone {k : ℕ} (bound : ∀ C ∈ F, C.length ≤ k) :
    ∀ C ∈ clone F, C.length ≤ max k 2 := by
  intro C present
  rcases List.mem_append.mp present with left | right
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp left
    exact (by simpa [row] using bound (F.get i) (List.get_mem F i) :
      ((row F i).map (newLiteral F)).length ≤ k).trans (le_max_left _ _)
  · obtain ⟨w, _, member⟩ := List.mem_flatMap.mp right
    rw [equalityCycle_width _ _ _ member]
    exact le_max_right _ _

variable [DecidableEq D]

private theorem loop_count (v : NewPort F) :
    uses (loops F) v ≤ if (owner F v).isSome then 2 else 0 := by
  let L := (Finset.univ : Finset W).toList
  let p (w : W) : Bool := decide (owner F v = some w)
  let block (w : W) := equalityCycle (.inr (.inl w)) (copies F w)
  have each (w) : uses (block w) v ≤ 2 * (if p w then 1 else 0) := by
    have le := uses_equalityCycle_le _ _ (cycles_nodup F w) v
    by_cases h : v ∈ Sum.inr (Sum.inl w) :: copies F w
    · simpa [p, h, owner_of_cycle_member F w h] using le
    · exact (by simpa [h] using le : uses (block w) v ≤ 0).trans (Nat.zero_le _)
  have count (l : List W) : uses (l.flatMap block) v ≤ 2 * l.countP p := by
    induction l with
    | nil => simp [uses]
    | cons w t ih =>
      rw [List.flatMap_cons, uses_append, List.countP_cons]
      have this := each w
      by_cases h : p w <;> simp only [h, ↓reduceIte] at * <;> omega
  change uses (L.flatMap block) v ≤ _
  apply (count L).trans
  cases eq : owner F v with
  | none => simp [p, eq]
  | some w =>
    have noDup : L.Nodup := Finset.nodup_toList _
    have counted : L.count w = 1 := List.count_eq_one_of_mem noDup (by simp [L])
    have pointwise : L.countP p = L.count w := by
      rw [List.count_eq_countP]
      apply List.countP_congr
      intro j _
      simp only [p,eq,Option.some.injEq,decide_eq_true_eq,beq_iff_eq]
      exact eq_comm
    simp [pointwise,counted]

theorem uses_clone_visible (d : D) : uses (clone F) (.inl d) = uses F (.inl d) := by
  have zero : uses (loops F) (.inl d) = 0 := Nat.eq_zero_of_le_zero (loop_count F (.inl d))
  rw [clone, uses_append, zero, Nat.add_zero]
  unfold uses
  rw [flatten_core, ← flatten_old F]
  simp only [List.countP_map]
  apply List.countP_congr
  intro p _
  cases eq : (oldLiteral F p).1 <;> simp [newLiteral,fresh,eq]

omit [Fintype W] in
private theorem core_count_private (w : W ⊕ Position F) : uses (core F) (.inr w) ≤ 1 := by
  rw [uses, flatten_core, List.countP_map]
  cases w with
  | inl k =>
    have none : ∀ p : Position F, (newLiteral F p).1 ≠ (Sum.inr (.inl k)) := by
      intro p
      cases eq : (oldLiteral F p).1 <;> simp [newLiteral,fresh,eq]
    have zero : (positions F).countP
        ((fun l => decide (l.1 = Sum.inr (Sum.inl k))) ∘ newLiteral F) = 0 :=
      List.countP_eq_zero.mpr (fun p _ => by simpa using none p)
    rw [zero]
    decide
  | inr q =>
    have count : (positions F).count q = 1 :=
      List.count_eq_one_of_mem (positions_nodup F) (mem_positions F q)
    rw [← count, List.count_eq_countP]
    apply List.countP_mono_left
    intro p _ equal
    have fixed := of_decide_eq_true equal
    cases eq : (oldLiteral F p).1 <;> simp_all [newLiteral, fresh]

theorem uses_clone_private (w : W ⊕ Position F) : uses (clone F) (.inr w) ≤ 3 := by
  rw [clone, uses_append]
  have cap := core_count_private F w
  have glue := loop_count F (.inr w)
  split at glue <;> omega

end PEqualNP.ResolutionCover.SliceComparator.OccurrenceCnf
