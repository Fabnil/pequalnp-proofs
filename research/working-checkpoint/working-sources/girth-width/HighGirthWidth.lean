import ExpanderResolutionTripleCover
import GirthLocalCounts

namespace PEqualNP.ResolutionCover.HighGirth

open PEqualNP.ProofComplexity (Clause ClauseSat)
open PEqualNP.Outside.L_meta_61145
open PEqualNP.SparseTriples (Formula)
open PEqualNP.SparseDegree (width count E enum menu fromIndex old_iff)

variable {v m h s : Nat} {len : Fin m → Nat}

noncomputable def coverBoard (hs : 0 < s) (S : Switch h s) (F : Formula v m len) :
    Finset Triple := boardOf (encodeEmb (E := E ∅ F) hs S)

noncomputable def coverDemand (s : Nat) (F : Formula v m len) (p : Fin 3 × Nat) : Prop :=
  IsActive (3*s*count ∅ F) (menu (len := len) (fun _ : Fin v => false)) p.1 p.2

abbrev CoverRow (hs : 0 < s) (S : Switch h s) (F : Formula v m len) :=
  {t // t ∈ coverBoard hs S F}

noncomputable def rowFlags (hs : 0 < s) (S : Switch h s)
    (F : Formula v m len) (positive : ∀ j, 0 < len j)
    (α : Fin v → Bool) (t : CoverRow hs S F) : Bool :=
  decide (t.val ∈ girthLift (E := E ∅ F) hs S (indexSelection F positive α))

private def rowsAt (B : Finset Triple) (p : Fin 3 × Nat) : Finset {t // t ∈ B} :=
  Finset.univ.filter (fun t : {t // t ∈ B} => t.val p.1 = p.2)

private def selectedRows (B : Finset Triple) (flags : {t // t ∈ B} → Bool) : Finset Triple :=
  (Finset.univ.filter (fun t => flags t = true)).image Subtype.val

private theorem selectedRows_sub (B : Finset Triple) (f : {t // t ∈ B} → Bool) :
    selectedRows B f ⊆ B := by
  rintro t ht
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
  exact r.property

private theorem selected_count (B : Finset Triple) (p : Fin 3 × Nat)
    (f : {t // t ∈ B} → Bool) :
    ((rowsAt B p).filter (fun t => f t = true)).card =
      (@Finset.filter Triple (fun t => t p.1 = p.2)
        (fun _ => Classical.propDecidable _) (selectedRows B f)).card := by
  have same :
      (@Finset.filter Triple (fun t => t p.1=p.2) (fun _ => Classical.propDecidable _) (selectedRows B f)) =
        (selectedRows B f).filter (fun t => t p.1=p.2) := by
    ext r
    simp only [Finset.mem_filter]
  rw [same]
  unfold rowsAt selectedRows
  rw [Finset.filter_image, Finset.card_image_of_injective _ Subtype.val_injective]
  simp only [Finset.filter_filter, and_comm]

private theorem flags_lift (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (positive : ∀ j, 0 < len j) (α : Fin v → Bool) :
    selectedRows (coverBoard hs S F) (rowFlags hs S F positive α) =
      girthLift (E := E ∅ F) hs S (indexSelection F positive α) := by
  ext t
  constructor
  · intro hit
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hit
    exact of_decide_eq_true (Finset.mem_filter.mp hr).2
  · intro hit
    let row : CoverRow hs S F := ⟨t, girthLift_subset hs S (indexSelection F positive α) hit⟩
    exact Finset.mem_image.mpr ⟨row,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hit⟩,rfl⟩

private theorem satisfies_guard (F : Formula v m len) {T : Finset (Fin v)} {g : Option (Fin m)}
    (guard : ∀ q, g = some q → T = clauseScope F q) (α : Fin v → Bool)
    (localSat : ∀ C ∈ sourceCNF F, C.image Prod.fst ⊆ T → ClauseSat α C) :
    ∀ q, g = some q → clauseHolds F α q := by
  intro q test
  have scope : (Finset.univ.image (F q)).image Prod.fst ⊆ T := by
    rw [guard q test, Finset.image_image]
    exact Finset.Subset.rfl
  obtain ⟨l, hl, truth⟩ := localSat _ ⟨q,rfl⟩ scope
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
  exact ⟨j,truth⟩

private theorem vertex_local (hs : 0 < s) (S : Switch h s)
    (F : Formula v m len) (positive : ∀ q, 0 < len q)
    (arity : ∀ q, len q ≤ 3) (i : Fin 3) (j : Nat) :
    ∃ T : Finset (Fin v), T.card ≤ 3 ∧ ∀ α : Fin v → Bool,
      (∀ C ∈ sourceCNF F, C.image Prod.fst ⊆ T → ClauseSat α C) →
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ((girthLift (E := E ∅ F) hs S (indexSelection F positive α)).filter
        (fun t => t i=j)).card = if coverDemand s F (i,j) then 1 else 0 := by
  by_cases low : j < width v len
  · let a : Fin (width v len) := ⟨j,low⟩
    obtain ⟨T,g,cap,guard,_,valid⟩ := index_fiber_local F positive arity i a
    refine ⟨T,cap,fun α small => ?_⟩
    refine lift_vertex_exact (E := E ∅ F) hs S (menu (fun _ => false))
      (indexSelection F positive α) i j ?_ ?_
    · intro b label
      have same : b = a := Fin.ext label.symm
      subst b
      exact valid α (satisfies_guard F guard α small)
    · intro r label
      omega
  · by_cases middle : j < width v len + count ∅ F
    · let r : Fin (count ∅ F) := ⟨j-width v len,by omega⟩
      have label : j = width v len + r.val := by dsimp [r]; omega
      obtain ⟨T,g,cap,guard,_,valid⟩ := index_fiber_local F positive arity i (E ∅ F r i)
      refine ⟨T,cap,fun α small => ?_⟩
      refine lift_vertex_exact (E := E ∅ F) hs S (menu (fun _ => false))
        (indexSelection F positive α) i j ?_ ?_
      · intro b hit
        exact (low (hit ▸ b.isLt)).elim
      · intro t hit
        have equal : t = r := Fin.ext (by omega)
        subst t
        rw [valid α (satisfies_guard F guard α small)]
        split <;> omega
    · refine ⟨∅,by simp,fun α _ => ?_⟩
      refine lift_vertex_exact (E := E ∅ F) hs S (menu (fun _ => false))
        (indexSelection F positive α) i j ?_ ?_
      · intro b hit
        exact (low (hit ▸ b.isLt)).elim
      · intro t hit
        have := t.isLt
        omega

private theorem flags_local (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (positive : ∀ q, 0 < len q) (arity : ∀ q, len q ≤ 3) (t : CoverRow hs S F) :
    ∃ T : Finset (Fin v), T.card ≤ 3 ∧ ∀ α β : Fin v → Bool,
      Set.EqOn α β ↑T → rowFlags hs S F positive α t = rowFlags hs S F positive β t := by
  obtain ⟨i,a,belongs⟩ := lift_row_local (E := E ∅ F) hs S t.val t.property
  obtain ⟨T,g,cap,_,agrees,_⟩ := index_fiber_local F positive arity i a
  refine ⟨T,cap,fun α β same => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [rowFlags,decide_eq_true_eq] using belongs _ _ (agrees same)

/-- The large-girth lift has a local substitution on all source assignments. -/
noncomputable def localEncoding (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (positive : ∀ q, 0 < len q) (arity : ∀ q, len q ≤ 3) :
    LocalEncoding (sourceCNF F) (boardCNF (coverBoard hs S F) (coverDemand s F)) 3 3 := by
  classical
  choose support small agrees using flags_local hs S F positive arity
  refine ⟨rowFlags hs S F positive,support,small,?_,?_⟩
  · intro t α β same
    exact agrees t α β same
  · rintro C ⟨⟨i,j⟩,inside⟩
    obtain ⟨T,cap,atVertex⟩ := vertex_local hs S F positive arity i j
    refine ⟨T,cap,fun α localSat => ?_⟩
    have raw := atVertex α localSat
    have countValid := selected_count (coverBoard hs S F) (i,j) (rowFlags hs S F positive α)
    rw [flags_lift] at countValid
    have card :
        ((rowsAt (coverBoard hs S F) (i,j)).filter
          (fun t => rowFlags hs S F positive α t = true)).card =
            if coverDemand s F (i,j) then 1 else 0 := countValid.trans raw
    exact (satisfies_fiber_iff _ _ _).mpr card C inside

theorem cover_satisfiable_source (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (ok : PEqualNP.ProofComplexity.Satisfiable (boardCNF (coverBoard hs S F) (coverDemand s F))) :
    PEqualNP.ProofComplexity.Satisfiable (sourceCNF F) := by
  classical
  obtain ⟨flags,satisfies⟩ := ok
  let B := coverBoard hs S F
  let W := selectedRows B flags
  let x : Menu (width v len) := menu (fun _ => false)
  have valid : BoardValid (3*s*count ∅ F) x W := by
    intro i j
    have countAt := (satisfies_cover_iff flags (rowsAt B) (coverDemand s F)).mp satisfies (i,j)
    rw [selected_count] at countAt
    exact countAt
  let emb := encodeEmb (E := E ∅ F) hs S
  let M := concreteCover (E := E ∅ F) hs S
  obtain ⟨A,eq⟩ := board_preimage (emb := emb) (selectedRows_sub B flags)
  have tagValid : TagValid emb x A :=
    (tagValid_map emb _ A).mp (eq ▸ valid)
  have old := abstract_read_of_valid M hs tagValid
  let R := taggedRead S A
  let W₀ := fromIndex ∅ F R
  have cover : PEqualNP.SparseTriples.Covers (fun _ => false) W₀ :=
    (old_iff ∅ F (fun _ => false) R).mp old
  let Y (i : Fin v) : Bool :=
    decide (PEqualNP.SparseTriples.cycleTrip F (.inl i) true ∈ W₀)
  have solves : PEqualNP.SparseTriples.Solves ∅ F (fun _ => false) Y W₀ := by
    refine ⟨?_,cover,?_⟩
    · intro t hit
      obtain ⟨r,_,rfl⟩ := (PEqualNP.SparseDegree.mem_fromIndex ∅ F).mp hit
      exact (enum ∅ F r).property
    · intro i
      simp [Y]
  exact ⟨Y,(source_satisfies F Y).mpr (PEqualNP.SparseTriples.solves_requires_sat solves).2⟩

theorem coverBoard_card (hs : 0 < s) (S : Switch h s) (F : Formula v m len) :
    (coverBoard hs S F).card = (6*s+1)*count ∅ F :=
  board_card (encodeEmb (E := E ∅ F) hs S)

theorem coverBoard_long (hs : 0 < s) (S : Switch h s) (F : Formula v m len) :
    NoShort h (coverBoard hs S F) :=
  encoded_noShort (E := E ∅ F) hs S

theorem coverBoard_degree (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (i : Fin 3) (j : Nat) : (degreeFiber (coverBoard hs S F) i j).card ≤ 3 := by
  let emb := encodeEmb (E := E ∅ F) hs S
  have equality : degreeFiber (coverBoard hs S F) i j =
      @Finset.filter Triple (fun t => t i=j) (fun _ => Classical.propDecidable _)
        (Finset.univ.map emb) := by
    ext t
    simp only [degreeFiber, coverBoard, boardOf, Finset.mem_filter, emb]
  rw [equality,map_tagCount]
  have bound := abstract_degrees (concreteCover (E := E ∅ F) hs S) hs i j
  exact bound.trans (by split <;> decide)

private theorem rowsAt_card_le (B : Finset Triple) (p : Fin 3 × Nat)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) : (rowsAt B p).card ≤ 3 := by
  have image : (rowsAt B p).image Subtype.val = degreeFiber B p.1 p.2 := by
    ext t
    rw [Finset.mem_image,mem_degreeFiber]
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨r.property,(Finset.mem_filter.mp hr).2⟩
    · rintro ⟨inBoard,onLabel⟩
      exact ⟨⟨t,inBoard⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,onLabel⟩,rfl⟩
  rw [← Finset.card_image_of_injective (rowsAt B p) Subtype.val_injective,image]
  exact degree p.1 p.2

theorem cover_axiom_width (B : Finset Triple) (need : Fin 3 × Nat → Prop)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (C : Clause {t // t ∈ B})
    (ax : C ∈ boardCNF B need) : C.card ≤ 3 := by
  obtain ⟨p,clauses⟩ := ax
  rcases clauses with positive | forbidden | conflict
  · obtain ⟨_,rfl⟩ := positive
    exact Finset.card_image_le.trans (rowsAt_card_le B p degree)
  · obtain ⟨_,t,_,rfl⟩ := forbidden
    simp
  · obtain ⟨t,_,u,_,_,rfl⟩ := conflict
    exact (Finset.card_insert_le _ _).trans (by simp)

end PEqualNP.ResolutionCover.HighGirth
