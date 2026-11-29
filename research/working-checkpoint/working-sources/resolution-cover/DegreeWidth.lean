import DegreeLocal
import GridSource
import IndexLocal
import MatchingCnf

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity (Clause ClauseSat IsRefutation)
open PEqualNP.Search.Helpers (DuplicatorStrategy)
open PEqualNP.SparseTriples (Formula Board slots occurrences)
open PEqualNP.SparseDegree (width count E enum menu fromIndex old_iff)
open PEqualNP.Outside.L_meta_61142_aux

variable {v m : Nat} {len : Fin m → Nat}

def sourceCNF (F : Formula v m len) : Set (Clause (Fin v)) :=
  Set.range (fun h => Finset.univ.image (F h))

theorem source_satisfies (F : Formula v m len) (α : Fin v → Bool) :
    PEqualNP.ProofComplexity.Satisfies α (sourceCNF F) ↔ ∀ h, clauseHolds F α h := by
  constructor
  · intro ok h
    obtain ⟨l, inClause, value⟩ := ok _ ⟨h, rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp inClause
    exact ⟨j, value⟩
  · rintro ok _ ⟨h, rfl⟩
    obtain ⟨j, value⟩ := ok h
    exact ⟨F h j, Finset.mem_image_of_mem _ (Finset.mem_univ j), value⟩

private theorem guard_holds (F : Formula v m len) {S : Finset (Fin v)} {g : Option (Fin m)}
    (scope : ∀ h, g = some h → S = clauseScope F h) (α : Fin v → Bool)
    (localSat : ∀ C ∈ sourceCNF F, C.image Prod.fst ⊆ S → ClauseSat α C) :
    ∀ h, g = some h → clauseHolds F α h := by
  intro h guards
  have inside : (Finset.univ.image (F h)).image Prod.fst ⊆ S := by
    rw [scope h guards, Finset.image_image]
    exact Finset.Subset.rfl
  obtain ⟨l, hl, value⟩ := localSat _ ⟨h, rfl⟩ inside
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
  exact ⟨j, value⟩

noncomputable def degreeBoard (F : Formula v m len) : Finset (Fin 3 → Nat) :=
  BF (width v len) (count ∅ F) (E ∅ F)

abbrev BoardRow (F : Formula v m len) := {t // t ∈ degreeBoard F}

noncomputable def liftedFiber (F : Formula v m len) (p : Fin 3 × Nat) : Finset (BoardRow F) :=
  Finset.univ.filter (fun t : BoardRow F => t.val p.1 = p.2)

noncomputable def liftedDemand (F : Formula v m len) (p : Fin 3 × Nat) : Prop :=
  activeF (width v len) (count ∅ F) (menu (fun _ => false)) p.1 p.2

noncomputable def degreeCNF (F : Formula v m len) : Set (Clause (BoardRow F)) :=
  coverCNF (liftedFiber F) (liftedDemand F)

noncomputable def degreeFlags (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (t : BoardRow F) : Bool :=
  decide (t.val ∈ liftF (width v len) (count ∅ F) (E ∅ F) (indexSelection F positive Y))

private noncomputable def rowsFor (F : Formula v m len) (f : BoardRow F → Bool) :
    Finset (Fin 3 → Nat) :=
  (Finset.univ.filter (fun t : BoardRow F => f t = true)).image Subtype.val

private theorem rowsFor_subset (F : Formula v m len) (f : BoardRow F → Bool) :
    rowsFor F f ⊆ degreeBoard F := by
  rintro t ht
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
  exact r.property

private theorem flag_count (F : Formula v m len) (p : Fin 3 × Nat) (f : BoardRow F → Bool) :
    ((liftedFiber F p).filter (fun t => f t = true)).card =
      (degreeFiber (rowsFor F f) p.1 p.2).card := by
  unfold degreeFiber rowsFor liftedFiber
  rw [Finset.filter_image, Finset.card_image_of_injective _ Subtype.val_injective]
  simp only [Finset.filter_filter, and_comm]

private theorem rows_degreeFlags (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) :
    rowsFor F (degreeFlags F positive Y) =
      liftF (width v len) (count ∅ F) (E ∅ F) (indexSelection F positive Y) := by
  ext t
  constructor
  · intro ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    exact of_decide_eq_true (Finset.mem_filter.mp hr).2
  · intro ht
    have inBoard := (lift_subset_and_ext (width v len) (count ∅ F) (E ∅ F)
      (indexSelection F positive Y)).1 ht
    exact Finset.mem_image.mpr ⟨⟨t, inBoard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ht⟩, rfl⟩

private theorem flags_local (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (size : ∀ h, len h ≤ 3) (t : BoardRow F) :
    ∃ S : Finset (Fin v), S.card ≤ 3 ∧ ∀ α β : Fin v → Bool,
      Set.EqOn α β ↑S → degreeFlags F positive α t = degreeFlags F positive β t := by
  have hit : t.val ∈ degreeFiber (degreeBoard F) 0 (t.val 0) :=
    mem_degreeFiber.mpr ⟨t.property, rfl⟩
  rcases degree_fiber_support (E ∅ F) 0 (t.val 0) with empty | ⟨i,a,scope⟩
  · change t.val ∈ degreeFiber (BF (width v len) (count ∅ F) (E ∅ F)) 0 (t.val 0) at hit
    rw [empty] at hit
    exact (Finset.notMem_empty _ hit).elim
  · obtain ⟨S,g,cap,guard,agrees,valid⟩ := index_fiber_local F positive size i a
    refine ⟨S,cap,fun α β eq => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [degreeFlags, decide_eq_true_eq]
    exact scope t.val hit _ _ (agrees eq)

private theorem fiber_local (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (size : ∀ h, len h ≤ 3) (i : Fin 3) (j : Nat) :
    ∃ S : Finset (Fin v), S.card ≤ 3 ∧ ∀ α : Fin v → Bool,
      (∀ C ∈ sourceCNF F, C.image Prod.fst ⊆ S → ClauseSat α C) →
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      (degreeFiber (liftF (width v len) (count ∅ F) (E ∅ F) (indexSelection F positive α))
        i j).card = if liftedDemand F (i,j) then 1 else 0 := by
  classical
  by_cases low : j < width v len
  · let a : Fin (width v len) := ⟨j,low⟩
    obtain ⟨S,g,cap,guard,agrees,valid⟩ := index_fiber_local F positive size i a
    refine ⟨S,cap,fun α small => ?_⟩
    apply degree_vertex_exact_of_local
    · intro b label
      have same : b = a := Fin.ext label.symm
      subst b
      exact valid α (guard_holds F guard α small)
    · intro r label
      omega
  · by_cases mid : j < width v len + count ∅ F
    · let r : Fin (count ∅ F) := ⟨j-width v len,by omega⟩
      have label : j = width v len + r.val := by dsimp [r]; omega
      obtain ⟨S,g,cap,guard,agrees,valid⟩ := index_fiber_local F positive size i (E ∅ F r i)
      refine ⟨S,cap,fun α small => ?_⟩
      apply degree_vertex_exact_of_local
      · intro b eq
        exact (low (eq ▸ b.isLt)).elim
      · intro t eq
        have e : t = r := Fin.ext (by omega)
        subst t
        rw [valid α (guard_holds F guard α small)]
        split <;> omega
    · refine ⟨∅,by simp,fun α _ => ?_⟩
      apply degree_vertex_exact_of_local
      · intro a eq
        exact (low (eq ▸ a.isLt)).elim
      · intro r eq
        have := r.isLt
        omega

/-- The degree-three board gives a local Boolean substitution on every source assignment. -/
noncomputable def degreeEncoding (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (size : ∀ h, len h ≤ 3) : LocalEncoding (sourceCNF F) (degreeCNF F) 3 3 := by
  classical
  choose supports bounded agrees using flags_local F positive size
  refine ⟨degreeFlags F positive,supports,bounded,?_,?_⟩
  · intro t α β agree
    exact agrees t α β agree
  · rintro C ⟨⟨i,j⟩,inFiber⟩
    obtain ⟨S,cap,exactAt⟩ := fiber_local F positive size i j
    refine ⟨S,cap,fun α localSat => ?_⟩
    have cardinal :
        ((liftedFiber F (i,j)).filter (fun t => degreeFlags F positive α t = true)).card =
        if liftedDemand F (i,j) then 1 else 0 := by
      rw [flag_count, rows_degreeFlags]
      exact exactAt α localSat
    exact (satisfies_fiber_iff _ _ _).mpr cardinal C inFiber

theorem degree_satisfiable_source (F : Formula v m len)
    (ok : PEqualNP.ProofComplexity.Satisfiable (degreeCNF F)) :
    PEqualNP.ProofComplexity.Satisfiable (sourceCNF F) := by
  classical
  obtain ⟨flags,holds⟩ := ok
  have valid : exactOnF (width v len) (count ∅ F) (menu (fun _ => false)) (rowsFor F flags) := by
    intro i j
    have known := (satisfies_cover_iff flags (liftedFiber F) (liftedDemand F)).mp holds (i,j)
    rw [flag_count] at known
    exact known
  obtain ⟨S,⟨old,_⟩,_⟩ := exactOn_exists_unique
    (width v len) (count ∅ F) (E ∅ F) _ _ (rowsFor_subset F flags) valid
  let W := fromIndex ∅ F S
  have cover : PEqualNP.SparseTriples.Covers (fun _ => false) W :=
    (old_iff ∅ F (fun _ => false) S).mp old
  let Y (i : Fin v) : Bool := decide (PEqualNP.SparseTriples.cycleTrip F (.inl i) true ∈ W)
  have solves : PEqualNP.SparseTriples.Solves ∅ F (fun _ => false) Y W := by
    refine ⟨?_,cover,?_⟩
    · intro t ht
      obtain ⟨r,_,rfl⟩ := (PEqualNP.SparseDegree.mem_fromIndex ∅ F).mp ht
      exact (enum ∅ F r).property
    · intro i
      simp [Y]
  exact ⟨Y,(source_satisfies F Y).mpr (PEqualNP.SparseTriples.solves_requires_sat solves).2⟩

private theorem source_grid_eq (K : Nat) :
    sourceCNF (GridSource.formula K) = (↑(GridSource.clauses K) : Set _) := by
  ext C
  change (∃ h, Finset.univ.image (GridSource.formula K h) = C) ↔ C ∈ GridSource.clauses K
  constructor
  · rintro ⟨h,rfl⟩
    have eq := ClauseIndex.row_eq_image (GridSource.clauses K) h
    change ClauseIndex.row (GridSource.clauses K) h = Finset.univ.image (GridSource.formula K h) at eq
    rw [← eq]
    exact ClauseIndex.row_mem (GridSource.clauses K) h
  · intro known
    obtain ⟨h,eh⟩ := (ClauseIndex.mem_family_iff _ _).mp known
    exact ⟨h,(ClauseIndex.row_eq_image (GridSource.clauses K) h).symm.trans eh⟩

/-- The Tseitin family yields degree-three exact-cover boards requiring width greater than k. -/
theorem grid_3matching_width (k : Nat) :
    let F := GridSource.formula (3*k+5)
    (degreeBoard F).card ≤ 2142 * (9*k+20)^2 ∧
    (∀ i j, (degreeFiber (degreeBoard F) i j).card ≤ 3) ∧
    ¬ PEqualNP.ProofComplexity.Satisfiable (degreeCNF F) ∧
    ∀ π : List (Clause (BoardRow F)), IsRefutation (degreeCNF F) π →
      (∀ C ∈ π, C.card ≤ k) → False := by
  dsimp only
  let K := 3*k+5
  let F := GridSource.formula K
  have side : GridSource.sideLength K = 9*k+20 := by
    simp [GridSource.sideLength,GridSource.gridParameter,K]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have rows : (degreeBoard F).card = 7 * count ∅ F :=
      BF_card (width _ _) (count ∅ F) (E ∅ F)
    have upper : count ∅ F ≤ 6 * slots (GridSource.variableCount K) (GridSource.lengths K) :=
      PEqualNP.SparseTriples.board_card ∅ F
    have vars := GridSource.variables_eq K
    have clauses := GridSource.card_le K
    have occ : occurrences (GridSource.lengths K) ≤ 3 * (GridSource.clauses K).card :=
      GridSource.occurrences_le K
    change (degreeBoard F).card ≤ _
    rw [rows, ← side]
    unfold slots at upper
    omega
  · intro i j
    exact (BF_deg (width _ _) (count ∅ F) (E ∅ F) i j).trans (by split <;> decide)
  · intro sat
    have source := degree_satisfiable_source F sat
    rw [source_grid_eq K] at source
    exact GridSource.unsat K source
  · intro π refuted width
    obtain ⟨D⟩ := GridSource.duplicator K
    have DS : DuplicatorStrategy (sourceCNF F) K := (source_grid_eq K).symm ▸ D
    let enc := degreeEncoding F (GridSource.lengths_positive K) (GridSource.width3 K)
    exact local_encoding_no_refutation enc DS (by dsimp [K]; omega) π refuted width

end PEqualNP.ResolutionCover
