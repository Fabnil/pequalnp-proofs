import ResolutionWidthTripleCover

namespace PEqualNP.ResolutionCover.TseitinCover

open Classical
open PEqualNP.ProofComplexity (Clause IsRefutation Satisfiable)
open PEqualNP.Search.Helpers (EdgeGraph DuplicatorStrategy tseitin tseitinClause tseitin_width
  tseitin_unsat tseitin_duplicator Falsifies)
open PEqualNP.SparseTriples (Formula slots occurrences board_card)
open PEqualNP.SparseDegree (count width E)
open PEqualNP.Outside.L_meta_61142_aux (BF_card BF_deg)
open scoped BigOperators

variable {m n : Nat}

noncomputable def lengths (G : EdgeGraph m n) (v₀ : Fin m) :=
  ClauseIndex.lengths (tseitin G v₀)

noncomputable def formula (G : EdgeGraph m n) (v₀ : Fin m) :
    Formula n (tseitin G v₀).card (lengths G v₀) :=
  ClauseIndex.formula (tseitin G v₀)

theorem source_eq (G : EdgeGraph m n) (v₀ : Fin m) :
    sourceCNF (formula G v₀) = (↑(tseitin G v₀) : Set (Clause (Fin n))) := by
  ext C
  change (∃ h, Finset.univ.image (formula G v₀ h) = C) ↔ C ∈ tseitin G v₀
  constructor
  · rintro ⟨h,rfl⟩
    have row := ClauseIndex.row_eq_image (tseitin G v₀) h
    change ClauseIndex.row (tseitin G v₀) h = Finset.univ.image (formula G v₀ h) at row
    rw [← row]
    exact ClauseIndex.row_mem (tseitin G v₀) h
  · intro mem
    obtain ⟨h,row⟩ := (ClauseIndex.mem_family_iff _ _).mp mem
    exact ⟨h,(ClauseIndex.row_eq_image (tseitin G v₀) h).symm.trans row⟩

theorem lengths_le (G : EdgeGraph m n) (v₀ : Fin m)
    (degree : ∀ v, (G.incident v).card ≤ 3) (h : Fin (tseitin G v₀).card) :
    lengths G v₀ h ≤ 3 :=
  tseitin_width G v₀ degree _ (ClauseIndex.row_mem (tseitin G v₀) h)

theorem lengths_positive (G : EdgeGraph m n) (v₀ : Fin m) {K : Nat}
    (D : DuplicatorStrategy (↑(tseitin G v₀) : Set (Clause (Fin n))) K)
    (h : Fin (tseitin G v₀).card) : 0 < lengths G v₀ h := by
  by_contra no
  have empty : ClauseIndex.row (tseitin G v₀) h = ∅ := Finset.card_eq_zero.mp (by
    change lengths G v₀ h = 0
    omega)
  exact D.no_falsify ∅ D.empty_mem _ (ClauseIndex.row_mem (tseitin G v₀) h)
    (by simp [empty,Falsifies])

private theorem bad_patterns_le (I : Finset (Fin n)) (demand : Prop)
    [DecidablePred (fun T : Finset (Fin n) => (T.card % 2 = 1) ≠ demand)]
    (degree : I.card ≤ 3) :
    (I.powerset.filter (fun T => (T.card % 2 = 1) ≠ demand)).card ≤ 4 := by
  let R := I.powerset.filter (fun T => (T.card % 2 = 1) ≠ demand)
  have bound (a b : Nat) (small : Nat.choose 3 a + Nat.choose 3 b ≤ 4)
      (sub : R ⊆ I.powersetCard a ∪ I.powersetCard b) : R.card ≤ 4 := by
    calc
      _ ≤ (I.powersetCard a ∪ I.powersetCard b).card := Finset.card_le_card sub
      _ ≤ (I.powersetCard a).card + (I.powersetCard b).card := Finset.card_union_le _ _
      _ = I.card.choose a + I.card.choose b := by simp only [Finset.card_powersetCard]
      _ ≤ Nat.choose 3 a + Nat.choose 3 b :=
        Nat.add_le_add (Nat.choose_le_choose a degree) (Nat.choose_le_choose b degree)
      _ ≤ 4 := small
  change R.card ≤ 4
  by_cases oddDemand : demand
  · apply bound 0 2 (by decide)
    intro T mem
    obtain ⟨subset,wrong⟩ := Finset.mem_filter.mp mem
    have sub := Finset.mem_powerset.mp subset
    have range := (Finset.card_le_card sub).trans degree
    have even : T.card % 2 ≠ 1 := fun odd => wrong (propext ⟨fun _ => oddDemand,fun _ => odd⟩)
    have sizes : T.card = 0 ∨ T.card = 2 := by omega
    exact Finset.mem_union.mpr (sizes.imp (fun h => Finset.mem_powersetCard.mpr ⟨sub,h⟩)
      (fun h => Finset.mem_powersetCard.mpr ⟨sub,h⟩))
  · apply bound 1 3 (by decide)
    intro T mem
    obtain ⟨subset,wrong⟩ := Finset.mem_filter.mp mem
    have sub := Finset.mem_powerset.mp subset
    have range := (Finset.card_le_card sub).trans degree
    have odd : T.card % 2 = 1 := by
      by_contra even
      exact wrong (propext ⟨fun h => (even h).elim,fun h => (oddDemand h).elim⟩)
    have sizes : T.card = 1 ∨ T.card = 3 := by omega
    exact Finset.mem_union.mpr (sizes.imp (fun h => Finset.mem_powersetCard.mpr ⟨sub,h⟩)
      (fun h => Finset.mem_powersetCard.mpr ⟨sub,h⟩))

theorem clauses_le (G : EdgeGraph m n) (v₀ : Fin m) (degree : ∀ v, (G.incident v).card ≤ 3) :
    (tseitin G v₀).card ≤ 4*m := by
  let part (v : Fin m) := ((G.incident v).powerset.filter
    (fun T => (T.card % 2 = 1) ≠ (v = v₀))).image (tseitinClause G v)
  change (Finset.univ.biUnion part).card ≤ 4*m
  calc
    _ ≤ ∑ v, (part v).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin m, 4 := Finset.sum_le_sum (fun v _ =>
      Finset.card_image_le.trans (bad_patterns_le (G.incident v) (v = v₀) (degree v)))
    _ = 4*m := by simp [Nat.mul_comm]

theorem occurrences_le (G : EdgeGraph m n) (v₀ : Fin m) (degree : ∀ v, (G.incident v).card ≤ 3) :
    occurrences (lengths G v₀) ≤ 12*m := by
  unfold occurrences
  calc
    _ ≤ ∑ _ : Fin (tseitin G v₀).card, 3 :=
      Finset.sum_le_sum (fun h _ => lengths_le G v₀ degree h)
    _ = 3*(tseitin G v₀).card := by simp [Nat.mul_comm]
    _ ≤ 12*m := by have count := clauses_le G v₀ degree; omega

theorem board_degree {v f : Nat} {len : Fin f → Nat} (F : Formula v f len) (i : Fin 3) (j : Nat) :
    (degreeFiber (degreeBoard F) i j).card ≤ 3 :=
  (BF_deg (width v len) (count ∅ F) (E ∅ F) i j).trans (by split <;> decide)

private theorem liftedFiber_card_le {v f : Nat} {len : Fin f → Nat} (F : Formula v f len)
    (p : Fin 3 × Nat) : (liftedFiber F p).card ≤ 3 := by
  have mem (t : BoardRow F) : t ∈ liftedFiber F p ↔ t.val p.1 = p.2 := by
    unfold liftedFiber
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have image : (liftedFiber F p).image Subtype.val = degreeFiber (degreeBoard F) p.1 p.2 := by
    ext t
    rw [Finset.mem_image,mem_degreeFiber]
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨r.property,(mem r).mp hr⟩
    · rintro ⟨inBoard,onLabel⟩
      exact ⟨⟨t,inBoard⟩,(mem ⟨t,inBoard⟩).mpr onLabel,rfl⟩
  rw [← Finset.card_image_of_injective (liftedFiber F p) Subtype.val_injective,image]
  exact board_degree F p.1 p.2

theorem degree_axiom_width {v f : Nat} {len : Fin f → Nat} (F : Formula v f len)
    (C : Clause (BoardRow F)) (ax : C ∈ degreeCNF F) : C.card ≤ 3 := by
  obtain ⟨p,clauses⟩ := ax
  rcases clauses with positive | forbidden | conflict
  · obtain ⟨_,rfl⟩ := positive
    exact Finset.card_image_le.trans (liftedFiber_card_le F p)
  · obtain ⟨_,t,_,rfl⟩ := forbidden
    simp
  · obtain ⟨t,_,u,_,_,rfl⟩ := conflict
    exact (Finset.card_insert_le _ _).trans (by simp)

/-- A robust cubic source gives a linear-sized degree-three cover CNF with a width lower bound. -/
theorem tseitin_3matching_width (G : EdgeGraph m n) (v₀ : Fin m) (k : Nat)
    (hm : 2 ≤ m) (degree : ∀ v, (G.incident v).card ≤ 3)
    (big : ∀ S : Finset (Fin n), S.card ≤ 3*(k+1)+3 → ∃ v, G.BigComp S v)
    (charge : G.BigComp ∅ v₀) :
    let F := formula G v₀
    (degreeBoard F).card ≤ 42*(n+12*m) ∧
    (∀ i j, (degreeFiber (degreeBoard F) i j).card ≤ 3) ∧
    (∀ C ∈ degreeCNF F, C.card ≤ 3) ∧
    ¬ Satisfiable (degreeCNF F) ∧
    ∀ π : List (Clause (BoardRow F)), IsRefutation (degreeCNF F) π →
      (∀ C ∈ π, C.card ≤ k) → False := by
  let F := formula G v₀
  obtain ⟨D⟩ := tseitin_duplicator G v₀ (3*k+5) hm
    (fun S bound => big S (by omega)) charge
  refine ⟨?_,board_degree F,degree_axiom_width F,?_,?_⟩
  · have boardSize : (degreeBoard F).card = 7 * count ∅ F :=
      BF_card (width _ _) (count ∅ F) (E ∅ F)
    have small : count ∅ F ≤ 6*slots n (lengths G v₀) := board_card ∅ F
    have occ := occurrences_le G v₀ degree
    change (degreeBoard F).card ≤ _
    rw [boardSize]
    unfold slots at small
    omega
  · intro sat
    have source := degree_satisfiable_source F sat
    change Satisfiable (sourceCNF (formula G v₀)) at source
    rw [source_eq] at source
    exact tseitin_unsat G v₀ source
  · intro π refuted widthBound
    have strategy : DuplicatorStrategy (sourceCNF F) (3*k+5) := (source_eq G v₀).symm ▸ D
    let enc := degreeEncoding F (lengths_positive G v₀ D) (lengths_le G v₀ degree)
    exact local_encoding_no_refutation enc strategy (by omega) π refuted widthBound

end PEqualNP.ResolutionCover.TseitinCover
