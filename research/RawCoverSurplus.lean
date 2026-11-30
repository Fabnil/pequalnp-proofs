import MonotoneRealBinaryMatching

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.SparseTriples

variable {v m : ℕ} {len : Fin m → ℕ}

private abbrev RowChoice (v : ℕ) {m : ℕ} (len : Fin m → ℕ) :=
  (Slot v len × Bool) ⊕ ((Fin v × Bool × Bool) ⊕ (Occurrence len × Bool))

private def clausePlacement (F : Formula v m len) (wide : ∀ h, 2 ≤ len h)
    (h : Fin m) (j : Fin (len h)) (y : Bool) : Fin (len h) :=
  if j.val = 0 ∧ literal F h j y = false then ⟨1, wide h⟩ else j

private theorem clausePlacement_allowed (F : Formula v m len) (wide : ∀ h, 2 ≤ len h)
    (h : Fin m) (j : Fin (len h)) (y : Bool) :
    PEqualNP.Outside.L_meta_61134.Clause.Allowed (fun _ => literal F h j y) j
      (clausePlacement F wide h j y).val := by
  by_cases first : j.val = 0
  · cases truth : literal F h j y
    · have next : j.val + 1 < len h := by rw [first]; exact wide h
      exact Or.inr (Or.inl ⟨next, by simp [clausePlacement, first, truth], rfl⟩)
    · exact Or.inl ⟨by simp [clausePlacement, first, truth], rfl⟩
  · exact Or.inr (Or.inr ⟨Nat.pos_of_ne_zero first, by simp [clausePlacement, first]⟩)

private noncomputable def chosenRow (F : Formula v m len) (wide : ∀ h, 2 ≤ len h) :
    RowChoice v len → Triple v len
  | .inl (s,y) => cycleTrip F s y
  | .inr (.inl (i,z,y)) => pinTrip i z y
  | .inr (.inr (o,y)) => clauseTrip o.1 o.2 (clausePlacement F wide o.1 o.2 y) y

private theorem chosenRow_mem (F : Formula v m len) (wide : ∀ h, 2 ≤ len h)
    (r : RowChoice v len) : chosenRow F wide r ∈ Board ∅ F := by
  apply mem_board.mpr
  rcases r with ⟨s,y⟩ | (⟨i,z,y⟩ | ⟨o,y⟩)
  · exact Or.inl ⟨s,y,rfl⟩
  · exact Or.inr (Or.inl ⟨i,z,y,fun hi => (Finset.notMem_empty i hi).elim,rfl⟩)
  · exact Or.inr (Or.inr ⟨o.1,o.2,clausePlacement F wide o.1 o.2 y,y,
      clausePlacement_allowed F wide o.1 o.2 y,rfl⟩)

private theorem chosenRow_injective (F : Formula v m len) (wide : ∀ h, 2 ≤ len h) :
    Function.Injective (chosenRow F wide) := by
  intro a b same
  have left := congrArg (fun t : Triple v len => t.1) same
  have right := congrArg (fun t : Triple v len => t.2.2) same
  rcases a with ⟨s,y⟩ | (⟨i,z,y⟩ | ⟨o,y⟩) <;>
    rcases b with ⟨s',y'⟩ | (⟨i',z',y'⟩ | ⟨o',y'⟩) <;>
    simp_all [chosenRow, cycleTrip, pinTrip, clauseTrip, pinPort, clausePort]

/-- With no pinned variables and clauses of width at least two, both bit modes
are present at every occurrence, in addition to the cycle and pin rows. -/
theorem raw_cover_surplus (F : Formula v m len) (wide : ∀ h, 2 ≤ len h) :
    6*v + 4*occurrences len ≤ PEqualNP.SparseDegree.count ∅ F := by
  let row (r : RowChoice v len) : ↥(Board ∅ F) := ⟨chosenRow F wide r, chosenRow_mem F wide r⟩
  have injective : Function.Injective row :=
    fun _ _ same => chosenRow_injective F wide (congrArg Subtype.val same)
  have cap := Fintype.card_le_of_injective row injective
  simp only [Fintype.card_coe, RowChoice, Slot, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, card_occurrences] at cap
  change 6*v + 4*occurrences len ≤ (Board ∅ F).card
  omega

open PEqualNP.ProofComplexity (Clause)
open CorrelationTrace (Var Pair input output indexed clauses)

private theorem two_lits {A : Type} {S : Finset A} {a b : A}
    (first : a ∈ S) (second : b ∈ S) (different : a ≠ b) : 2 ≤ S.card :=
  Nat.succ_le_of_lt (Finset.one_lt_card.mpr ⟨a,first,b,second,different⟩)

private theorem output_input_ne {n : ℕ} (p : Pair n) (i : Fin n) (a b : Bool) :
    ((output p,a) : Var n × Bool) ≠ (input i,b) := by
  intro same
  have vars := congrArg Prod.fst same
  change (Sum.inr p : Var n) = Sum.inl i at vars
  cases vars

private theorem correlation_clauses_ge_two {n : ℕ} {C : Clause (Var n)} (member : C ∈ clauses n) :
    2 ≤ C.card := by
  let impliesIn (p : Pair n) (i : Fin n) : Clause (Var n) :=
    {(output p,false),(input i,true)}
  let impliesOut (p : Pair n) : Clause (Var n) :=
    {(output p,true),(input p.1,false),(input p.2,false)}
  change C ∈ (Finset.univ : Finset (Pair n)).biUnion
    (fun p => {impliesIn p p.1,impliesIn p p.2,impliesOut p}) at member
  have binary (p : Pair n) (i : Fin n) : 2 ≤ (impliesIn p i).card :=
    two_lits (by simp [impliesIn]) (by simp [impliesIn]) (output_input_ne p i false true)
  obtain ⟨p,_,branch⟩ := Finset.mem_biUnion.mp member
  simp only [Finset.mem_insert,Finset.mem_singleton] at branch
  rcases branch with rfl | rfl | rfl
  · exact binary p p.1
  · exact binary p p.2
  · exact two_lits (by simp [impliesOut]) (by simp [impliesOut]) (output_input_ne p p.1 true false)

/-- Each correlation clause has two distinct literals even on a diagonal pair. -/
theorem correlation_lengths_ge_two (n : ℕ) (h : Fin (indexed n).card) :
    2 ≤ ClauseIndex.lengths (indexed n) h := by
  have mem := ClauseIndex.row_mem (indexed n) h
  obtain ⟨C, member, same⟩ := ReindexCNF.mem_reindex.mp mem
  change 2 ≤ (ClauseIndex.row (indexed n) h).card
  rw [← same, ReindexCNF.clause_card]
  exact correlation_clauses_ge_two member

end PEqualNP.ResolutionCover.Polytope
