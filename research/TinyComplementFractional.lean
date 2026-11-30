import OddComplementFractional

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF perfect_iff_unique)
open Polytope (point weightedScore matchingPolytope)
open ConnectedGap (BoardConnected RowReach rowReach_of_shared rowReach_symm)
open scoped BigOperators

private def twoModeRow (p : Bool × Fin 3) (i : Fin 3) : ℕ :=
  (if p.1 then p.2+i else p.2).val

private theorem row_at_zero (p : Bool × Fin 3) : twoModeRow p 0 = p.2.val := by
  cases h : p.1 <;> simp [twoModeRow,h]

private theorem row_label_bound (p : Bool × Fin 3) (i : Fin 3) : twoModeRow p i < 3 := by
  unfold twoModeRow
  exact Fin.isLt _

private theorem row_of_first_two (p q : Bool × Fin 3)
    (first : twoModeRow p 0 = twoModeRow q 0) (second : twoModeRow p 1 = twoModeRow q 1) :
    p = q := by
  revert p q
  decide

private def rowEmbedding : (Bool × Fin 3) ↪ Triple :=
  ⟨twoModeRow,fun p q same => row_of_first_two p q (congrFun same 0) (congrFun same 1)⟩

private def twoModeBoard : Finset Triple := Finset.univ.map rowEmbedding

private noncomputable def twoModeRows : (Bool × Fin 3) ≃ ↥twoModeBoard :=
  Equiv.ofBijective (fun p => ⟨twoModeRow p, Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩) (by
    constructor
    · intro p q same
      exact rowEmbedding.injective (congrArg (fun t : ↥twoModeBoard => t.val) same)
    · intro t
      obtain ⟨p,_,hp⟩ := Finset.mem_map.mp t.property
      exact ⟨p,Subtype.ext hp⟩)

@[simp] private theorem twoModeRows_val (p : Bool × Fin 3) :
    (twoModeRows p).val = twoModeRow p := rfl

private theorem cross_modes (p q : Bool × Fin 3) (different : p.1 ≠ q.1) :
    ∃ i : Fin 3, twoModeRow p i = twoModeRow q i := by
  revert p q
  decide

private theorem same_mode_label (b : Bool) (i j : Fin 3) :
    ∃ s : Fin 3, twoModeRow (b,s) i = j.val ∧
      ∀ t : Fin 3, twoModeRow (b,t) i = j.val → t = s := by
  revert b i j
  decide

private noncomputable def twoModeFlags (b : Bool) (t : ↥twoModeBoard) : Bool :=
  (twoModeRows.symm t).1 == b

@[simp] private theorem twoModeFlags_at (b : Bool) (p : Bool × Fin 3) :
    twoModeFlags b (twoModeRows p) = (p.1 == b) := by
  simp [twoModeFlags]

private theorem twoModeFits (b : Bool) : Satisfies (twoModeFlags b) (perfectCNF twoModeBoard) := by
  apply (perfect_iff_unique _ _).mpr
  rintro i j ⟨t,member,coord⟩
  obtain ⟨p,hp⟩ := twoModeRows.surjective ⟨t,member⟩
  have label : twoModeRow p i = j :=
    (congrFun (congrArg (fun r : ↥twoModeBoard => r.val) hp) i).trans coord
  have bound : j < 3 := label ▸ row_label_bound p i
  obtain ⟨k,hk,only⟩ := same_mode_label b i ⟨j,bound⟩
  refine ⟨twoModeRows (b,k),⟨hk,by simp⟩,?_⟩
  intro y hy
  obtain ⟨q,rfl⟩ := twoModeRows.surjective y
  have phase : q.1 = b := by
    simpa only [twoModeFlags_at,beq_iff_eq] using hy.2
  have hit : twoModeRow (b,q.2) i = j := by
    have eq : q = (b,q.2) := Prod.ext phase rfl
    rw [← eq]
    exact hy.1
  exact congrArg twoModeRows (Prod.ext phase (only _ hit))

private theorem fits_has_mode (flags : ↥twoModeBoard → Bool)
    (fit : Satisfies flags (perfectCNF twoModeBoard)) : ∃ b, flags = twoModeFlags b := by
  have cover := (perfect_iff_unique _ _).mp fit
  have first : PerfectCover.incident twoModeBoard (0,0) :=
    ⟨(twoModeRows (false,0)).val,(twoModeRows (false,0)).property,by simp [row_at_zero]⟩
  obtain ⟨t,ht,_⟩ := cover 0 0 first
  obtain ⟨p,rfl⟩ := twoModeRows.surjective t
  have side (r : Bool × Fin 3) (chosen : flags (twoModeRows r) = true) : r.1 = p.1 := by
    by_contra different
    obtain ⟨i,shares⟩ := cross_modes r p different
    obtain ⟨_,_,unique⟩ := cover i (twoModeRow r i) ⟨_,(twoModeRows r).property,rfl⟩
    have one := unique (twoModeRows r) ⟨rfl,chosen⟩
    have two := unique (twoModeRows p) ⟨shares.symm,ht.2⟩
    exact different (congrArg Prod.fst (twoModeRows.injective (one.trans two.symm)))
  have all (j : Fin 3) : flags (twoModeRows (p.1,j)) = true := by
    have present : PerfectCover.incident twoModeBoard (0,j.val) :=
      ⟨(twoModeRows (p.1,j)).val,(twoModeRows (p.1,j)).property,by simp [row_at_zero]⟩
    obtain ⟨u,hu,_⟩ := cover 0 j.val present
    obtain ⟨r,rfl⟩ := twoModeRows.surjective u
    have position : r.2 = j := Fin.ext (by simpa only [twoModeRows_val,row_at_zero] using hu.1)
    have eq : r = (p.1,j) := Prod.ext (side r hu.2) position
    simpa only [eq] using hu.2
  refine ⟨p.1,?_⟩
  funext y
  obtain ⟨r,rfl⟩ := twoModeRows.surjective y
  apply Bool.eq_iff_iff.mpr
  rw [twoModeFlags_at,beq_iff_eq]
  exact ⟨side r,fun atSide => (show (p.1,r.2)=r from Prod.ext atSide.symm rfl) ▸ all r.2⟩

private theorem twoModeConnected : BoardConnected twoModeBoard := by
  have reach (p q : Bool × Fin 3) (different : p.1 ≠ q.1) :
      RowReach twoModeBoard (twoModeRows p).val (twoModeRows q).val := by
    obtain ⟨i,shares⟩ := cross_modes p q different
    exact rowReach_of_shared (twoModeRows p).property (twoModeRows q).property shares
  refine ⟨⟨_,(twoModeRows (false,0)).property⟩,?_⟩
  intro x hx y hy
  obtain ⟨p,hp⟩ := twoModeRows.surjective ⟨x,hx⟩
  obtain ⟨q,hq⟩ := twoModeRows.surjective ⟨y,hy⟩
  change RowReach twoModeBoard (⟨x,hx⟩ : ↥twoModeBoard).val (⟨y,hy⟩ : ↥twoModeBoard).val
  rw [← hp,← hq]
  by_cases same : p.1 = q.1
  · let other : Bool × Fin 3 := (!p.1,0)
    have first : p.1 ≠ other.1 := by dsimp [other]; cases p.1 <;> decide
    have second : q.1 ≠ other.1 := same ▸ first
    exact (reach p other first).trans (rowReach_symm (reach q other second))
  · exact reach p q same

/-- The six triples of the two cyclic modes already exhibit the fractional
obstruction on a connected half slice of rank three. -/
theorem exists_connected_rank_three_fractional_obstruction :
    ∃ B : Finset Triple, B.card = 6 ∧ BoardConnected B ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = 3) ∧
      ∃ x : ↥B → ℝ, (∀ t, 0 ≤ x t) ∧ (∑ t, x t) = 3 ∧
        x ∉ matchingPolytope B ∧
        ∀ w, RankInput B 3 w → ∃ b, Satisfies b (perfectCNF B) ∧
          weightedScore w x ≤ weightedScore w (point b) := by
  have card : twoModeBoard.card = 6 := by simp [twoModeBoard]
  have banks (i : Fin 3) : (twoModeBoard.image (fun t => t i)).card = 3 := by
    have labels : twoModeBoard.image (fun t => t i) = Finset.range 3 := by
      ext j
      rw [Finset.mem_image,Finset.mem_range]
      constructor
      · rintro ⟨t,ht,rfl⟩
        obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp ht
        exact row_label_bound p i
      · intro small
        exact ⟨(twoModeRows (false,⟨j,small⟩)).val,(twoModeRows (false,⟨j,small⟩)).property,rfl⟩
    simp [labels]
  have opposes (t : ↥twoModeBoard) : twoModeFlags true t = !twoModeFlags false t := by
    obtain ⟨p,rfl⟩ := twoModeRows.surjective t
    rw [twoModeFlags_at,twoModeFlags_at]
    cases p.1 <;> rfl
  have distinct : twoModeRows (false,0) ≠ twoModeRows (false,1) := by
    intro same
    exact (by decide : (0:Fin 3) ≠ 1) (congrArg Prod.snd (twoModeRows.injective same))
  have tied (b : ↥twoModeBoard → Bool) (fit : Satisfies b (perfectCNF twoModeBoard)) :
      b (twoModeRows (false,0)) = b (twoModeRows (false,1)) := by
    obtain ⟨phase,rfl⟩ := fits_has_mode b fit
    simp
  refine ⟨twoModeBoard,card,twoModeConnected,banks,?_⟩
  simpa only [Nat.cast_ofNat] using
    exists_fractional_slope_outside_of_odd_complement twoModeBoard 3 card (by decide)
      (twoModeFlags false) (twoModeFlags true) (twoModeFits false) (twoModeFits true)
      opposes _ _ distinct tied

end PEqualNP.ResolutionCover.BalancedSlice
