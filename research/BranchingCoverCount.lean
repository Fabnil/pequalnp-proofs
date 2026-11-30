import BranchingGeometry
import SubboardCovers

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple incident perfectCNF perfect_iff_unique)

noncomputable def degreeThreeLabels (B : Finset Triple) : Finset Label := by
  classical
  exact (B.biUnion fun t => Finset.univ.image fun i => (i,t i)).filter
    fun p => (degreeFiber B p.1 p.2).card = 3

@[simp] theorem mem_degreeThreeLabels {B : Finset Triple} {p : Label} :
    p ∈ degreeThreeLabels B ↔ (degreeFiber B p.1 p.2).card = 3 := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨t,hit⟩ := Finset.card_pos.mp (show 0 < (degreeFiber B p.1 p.2).card by omega)
  obtain ⟨mem,coord⟩ := mem_degreeFiber.mp hit
  exact Finset.mem_biUnion.mpr ⟨t,mem,Finset.mem_image.mpr
    ⟨p.1,Finset.mem_univ _,Prod.ext rfl coord⟩⟩

private theorem degreeThree_occurs {B : Finset Triple} (p : ↥(degreeThreeLabels B)) : incident B p.val := by
  have card := mem_degreeThreeLabels.mp p.property
  obtain ⟨t,hit⟩ := Finset.card_pos.mp
    (show 0 < (degreeFiber B p.val.1 p.val.2).card by omega)
  exact ⟨t,(mem_degreeFiber.mp hit).1,(mem_degreeFiber.mp hit).2⟩

private theorem degreeThree_other {B : Finset Triple} (p : ↥(degreeThreeLabels B)) (a : ↥B) :
    ∃ r : ↥B, r ≠ a ∧ r.val p.val.1 = p.val.2 := by
  have card := mem_degreeThreeLabels.mp p.property
  obtain ⟨r,hr,s,hs,distinct⟩ := Finset.one_lt_card.mp
    (show 1 < (degreeFiber B p.val.1 p.val.2).card by omega)
  by_cases same : r = a.val
  · refine ⟨⟨s,(mem_degreeFiber.mp hs).1⟩,?_,(mem_degreeFiber.mp hs).2⟩
    intro eq
    exact distinct (same.trans (congrArg (fun t : ↥B => t.val) eq).symm)
  · exact ⟨⟨r,(mem_degreeFiber.mp hr).1⟩,fun eq => same (congrArg (fun t : ↥B => t.val) eq),
      (mem_degreeFiber.mp hr).2⟩

noncomputable def perfectCovers (B : Finset Triple) : Finset (↥B → Bool) := by
  classical
  exact Finset.univ.filter fun flags => Satisfies flags (perfectCNF B)

@[simp] theorem mem_perfectCovers {B : Finset Triple} {flags : ↥B → Bool} :
    flags ∈ perfectCovers B ↔ Satisfies flags (perfectCNF B) := by
  classical
  simp [perfectCovers]

private theorem equal_of_equal_off_one {B : Finset Triple} {x y : ↥B → Bool} {p : Label}
    (fitX : Satisfies x (perfectCNF B)) (fitY : Satisfies y (perfectCNF B))
    (t : ↥B) (coord : t.val p.1 = p.2)
    (agree : ∀ u : ↥B, u.val p.1 = p.2 → u ≠ t → x u = y u) : x t = y t := by
  have hit {b c : ↥B → Bool} (validB : Satisfies b (perfectCNF B))
      (validC : Satisfies c (perfectCNF B))
      (same : ∀ u : ↥B, u.val p.1 = p.2 → u ≠ t → b u = c u)
      (chosen : b t = true) : c t = true := by
    have occurs : incident B p := ⟨t.val,t.property,coord⟩
    obtain ⟨_,_,only⟩ := (perfect_iff_unique B b).mp validB p.1 p.2 occurs
    obtain ⟨u,hu,_⟩ := (perfect_iff_unique B c).mp validC p.1 p.2 occurs
    by_cases eq : u = t
    · simpa only [eq] using hu.2
    · have chosenU := (same u hu.1 eq).trans hu.2
      exact (eq ((only u ⟨hu.1,chosenU⟩).trans (only t ⟨coord,chosen⟩).symm)).elim
  cases hX : x t <;> cases hY : y t
  · rfl
  · have bad := hit fitY fitX (fun u h ne => (agree u h ne).symm) hY
    rw [hX] at bad
    cases bad
  · have bad := hit fitX fitY agree hX
    rw [hY] at bad
    cases bad
  · rfl

/-- One base row and one row per degree-three coordinate determine a perfect cover. -/
theorem exists_cover_readout (B : Finset Triple) (connected : BoardConnected B)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) :
    ∃ tap : Option ↥(degreeThreeLabels B) → ↥B,
      Function.Injective (fun b : ↥(perfectCovers B) => fun a => b.val (tap a)) := by
  classical
  obtain ⟨r0,hr0⟩ := connected.1
  let base : ↥B := ⟨r0,hr0⟩
  let close (p : ↥(degreeThreeLabels B)) := nearestRow base p.val (degreeThree_occurs p)
  choose extra extra_ne extra_inc using fun p => degreeThree_other p (close p)
  let tap : Option ↥(degreeThreeLabels B) → ↥B := fun a => a.elim base extra
  refine ⟨tap,?_⟩
  intro x y equality
  apply Subtype.ext
  funext t
  have fitX := mem_perfectCovers.mp x.property
  have fitY := mem_perfectCovers.mp y.property
  have root_equal : x.val base = y.val base := congrFun equality none
  have extra_equal (p : ↥(degreeThreeLabels B)) : x.val (extra p) = y.val (extra p) :=
    congrFun equality (some p)
  have equal_at_rank (n : ℕ) : ∀ u : ↥B, rowRank base u = n → x.val u = y.val u := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u rank
      by_cases atRoot : u = base
      · simpa only [atRoot] using root_equal
      obtain ⟨v,i,coord,earlier⟩ := rowRank_predecessor connected base u atRoot
      let label : Label := (i,u.val i)
      let fiber := degreeFiber B i (u.val i)
      have memU : u.val ∈ fiber := mem_degreeFiber.mpr ⟨u.property,rfl⟩
      have memV : v.val ∈ fiber := mem_degreeFiber.mpr ⟨v.property,coord.symm⟩
      have neUV : u.val ≠ v.val := by
        intro same
        exact (ne_of_lt earlier) (congrArg (rowRank base) (Subtype.ext same)).symm
      have two : 2 ≤ fiber.card := Finset.one_lt_card.mpr ⟨u.val,memU,v.val,memV,neUV⟩
      have three := degree i (u.val i)
      change fiber.card ≤ 3 at three
      have vAgree := ih (rowRank base v) (rank ▸ earlier) v rfl
      by_cases cap : fiber.card = 2
      · have fiberEq : ({u.val,v.val} : Finset Triple) = fiber := by
          apply Finset.eq_of_subset_of_card_le (Finset.insert_subset memU (Finset.singleton_subset_iff.mpr memV))
          simp [cap, Finset.card_insert_of_notMem, neUV]
        apply equal_of_equal_off_one (p:=label) fitX fitY u rfl
        intro z hz diff
        have member : z.val ∈ fiber := mem_degreeFiber.mpr ⟨z.property,hz⟩
        rw [← fiberEq,Finset.mem_insert,Finset.mem_singleton] at member
        have eq : z = v := Subtype.ext (member.resolve_left fun eq => diff (Subtype.ext eq))
        simpa only [eq] using vAgree
      · have size : fiber.card = 3 := by omega
        let p : ↥(degreeThreeLabels B) := ⟨label,mem_degreeThreeLabels.mpr size⟩
        let a := close p
        let b := extra p
        have aCoord : a.val i = u.val i := nearestRow_incident base label (degreeThree_occurs p)
        have aBefore : rowRank base a < rowRank base u :=
          (nearestRow_min base label (degreeThree_occurs p) v coord.symm).trans_lt earlier
        have aAgree := ih (rowRank base a) (rank ▸ aBefore) a rfl
        have bAgree := extra_equal p
        by_cases bIsU : b = u
        · exact bIsU ▸ bAgree
        have memA : a.val ∈ fiber := mem_degreeFiber.mpr ⟨a.property,aCoord⟩
        have memB : b.val ∈ fiber := mem_degreeFiber.mpr ⟨b.property,extra_inc p⟩
        have neUA : u.val ≠ a.val := fun eq => (ne_of_lt aBefore)
          (congrArg (rowRank base) (Subtype.ext eq)).symm
        have neUB : u.val ≠ b.val := fun eq => bIsU (Subtype.ext eq.symm)
        have neAB : a.val ≠ b.val := fun eq => extra_ne p (Subtype.ext eq.symm)
        have fiberEq : ({u.val,a.val,b.val} : Finset Triple) = fiber := by
          apply Finset.eq_of_subset_of_card_le (Finset.insert_subset memU
            (Finset.insert_subset memA (Finset.singleton_subset_iff.mpr memB)))
          simp [size, Finset.card_insert_of_notMem, neUA, neUB, neAB]
        apply equal_of_equal_off_one (p:=label) fitX fitY u rfl
        intro z hz diff
        have member : z.val ∈ fiber := mem_degreeFiber.mpr ⟨z.property,hz⟩
        rw [← fiberEq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at member
        rcases member.resolve_left (fun eq => diff (Subtype.ext eq)) with eq | eq
        · have same : z = a := Subtype.ext eq
          simpa only [same] using aAgree
        · have same : z = b := Subtype.ext eq
          simpa only [same] using bAgree
  exact equal_at_rank (rowRank base t) t rfl

theorem card_perfectCovers_le (B : Finset Triple) (connected : BoardConnected B)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) :
    (perfectCovers B).card ≤ 2 ^ (1 + (degreeThreeLabels B).card) := by
  classical
  obtain ⟨tap,injective⟩ := exists_cover_readout B connected degree
  have cap := Fintype.card_le_of_injective
    (fun b : ↥(perfectCovers B) => fun a => b.val (tap a)) injective
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_option, Fintype.card_bool,
    Nat.add_comm] using cap

end PEqualNP.ResolutionCover.ConnectedGap
