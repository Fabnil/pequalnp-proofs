import PEqualNP.Defs

-- The cover construction and read sets below are from PlaneCoverReadSets.lean.

namespace PlaneCoverReadSets

variable {V : Type} [Fintype V] [DecidableEq V]

def colorClass (color : V → Bool) (c : Bool) : Finset V :=
  Finset.univ.filter fun v => color v = c

def neighbors (adj : V → V → Prop) [DecidableRel adj] (v : V) : Finset V :=
  Finset.univ.filter (adj v)

def Covers (adj : V → V → Prop) (C : Finset V) : Prop :=
  ∀ v w, adj v w → v ∈ C ∨ w ∈ C

def MinimalCover (adj : V → V → Prop) (C : Finset V) : Prop :=
  Covers adj C ∧ ∀ C' ⊆ C, Covers adj C' → C ⊆ C'

def sideCover (adj : V → V → Prop) [DecidableRel adj] (color : V → Bool)
    (c : Bool) (S : Finset V) : Finset V :=
  (colorClass color c \ S) ∪ S.biUnion (neighbors adj)

/-- A vertex outside the selected small set has a neighbor outside the
neighborhood union, because each selected vertex accounts for at most one. -/
private theorem neighborOutside (adj : V → V → Prop) [DecidableRel adj]
    {S : Finset V} {v : V} (misses : v ∉ S)
    (thin : ∀ v w, v ≠ w → ((neighbors adj v) ∩ (neighbors adj w)).card ≤ 1)
    (small : S.card < (neighbors adj v).card) : ∃ w ∈ neighbors adj v, w ∉ S.biUnion (neighbors adj) := by
  classical
  have identity : (neighbors adj v) ∩ S.biUnion (neighbors adj) =
      S.biUnion (fun u => neighbors adj v ∩ neighbors adj u) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hv, u, hu, hwu⟩
      exact ⟨u, hu, hv, hwu⟩
    · rintro ⟨u, hu, hv, hwu⟩
      exact ⟨hv, u, hu, hwu⟩
  have bound : ((neighbors adj v) ∩ S.biUnion (neighbors adj)).card ≤ S.card := by
    rw [identity]
    calc
      _ ≤ ∑ u ∈ S, (neighbors adj v ∩ neighbors adj u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S, 1 := Finset.sum_le_sum (fun u hu => thin v u (fun eq => misses (eq ▸ hu)))
      _ = S.card := by simp
  by_contra! covered
  have sub : neighbors adj v ⊆ neighbors adj v ∩ S.biUnion (neighbors adj) := by
    intro w mem
    exact Finset.mem_inter.mpr ⟨mem, covered w mem⟩
  exact (not_le_of_gt small) ((Finset.card_le_card sub).trans bound)

/-- On a regular bipartite incidence graph with at most one common neighbor,
omitting fewer than one degree's worth of vertices on a color class gives a
minimal cover by adding their neighbors. -/
theorem smallSideCover (adj : V → V → Prop) [DecidableRel adj] (color : V → Bool)
    (symmetric : Std.Symm adj) (bipartite : ∀ v w, adj v w → color v ≠ color w)
    {d : ℕ} (degree : ∀ v, (neighbors adj v).card = d)
    (thin : ∀ v w, v ≠ w → ((neighbors adj v) ∩ (neighbors adj w)).card ≤ 1)
    (c : Bool) (S : Finset V) (side : S ⊆ colorClass color c)
    (small : S.card < d) : MinimalCover adj (sideCover adj color c S) := by
  classical
  have colors (v : V) (mem : v ∈ S) : color v = c := (Finset.mem_filter.mp (side mem)).2
  have outsideHalo (v : V) (same : color v = c) : v ∉ S.biUnion (neighbors adj) := by
    intro hit
    obtain ⟨w, mem, incident⟩ := Finset.mem_biUnion.mp hit
    exact bipartite w v (Finset.mem_filter.mp incident).2 ((colors w mem).trans same.symm)
  have coverOnSide (v w : V) (incident : adj v w) (colored : color v = c) :
      v ∈ sideCover adj color c S ∨ w ∈ sideCover adj color c S := by
    by_cases hv : v ∈ S
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, incident⟩⟩))
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, colored⟩, hv⟩))
  refine ⟨?_, ?_⟩
  · intro v w incident
    by_cases same : color v = c
    · exact coverOnSide v w incident same
    · have other : color w = c := by
        have opp := bipartite v w incident
        cases hv : color v <;> cases hw : color w <;> cases c <;> simp_all
      exact (coverOnSide w v (symmetric.symm _ _ incident) other).symm
  · intro C sub cv v mem
    rcases Finset.mem_union.mp mem with own | halo
    · obtain ⟨onSide, misses⟩ := Finset.mem_sdiff.mp own
      have same := (Finset.mem_filter.mp onSide).2
      obtain ⟨w, near, outside⟩ := neighborOutside adj misses thin (by simpa [degree] using small)
      have incident := (Finset.mem_filter.mp near).2
      have notCover : w ∉ sideCover adj color c S := by
        intro member
        rcases Finset.mem_union.mp member with left | right
        · exact bipartite v w incident (same.trans (Finset.mem_filter.mp (Finset.mem_sdiff.mp left).1).2.symm)
        · exact outside right
      exact (cv v w incident).resolve_right (fun hit => notCover (sub hit))
    · obtain ⟨w, chosen, near⟩ := Finset.mem_biUnion.mp halo
      have notCover : w ∉ sideCover adj color c S := by
        intro member
        rcases Finset.mem_union.mp member with left | right
        · exact (Finset.mem_sdiff.mp left).2 chosen
        · exact outsideHalo w (colors w chosen) right
      exact (cv w v (Finset.mem_filter.mp near).2).resolve_left (fun hit => notCover (sub hit))

variable {J : Type} [Fintype J] [DecidableEq J] in
def Reads (sides : J → Finset V) (v : V) : Finset J :=
  Finset.univ.filter fun j => v ∈ sides j

/-- Opposing sides cannot each be the only way to cover a vertex on the same shore.
With two reads of each vertex, two omitted blockers suffice to force this conflict. -/
theorem noOpposingSidesWithTwoBlockers {k d : ℕ}
    (adj : V → V → Prop) [DecidableRel adj] (color : V → Bool)
    (symmetric : Std.Symm adj) (bipartite : ∀ v w, adj v w → color v ≠ color w)
    (degree : ∀ v, (neighbors adj v).card = d) (room : 2 < d)
    (thin : ∀ v w, v ≠ w → ((neighbors adj v) ∩ (neighbors adj w)).card ≤ 1)
    (sides : Fin k × Bool → Finset V)
    (represents : ∀ C, MinimalCover adj C → ∃ L R : Finset (Fin k),
      Disjoint L R ∧ L.biUnion (fun i => sides (i,true)) ∪
        R.biUnion (fun i => sides (i,false)) = C)
    {i : Fin k} {s t : Fin k × Bool} {p q x y : V}
    (cp : color p = true) (cq : color q = true) (cx : color x = true) (cy : color y = true)
    (px : p ≠ x) (py : p ≠ y) (qx : q ≠ x) (qy : q ≠ y)
    (pHere : p ∈ sides (i,true)) (qHere : q ∈ sides (i,false))
    (sOther : s ≠ (i,true)) (tOther : t ≠ (i,false))
    (pThere : p ∈ sides s) (qThere : q ∈ sides t)
    (xThere : x ∈ sides s) (yThere : y ∈ sides t)
    (pReads : (Reads sides p).card = 2) (qReads : (Reads sides q).card = 2) : False := by
  classical
  let blocked : Finset V := {x,y}
  have pOutside : p ∉ blocked := by simp [blocked,px,py]
  have qOutside : q ∉ blocked := by simp [blocked,qx,qy]
  have small (v : V) : blocked.card < (neighbors adj v).card := by
    rw [degree]
    exact Finset.card_le_two.trans_lt room
  obtain ⟨a,ha,notA⟩ := neighborOutside adj pOutside thin (small p)
  obtain ⟨b,hb,notB⟩ := neighborOutside adj qOutside thin (small q)
  have lineColor {v w : V} (point : color v = true) (near : w ∈ neighbors adj v) :
      color w = false := by
    have other := bipartite v w (Finset.mem_filter.mp near).2
    cases hw : color w <;> simp_all
  let omitted : Finset V := {a,b}
  have lineSide : omitted ⊆ colorClass color false := by
    intro w hw
    simp only [omitted, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lineColor cp ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lineColor cq hb⟩
  let cover := sideCover adj color false omitted
  have minimal : MinimalCover adj cover :=
    smallSideCover adj color symmetric bipartite degree thin false omitted lineSide
      (Finset.card_le_two.trans_lt room)
  have includes {v w : V} (chosen : w ∈ omitted) (near : w ∈ neighbors adj v) :
      v ∈ cover := by
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨w,chosen,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      symmetric.symm _ _ (Finset.mem_filter.mp near).2⟩⟩
  have excludes {v : V} (colored : color v = true) (blocker : v ∈ blocked) :
      v ∉ cover := by
    intro mem
    rcases Finset.mem_union.mp mem with line | halo
    · have eq := (Finset.mem_filter.mp (Finset.mem_sdiff.mp line).1).2
      simp [colored] at eq
    · obtain ⟨w,hw,hv⟩ := Finset.mem_biUnion.mp halo
      have bad : w ∈ blocked.biUnion (neighbors adj) := Finset.mem_biUnion.mpr
        ⟨v,blocker,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          symmetric.symm _ _ (Finset.mem_filter.mp hv).2⟩⟩
      simp only [omitted, Finset.mem_insert, Finset.mem_singleton] at hw
      exact hw.elim (fun he => notA (he ▸ bad)) (fun he => notB (he ▸ bad))
  obtain ⟨L,R,separate,coverEq⟩ := represents cover minimal
  let chosen (a : Fin k × Bool) : Prop := if a.2 then a.1 ∈ L else a.1 ∈ R
  have selectedSubset (a : Fin k × Bool) (pick : chosen a) : sides a ⊆ cover := by
    rcases a with ⟨j,b⟩
    intro v hv
    rw [← coverEq]
    cases b
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,by simpa [chosen] using pick,hv⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,by simpa [chosen] using pick,hv⟩)
  have selectedMember {v : V} (inCover : v ∈ cover) :
      ∃ a : Fin k × Bool, chosen a ∧ v ∈ sides a := by
    rw [← coverEq] at inCover
    rcases Finset.mem_union.mp inCover with left | right
    · obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp left
      exact ⟨(j,true),by simpa [chosen] using hj,hv⟩
    · obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp right
      exact ⟨(j,false),by simpa [chosen] using hj,hv⟩
  have forces (v w : V) (j alt : Fin k × Bool) (apart : j ≠ alt)
      (here : v ∈ sides j) (there : v ∈ sides alt) (blocker : w ∈ sides alt)
      (twice : (Reads sides v).card = 2) (inCover : v ∈ cover) (missing : w ∉ cover) :
      chosen j := by
    have reads : Reads sides v = {j,alt} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · simp [Reads,here]
        · simp [Reads,there]
      · rw [twice, Finset.card_pair apart]
    obtain ⟨a,pick,hit⟩ := selectedMember inCover
    have occurs : a ∈ Reads sides v := by simp [Reads,hit]
    rw [reads] at occurs
    simp only [Finset.mem_insert, Finset.mem_singleton] at occurs
    rcases occurs with eq | eq
    · exact eq ▸ pick
    · exact (missing (selectedSubset a pick (eq.symm ▸ blocker))).elim
  have chooseLeft := forces p x (i,true) s sOther.symm pHere pThere xThere pReads
    (includes (by simp [omitted]) ha) (excludes cx (by simp [blocked]))
  have chooseRight := forces q y (i,false) t tOther.symm qHere qThere yThere qReads
    (includes (by simp [omitted]) hb) (excludes cy (by simp [blocked]))
  exact Finset.disjoint_left.mp separate
    (show i ∈ L by simpa [chosen] using chooseLeft)
    (show i ∈ R by simpa [chosen] using chooseRight)

end PlaneCoverReadSets

#print axioms PlaneCoverReadSets.noOpposingSidesWithTwoBlockers
