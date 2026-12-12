import Mathlib

namespace PairedImplicationPaths

structure RawLiteral (ι : Type*) where
  block : ι
  side : Bool
  sign : Bool

namespace RawLiteral

def dual (u : RawLiteral ι) : RawLiteral ι := ⟨u.block, u.side, !u.sign⟩

def across (u : RawLiteral ι) (b : Bool) : RawLiteral ι :=
  ⟨u.block, !u.side, xor u.sign b⟩

@[simp] theorem dual_block (u : RawLiteral ι) : u.dual.block = u.block := rfl

@[simp] theorem across_block (u : RawLiteral ι) (b : Bool) : (u.across b).block = u.block := rfl

@[simp] theorem dual_side (u : RawLiteral ι) : u.dual.side = u.side := by
  cases u with | mk i s b => cases s <;> rfl

@[simp] theorem across_side (u : RawLiteral ι) (b : Bool) : (u.across b).side = !u.side := rfl

@[simp] theorem dual_dual (u : RawLiteral ι) : u.dual.dual = u := by
  cases u with | mk i s b => cases s <;> cases b <;> rfl

@[simp] theorem across_dual_across (u : RawLiteral ι) (b : Bool) :
    (u.across b).dual.across b = u.dual := by
  cases u with | mk i s t => cases s <;> cases t <;> cases b <;> rfl

theorem eq_or_eq_dual {u v : RawLiteral ι} (hb : u.block = v.block) (hs : u.side = v.side) :
    u = v ∨ u = v.dual := by
  rcases u with ⟨i,s,b⟩
  rcases v with ⟨j,t,c⟩
  simp only at hb hs
  subst j
  subst t
  cases b <;> cases c <;> first | exact Or.inl rfl | exact Or.inr rfl

end RawLiteral

variable {ι : Type*} [DecidableEq ι]

abbrev Support (ι : Type*) := Finset (ι × Bool)

def Agree (p : ι → Bool) (S : Support ι) : Prop := ∀ i b, (i,b) ∈ S → p i = b

def Consistent (S : Support ι) : Prop := ∃ p, Agree p S

omit [DecidableEq ι] in
theorem consistent_mono {S T : Support ι} (h : S ⊆ T) : Consistent T → Consistent S := by
  rintro ⟨p, hp⟩
  exact ⟨p, fun i b hb => hp i b (h hb)⟩

omit [DecidableEq ι] in
theorem opposite_not_mem {S : Support ι} (h : Consistent S) {i : ι} {b : Bool}
    (hmem : (i,b) ∈ S) : (i,!b) ∉ S := by
  intro hother
  obtain ⟨p, hp⟩ := h
  have he := (hp i b hmem).symm.trans (hp i (!b) hother)
  cases b <;> cases he

theorem consistent_insert {S : Support ι} (h : Consistent S) {i : ι} {b : Bool}
    (hnot : (i,!b) ∉ S) : Consistent (insert (i,b) S) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨fun j => if j=i then b else p j, ?_⟩
  intro j c hc
  rcases Finset.mem_insert.mp hc with hEq | hOld
  · simp only [Prod.mk.injEq] at hEq
    simp [hEq.1, hEq.2]
  · by_cases hji : j=i
    · subst j
      have hbc : c=b := by
        by_contra hne
        have he : c = !b := by cases b <;> cases c <;> simp_all
        exact hnot (he ▸ hOld)
      simp [hbc]
    · simpa [hji] using hp j c hOld

inductive Route (E : RawLiteral ι → RawLiteral ι → Prop) :
    RawLiteral ι → RawLiteral ι → Support ι → Prop where
  | refl (u) : Route E u u ∅
  | fixed {u v w S} : E u v → Route E v w S → Route E u w S
  | switched {u w b S} : Route E (u.across b) w S → Route E u w (insert (u.block,b) S)

namespace Route

variable {E : RawLiteral ι → RawLiteral ι → Prop}

theorem append {u v w : RawLiteral ι} {S T : Support ι}
    (P : Route E u v S) (Q : Route E v w T) : Route E u w (S ∪ T) := by
  induction P with
  | refl => simpa using Q
  | fixed e _ ih => exact .fixed e (ih Q)
  | switched tail ih =>
    rw [Finset.insert_union]
    exact .switched (ih Q)

def Skew (E : RawLiteral ι → RawLiteral ι → Prop) : Prop :=
  ∀ u v, E u v → E v.dual u.dual

theorem reverseDual (hE : Skew E) {u v : RawLiteral ι} {S : Support ι} (P : Route E u v S) :
    Route E v.dual u.dual S := by
  induction P with
  | refl => exact .refl _
  | @fixed u v w S e tail ih =>
    have one : Route E v.dual u.dual ∅ := .fixed (hE u v e) (.refl _)
    simpa using ih.append one
  | @switched u w b S tail ih =>
    have finish : Route E ((u.across b).dual.across b) u.dual ∅ := by
      rw [RawLiteral.across_dual_across]
      exact .refl _
    have one : Route E (u.across b).dual u.dual {(u.block,b)} := by
      simpa using Route.switched finish
    simpa [Finset.union_comm] using ih.append one

def Visits (E : RawLiteral ι → RawLiteral ι → Prop) (u v : RawLiteral ι)
    (S : Support ι) (r : RawLiteral ι) : Prop :=
  ∃ P Q : Support ι, P ⊆ S ∧ Q ⊆ S ∧ Route E u r P ∧ Route E r v Q

theorem visits_or_dual_of_control {u v r : RawLiteral ι} {S : Support ι} {b : Bool}
    (Q : Route E u v S) (hm : (r.block,b) ∈ S) : Visits E u v S r ∨ Visits E u v S r.dual := by
  induction Q with
  | refl => simp at hm
  | @fixed u w v S e _ ih =>
    have lift (x) : Visits E w v S x → Visits E u v S x := by
      rintro ⟨P,Q,hP,hQ,p,q⟩
      exact ⟨P,Q,hP,hQ,.fixed e p,q⟩
    exact (ih hm).imp (lift _) (lift _)
  | @switched u v c S tail ih =>
    rcases Finset.mem_insert.mp hm with he | hm
    · have hb : u.block = r.block := (congrArg Prod.fst he).symm
      have hu : Visits E u v (insert (u.block,c) S) u :=
        ⟨∅, _, Finset.empty_subset _, Finset.Subset.rfl, .refl _, .switched tail⟩
      have hv : Visits E u v (insert (u.block,c) S) (u.across c) :=
        ⟨{(u.block,c)}, S, by simp, Finset.subset_insert _ _, .switched (.refl _), tail⟩
      by_cases hs : u.side = r.side
      · rcases RawLiteral.eq_or_eq_dual hb hs with h | h <;> simp_all
      · have hs' : (u.across c).side = r.side := by
          simp only [RawLiteral.across_side]
          cases hU : u.side <;> cases hR : r.side <;> simp_all
        rcases RawLiteral.eq_or_eq_dual (by simpa using hb) hs' with h | h <;> simp_all
    · have lift (x) : Visits E (u.across c) v S x →
          Visits E u v (insert (u.block,c) S) x := by
        rintro ⟨P,Q,hP,hQ,p,q⟩
        exact ⟨insert (u.block,c) P, Q, Finset.insert_subset_insert _ hP,
          hQ.trans (Finset.subset_insert _ _), .switched p, q⟩
      exact (ih hm).imp (lift _) (lift _)

private theorem uncrossTo (hE : Skew E) {a b c d : RawLiteral ι} {S T : Support ι}
    (P : Route E a b S) (Q : Route E c d T)
    (hS : Consistent S) (hT : Consistent T) :
    Consistent (S ∪ T) ∨
      ∃ U ⊆ S ∪ T, Consistent U ∧ (Route E a c.dual U ∨ Route E a d U) := by
  induction P with
  | refl => exact Or.inl (by simpa using hT)
  | fixed e _ ih =>
    rcases ih hS with h | ⟨U,hU,hc,ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨U,hU,hc,ht.imp (.fixed e) (.fixed e)⟩
  | @switched u w b' S tail ih =>
    have hin : (u.block,b') ∈ insert (u.block,b') S := Finset.mem_insert_self _ _
    have hPnot := opposite_not_mem hS hin
    have small : S ⊆ insert (u.block,b') S := Finset.subset_insert _ _
    by_cases hc : (u.block,!b') ∈ T
    · rcases Q.visits_or_dual_of_control hc with h | h
      · obtain ⟨P,Q,hP,hQ,p,q⟩ := h
        exact Or.inr ⟨Q,hQ.trans (Finset.subset_union_right), consistent_mono hQ hT,Or.inr q⟩
      · obtain ⟨P,Q,hP,hQ,p,q⟩ := h
        exact Or.inr ⟨P,hP.trans (Finset.subset_union_right), consistent_mono hP hT,
          Or.inl (by simpa using p.reverseDual hE)⟩
    · have hn : (u.block,!b') ∉ S ∪ T := by
        simpa only [Finset.mem_union, not_or] using And.intro (fun h => hPnot (small h)) hc
      rcases ih (consistent_mono small hS) with h | ⟨U,hU,hUok,hpaths⟩
      · exact Or.inl (by simpa [Finset.insert_union] using consistent_insert h hn)
      · have newSub : insert (u.block,b') U ⊆ insert (u.block,b') S ∪ T := by
          rw [Finset.insert_union]
          exact Finset.insert_subset_insert _ hU
        exact Or.inr ⟨_,newSub,consistent_insert hUok (fun h => hn (hU h)),
          hpaths.imp .switched .switched⟩

/-- If two implication walks cannot use one parity vector, there is a cross implication
    using a subset of their mode labels and consistent at every block. -/
theorem uncross (hE : Skew E) {a b c d : RawLiteral ι} {S T : Support ι}
    (P : Route E a b.dual S) (Q : Route E c d.dual T)
    (hS : Consistent S) (hT : Consistent T) :
    Consistent (S ∪ T) ∨
      ∃ U ⊆ S ∪ T, Consistent U ∧ (Route E a c.dual U ∨ Route E a d.dual U) :=
  uncrossTo hE P Q hS hT

end Route

namespace SwapSymmetric

def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

private theorem majority_two : ∀ a b c d : Bool,
    (a = d ∧ b = d) ∨ (a = d ∧ c = d) ∨ (b = d ∧ c = d) → majority a b c = d := by
  decide

private theorem majority_clause : ∀ a b c d e f s t : Bool,
    (a = s ∨ d = t) → (b = s ∨ e = t) → (c = s ∨ f = t) →
      majority a b c = s ∨ majority d e f = t := by decide

private theorem realize_units {M : (ι → Bool) → Prop}
    (hM : ∃ f, M f)
    (closed : ∀ f g h, M f → M g → M h → M (fun i => majority (f i) (g i) (h i)))
    (units : List (ι × Bool))
    (pairs : ∀ u ∈ units, ∀ v ∈ units, ∃ f, M f ∧ f u.1 = u.2 ∧ f v.1 = v.2) :
    ∃ f, M f ∧ ∀ u ∈ units, f u.1 = u.2 := by
  match units with
  | [] => simpa using hM
  | [a] =>
    obtain ⟨f,hf,ha,_⟩ := pairs a (by simp) a (by simp)
    refine ⟨f,hf,?_⟩
    simpa
  | [a,b] =>
    obtain ⟨f,hf,ha,hb⟩ := pairs a (by simp) b (by simp)
    refine ⟨f,hf,?_⟩
    simp [ha,hb]
  | a :: b :: c :: rest =>
    have sub₁ : ∀ x ∈ b::c::rest, x ∈ a::b::c::rest := by simp_all
    have sub₂ : ∀ x ∈ a::c::rest, x ∈ a::b::c::rest := by
      intro x hx
      simp only [List.mem_cons] at hx ⊢
      tauto
    have sub₃ : ∀ x ∈ a::b::rest, x ∈ a::b::c::rest := by
      intro x hx
      simp only [List.mem_cons] at hx ⊢
      tauto
    obtain ⟨f,hf,hfUnits⟩ := realize_units hM closed (b::c::rest)
      (fun u hu v hv => pairs u (sub₁ u hu) v (sub₁ v hv))
    obtain ⟨g,hg,hgUnits⟩ := realize_units hM closed (a::c::rest)
      (fun u hu v hv => pairs u (sub₂ u hu) v (sub₂ v hv))
    obtain ⟨h,hh,hhUnits⟩ := realize_units hM closed (a::b::rest)
      (fun u hu v hv => pairs u (sub₃ u hu) v (sub₃ v hv))
    refine ⟨_,closed f g h hf hg hh,?_⟩
    intro u hu
    apply majority_two
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | rfl | hu
    · exact Or.inr (Or.inr ⟨hgUnits u (by simp),hhUnits u (by simp)⟩)
    · exact Or.inr (Or.inl ⟨hfUnits u (by simp),hhUnits u (by simp)⟩)
    · exact Or.inl ⟨hfUnits u (by simp),hgUnits u (by simp)⟩
    · exact Or.inl ⟨hfUnits u (by simp [hu]),hgUnits u (by simp [hu])⟩
termination_by units.length

abbrev Formula (ι : Type*) := RawLiteral ι → RawLiteral ι → Prop

def Holds (P : Finset ι) (f : ι → Bool) (l : RawLiteral ι) : Prop :=
  (f l.block ^^ (l.side && decide (l.block ∈ P))) = l.sign

def Model (C : Formula ι) (P : Finset ι) (f : ι → Bool) : Prop :=
  ∀ l r, C l r → Holds P f l ∨ Holds P f r

def Symmetric (C : Formula ι) : Prop := ∀ l r, C l r → C (l.across false) (r.across false)

private theorem holds_inactive {P : Finset ι} {f : ι → Bool} {l : RawLiteral ι}
    (hl : l.block ∉ P) : Holds P f l ↔ f l.block = l.sign := by
  simp [Holds,hl]

private theorem holds_active_swap {P : Finset ι} {f : ι → Bool} {l : RawLiteral ι}
    (hl : l.block ∈ P) : Holds P f (l.across false) ↔ ¬ Holds P f l := by
  cases hs : l.side <;> cases ht : l.sign <;> cases hf : f l.block <;>
    simp [Holds,RawLiteral.across,hl,hs,ht,hf]

/-- A clause with one odd block acts only on its even endpoint once its swapped clause is used. -/
private theorem crossing_forces {C : Formula ι} {P : Finset ι} {f : ι → Bool}
    {l r : RawLiteral ι} (symm : Symmetric C) (hf : Model C P f)
    (hl : l.block ∈ P) (hr : r.block ∉ P) (hc : C l r ∨ C r l) :
    f r.block = r.sign := by
  have original : Holds P f l ∨ Holds P f r := hc.elim (hf l r) (fun h => (hf r l h).symm)
  have swapped : Holds P f (l.across false) ∨ Holds P f (r.across false) :=
    hc.elim (fun h => hf _ _ (symm _ _ h)) (fun h => (hf _ _ (symm _ _ h)).symm)
  rw [holds_inactive hr] at original
  have hr' : (r.across false).block ∉ P := by simpa using hr
  rw [holds_active_swap hl, holds_inactive hr'] at swapped
  have hs : (r.across false).sign = r.sign := by simp [RawLiteral.across]
  rw [RawLiteral.across_block,hs] at swapped
  by_cases h : Holds P f l
  · exact swapped.resolve_left (fun hn => hn h)
  · exact original.resolve_left h

private def Source (C : Formula ι) (P : Finset ι) (u : ι × Bool) (s : ι) : Prop :=
  ∃ l r, l.block = s ∧ r.block = u.1 ∧ r.sign = u.2 ∧
    s ∈ P ∧ u.1 ∉ P ∧ (C l r ∨ C r l)

private def Quiet (C : Formula ι) (P : Finset ι) (f : ι → Bool) : Prop :=
  ∀ l r, C l r → l.block ∉ P → r.block ∉ P → f l.block = l.sign ∨ f r.block = r.sign

/-- Full paired-XOR projection for a swap-symmetric binary formula follows from the all-odd
    phase and the phases with at most two odd blocks, including the all-even phase. -/
theorem full_of_small [Fintype ι] {C : Formula ι} (symm : Symmetric C)
    (allOdd : ∃ f, Model C Finset.univ f)
    (small : ∀ P : Finset ι, P.card ≤ 2 → ∃ f, Model C P f) :
    ∀ P : Finset ι, ∃ f, Model C P f := by
  classical
  intro P
  let units := (Finset.univ : Finset (ι × Bool)).filter (fun u => ∃ s, Source C P u s)
  have hQuiet₀ : ∃ f, Quiet C P f := by
    obtain ⟨f,hf⟩ := small ∅ (by simp)
    refine ⟨f,fun l r hc _ _ => ?_⟩
    simpa [Holds] using hf l r hc
  have hClosed : ∀ f g h, Quiet C P f → Quiet C P g → Quiet C P h →
      Quiet C P (fun i => majority (f i) (g i) (h i)) := by
    intro f g h hf hg hh l r hc hl hr
    exact majority_clause _ _ _ _ _ _ _ _ (hf l r hc hl hr) (hg l r hc hl hr) (hh l r hc hl hr)
  have hPairs : ∀ u ∈ units.toList, ∀ v ∈ units.toList,
      ∃ f, Quiet C P f ∧ f u.1 = u.2 ∧ f v.1 = v.2 := by
    intro u hu v hv
    obtain ⟨s,hs⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
    obtain ⟨l₁,r₁,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hs
    obtain ⟨l₂,r₂,j₁,j₂,j₃,j₄,j₅,j₆⟩ := ht
    have sub : ({s,t} : Finset ι) ⊆ P := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    obtain ⟨f,hf⟩ := small {s,t} Finset.card_le_two
    refine ⟨f,?_,?_,?_⟩
    · intro l r hc hl hr
      simpa [holds_inactive (fun h => hl (sub h)), holds_inactive (fun h => hr (sub h))] using hf l r hc
    · rw [← h₂,← h₃]
      exact crossing_forces symm hf (by simp [h₁]) (fun h => h₅ (h₂ ▸ sub h)) h₆
    · rw [← j₂,← j₃]
      exact crossing_forces symm hf (by simp [j₁]) (fun h => j₅ (j₂ ▸ sub h)) j₆
  obtain ⟨g,hg,hUnits⟩ := realize_units hQuiet₀ hClosed units.toList hPairs
  obtain ⟨f,hf⟩ := allOdd
  let w := fun i => if i∈P then f i else g i
  refine ⟨w,?_⟩
  intro l r hc
  by_cases hl : l.block ∈ P <;> by_cases hr : r.block ∈ P
  · simpa [Holds,w,hl,hr] using hf l r hc
  · have hR := hUnits (r.block,r.sign) (by
      apply Finset.mem_toList.mpr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,l.block,?_⟩
      exact ⟨l,r,rfl,rfl,rfl,hl,hr,Or.inl hc⟩)
    exact Or.inr (by simpa [Holds,w,hr] using hR)
  · have hL := hUnits (l.block,l.sign) (by
      apply Finset.mem_toList.mpr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,r.block,?_⟩
      exact ⟨r,l,rfl,rfl,rfl,hr,hl,Or.inr hc⟩)
    exact Or.inl (by simpa [Holds,w,hl] using hL)
  · simpa [Holds,w,hl,hr] using hg l r hc hl hr

end SwapSymmetric
end PairedImplicationPaths
