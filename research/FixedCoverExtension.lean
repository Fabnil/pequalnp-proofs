import BridgeRows

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF boardEmbedding incident perfect_iff_unique)

/-- The enlarged board has exactly the original choices and fixed flags on its
added rows. -/
structure FixedCoverExtension (B D : Finset Triple) where
  included : B ⊆ D
  fixed : ↥D → Bool
  covers_iff : ∀ flags, Satisfies flags (perfectCNF D) ↔
    Satisfies (flags ∘ boardEmbedding included) (perfectCNF B) ∧
      ∀ t : ↥D, t.val ∉ B → flags t = fixed t

namespace FixedCoverExtension

variable {A B D : Finset Triple}

def restrict (E : FixedCoverExtension B D) (flags : ↥D → Bool) : ↥B → Bool :=
  flags ∘ boardEmbedding E.included

noncomputable def extend (E : FixedCoverExtension B D) (flags : ↥B → Bool) (t : ↥D) : Bool := by
  classical
  exact if h : t.val ∈ B then flags ⟨t.val,h⟩ else E.fixed t

@[simp] theorem restrict_extend (E : FixedCoverExtension B D) (flags : ↥B → Bool) :
    E.restrict (E.extend flags) = flags := by
  funext t
  change (if h : t.val ∈ B then flags ⟨t.val,h⟩ else E.fixed (boardEmbedding E.included t)) = flags t
  exact dite_eq_left t.property

theorem extend_satisfies (E : FixedCoverExtension B D) {flags : ↥B → Bool}
    (valid : Satisfies flags (perfectCNF B)) : Satisfies (E.extend flags) (perfectCNF D) := by
  apply (E.covers_iff _).mpr
  refine ⟨?_,?_⟩
  · change Satisfies (E.restrict (E.extend flags)) (perfectCNF B)
    rw [restrict_extend]
    exact valid
  · intro t outside
    simp only [extend, dite_eq_right outside]

theorem restrict_satisfies (E : FixedCoverExtension B D) {flags : ↥D → Bool}
    (valid : Satisfies flags (perfectCNF D)) : Satisfies (E.restrict flags) (perfectCNF B) :=
  ((E.covers_iff flags).mp valid).1

theorem satisfiable (E : FixedCoverExtension B D) (possible : Satisfiable (perfectCNF B)) :
    Satisfiable (perfectCNF D) := by
  obtain ⟨flags,valid⟩ := possible
  exact ⟨E.extend flags,E.extend_satisfies valid⟩

noncomputable def trans (E : FixedCoverExtension B A) (F : FixedCoverExtension A D) :
    FixedCoverExtension B D := by
  classical
  let fixed (t : ↥D) := if h : t.val ∈ A then E.fixed ⟨t.val,h⟩ else F.fixed t
  refine ⟨E.included.trans F.included,fixed,?_⟩
  intro flags
  constructor
  · intro valid
    obtain ⟨middle,outer⟩ := (F.covers_iff flags).mp valid
    obtain ⟨inner,defaults⟩ := (E.covers_iff (F.restrict flags)).mp middle
    refine ⟨inner,?_⟩
    intro t outside
    by_cases mid : t.val ∈ A
    · have h := defaults ⟨t.val,mid⟩ outside
      change flags (boardEmbedding F.included ⟨t.val,mid⟩) = E.fixed ⟨t.val,mid⟩ at h
      rw [show boardEmbedding F.included ⟨t.val,mid⟩ = t from Subtype.ext rfl] at h
      simpa only [fixed,dite_eq_left mid] using h
    · simpa only [fixed,dite_eq_right mid] using outer t mid
  · rintro ⟨inner,defaults⟩
    apply (F.covers_iff flags).mpr
    refine ⟨(E.covers_iff (F.restrict flags)).mpr ⟨inner,?_⟩,?_⟩
    · intro t outside
      have h := defaults (boardEmbedding F.included t) outside
      change F.restrict flags t = fixed (boardEmbedding F.included t) at h
      have member : (boardEmbedding F.included t).val ∈ A := t.property
      simp only [fixed,dite_eq_left member] at h
      exact h.trans (congrArg E.fixed (Subtype.ext rfl))
    · intro t outside
      have h := defaults t (fun hit => outside (E.included hit))
      simpa only [fixed,dite_eq_right outside] using h

/-- Rows with labels disjoint from all other rows must be selected. -/
def isolated (included : B ⊆ D)
    (isolatedRow : ∀ t : ↥D, t.val ∉ B → ∀ (i : Fin 3) (u : ↥D), u.val i=t.val i → u=t) :
    FixedCoverExtension B D where
  included := included
  fixed := fun _ => true
  covers_iff := by
    classical
    intro flags
    have old_if_hit {i : Fin 3} {j : ℕ} (occurs : incident B (i,j)) (t : ↥D)
        (label : t.val i = j) : t.val ∈ B := by
      by_contra outside
      obtain ⟨r,member,coord⟩ := occurs
      have equal := isolatedRow t outside i (boardEmbedding included ⟨r,member⟩) (coord.trans label.symm)
      exact outside (congrArg (fun u : ↥D => u.val) equal ▸ member)
    constructor
    · intro valid
      refine ⟨(perfect_iff_unique _ _).mpr ?_,?_⟩
      · intro i j occurs
        obtain ⟨r,mem,coord⟩ := occurs
        obtain ⟨t,matchT,only⟩ := (perfect_iff_unique D flags).mp valid i j ⟨r,included mem,coord⟩
        let tOld : ↥B := ⟨t.val,old_if_hit ⟨r,mem,coord⟩ t matchT.1⟩
        refine ⟨tOld,matchT,?_⟩
        intro u hit
        exact Subtype.ext (congrArg (fun a : ↥D => a.val) (only (boardEmbedding included u) hit))
      · intro t outside
        obtain ⟨u,hit,_⟩ := (perfect_iff_unique D flags).mp valid 0 (t.val 0) ⟨t.val,t.property,rfl⟩
        exact isolatedRow t outside 0 u hit.1 ▸ hit.2
    · rintro ⟨valid,defaults⟩
      apply (perfect_iff_unique D flags).mpr
      rintro i j ⟨r,mem,coord⟩
      by_cases old : r ∈ B
      · have occurs : incident B (i,j) := ⟨r,old,coord⟩
        obtain ⟨t,hit,only⟩ := (perfect_iff_unique B _).mp valid i j occurs
        refine ⟨boardEmbedding included t,hit,?_⟩
        intro u hitU
        let uOld : ↥B := ⟨u.val,old_if_hit occurs u hitU.1⟩
        exact Subtype.ext (congrArg (fun a : ↥B => a.val) (only uOld hitU))
      · let rNew : ↥D := ⟨r,mem⟩
        exact ⟨rNew,⟨coord,defaults rNew old⟩,
          fun u hit => isolatedRow rNew old i u (hit.1.trans coord.symm)⟩

noncomputable def bridge (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ k, incident B (port k)) : FixedCoverExtension B (extendBoard B port) := by
  classical
  let fixed (t : ↥(extendBoard B port)) := decide (t.val ∈ forcedRows B c)
  have yes (k : Fin (c+1)) : fixed (forcedVar B port k) = true :=
    decide_eq_true ((mem_forcedRows B).mpr ⟨k,rfl⟩)
  have no (k : Fin c) : fixed (connectorVar B port k) = false := by
    apply decide_eq_false
    intro mem
    obtain ⟨j,eq⟩ := (mem_forcedRows B).mp mem
    exact connectorRow_ne_forcedRow B port k j.val eq
  refine ⟨old_subset_extend B port,fixed,?_⟩
  intro flags
  rw [satisfies_extendBoard_iff B port occurs]
  change (Satisfies (restrictFlags B port flags) (perfectCNF B) ∧ _) ↔
    (Satisfies (restrictFlags B port flags) (perfectCNF B) ∧ _)
  constructor
  · rintro ⟨valid,forced,absent⟩
    refine ⟨valid,?_⟩
    intro t outside
    rcases (mem_extendBoard B port).mp t.property with old | ⟨k,eq⟩ | ⟨k,eq⟩
    · exact (outside old).elim
    · have same : t = forcedVar B port k := Subtype.ext eq
      exact same.symm ▸ (forced k).trans (yes k).symm
    · have same : t = connectorVar B port k := Subtype.ext eq
      exact same.symm ▸ (absent k).trans (no k).symm
  · rintro ⟨valid,defaults⟩
    exact ⟨valid,
      fun k => (defaults (forcedVar B port k) (forcedRow_not_mem B k.val)).trans (yes k),
      fun k => (defaults (connectorVar B port k) (connectorRow_not_mem B port k)).trans (no k)⟩

end FixedCoverExtension

end PEqualNP.ResolutionCover.ConnectedGap
