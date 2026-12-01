import ResolutionPathInterpolation
import Mathlib.Data.Set.Lattice.Indexed

namespace PEqualNP.ProofComplexity.PathInterpolation

open scoped Classical

variable {V : Type} [DecidableEq V] {F : ℕ → Set (Clause V)} {s : ℕ}

def prefixClauses (F : ℕ → Set (Clause V)) (k : ℕ) : Set (Clause V) :=
  {C | ∃ i < k, C ∈ F i}

def suffixClauses (F : ℕ → Set (Clause V)) (k : ℕ) : Set (Clause V) :=
  {C | ∃ i, k ≤ i ∧ C ∈ F i}

omit [DecidableEq V] in
private theorem prefix_step (F : ℕ → Set (Clause V)) (k : ℕ) :
    prefixClauses F k ∪ F k = prefixClauses F (k+1) := by
  ext C
  constructor
  · rintro (⟨i,before,mem⟩ | mem)
    · exact ⟨i,by omega,mem⟩
    · exact ⟨k,by omega,mem⟩
  · rintro ⟨i,before,mem⟩
    by_cases atK : i = k
    · exact Or.inr (atK ▸ mem)
    · exact Or.inl ⟨i,by omega,mem⟩

omit [DecidableEq V] in
private theorem suffix_step (F : ℕ → Set (Clause V)) (k : ℕ) :
    F k ∪ suffixClauses F (k+1) = suffixClauses F k := by
  ext C
  constructor
  · rintro (mem | ⟨i,after,mem⟩)
    · exact ⟨k,le_rfl,mem⟩
    · exact ⟨i,by omega,mem⟩
  · rintro ⟨i,after,mem⟩
    by_cases atK : i = k
    · exact Or.inl (atK ▸ mem)
    · exact Or.inr ⟨i,by omega,mem⟩

/-- An indexed partition of one fixed resolution trace. The block of an axiom
is fixed before any interpolation cut is selected. -/
structure Tape (F : ℕ → Set (Clause V)) (s : ℕ) where
  trace : Trace (⋃ k, F k) ∅ ∅ s
  block : Fin s → ℕ
  axiomBlock : ∀ g, trace.rule g = .axiomA → trace.clause g ∈ F (block g)

namespace Tape

variable (D : Tape F s)

private theorem axiom_or_resolve (g : Fin s) : D.trace.rule g = .axiomA ∨
    ∃ (v : V) (a b : Fin g.val), D.trace.rule g = .resolve v a b := by
  have valid := D.trace.valid g
  cases source : D.trace.rule g with
  | axiomA => exact Or.inl rfl
  | axiomT => rw [source] at valid; exact False.elim valid
  | axiomB => rw [source] at valid; exact False.elim valid
  | resolve v a b => exact Or.inr ⟨v,a,b,rfl⟩

private def windowRule (k : ℕ) (g : Fin s) : Rule V g.val :=
  match D.trace.rule g with
  | .resolve v a b => .resolve v a b
  | _ => if D.block g < k then .axiomA else if D.block g = k then .axiomT else .axiomB

def window (k : ℕ) : Trace (prefixClauses F k) (F k) (suffixClauses F (k+1)) s where
  clause := D.trace.clause
  rule := D.windowRule k
  valid g := by
    rcases D.axiom_or_resolve g with source | ⟨v,a,b,source⟩
    · have mem := D.axiomBlock g source
      by_cases before : D.block g < k
      · simpa only [windowRule,source,ite_eq_left before,Rule.Valid] using
          (show D.trace.clause g ∈ prefixClauses F k from ⟨D.block g,before,mem⟩)
      · by_cases equal : D.block g = k
        · rw [windowRule,source,ite_eq_right before,ite_eq_left equal,Rule.Valid]
          simpa only [equal] using mem
        · simpa only [windowRule,source,ite_eq_right before,ite_eq_right equal,Rule.Valid] using
            (show D.trace.clause g ∈ suffixClauses F (k+1) from ⟨D.block g,by omega,mem⟩)
    · have valid := D.trace.valid g
      rw [source] at valid
      simpa only [windowRule,source,Rule.Valid] using valid

private def atCut (k : ℕ) (moved : Bool) := if moved then k+1 else k

private def cutLocal (F : ℕ → Set (Clause V)) (k : ℕ) : Set V :=
  occurs (prefixClauses F k) \ occurs (suffixClauses F k)

omit [DecidableEq V] in
private theorem window_local (F : ℕ → Set (Clause V)) (k : ℕ) (moved : Bool) :
    localVars (prefixClauses F k) (F k) (suffixClauses F (k+1)) moved =
      cutLocal F (atCut k moved) := by
  cases moved <;> simp [localVars,atCut,cutLocal,prefix_step,suffix_step]

noncomputable def gateAt (k : ℕ) (g : Fin s) : LabelGate V g.val :=
  match D.trace.rule g with
  | .resolve v a b => .join (decide (v ∈ cutLocal F k)) a b
  | _ => if D.block g < k then
      .projection ((D.trace.clause g).filter fun l => l.1 ∉ cutLocal F k) else .truth

theorem window_gate (k : ℕ) (moved : Bool) (g : Fin s) :
    (D.window k).gate moved g = D.gateAt (atCut k moved) g := by
  rcases D.axiom_or_resolve g with source | ⟨v,a,b,source⟩
  · by_cases before : D.block g < k
    · have beforeNext : D.block g < k+1 := by omega
      cases moved <;> simp [Trace.gate,window,windowRule,source,gateAt,window_local,atCut,before,beforeNext]
    · by_cases equal : D.block g = k
      · cases moved <;> simp [Trace.gate,window,windowRule,source,gateAt,window_local,atCut,equal]
      · have pastNext : ¬ D.block g < k+1 := by omega
        cases moved <;> simp [Trace.gate,window,windowRule,source,gateAt,atCut,before,equal,pastNext]
  · simp [Trace.gate,window,windowRule,source,gateAt,window_local]

/-- The label at a cut is always evaluated on the same proof tape. -/
def labelAt (k : ℕ) (x : V → Bool) (g : Fin s) : Prop := (D.window k).label false x g

theorem labelAt_eq_def (k : ℕ) (x : V → Bool) (g : Fin s) :
    D.labelAt k x g ↔ match D.gateAt k g with
      | .truth => True
      | .projection C => ClauseSat x C
      | .join any a b =>
        if any then D.labelAt k x (parent g a) ∨ D.labelAt k x (parent g b)
        else D.labelAt k x (parent g a) ∧ D.labelAt k x (parent g b) := by
  unfold labelAt
  rw [Trace.label.eq_def (D.window k) false x g,D.window_gate k false g,show atCut k false = k from rfl]
  exact Iff.rfl

theorem adjacent_output {g : Fin s} (empty : D.trace.clause g = ∅) (k : ℕ) (x : V → Bool)
    (satisfies : Satisfies x (F k)) (atCut : D.labelAt k x g) : D.labelAt (k+1) x g := by
  have same (i : Fin s) : (D.window k).gate true i = (D.window (k+1)).gate false i :=
    (D.window_gate k true i).trans (D.window_gate (k+1) false i).symm
  apply ((D.window k).label_congr (D.window (k+1)) same x g).mp
  exact (D.window k).adjacent_output empty x satisfies atCut

private theorem projection_source {g : Fin s} {k : ℕ} {C : Clause V}
    (projection : D.gateAt k g = .projection C) :
    D.trace.rule g = .axiomA ∧ D.block g < k ∧
      ∀ l ∈ C, l ∈ D.trace.clause g ∧ l.1 ∉ cutLocal F k := by
  rcases D.axiom_or_resolve g with source | ⟨v,a,b,source⟩
  · by_cases before : D.block g < k
    · simp only [gateAt,source,ite_eq_left before,LabelGate.projection.injEq] at projection
      exact ⟨source,before,fun l mem => Finset.mem_filter.mp (projection ▸ mem)⟩
    · simp [gateAt,source,before] at projection
  · simp [gateAt,source] at projection

theorem projection_card_le {g : Fin s} {k : ℕ} {C : Clause V}
    (form : D.gateAt k g = .projection C) : C.card ≤ (D.trace.clause g).card :=
  Finset.card_le_card fun l mem => ((D.projection_source form).2.2 l mem).1

theorem projection_card_le_of_block_width {w : ℕ} {g : Fin s} {k : ℕ} {C : Clause V}
    (width : ∀ i C', C' ∈ F i → C'.card ≤ w) (form : D.gateAt k g = .projection C) : C.card ≤ w :=
  (D.projection_card_le form).trans (width _ _ (D.axiomBlock g (D.projection_source form).1))

private theorem projection_shared {g : Fin s} {k : ℕ} {C : Clause V}
    (projection : D.gateAt k g = .projection C) {l : Literal V} (mem : l ∈ C) :
    l.1 ∈ occurs (prefixClauses F k) ∩ occurs (suffixClauses F k) := by
  obtain ⟨source,before,orig⟩ := D.projection_source projection
  obtain ⟨literal,kept⟩ := orig l mem
  have left : l.1 ∈ occurs (prefixClauses F k) :=
    ⟨D.trace.clause g,⟨D.block g,before,D.axiomBlock g source⟩,l.2,literal⟩
  exact ⟨left,by_contradiction (fun right => kept ⟨left,right⟩)⟩

/-- Inputs away from the variables shared by the two parts cannot affect a label. -/
theorem labelAt_congrOn (k : ℕ) {x y : V → Bool}
    (agrees : Set.EqOn x y (occurs (prefixClauses F k) ∩ occurs (suffixClauses F k)))
    (g : Fin s) : D.labelAt k x g ↔ D.labelAt k y g := by
  refine Trace.fin_induction (P:=fun j => D.labelAt k x j ↔ D.labelAt k y j) ?_ g
  intro i earlier
  rw [D.labelAt_eq_def k x i,D.labelAt_eq_def k y i]
  cases form : D.gateAt k i with
  | truth => rfl
  | projection C =>
    constructor <;> rintro ⟨l,mem,value⟩
    · exact ⟨l,mem,(agrees (D.projection_shared form mem)).symm.trans value⟩
    · exact ⟨l,mem,(agrees (D.projection_shared form mem)).trans value⟩
  | join useOr a b =>
    have left := earlier (parent i a) a.isLt
    have right := earlier (parent i b) b.isLt
    cases useOr <;> simp [left,right]

theorem labelAt_zero (x : V → Bool) (g : Fin s) : D.labelAt 0 x g := by
  refine Trace.fin_induction (P:=fun j => D.labelAt 0 x j) ?_ g
  intro i earlier
  rw [D.labelAt_eq_def]
  rcases D.axiom_or_resolve i with source | ⟨v,a,b,source⟩
  · simp [gateAt,source]
  · simp only [gateAt,source]
    have left := earlier (parent i a) a.isLt
    have right := earlier (parent i b) b.isLt
    split <;> simp [left,right]

theorem not_labelAt_of_suffix_empty (k : ℕ) (empty : suffixClauses F k = ∅)
    (x : V → Bool) (g : Fin s) : ¬ D.labelAt k x g := by
  refine Trace.fin_induction (P:=fun j => ¬ D.labelAt k x j) ?_ g
  intro i earlier
  rw [D.labelAt_eq_def]
  rcases D.axiom_or_resolve i with source | ⟨v,a,b,source⟩
  · have mem := D.axiomBlock i source
    have before : D.block i < k := by
      by_contra tooLate
      have inSuffix : D.trace.clause i ∈ suffixClauses F k := ⟨D.block i,by omega,mem⟩
      simp [empty] at inSuffix
    simp only [gateAt,source,ite_eq_left before]
    rintro ⟨l,memProj,_⟩
    have shared := D.projection_shared (g:=i) (k:=k) (by simp [gateAt,source,before]) memProj
    obtain ⟨C,memC,_⟩ := shared.2
    simp [empty] at memC
  · simp only [gateAt,source]
    have left := earlier (parent i a) a.isLt
    have right := earlier (parent i b) b.isLt
    split <;> simp [left,right]

end Tape

end PEqualNP.ProofComplexity.PathInterpolation
