import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fin.Basic

namespace PEqualNP.ResolutionCover.OrderedCutEnvelope

variable {X Y : Type} {L : ℕ}

/-- A cut for a sequence of total deterministic updates. -/
structure IsCut {S : Type} (step : Fin L → S → S) (starts forbidden : S → Bool)
    (cut : Fin (L + 1) → S → Bool) : Prop where
  accepts : ∀ q, starts q = true → cut 0 q = true
  rejects : ∀ q, forbidden q = true → cut (Fin.last L) q = false
  follows : ∀ i q, cut i.castSucc q = true → cut i.succ (step i q) = true

def project (e : Fin (L + 1) → Y → X) (cut : Fin (L + 1) → X → Bool) :
    Fin (L + 1) → Y → Bool :=
  fun t y => cut t (e t y)

theorem project_valid {stepX : Fin L → X → X} {stepY : Fin L → Y → Y}
    {starts forbidden : X → Bool} {e : Fin (L + 1) → Y → X}
    (commute : ∀ i y, stepX i (e i.castSucc y) = e i.succ (stepY i y))
    {cut : Fin (L + 1) → X → Bool} (valid : IsCut stepX starts forbidden cut) :
    IsCut stepY (starts ∘ e 0) (forbidden ∘ e (Fin.last L)) (project e cut) := by
  constructor
  · exact fun y yes => valid.accepts (e 0 y) yes
  · exact fun y yes => valid.rejects (e (Fin.last L) y) yes
  · intro i y yes
    change cut i.succ (e i.succ (stepY i y)) = true
    rw [← commute]
    exact valid.follows i (e i.castSucc y) yes

/-- States outside the envelope have false labels. -/
noncomputable def lift (e : Fin (L + 1) → Y → X) (cut : Fin (L + 1) → Y → Bool) :
    Fin (L + 1) → X → Bool := by
  classical
  exact fun t q => decide (∃ y, e t y = q ∧ cut t y = true)

theorem project_lift {e : Fin (L + 1) → Y → X}
    (injective : ∀ t, Function.Injective (e t)) (cut : Fin (L + 1) → Y → Bool) :
    project e (lift e cut) = cut := by
  classical
  funext t y
  change decide (∃ z, e t z = e t y ∧ cut t z = true) = cut t y
  cases h : cut t y
  · apply decide_eq_false
    rintro ⟨z, equal, yes⟩
    have eq := injective t equal
    subst z
    rw [h] at yes
    exact Bool.noConfusion yes
  · exact decide_eq_true ⟨y, rfl, h⟩

theorem lift_valid {stepX : Fin L → X → X} {stepY : Fin L → Y → Y}
    {starts forbidden : X → Bool} {e : Fin (L + 1) → Y → X}
    (commute : ∀ i y, stepX i (e i.castSucc y) = e i.succ (stepY i y))
    (inside : ∀ q, starts q = true → ∃ y, e 0 y = q)
    {cut : Fin (L + 1) → Y → Bool}
    (valid : IsCut stepY (starts ∘ e 0) (forbidden ∘ e (Fin.last L)) cut) :
    IsCut stepX starts forbidden (lift e cut) := by
  classical
  constructor
  · intro q yes
    obtain ⟨y, equal⟩ := inside q yes
    apply decide_eq_true
    refine ⟨y, equal, valid.accepts y ?_⟩
    change starts (e 0 y) = true
    rwa [equal]
  · intro q forbiddenQ
    apply decide_eq_false
    rintro ⟨y, equal, yes⟩
    have no := valid.rejects y (show forbidden (e (Fin.last L) y) = true by rwa [equal])
    rw [no] at yes
    exact Bool.noConfusion yes
  · intro i q yes
    have seen : ∃ y, e i.castSucc y = q ∧ cut i.castSucc y = true :=
      of_decide_eq_true yes
    obtain ⟨y, equal, yesY⟩ := seen
    apply decide_eq_true
    refine ⟨stepY i y, ?_, valid.follows i y yesY⟩
    rw [← commute, equal]

/-- Exactly the same probe values occur in cuts on the two state sets. -/
theorem probe_value_iff {stepX : Fin L → X → X} {stepY : Fin L → Y → Y}
    {starts forbidden : X → Bool} {e : Fin (L + 1) → Y → X}
    (commute : ∀ i y, stepX i (e i.castSucc y) = e i.succ (stepY i y))
    (injective : ∀ t, Function.Injective (e t))
    (inside : ∀ q, starts q = true → ∃ y, e 0 y = q)
    (t : Fin (L + 1)) (y : Y) (bit : Bool) :
    (∃ cut, IsCut stepX starts forbidden cut ∧ cut t (e t y) = bit) ↔
    (∃ cut, IsCut stepY (starts ∘ e 0) (forbidden ∘ e (Fin.last L)) cut ∧ cut t y = bit) := by
  constructor
  · rintro ⟨cut, valid, value⟩
    exact ⟨project e cut, project_valid commute valid, value⟩
  · rintro ⟨cut, valid, value⟩
    refine ⟨lift e cut, lift_valid commute inside valid, ?_⟩
    change project e (lift e cut) t y = bit
    rw [project_lift injective, value]

end PEqualNP.ResolutionCover.OrderedCutEnvelope
