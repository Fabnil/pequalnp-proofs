import Mathlib

namespace BasinAttractor

open Relation

/-- The closure of a certificate under vertices with a forced continuation into it. -/
inductive Forced {V : Type*} (edge : V → V → Prop) (seed : V → Prop) : V → Prop where
  | present {v : V} (inSeed : seed v) : Forced edge seed v
  | all_successors {v : V} (hasStep : ∃ w, edge v w)
      (above : ∀ w, edge v w → Forced edge seed w) : Forced edge seed v

/-- A selector chooses an outgoing arc at every non-sink. -/
def Legal {V : Type*} (edge : V → V → Prop) (next : V → Option V) : Prop :=
  (∀ v, (∃ w, edge v w) → next v ≠ none) ∧
  (∀ v w, next v = some w → edge v w)

def Arc {V : Type*} (next : V → Option V) (v w : V) : Prop :=
  next v = some w

theorem reaches_for_every_selection {V : Type*} {edge : V → V → Prop} {seed : V → Prop}
    {next : V → Option V} (legal : Legal edge next) {v : V} (forced : Forced edge seed v) :
    ∃ w, seed w ∧ ReflTransGen (Arc next) v w := by
  induction forced with
  | @present v hv => exact ⟨v, hv, ReflTransGen.refl⟩
  | @all_successors v outgoing _ reaches =>
    cases h : next v with
    | none => exact (legal.1 v outgoing h).elim
    | some w =>
      obtain ⟨target, root, path⟩ := reaches w (legal.2 v w h)
      exact ⟨target, root, path.head h⟩

/-- Keep all prescribed choices inside the attractor and make the outside closed. -/
theorem outside_selection {V : Type*} (edge : V → V → Prop) (seed : V → Prop)
    (old : V → Option V) (legal : Legal edge old) :
    ∃ next, Legal edge next ∧
      (∀ v, Forced edge seed v → next v = old v) ∧
      (∀ v w, ¬Forced edge seed v → Arc next v w → ¬Forced edge seed w) := by
  classical
  have outsideStep (v : V) (outside : ¬Forced edge seed v) (hasStep : ∃ w, edge v w) :
      ∃ w, edge v w ∧ ¬Forced edge seed w := by
    by_contra noStep
    apply outside
    refine Forced.all_successors hasStep (fun w step => ?_)
    by_contra outsideW
    exact noStep ⟨w, step, outsideW⟩
  let next (v : V) : Option V :=
    if inside : Forced edge seed v then old v
    else if outgoing : ∃ w, edge v w then some (Classical.choose (outsideStep v inside outgoing))
    else none
  have staysOutside (v w : V) (outside : ¬Forced edge seed v) (step : Arc next v w) :
      edge v w ∧ ¬Forced edge seed w := by
    by_cases outgoing : ∃ u, edge v u
    · have target : Classical.choose (outsideStep v outside outgoing) = w := by
        simpa [Arc, next, outside, outgoing] using step
      exact target ▸ Classical.choose_spec (outsideStep v outside outgoing)
    · simp [Arc, next, outside, outgoing] at step
  refine ⟨next, ⟨?_, ?_⟩, ?_, fun v w hv hw => (staysOutside v w hv hw).2⟩
  · intro v outgoing
    by_cases inside : Forced edge seed v
    · simpa [next, inside] using legal.1 v outgoing
    · simp [next, inside, outgoing]
  · intro v w step
    by_cases inside : Forced edge seed v
    · exact legal.2 v w (by simpa [next, inside] using step)
    · exact (staysOutside v w inside step).1
  · intro v inside
    simp [next, inside]

theorem forced_iff_every_selection {V : Type*} {edge : V → V → Prop} {seed : V → Prop}
    {old : V → Option V} (legalOld : Legal edge old) (v : V) :
    Forced edge seed v ↔
      ∀ next, Legal edge next → ∃ w, seed w ∧ ReflTransGen (Arc next) v w := by
  constructor
  · exact fun forced _ legal => reaches_for_every_selection legal forced
  · intro universal
    by_contra outside
    obtain ⟨next, legal, _, closed⟩ := outside_selection edge seed old legalOld
    obtain ⟨target, hit, path⟩ := universal next legal
    have remainsOutside {w : V} (route : ReflTransGen (Arc next) v w) :
        ¬Forced edge seed w := by
      induction route with
      | refl => exact outside
      | tail _ step previous => exact closed _ _ previous step
    exact remainsOutside path (Forced.present hit)

end BasinAttractor

#print axioms BasinAttractor.reaches_for_every_selection
#print axioms BasinAttractor.outside_selection
#print axioms BasinAttractor.forced_iff_every_selection
