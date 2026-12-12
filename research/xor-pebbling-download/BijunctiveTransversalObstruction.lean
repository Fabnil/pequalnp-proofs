import Mathlib

namespace BijunctiveTransversalObstruction

abbrev Raw := Bool × Bool × Bool × Bool × Bool
abbrev Phase := Bool × Bool × Bool

def clauseFormula : Raw → Bool
  | (a, b, c, d, e) => (a || !b) && (a || e) && (!b || !c) && (!b || d) && (!c || !e)

def phase : Raw → Phase
  | (a, b, c, d, e) => (a ^^ b, a ^^ c, d ^^ e)

def majBit (a b c : Bool) : Bool :=
  if a = b then a else c

def maj : Raw → Raw → Raw → Raw
  | (a, b, c, d, e), (a', b', c', d', e'), (a'', b'', c'', d'', e'') =>
    (majBit a a' a'', majBit b b' b'', majBit c c' c'', majBit d d' d'', majBit e e' e'')

def world (n : ℕ) : Raw :=
  (n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4)

theorem full_image : ∀ p : Phase, ∃ w : Raw, clauseFormula w = true ∧ phase w = p := by
  decide

private def checkFiber (v w : Raw) : Bool :=
  !clauseFormula v || (phase v != phase w) || (v == w)

private theorem checked_singleton_fibers (v : Raw) :
    checkFiber v (world 5) = true ∧ checkFiber v (world 11) = true ∧
      checkFiber v (world 16) = true ∧ checkFiber v (world 24) = true ∧
      checkFiber v (world 27) = true := by
  rcases v with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem checked_valid {v w : Raw} (checked : checkFiber v w = true)
    (valid : clauseFormula v = true) (same : phase v = phase w) : v = w := by
  simpa [checkFiber, valid, same] using checked

theorem no_majority_closed_transversal (R : Set Raw)
    (subset : ∀ w ∈ R, clauseFormula w = true)
    (closed : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, maj x y z ∈ R)
    (onto : ∀ p, ∃ w ∈ R, phase w = p) :
    ∃ x ∈ R, ∃ y ∈ R, phase x = phase y ∧ x ≠ y := by
  have forced (w : Raw) (unique : ∀ v : Raw,
      clauseFormula v = true → phase v = phase w → v = w) : w ∈ R := by
    obtain ⟨v, hv, image⟩ := onto (phase w)
    simpa only [unique v (subset v hv) image] using hv
  have w5 := forced (world 5) (fun v => checked_valid (checked_singleton_fibers v).1)
  have w11 := forced (world 11) (fun v => checked_valid (checked_singleton_fibers v).2.1)
  have w16 := forced (world 16) (fun v => checked_valid (checked_singleton_fibers v).2.2.1)
  have w24 := forced (world 24) (fun v => checked_valid (checked_singleton_fibers v).2.2.2.1)
  have w27 := forced (world 27) (fun v => checked_valid (checked_singleton_fibers v).2.2.2.2)
  have w1 : world 1 ∈ R := closed (world 5) w5 (world 11) w11 (world 16) w16
  have w25 : world 25 ∈ R := closed (world 5) w5 (world 24) w24 (world 27) w27
  exact ⟨world 1, w1, world 25, w25, rfl, by decide⟩

abbrev DisjointRaw := Bool × Bool × Bool × Bool × Bool × Bool

def copyRoot : Raw → DisjointRaw
  | (a, b, c, d, e) => (a, b, a, c, d, e)

def forgetCopy : DisjointRaw → Raw
  | (a, b, _, c, d, e) => (a, b, c, d, e)

def disjointFormula : DisjointRaw → Bool
  | (a, b, a', c, d, e) => (a == a') && clauseFormula (a, b, c, d, e)

def disjointPhase : DisjointRaw → Phase
  | (a, b, a', c, d, e) => (a ^^ b, a' ^^ c, d ^^ e)

def disjointMaj : DisjointRaw → DisjointRaw → DisjointRaw → DisjointRaw
  | (a, b, u, c, d, e), (a', b', u', c', d', e'), (a'', b'', u'', c'', d'', e'') =>
    (majBit a a' a'', majBit b b' b'', majBit u u' u'', majBit c c' c'',
      majBit d d' d'', majBit e e' e'')

private theorem copyPhase (w : Raw) : disjointPhase (copyRoot w) = phase w := by
  rcases w with ⟨a, b, c, d, e⟩
  rfl

private theorem copyFormula (w : Raw) : disjointFormula (copyRoot w) = clauseFormula w := by
  rcases w with ⟨a, b, c, d, e⟩
  simp [copyRoot, disjointFormula]

private theorem copyIdentity (w : DisjointRaw) (h : disjointFormula w = true) :
    copyRoot (forgetCopy w) = w := by
  rcases w with ⟨a, b, a', c, d, e⟩
  have same : a = a' := by simpa [disjointFormula] using (Bool.and_eq_true_iff.mp h).1
  subst a'
  rfl

private theorem copyMajority (x y z : Raw) :
    copyRoot (maj x y z) = disjointMaj (copyRoot x) (copyRoot y) (copyRoot z) := by
  rcases x with ⟨a, b, c, d, e⟩
  rcases y with ⟨a', b', c', d', e'⟩
  rcases z with ⟨a'', b'', c'', d'', e''⟩
  rfl

theorem full_disjoint_image (p : Phase) :
    ∃ w : DisjointRaw, disjointFormula w = true ∧ disjointPhase w = p := by
  obtain ⟨w, valid, image⟩ := full_image p
  exact ⟨copyRoot w, (copyFormula w).trans valid, (copyPhase w).trans image⟩

/-- One fixed 2-CNF with three disjoint XOR pairs and a full parity image
has no majority-closed unique subrelation covering that image. -/
theorem no_disjoint_majority_closed_transversal (R : Set DisjointRaw)
    (subset : ∀ w ∈ R, disjointFormula w = true)
    (closed : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, disjointMaj x y z ∈ R)
    (onto : ∀ p, ∃ w ∈ R, disjointPhase w = p) :
    ∃ x ∈ R, ∃ y ∈ R, disjointPhase x = disjointPhase y ∧ x ≠ y := by
  let T : Set Raw := {w | copyRoot w ∈ R}
  have valid (w : Raw) (hw : w ∈ T) : clauseFormula w = true :=
    (copyFormula w).symm.trans (subset (copyRoot w) hw)
  have majClosed (x : Raw) (hx : x ∈ T) (y : Raw) (hy : y ∈ T) (z : Raw) (hz : z ∈ T) :
      maj x y z ∈ T := by
    change copyRoot (maj x y z) ∈ R
    rw [copyMajority]
    exact closed _ hx _ hy _ hz
  have phaseFull (p : Phase) : ∃ w ∈ T, phase w = p := by
    obtain ⟨w, hw, image⟩ := onto p
    have eq := copyIdentity w (subset w hw)
    exact ⟨forgetCopy w, show copyRoot (forgetCopy w) ∈ R from eq.symm ▸ hw,
      (copyPhase _).symm.trans ((congrArg disjointPhase eq).trans image)⟩
  obtain ⟨x, hx, y, hy, hPhase, hne⟩ := no_majority_closed_transversal T valid majClosed phaseFull
  refine ⟨copyRoot x, hx, copyRoot y, hy, ?_, ?_⟩
  · simpa only [copyPhase] using hPhase
  · intro eq
    apply hne
    rcases x with ⟨a, b, c, d, e⟩
    rcases y with ⟨a', b', c', d', e'⟩
    exact congrArg forgetCopy eq

end BijunctiveTransversalObstruction

#print axioms BijunctiveTransversalObstruction.full_disjoint_image
#print axioms BijunctiveTransversalObstruction.no_disjoint_majority_closed_transversal
