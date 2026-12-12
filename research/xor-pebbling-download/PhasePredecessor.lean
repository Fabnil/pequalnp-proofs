import Mathlib

namespace PhasePredecessor

def majBit (a b c : Bool) : Bool := if a = b then a else c

structure Raw (I P : Type) where
  state : I → Bool
  left : P → Bool
  right : P → Bool

def Raw.phase {I P : Type} (x : Raw I P) : P → Bool :=
  fun i => x.left i ^^ x.right i

def Raw.majority {I P : Type} (x y z : Raw I P) : Raw I P :=
  ⟨fun i => majBit (x.state i) (y.state i) (z.state i),
    fun i => majBit (x.left i) (y.left i) (z.left i),
    fun i => majBit (x.right i) (y.right i) (z.right i)⟩

private theorem pair_majority_phase (a b c d e f : Bool) :
    (a ^^ b) = (c ^^ d) →
    (majBit a c e ^^ majBit b d f) = (if a = c then a ^^ b else e ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- The majority phase of two lifts of one phase and a third lift freezes
exactly the positions at which the first two raw pairs agree. -/
theorem Raw.majority_phase {I P : Type} (x y z : Raw I P)
    (same : x.phase = y.phase) :
    (x.majority y z).phase = fun i =>
      if x.left i = y.left i then x.phase i else z.phase i := by
  funext i
  exact pair_majority_phase _ _ _ _ _ _ (congrFun same i)

/-- Two opposite endpoint branches can use different predecessors only
if some other phase in their restricted cube is nonconstant in the state. -/
theorem no_switch_with_constant_interior {I P : Type} (R : Set (Raw I P))
    (closed : ∀ x y z, x ∈ R → y ∈ R → z ∈ R → x.majority y z ∈ R)
    (x y z w : Raw I P) (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hw : w ∈ R)
    (source : x.phase = y.phase) (target : z.phase = w.phase) (out : P) (j : I) (sign : Bool)
    (oppositeRails : x.left out ≠ y.left out)
    (phaseChanges : x.phase out ≠ z.phase out)
    (sameInput : x.state j = y.state j)
    (oppositeTargets : z.left out ≠ w.left out)
    (targetRule : ∀ t ∈ R, t.phase = z.phase → t.left out = (t.state j ^^ sign))
    (interior : ∀ s t, s ∈ R → t ∈ R → s.phase = t.phase →
      s.phase ≠ x.phase → s.phase ≠ z.phase → s.left out = t.left out) :
    False := by
  let a := x.majority y z
  let b := x.majority y w
  have ha : a ∈ R := closed _ _ _ hx hy hz
  have hb : b ∈ R := closed _ _ _ hx hy hw
  have phases : a.phase = b.phase := by
    unfold a b
    rw [Raw.majority_phase _ _ _ source, Raw.majority_phase _ _ _ source, target]
  have offSource : a.phase ≠ x.phase := by
    intro h
    have hAt := congrFun h out
    rw [show a.phase = _ from Raw.majority_phase _ _ _ source] at hAt
    simp [oppositeRails] at hAt
    exact phaseChanges hAt.symm
  have outA : a.left out = z.left out := by simp [a, Raw.majority, majBit, oppositeRails]
  have outB : b.left out = w.left out := by simp [b, Raw.majority, majBit, oppositeRails]
  have different : a.left out ≠ b.left out := by
    simpa only [outA, outB] using oppositeTargets
  by_cases atTarget : a.phase = z.phase
  · have sa : a.state j = x.state j := by simp [a, Raw.majority, majBit, sameInput]
    have sb : b.state j = x.state j := by simp [b, Raw.majority, majBit, sameInput]
    apply different
    rw [targetRule _ ha atTarget, targetRule _ hb (phases.symm.trans atTarget), sa, sb]
  · exact different (interior a b ha hb phases offSource atTarget)

/-- Two opposite state/output lifts at one phase make every phase coordinate
where their raw pairs agree irrelevant to the scalar output. -/
theorem erase_agreeing_pairs {I P : Type} (R : Set (Raw I P))
    (closed : ∀ x y z, x ∈ R → y ∈ R → z ∈ R → x.majority y z ∈ R)
    (f : Bool → (P → Bool) → Bool) (predecessor : I) (out : P)
    (valid : ∀ w ∈ R, w.left out = f (w.state predecessor) w.phase)
    (total : ∀ (s : Bool) (p : P → Bool), ∃ w ∈ R, w.state predecessor = s ∧ w.phase = p)
    (u v : Raw I P) (hu : u ∈ R) (hv : v ∈ R) (same : u.phase = v.phase)
    (oppositeState : u.state predecessor ≠ v.state predecessor)
    (oppositeRails : u.left out ≠ v.left out) (s : Bool) (p : P → Bool) :
    f s (fun i => if u.left i = v.left i then u.phase i else p i) = f s p := by
  obtain ⟨w, hw, hs, hp⟩ := total s p
  have h := valid _ (closed u v w hu hv hw)
  have ho : (u.majority v w).left out = w.left out := by
    simp [Raw.majority, majBit, oppositeRails]
  have hstate : (u.majority v w).state predecessor = s := by
    simp [Raw.majority, majBit, oppositeState, hs]
  rw [ho, hstate, Raw.majority_phase _ _ _ same, hp] at h
  rw [← h, valid w hw, hs, hp]

def negate {J : Type} (v : J → Bool) : J → Bool := fun i => !v i

def median {J : Type} (x y z : J → Bool) : J → Bool :=
  fun i => majBit (x i) (y i) (z i)

def antipodalPart {J : Type} (R : Set (J → Bool)) : Set (J → Bool) :=
  {x | x ∈ R ∧ negate x ∈ R}

private theorem bit_median_commutes_negation (a b c : Bool) :
    (!(majBit a b c)) = majBit (!a) (!b) (!c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem bit_ternary_xor (a b c : Bool) :
    majBit (majBit (!a) b c) (majBit a (!b) c) (majBit a b (!c)) =
      ((a ^^ b) ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- The part admitting complementary raw models is ternary-XOR-closed,
so when nonempty it is an affine set over the Boolean field. -/
theorem ternary_xor_closed_antipodes {J : Type} (R : Set (J → Bool))
    (closed : ∀ x y z, x ∈ R → y ∈ R → z ∈ R → median x y z ∈ R)
    (x y z : J → Bool) (hx : x ∈ antipodalPart R) (hy : y ∈ antipodalPart R)
    (hz : z ∈ antipodalPart R) :
    (fun i => (x i ^^ y i) ^^ z i) ∈ antipodalPart R := by
  have compl {v : J → Bool} (hv : v ∈ antipodalPart R) : negate v ∈ antipodalPart R := by
    have involution : negate (negate v) = v := by
      funext i
      cases h : v i <;> simp [negate, h]
    exact ⟨hv.2, involution.symm ▸ hv.1⟩
  have med {a b c : J → Bool} (ha : a ∈ antipodalPart R) (hb : b ∈ antipodalPart R)
      (hc : c ∈ antipodalPart R) : median a b c ∈ antipodalPart R := by
    refine ⟨closed _ _ _ ha.1 hb.1 hc.1, ?_⟩
    have eq : negate (median a b c) = median (negate a) (negate b) (negate c) :=
      funext fun i => bit_median_commutes_negation _ _ _
    rw [eq]
    exact closed _ _ _ ha.2 hb.2 hc.2
  have out := med (med (compl hx) hy hz) (med hx (compl hy) hz) (med hx hy (compl hz))
  have eq : median (median (negate x) y z) (median x (negate y) z) (median x y (negate z)) =
      (fun i => (x i ^^ y i) ^^ z i) := funext fun i => bit_ternary_xor _ _ _
  exact eq ▸ out

end PhasePredecessor

#print axioms PhasePredecessor.Raw.majority_phase
#print axioms PhasePredecessor.no_switch_with_constant_interior
#print axioms PhasePredecessor.erase_agreeing_pairs
#print axioms PhasePredecessor.ternary_xor_closed_antipodes
