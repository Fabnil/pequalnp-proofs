import Mathlib

namespace AffineCodim

def majorityBit (a b c : Bool) : Bool := if a = b then a else c

structure Lift (I P : Type) where
  state : I → Bool
  left : P → Bool
  right : P → Bool
  output : Bool

def Lift.phase {I P : Type} (x : Lift I P) : P → Bool := fun i => x.left i ^^ x.right i

def Lift.majority {I P : Type} (x y z : Lift I P) : Lift I P :=
  ⟨fun i => majorityBit (x.state i) (y.state i) (z.state i),
    fun i => majorityBit (x.left i) (y.left i) (z.left i),
    fun i => majorityBit (x.right i) (y.right i) (z.right i),
    majorityBit x.output y.output z.output⟩

private theorem pair_phase (a b c d e f : Bool) :
    (a ^^ b) = (c ^^ d) →
    (majorityBit a c e ^^ majorityBit b d f) = (if a = c then a ^^ b else e ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem Lift.majority_phase {I P : Type} (x y z : Lift I P) (same : x.phase = y.phase) :
    (x.majority y z).phase = fun i => if x.left i = y.left i then x.phase i else z.phase i :=
  funext fun i => pair_phase _ _ _ _ _ _ (congrFun same i)

/-- The output at a nearby promised phase can only see the state coordinates
on which the two fixed source lifts differ. -/
theorem agree_on_changed_state {I P : Type} (R : Set (Lift I P)) (Q : Set (P → Bool))
    (closed : ∀ x y z, x ∈ R → y ∈ R → z ∈ R → x.majority y z ∈ R)
    (unique : ∀ x y, x ∈ R → y ∈ R → x.phase ∈ Q → x.phase = y.phase →
      x.state = y.state → x.output = y.output)
    (u v x y : Lift I P) (hu : u ∈ R) (hv : v ∈ R) (hx : x ∈ R) (hy : y ∈ R)
    (source : u.phase = v.phase) (target : x.phase = y.phase) (oppOut : u.output ≠ v.output)
    (nearby : (fun i => if u.left i = v.left i then u.phase i else x.phase i) ∈ Q)
    (agree : ∀ i, u.state i ≠ v.state i → x.state i = y.state i) : x.output = y.output := by
  let a := u.majority v x
  let b := u.majority v y
  have ha : a ∈ R := closed _ _ _ hu hv hx
  have hb : b ∈ R := closed _ _ _ hu hv hy
  have hpa : a.phase ∈ Q := by rwa [Lift.majority_phase _ _ _ source]
  have hphase : a.phase = b.phase := by
    rw [show a.phase = _ from Lift.majority_phase _ _ _ source,
      show b.phase = _ from Lift.majority_phase _ _ _ source, target]
  have hstate : a.state = b.state := by
    funext i
    by_cases h : u.state i = v.state i
    · simp [a, b, Lift.majority, majorityBit, h]
    · simp [a, b, Lift.majority, majorityBit, h, agree i h]
  simpa [a, b, Lift.majority, majorityBit, oppOut] using unique a b ha hb hpa hphase hstate

/-- Any collection of exact separators in the span of `feature` uses at most
as many labels as features. Applied to degree-bounded Boolean monomials, this
is the dimension bound for affine predecessor neighborhoods. -/
theorem separation_rank_bound {F Q K J : Type} [Field F] [Fintype K] [Fintype J]
    [DecidableEq K] (probe : K → Q) (feature : J → Q → F) (coeff : K → J → F)
    (sep : ∀ i j, ∑ k, coeff i k * feature k (probe j) = (if i = j then 1 else 0)) :
    Fintype.card K ≤ Fintype.card J := by
  classical
  let M : Matrix K J F := fun i j => feature j (probe i)
  let L : (J → F) →ₗ[F] (K → F) := Matrix.mulVecLin M
  have h : L ∘ coeff = (Pi.basisFun F K) := by
    funext i j
    have h' := sep i j
    change (∑ k, feature k (probe j) * coeff i k) = (Pi.basisFun F K i) j
    simpa [mul_comm, Pi.basisFun_apply, Pi.single_apply, eq_comm] using h'
  have independent : LinearIndependent F coeff :=
    LinearIndependent.of_comp L (h.symm ▸ (Pi.basisFun F K).linearIndependent)
  simpa using independent.fintype_card_le_finrank

end AffineCodim

#print axioms AffineCodim.agree_on_changed_state
#print axioms AffineCodim.separation_rank_bound
