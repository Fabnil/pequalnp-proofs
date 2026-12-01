import ParityReachInterval

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n a b k : ℕ} {f I J C : (Fin n → Bool) → Bool}

/-- A left acceptance and a right rejection cannot be joined by a
parity path across a consistent pair of layer predicates. -/
def ParityBoundaryConsistent (f : (Fin n → Bool) → Bool) (a b : ℕ)
    (I J : (Fin n → Bool) → Bool) : Prop :=
  ∀ X Y, hammingWeight X = a → hammingWeight Y = b → I X = true → J Y = false →
    ¬ ParityReach f X Y

def parityReachFromLayer (f : (Fin n → Bool) → Bool) (a k : ℕ)
    (I : (Fin n → Bool) → Bool) : Set (Fin n → Bool) :=
  {X | hammingWeight X = k ∧ ∃ Y, hammingWeight Y = a ∧ I Y = true ∧ ParityReach f Y X}

def parityReachToLayer (f : (Fin n → Bool) → Bool) (k b : ℕ)
    (J : (Fin n → Bool) → Bool) : Set (Fin n → Bool) :=
  {X | hammingWeight X = k ∧ ∃ Y, hammingWeight Y = b ∧ J Y = false ∧ ParityReach f X Y}

/-- The two path-verifier predicates at a middle layer are disjoint. -/
theorem parity_middle_pairs_disjoint (boundary : ParityBoundaryConsistent f a b I J) :
    Disjoint (parityReachFromLayer f a k I) (parityReachToLayer f k b J) := by
  apply Set.disjoint_left.mpr
  rintro X ⟨_,U,weightU,yes,fromU⟩ ⟨_,V,weightV,no,toV⟩
  exact boundary U V weightU weightV yes no (fromU.trans toV)

/-- Any separator of the two middle predicates maintains the invariant
on both intervals. -/
theorem parityBoundaryConsistent_of_middle_separator
    (yes : ∀ X ∈ parityReachFromLayer f a k I, C X = true)
    (no : ∀ X ∈ parityReachToLayer f k b J, C X = false) :
    ParityBoundaryConsistent f a k I C ∧ ParityBoundaryConsistent f k b C J := by
  constructor
  · intro U X weightU weightX accept deny path
    have marked := yes X ⟨weightX,U,weightU,accept,path⟩
    exact Bool.noConfusion (marked.symm.trans deny)
  · intro X V weightX weightV accept deny path
    have marked := no X ⟨weightX,V,weightV,deny,path⟩
    exact Bool.noConfusion (accept.symm.trans marked)

theorem edge_le_of_parityBoundaryConsistent (boundary : ParityBoundaryConsistent f a b I J)
    {X Y : Fin n → Bool} (wX : hammingWeight X = a) (wY : hammingWeight Y = b)
    (edge : ParityStep f X Y) : I X ≤ J Y := by
  apply Bool.le_iff_imp.mpr
  intro yes
  apply Bool.eq_true_of_not_eq_false
  intro no
  exact boundary X Y wX wY yes no (Relation.ReflTransGen.single edge)

end PEqualNP.ResolutionCover.SliceComparator
