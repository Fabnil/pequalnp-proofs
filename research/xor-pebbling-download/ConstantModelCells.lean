import Mathlib

namespace ConstantModelCells

variable {I G : Type*} [DecidableEq I] [Fintype G]

def inCube (requirements : Finset (I × Bool)) (phase : I → Bool) : Prop :=
  ∀ entry ∈ requirements, phase entry.1 = entry.2

instance (requirements : Finset (I × Bool)) (phase : I → Bool) :
    Decidable (inCube requirements phase) := by
  unfold inCube
  infer_instance

def modelList (requirements : G → Finset (I × Bool)) (phase : I → Bool) : Finset G :=
  Finset.univ.filter fun g => inCube (requirements g) phase

def cellRequirements (requirements : G → Finset (I × Bool)) (phase : I → Bool) :
    Finset (I × Bool) :=
  (modelList requirements phase).biUnion requirements

theorem cell_iff (requirements : G → Finset (I × Bool)) (p q : I → Bool)
    (sameCard : (modelList requirements q).card = (modelList requirements p).card) :
    modelList requirements q = modelList requirements p ↔
      inCube (cellRequirements requirements p) q := by
  constructor
  · intro equal entry hentry
    obtain ⟨g, hp, hg⟩ := Finset.mem_biUnion.mp hentry
    rw [← equal] at hp
    exact (Finset.mem_filter.mp hp).2 entry hg
  · intro all
    symm
    apply Finset.eq_of_subset_of_card_le _ sameCard.le
    intro g hg
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun entry hentry => ?_⟩
    exact all entry (Finset.mem_biUnion.mpr ⟨g, hg, hentry⟩)

def fixedRefs (requirements : Finset (I × Bool)) : Finset I :=
  requirements.image Prod.fst

omit [Fintype G] in
theorem refs_subset_of_cube_containment (small large : Finset (I × Bool)) (p : I → Bool)
    (valid : inCube small p) (contain : ∀ q, inCube small q → inCube large q) :
    fixedRefs large ⊆ fixedRefs small := by
  intro i hi
  obtain ⟨⟨j, b⟩, hj, eq⟩ := Finset.mem_image.mp hi
  change j = i at eq
  subst j
  by_contra missing
  let q := Function.update p i (!b)
  have smallQ : inCube small q := by
    intro entry hentry
    have different : entry.1 ≠ i := by
      intro eq
      exact missing (Finset.mem_image.mpr ⟨entry, hentry, eq⟩)
    simpa only [q, Function.update_of_ne different] using valid entry hentry
  have notB := contain q smallQ (i, b) hj
  cases b <;> simp [q] at notB

/-- With equal list cardinalities, a cube preserving an upper bound on a
list is contained in the exact list cell and bounds its codimension. -/
theorem cell_width_le_of_upper_certificate (requirements : G → Finset (I × Bool))
    (p : I → Bool) (constant : ∀ q, (modelList requirements q).card = (modelList requirements p).card)
    (certificate : Finset (I × Bool)) (atP : inCube certificate p)
    (upper : ∀ q, inCube certificate q → modelList requirements q ⊆ modelList requirements p) :
    (fixedRefs (cellRequirements requirements p)).card ≤ (fixedRefs certificate).card := by
  apply Finset.card_le_card
  refine refs_subset_of_cube_containment _ _ p atP (fun q hq => ?_)
  apply (cell_iff requirements p q (constant q)).mp
  exact Finset.eq_of_subset_of_card_le (upper q hq) (constant q).symm.le

end ConstantModelCells

namespace VaryingDirectionExample

def rawFormula (g a h b : Bool) : Bool :=
  (g || h) && (a || !b) && (h || !b)

def orientations (p q : Bool) : Finset (Bool × Bool) :=
  Finset.univ.filter fun (g, h) => rawFormula g (g ^^ p) h (h ^^ q) = true

def directions (p q : Bool) : Finset (Bool × Bool) :=
  ((orientations p q) ×ˢ (orientations p q)).image
    fun (g, h) => (g.1 ^^ h.1, g.2 ^^ h.2)

theorem orientation_count (p q : Bool) : (orientations p q).card = 2 := by
  cases p <;> cases q <;> decide

theorem direction_when_q (p : Bool) :
    directions p true = {(false, false), (true, false)} := by
  cases p <;> decide

theorem direction_when_zero :
    directions false false = {(false, false), (false, true)} := by
  decide

theorem direction_when_p :
    directions true false = {(false, false), (true, true)} := by
  decide

end VaryingDirectionExample

#print axioms ConstantModelCells.cell_iff
#print axioms ConstantModelCells.cell_width_le_of_upper_certificate
#print axioms VaryingDirectionExample.orientation_count
#print axioms VaryingDirectionExample.direction_when_q
#print axioms VaryingDirectionExample.direction_when_zero
#print axioms VaryingDirectionExample.direction_when_p
