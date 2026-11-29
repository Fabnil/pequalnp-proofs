import Compose

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61135 (BitCircuit)
open PEqualNP.Outside.L_meta_61142_aux

variable {v m : Nat} {len : Fin m → Nat}

def DegreeCover (U : Finset (Fin v)) (F : Formula v m len) (X : Fin v → Bool)
    (W : Finset (Fin 3 → Nat)) : Prop :=
  W ⊆ degreeBoard U F ∧ exactOnF (width v len) (count U F) (menu X) W

private noncomputable def decoded (U : Finset (Fin v)) (F : Formula v m len)
    (W : Finset (Fin 3 → Nat)) (i : Fin v) : Bool :=
  @decide (readTrip U F i ∈ W) (Classical.propDecidable _)

private theorem decoded_solves {U : Finset (Fin v)} {F : Formula v m len}
    {X : Fin v → Bool} {W : Finset (Fin 3 → Nat)} (cover : DegreeCover U F X W) :
    DegreeSolves U F X (decoded U F W) W :=
  ⟨cover.1,cover.2,fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)⟩

theorem degree_assignment {U : Finset (Fin v)} {F : Formula v m len}
    {X Y : Fin v → Bool} {W : Finset (Fin 3 → Nat)} (h : DegreeSolves U F X Y W) :
    Satisfies U F X Y := by
  obtain ⟨W₀, old, _⟩ := recover_degree_solves U F h
  exact solves_requires_sat old

theorem unique_degree_cover {U : Finset (Fin v)} {F : Formula v m len}
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y)
    (unique : ∀ Z, Satisfies U F X Z → Z = Y) :
    ∃! W, DegreeCover U F X W := by
  have sol := degree_selected_solves U F sat
  refine ⟨degreeSelected U F sat,⟨sol.1,sol.2.1⟩,fun W good => ?_⟩
  have h := decoded_solves good
  have same := unique (decoded U F W) (degree_assignment h)
  rw [same] at h
  exact (degree_solves_iff_selected U F sat W).mp h

theorem degree_cover_bound {U : Finset (Fin v)} {F : Formula v m len}
    {X : Fin v → Bool} {W : Finset (Fin 3 → Nat)} (h : DegreeCover U F X W) :
    W.card ≤ 20 * slots v len := by
  rw [degree_solves_card U F (decoded_solves h)]
  have count_le : count U F ≤ 6 * slots v len := board_card U F
  unfold budget
  omega

/-- A shared degree-three board retains the exact pinned fibres and both gate-budget transfers. -/
theorem degree_three_reduction (U : Finset (Fin v)) (F : Formula v m len) :
    (degreeBoard U F).card ≤ 42 * slots v len ∧
    (∀ i j, ((degreeBoard U F).filter (fun t => t i = j)).card ≤ 3) ∧
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∀ X Y, ((degreeBoard U F).powerset.filter (DegreeSolves U F X Y)).card =
      if Satisfies U F X Y then 1 else 0) ∧
    (∀ X W, DegreeCover U F X W → W.card ≤ 20 * slots v len) ∧
    ∀ f : (Fin v → Bool) → Fin v → Bool, (∀ X, Satisfies U F X (f X)) → ∀ g,
      (DegreeListCircuit U F f g → BitCircuit f g) ∧
      (BitCircuit f g → DegreeListCircuit U F f (g+42*slots v len)) := by
  classical
  refine ⟨(degree_board_bound U F).2.1,?_,degree_solutions_count U F,?_,?_⟩
  · intro i j
    have h := (degree_board_bound U F).2.2.2 i j
    exact h.trans (show (if j < width v len then 1 else 3) ≤ 3 by split <;> decide)
  · intro X W h
    exact degree_cover_bound h
  · intro f total g
    exact ⟨degree_to_bits,bits_to_degree total⟩

end PEqualNP.SparseDegree
