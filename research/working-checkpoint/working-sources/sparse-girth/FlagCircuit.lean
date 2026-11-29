import Suffix

namespace PEqualNP.SparseDegree

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs

noncomputable def pick {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T)
    (t : T) : Sig v :=
  fun X => @decide (t ∈ S X) (Classical.propDecidable _)

theorem pick_true {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T)
    (t : T) (X : Fin v → Bool) : pick S t X = true ↔ t ∈ S X :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Membership flags have fixed taps, with repeated taps and the two constant inputs allowed. -/
def FlagCircuit {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T) (g : Nat) : Prop :=
  ∃ C : Circuit, Admissible v g C ∧ ∃ tap : T → Fin (v+2+C.size),
    ∀ X t, (C.wires (input X)).getD (tap t).val false = pick S t X

theorem reuse_taps {v g : Nat} {A B : Type} {S : (Fin v → Bool) → Finset A}
    {T : (Fin v → Bool) → Finset B} (index : B → A)
    (eq : ∀ X b, b ∈ T X ↔ index b ∈ S X) (fit : FlagCircuit S g) : FlagCircuit T g := by
  obtain ⟨C,ok,tap,sound⟩ := fit
  refine ⟨C,ok,tap ∘ index,fun X t => (sound X (index t)).trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [pick_true, pick_true, eq X t]

theorem flags_mono {v g g' : Nat} {T : Type} {S : (Fin v → Bool) → Finset T}
    (le : g ≤ g') (fit : FlagCircuit S g) : FlagCircuit S g' := by
  obtain ⟨C,⟨fan,back,out,size⟩,tap,eval⟩ := fit
  exact ⟨C,⟨fan,back,out,size.trans le⟩,tap,eval⟩

theorem seed_flags {v g : Nat} {T : Type} {S : (Fin v → Bool) → Finset T}
    {C : Circuit} {tap : T → Fin (v+2+C.size)}
    (ok : Admissible v g C)
    (eval : ∀ X t, (C.wires (input X)).getD (tap t).val false = pick S t X) :
    Scheduled v C.size (Set.range (pick S) ∪ {constSignal false}) := by
  refine ⟨C.gates,rfl,ok.2.1,ok.1,?_⟩
  intro s hs
  rcases hs with ⟨t,rfl⟩ | hfalse
  · exact ⟨(tap t).val,(tap t).isLt,fun X => eval X t⟩
  · obtain rfl := Set.mem_singleton_iff.mp hfalse
    refine ⟨v,by omega,fun X => ?_⟩
    have before : v < (input X).length := by simp [input]
    change (C.wires (input X)).getD v false = false
    rw [wire_prefix _ _ before]
    simp [input]

end PEqualNP.SparseDegree
