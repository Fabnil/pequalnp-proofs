import GirthFlags
import ModeCompiler

namespace PEqualNP.SparseGirth

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs (constSignal)
open PEqualNP.SparseDegree (pick FlagCircuit reuse_taps seed_flags)
open PEqualNP.Outside.L_meta_61145

variable {h s n p v k : Nat} {E : Fin p → Fin 3 → Fin n}

noncomputable def liftedFlags (hs : 0 < s) (K : Switch h s)
    (R : (Fin v → Bool) → Finset (Fin p)) (X : Fin v → Bool) : Finset Triple :=
  lifted hs K (R X) (fun a => modeSignal E (pick R) a X)

theorem diagonal_flags (hs : 0 < s) (K : Switch h s)
    (R : (Fin v → Bool) → Finset (Fin p))
    (fit : FlagCircuit (liftedFlags (E := E) hs K R) k) : FlagCircuit R k :=
  reuse_taps (diagonal n)
    (fun X r => (mem_lifted_diag hs K (R X) (fun a => modeSignal E (pick R) a X) r).symm)
    fit

/-- Output taps within a switch reuse its two mode signals. -/
theorem high_girth_flags (hs : 0 < s) (K : Switch h s)
    (R : (Fin v → Bool) → Finset (Fin p)) (fit : FlagCircuit R k) :
    FlagCircuit (liftedFlags (E := E) hs K R) (k+6*p) := by
  classical
  obtain ⟨C,ok,tap,eval⟩ := fit
  let stock : Set (Sig v) := Set.range (pick R) ∪ {constSignal false}
  let modes : Set (Sig v) :=
    Set.range (modeSignal E (pick R)) ∪ Set.range (fun a => bnt (modeSignal E (pick R) a))
  have plan : Build stock modes (6*p) :=
    mode_plan E (pick R) (fun r => Or.inl ⟨r,rfl⟩) (Or.inr rfl)
  obtain ⟨cost,hle,gs,hgs,back,fan,signals⟩ :=
    plan.run (seed_flags ok eval) (fun _ h => h)
  let C' : Circuit := ⟨gs,0⟩
  have hsize : C'.size = C.size+cost := hgs
  have admission : Admissible v (k+6*p) C' := by
    have hk := ok.2.2.2
    exact ⟨fan,back,by change 0 < v+2+C'.size; omega,by omega⟩
  have allFlags (t : Triple) : pick (liftedFlags (E := E) hs K R) t ∈ stock ∪ modes := by
    by_cases ht : t ∈ boardOf (encodeEmb (E := E) hs K)
    · obtain ⟨tag,_,rfl⟩ := Finset.mem_map.mp ht
      rcases tag with ⟨a,u⟩ | r
      · change pick (liftedFlags (E := E) hs K R) (piece hs K a u) ∈ stock ∪ modes
        unfold liftedFlags
        rw [flag_lifted_piece]
        apply Or.inr
        cases val : switchPhase K u
        · exact Or.inr ⟨a,rfl⟩
        · exact Or.inl ⟨a,rfl⟩
      · change pick (liftedFlags (E := E) hs K R) (diagonal n r) ∈ stock ∪ modes
        unfold liftedFlags
        rw [flag_lifted_diag]
        exact Or.inl (Or.inl ⟨r,rfl⟩)
    · unfold liftedFlags
      rw [flag_lifted_outside hs K R _ t ht]
      exact Or.inl (Or.inr rfl)
  choose wire hwire hw using fun t => signals (pick (liftedFlags (E := E) hs K R) t) (allFlags t)
  exact ⟨C',admission,fun t => ⟨wire t,by have := hwire t; omega⟩,fun X t => hw t X⟩

end PEqualNP.SparseGirth
