import GirthOn

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61145 (Switch NoShort switch_exists)
open PEqualNP.Outside.L_meta_61135.Compiler (Sig)

variable {v m k h s : Nat} {len : Fin m → Nat}

theorem guarded_girth_to_bits {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len}
    {A : Sig v} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : GuardedGirthList hs K U F A f k) : SelectorWithGuard A f k := by
  obtain ⟨C,ok,bits,guard,enabled,eval⟩ := guarded_girth_read hs K fit
  exact ⟨C,ok,bits,guard,enabled,fun X yes i => by simpa [yes] using eval X i⟩

/--
One fixed board supports any specified domain. With a guard in the input
circuit, every flag can also be made identically false outside the domain.
-/
theorem sparse_high_girth_promises (h : Nat) (hg : 2 ≤ h)
    (U : Finset (Fin v)) (F : Formula v m len) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ (s : Nat) (hs : 0 < s) (K : Switch h s), s ≤ 8*2^h ∧
      (girthBoard hs K U F).card ≤ 6*(6*s+1)*slots v len ∧
      NoShort h (girthBoard hs K U F) ∧
      (∀ i j, ((girthBoard hs K U F).filter (fun t => t i=j)).card ≤ 3) ∧
      (∀ X Y, ((girthBoard hs K U F).powerset.filter (GirthSolves hs K U F X Y)).card =
        if Satisfies U F X Y then 1 else 0) ∧
      (∀ (P : Set (Fin v → Bool)) (f : (Fin v → Bool) → Fin v → Bool),
        (∀ X ∈ P, Satisfies U F X (f X)) → ∀ k,
          (GirthListOn hs K U F P f k → SelectorOn P f k) ∧
          (SelectorOn P f k → GirthListOn hs K U F P f (k+42*slots v len))) ∧
      (∀ (A : Sig v) (f : (Fin v → Bool) → Fin v → Bool),
        (∀ X, A X = true → Satisfies U F X (f X)) → ∀ k,
          (GuardedGirthList hs K U F A f k → SelectorWithGuard A f k) ∧
          (SelectorWithGuard A f k → GuardedGirthList hs K U F A f (k+66*slots v len))) := by
  classical
  obtain ⟨s,hs,cap,⟨K⟩⟩ := switch_exists h hg
  obtain ⟨size,long,_,degree⟩ := sparse_girth_geometry hs K U F
  exact ⟨s,hs,K,cap,size,long,degree,girth_solution_count hs K U F,
    fun _ _ sat _ => ⟨girth_to_bits_on,bits_to_girth_on hs K sat⟩,
    fun _ _ sat _ => ⟨guarded_girth_to_bits,guarded_bits_to_girth hs K sat⟩⟩

end PEqualNP.SparseGirth
