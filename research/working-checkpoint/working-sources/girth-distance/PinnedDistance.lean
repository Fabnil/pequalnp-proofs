import CoverDistance
import PinnedTransfer

namespace PEqualNP.GirthDistance

open PEqualNP.SparseGirth
open PEqualNP.SparseTriples (Formula Satisfies slots occurrences)
open PEqualNP.Outside.L_meta_61145 (Triple Switch NoShort switch_exists)
open scoped symmDiff

variable {h s v m r : Nat} {len : Fin m → Nat}

theorem pinned_solution_distance (hs : 0 < s) (K : Switch h s) (h2 : 2 ≤ h)
    (radius : 2*r ≤ h) {U : Finset (Fin v)} {F : Formula v m len}
    {X Y Y' : Fin v → Bool} {W Z : Finset Triple}
    (solW : GirthSolves hs K U F X Y W) (solZ : GirthSolves hs K U F X Y' Z)
    (different : Y ≠ Y') : 2^(r+2) ≤ (W ∆ Z).card+2 := by
  have distinct : W ≠ Z := by
    intro eq
    subst Z
    apply different
    funext i
    exact Bool.eq_iff_iff.mpr ((solW.2 i).trans (solZ.2 i).symm)
  have long : NoShort h (girthBoard hs K U F) := (sparse_girth_geometry hs K U F).2.1
  exact exact_cover_distance long h2 radius solW.1.1 solZ.1.1 solW.1.2 solZ.1.2 distinct

theorem satisfying_covers_distance (hs : 0 < s) (K : Switch h s) (h2 : 2 ≤ h)
    (radius : 2*r ≤ h) {U : Finset (Fin v)} {F : Formula v m len}
    {X Y Y' : Fin v → Bool} (sat : Satisfies U F X Y) (sat' : Satisfies U F X Y')
    (different : Y ≠ Y') :
    ∃ W Z, GirthSolves hs K U F X Y W ∧ GirthSolves hs K U F X Y' Z ∧
      2^(r+2) ≤ (W ∆ Z).card+2 := by
  obtain ⟨W,solW,_⟩ := unique_girth_solution hs K sat
  obtain ⟨Z,solZ,_⟩ := unique_girth_solution hs K sat'
  exact ⟨W,Z,solW,solZ,pinned_solution_distance hs K h2 radius solW solZ different⟩

def oneBitFormula : Formula 1 0 (fun _ => 0) := Fin.elim0

/-- Two completions of one unpinned bit have unique covers separated by the girth bound. -/
theorem one_bit_cover_gap (h r : Nat) (h2 : 2 ≤ h) (radius : 2*r ≤ h) :
    let U : Finset (Fin 1) := ∅
    let X : Fin 1 → Bool := fun _ => false
    let Y₀ : Fin 1 → Bool := fun _ => false
    let Y₁ : Fin 1 → Bool := fun _ => true
    ((Finset.univ : Finset (Fin 1)).filter (fun i => Y₀ i ≠ Y₁ i)).card = 1 ∧
    ∃ (s : Nat) (hs : 0 < s) (K : Switch h s),
      let B := girthBoard hs K U oneBitFormula
      s ≤ 8*2^h ∧ B.card ≤ 6*(6*s+1) ∧ NoShort h B ∧
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       ∀ i j, (B.filter (fun t => t i=j)).card ≤ 3) ∧
      (∃! W, GirthSolves hs K U oneBitFormula X Y₀ W) ∧
      (∃! Z, GirthSolves hs K U oneBitFormula X Y₁ Z) ∧
      ∀ W Z, GirthSolves hs K U oneBitFormula X Y₀ W →
        GirthSolves hs K U oneBitFormula X Y₁ Z → 2^(r+2) ≤ (W ∆ Z).card+2 := by
  classical
  have sat (Y : Fin 1 → Bool) :
      Satisfies (∅ : Finset (Fin 1)) oneBitFormula (fun _ => false) Y := by
    refine ⟨?_,fun i => i.elim0⟩
    intro i hi
    simp at hi
  have different : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro eq
    exact Bool.false_ne_true (congrFun eq 0)
  obtain ⟨s,hs,cap,⟨K⟩⟩ := switch_exists h h2
  obtain ⟨size,long,_,degree⟩ := sparse_girth_geometry hs K ∅ oneBitFormula
  have slotsOne : slots 1 (fun _ : Fin 0 => 0) = 1 := by simp [slots,occurrences]
  refine ⟨?_,s,hs,K,cap,?_,long,degree,unique_girth_solution hs K (sat _),
    unique_girth_solution hs K (sat _),fun W Z solW solZ => ?_⟩
  · simp
  · simpa only [slotsOne,Nat.mul_one] using size
  · exact pinned_solution_distance hs K h2 radius solW solZ different

end PEqualNP.GirthDistance
