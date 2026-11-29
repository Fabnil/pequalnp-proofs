import CorrelationRectangleBound

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ResolutionCover.PerfectCover (Triple)

/-- A formal inequality lower bound for ordinary balanced high-girth perfect 3DM.
The term r+1 accounts for the empty intersection face in the rectangle proof. -/
theorem correlation_matching_extension_bound (n h : Nat) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : Nat),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ r : Nat, LinearFormulation (matchingPolytope B) r →
        (3/2 : ℝ)^n ≤ (r : ℝ)+1 := by
  obtain ⟨B,k,tap,lower,upper,long,kpos,parts,degree,_,reads⟩ :=
    correlation_polytope_projection n h nPos hTwo
  refine ⟨B,k,lower,upper,long,kpos,parts,degree,?_⟩
  intro r E
  exact correlation_inequality_bound_real (E.project (readCoordinates tap).toAffineMap reads)

/-- Taking n = 2^h keeps the incidence-girth cutoff logarithmic in the number
of triples and retains an explicit inequality lower bound. -/
theorem correlation_matching_growing_girth (h : Nat) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : Nat),
      (2^h)^2 ≤ B.card ∧ B.card ≤ 3234*(2^h)^3 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ r : Nat, LinearFormulation (matchingPolytope B) r →
        (3/2 : ℝ)^(2^h) ≤ (r : ℝ)+1 := by
  let p := (2 : Nat)^h
  have ppos : 0 < p := by dsimp [p]; positivity
  obtain ⟨B,k,lower,upper,girth,kpos,parts,degree,hard⟩ :=
    correlation_matching_extension_bound p h ppos hTwo
  have psq : p ≤ p*p := by
    simpa only [mul_one] using (Nat.mul_le_mul_left p (show 1 ≤ p by omega))
  have lower' : p^2 ≤ B.card := by rw [pow_two]; omega
  have upper' : B.card ≤ 3234*p^3 := by
    calc
      _ ≤ 294*p*(p+10*p*p) := upper
      _ = 294*p*(p+10*(p*p)) := by ring
      _ ≤ 294*p*(11*(p*p)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact ⟨B,k,lower',upper',girth,kpos,parts,degree,hard⟩

end PEqualNP.ResolutionCover.Polytope
