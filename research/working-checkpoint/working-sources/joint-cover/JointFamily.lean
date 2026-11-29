import JointCover
import JointHardSource
import PerfectCoverParityResolution

namespace PEqualNP.ResolutionCover.PerfectCover

open MvPolynomial PEqualNP.ProofComplexity
open PEqualNP.Search (SoSRefutable)
open PEqualNP.Outside.L_meta_61145 (NoShort)

set_option maxHeartbeats 1000000 in
/-- The same balanced perfect 3DM instances are hard for PC over F₂, SoS over ℝ,
and resolution over linear equations over F₂. -/
theorem balanced_perfect_cover_joint_hardness :
    ∃ K A : Nat, 0 < K ∧ 0 < A ∧ ∀ h N : Nat, 2 ≤ h → 32*K ≤ N →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        2*(N/K) < B.card ∧ B.card ≤ A*2^h*N ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ perfectCNF B, C.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
        (¬ ∃ x : ↥B → ℝ, ∀ p ∈ matchingSystem B, eval x p = 0) ∧
        ¬ PCRefutable (cnfSystem (perfectCNF B)) (N/K) ∧
        ¬ SoSRefutable (SoS.signCNF (perfectCNF B)) (N/K) ∧
        ¬ SoSRefutable (matchingSystem B) (N/K) ∧
        ∀ π : List (LinClause ↥B), IsLinRefutation (perfectCNF B) π →
          Real.exp ((N : ℝ)/(1024*(K : ℝ)^2*(A : ℝ)*(2 : ℝ)^h)) ≤ (π.length : ℝ) := by
  obtain ⟨K,C,Kpos,Cpos,family⟩ := SelectorCNF.joint_hard_3cnf_family
  let A := 882*C
  have Apos : 0 < A := by dsimp [A]; positivity
  refine ⟨K,A,Kpos,Apos,?_⟩
  intro h N two large
  obtain ⟨n,F,small,unsat,pcSource,sosSource,sizeSource⟩ := family N large
  let D := N/K
  obtain ⟨B,k,lower,upper,girth,kpos,balance,degree,width,unsatB,infeasible,pcHard,sosCNF,sosHard⟩ :=
    cover_of_pc_and_sos_hard_cnf F small unsat h D D two pcSource sosSource
  have size : B.card ≤ A*2^h*N := by
    calc
      B.card ≤ 882*2^h*(n+F.card) := upper
      _ ≤ 882*2^h*(C*N) := Nat.mul_le_mul_left _ sizeSource
      _ = A*2^h*N := by dsimp [A]; ring
  refine ⟨B,k,lower,size,girth,kpos,balance,degree,width,unsatB,infeasible,pcHard,
    sosCNF,sosHard,?_⟩
  intro π proof
  have d32 : 32 ≤ D := (Nat.le_div_iff_mul_le Kpos).mpr large
  have scale : N ≤ 2*K*D := by
    calc
      N ≤ K*(D+1) := (Nat.lt_mul_div_succ N Kpos).le
      _ ≤ K*(2*D) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have Kreal : (0 : ℝ) < K := by exact_mod_cast Kpos
  have Areal : (0 : ℝ) < A := by exact_mod_cast Apos
  have rows : 0 < B.card := (Nat.zero_le _).trans_lt lower
  have rowsReal : (0 : ℝ) < B.card := by exact_mod_cast rows
  have cap : (B.card : ℝ) ≤ (A : ℝ)*(2 : ℝ)^h*(N : ℝ) := by exact_mod_cast size
  have scaleReal : (N : ℝ) ≤ 2*(K : ℝ)*(D : ℝ) := by exact_mod_cast scale
  have square := pow_le_pow_left₀ (show (0 : ℝ) ≤ N by positivity) scaleReal 2
  let den : ℝ := 1024*(K : ℝ)^2*(A : ℝ)*(2 : ℝ)^h
  have exponent : (N : ℝ)/den ≤ (D : ℝ)^2/(256*(B.card : ℝ)) := by
    apply (div_le_div_iff₀ (by dsimp [den]; positivity) (by positivity)).mpr
    calc
      (N : ℝ)*(256*(B.card : ℝ)) ≤ (N : ℝ)*(256*((A : ℝ)*(2 : ℝ)^h*(N : ℝ))) := by
        gcongr
      _ = (256*(A : ℝ)*(2 : ℝ)^h)*(N : ℝ)^2 := by ring
      _ ≤ (256*(A : ℝ)*(2 : ℝ)^h)*(2*(K : ℝ)*(D : ℝ))^2 :=
        mul_le_mul_of_nonneg_left square (by positivity)
      _ = (D : ℝ)^2*den := by dsimp [den]; ring
  exact (Real.exp_le_exp.mpr exponent).trans (perfect_cover_parity_length_of_degree width d32 pcHard π proof)

/-- A single growing-girth family retains all three proof-complexity bounds. -/
theorem balanced_perfect_cover_joint_growing_girth :
    ∃ K A : Nat, 0 < K ∧ 0 < A ∧ ∀ q h : Nat, 2 ≤ q → 2 ≤ h →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        64*(2^h)^q < B.card ∧ B.card ≤ 32*K*A*(2^h)^(q+1) ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        ¬ Satisfiable (perfectCNF B) ∧
        ¬ PCRefutable (cnfSystem (perfectCNF B)) (32*(2^h)^q) ∧
        ¬ SoSRefutable (matchingSystem B) (32*(2^h)^q) ∧
        ∀ π : List (LinClause ↥B), IsLinRefutation (perfectCNF B) π →
          Real.exp (((2 : ℝ)^h)^(q-1)/(32*(K : ℝ)*(A : ℝ))) ≤ (π.length : ℝ) := by
  obtain ⟨K,A,Kpos,Apos,family⟩ := balanced_perfect_cover_joint_hardness
  refine ⟨K,A,Kpos,Apos,?_⟩
  intro q h qTwo hTwo
  let p : Nat := (2^h)^q
  have ppos : 0 < p := by dsimp [p]; positivity
  have p1 : 1 ≤ p := ppos
  let N := 32*K*p
  have large : 32*K ≤ N := by
    simpa only [N,mul_one] using Nat.mul_le_mul_left (32*K) p1
  obtain ⟨B,k,lower,upper,long,kpos,parts,degree,_,unsat,_,pc,_,sos,parity⟩ :=
    family h N hTwo large
  have quotient : N/K = 32*p := by
    rw [show N = (32*p)*K by dsimp [N]; ring, Nat.mul_div_cancel _ Kpos]
  rw [quotient] at lower pc sos
  have cap : B.card ≤ 32*K*A*(2^h)^(q+1) := by
    calc
      _ ≤ A*2^h*N := upper
      _ = _ := by simp [N,p,pow_succ]; ring
  have minSize : 64*p < B.card := by omega
  refine ⟨B,k,minSize,cap,long,kpos,parts,degree,unsat,pc,sos,?_⟩
  intro π valid
  have Kr : (0 : ℝ) < K := by exact_mod_cast Kpos
  have Ar : (0 : ℝ) < A := by exact_mod_cast Apos
  have pr : (0 : ℝ) < (2 : ℝ)^h := by positivity
  have exponent : ((N : ℝ)/(1024*(K : ℝ)^2*(A : ℝ)*(2 : ℝ)^h)) =
      ((2 : ℝ)^h)^(q-1)/(32*(K : ℝ)*(A : ℝ)) := by
    have split : ((2 : ℝ)^h)^q = ((2 : ℝ)^h)^(q-1)*(2 : ℝ)^h := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ q by omega)]
    simp only [N,p,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [split]
    field_simp [Kr.ne',Ar.ne',pr.ne']
    norm_num
  have bound := parity π valid
  rwa [exponent] at bound

end PEqualNP.ResolutionCover.PerfectCover
