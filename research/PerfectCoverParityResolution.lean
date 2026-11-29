import PerfectCoverPC
import PEqualNP.ProofComplexity.Helpers.DegSizeAssembly

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort)

/-- The degree-to-size bound for the exact cover CNF, counting one variable per row. -/
theorem perfect_cover_parity_length_of_degree {B : Finset (Fin 3 → Nat)} {D : Nat}
    (width : ∀ C ∈ perfectCNF B, C.card ≤ 3) (large : 32 ≤ D)
    (noPC : ¬ PCRefutable (cnfSystem (perfectCNF B)) D)
    (π : List (LinClause ↥B)) (refutation : IsLinRefutation (perfectCNF B) π) :
    Real.exp (((D : ℝ)^2) / (256 * (B.card : ℝ))) ≤ (π.length : ℝ) := by
  classical
  simpa only [Fintype.card_coe] using
    DegSizeAssembly.degree_to_size_256 (↥B) (perfectCNF B) π 3 D width
      (by omega) large refutation noPC

/-- For each fixed girth parameter, the balanced perfect-cover family is exponentially
hard for dag-like Res(⊕), measured both in the source parameter and in the row count. -/
theorem balanced_perfect_cover_parity_length :
    ∃ K A : Nat, 0 < K ∧ 0 < A ∧ ∀ h N : Nat, 2 ≤ h → 96*K ≤ N →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        N/(3*K) < B.card ∧ B.card ≤ A*2^h*N ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ perfectCNF B, C.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
        ¬ PCRefutable (cnfSystem (perfectCNF B)) (N/(3*K)) ∧
        ∀ π : List (LinClause ↥B), IsLinRefutation (perfectCNF B) π →
          Real.exp ((N : ℝ)/(9216*(K : ℝ)^2*(A : ℝ)*(2 : ℝ)^h)) ≤ (π.length : ℝ) ∧
          Real.exp ((B.card : ℝ)/(9216*(K : ℝ)^2*(A : ℝ)^2*((2 : ℝ)^h)^2)) ≤ (π.length : ℝ) := by
  obtain ⟨K,A,Kpos,Apos,family⟩ := balanced_perfect_cover_pc_family
  refine ⟨K,A,Kpos,Apos,?_⟩
  intro h N girth large
  have enough : 12*K ≤ N := (Nat.mul_le_mul_right K (by decide : 12 ≤ 96)).trans large
  obtain ⟨B,k,lower,upper,long,kpos,banks,degree,width,unsat,noPC⟩ := family h N girth enough
  let D := N/(3*K)
  have divisor : 0 < 3*K := by positivity
  have d32 : 32 ≤ D := by
    change 32 ≤ N/(3*K)
    apply (Nat.le_div_iff_mul_le divisor).mpr
    calc 32*(3*K) = 96*K := by ring
      _ ≤ N := large
  have scale : N ≤ 6*K*D := by
    calc N ≤ (3*K)*(D+1) := (Nat.lt_mul_div_succ N divisor).le
      _ ≤ (3*K)*(2*D) := Nat.mul_le_mul_left _ (by omega)
      _ = 6*K*D := by ring
  have Kreal : (0 : ℝ) < K := by exact_mod_cast Kpos
  have Areal : (0 : ℝ) < A := by exact_mod_cast Apos
  have rowsPositive : 0 < B.card := (Nat.zero_le _).trans_lt lower
  have rowsReal : (0 : ℝ) < B.card := by exact_mod_cast rowsPositive
  have cap : (B.card : ℝ) ≤ (A : ℝ)*(2 : ℝ)^h*(N : ℝ) := by exact_mod_cast upper
  have scaleReal : (N : ℝ) ≤ 6*(K : ℝ)*(D : ℝ) := by exact_mod_cast scale
  have square := pow_le_pow_left₀ (show (0 : ℝ) ≤ N by positivity) scaleReal 2
  let den : ℝ := 9216*(K : ℝ)^2*(A : ℝ)*(2 : ℝ)^h
  have denPos : 0 < den := by
    dsimp [den]
    positivity
  have fromSource : (N : ℝ)/den ≤ (D : ℝ)^2/(256*(B.card : ℝ)) := by
    have rightPos : (0 : ℝ) < 256*(B.card : ℝ) := by positivity
    apply (div_le_div_iff₀ denPos rightPos).mpr
    calc (N : ℝ)*(256*(B.card : ℝ)) ≤ (N : ℝ)*(256*((A : ℝ)*(2 : ℝ)^h*(N : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap (by norm_num)) (by positivity)
      _ = (256*(A : ℝ)*(2 : ℝ)^h)*(N : ℝ)^2 := by ring
      _ ≤ (256*(A : ℝ)*(2 : ℝ)^h)*(6*(K : ℝ)*(D : ℝ))^2 :=
        mul_le_mul_of_nonneg_left square (by positivity)
      _ = (D : ℝ)^2*den := by
        dsimp [den]
        ring
  have fromRows : (B.card : ℝ)/(9216*(K : ℝ)^2*(A : ℝ)^2*((2 : ℝ)^h)^2) ≤ (N : ℝ)/den := by
    have factor : (9216*(K : ℝ)^2*(A : ℝ)^2*((2 : ℝ)^h)^2) = den*((A : ℝ)*(2 : ℝ)^h) := by
      dsimp [den]
      ring
    rw [factor]
    apply (div_le_div_iff₀ (mul_pos denPos (by positivity)) denPos).mpr
    calc (B.card : ℝ)*den ≤ ((A : ℝ)*(2 : ℝ)^h*(N : ℝ))*den :=
        mul_le_mul_of_nonneg_right cap denPos.le
      _ = (N : ℝ)*(den*((A : ℝ)*(2 : ℝ)^h)) := by ring
  refine ⟨B,k,lower,upper,long,kpos,banks,degree,width,unsat,noPC,?_⟩
  intro π refutation
  have bound := perfect_cover_parity_length_of_degree width d32 noPC π refutation
  exact ⟨(Real.exp_le_exp.mpr fromSource).trans bound,
    (Real.exp_le_exp.mpr (fromRows.trans fromSource)).trans bound⟩

private theorem parity_rows_rpow_le (q : Nat) {T p C : ℝ}
    (rows : 0 ≤ T) (ppos : 0 < p) (Cone : 1 ≤ C) (cap : T ≤ C*p^(q+1)) :
    T ^ (((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ)) ≤ C*p^(q-1) := by
  let e : ℝ := ((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ)
  have enonneg : 0 ≤ e := by
    unfold e
    positivity
  have ele : e ≤ 1 := by
    unfold e
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((q+1 : Nat) : ℝ))).mpr
    rw [one_mul]
    exact_mod_cast (show q-1 ≤ q+1 by omega)
  have exponent : ((q+1 : Nat) : ℝ)*e = ((q-1 : Nat) : ℝ) := by
    unfold e
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  have power : (p^(q+1))^e = p^(q-1) := by
    rw [← Real.rpow_natCast_mul ppos.le,exponent,Real.rpow_natCast]
  have Czero : 0 ≤ C := zero_le_one.trans Cone
  have coefficient : C^e ≤ C := by
    calc C^e ≤ C^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le Cone ele
      _ = C := Real.rpow_one _
  change T^e ≤ _
  calc
    _ ≤ (C*p^(q+1))^e := Real.rpow_le_rpow rows cap enonneg
    _ = C^e*p^(q-1) := by rw [Real.mul_rpow Czero (pow_nonneg ppos.le _),power]
    _ ≤ _ := mul_le_mul_of_nonneg_right coefficient (pow_nonneg ppos.le _)

/-- Growing girth preserves stretched-exponential Res(⊕) length with one constant for all
growth parameters. The lower and upper row counts locate the girth cutoff on a logarithmic scale. -/
theorem balanced_perfect_cover_growing_girth_parity_length :
    ∃ (C : Nat) (c : ℝ), 0 < C ∧ 0 < c ∧ ∀ q h : Nat, 2 ≤ q → 2 ≤ h →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        32*(2^h)^q < B.card ∧ B.card ≤ C*(2^h)^(q+1) ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ A ∈ perfectCNF B, A.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
        ¬ PCRefutable (cnfSystem (perfectCNF B)) (32*(2^h)^q) ∧
        ∀ π : List (LinClause ↥B), IsLinRefutation (perfectCNF B) π →
          Real.exp (c*(B.card : ℝ)^(((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ))) ≤ (π.length : ℝ) := by
  obtain ⟨K,A,Kpos,Apos,family⟩ := balanced_perfect_cover_parity_length
  let C := 96*K*A
  have Cpos : 0 < C := by
    dsimp [C]
    positivity
  have Creal : (0 : ℝ) < C := by exact_mod_cast Cpos
  have Cone : (1 : ℝ) ≤ C := by exact_mod_cast Nat.succ_le_of_lt Cpos
  let c : ℝ := 1/(C : ℝ)^2
  have cpos : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨C,c,Cpos,cpos,?_⟩
  intro q h hq hMin
  let N : Nat := 96*K*((2 : Nat)^h)^q
  have powers : 1 ≤ ((2 : Nat)^h)^q := Nat.succ_le_of_lt (by positivity)
  have large : 96*K ≤ N := by
    simpa only [N,Nat.mul_one] using Nat.mul_le_mul_left (96*K) powers
  obtain ⟨B,k,lower,upper,long,kpos,banks,degree,width,unsat,noPC,len⟩ := family h N hMin large
  have dValue : N/(3*K) = 32*((2 : Nat)^h)^q := by
    have rearranged : 96*K*((2 : Nat)^h)^q = (32*((2 : Nat)^h)^q)*(3*K) := by ring
    change (96*K*((2 : Nat)^h)^q)/(3*K) = _
    rw [rearranged,Nat.mul_div_cancel _ (by positivity)]
  rw [dValue] at lower noPC
  have cap : B.card ≤ C*((2 : Nat)^h)^(q+1) := by
    calc B.card ≤ A*2^h*N := upper
      _ = _ := by
        unfold N C
        rw [pow_succ]
        ring
  refine ⟨B,k,lower,cap,long,kpos,banks,degree,width,unsat,noPC,?_⟩
  let p : ℝ := (2 : ℝ)^h
  have ppos : 0 < p := by
    dsimp [p]
    positivity
  have Kreal : (0 : ℝ) < K := by exact_mod_cast Kpos
  have Areal : (0 : ℝ) < A := by exact_mod_cast Apos
  have Cscale : (C : ℝ) = 96*(K : ℝ)*(A : ℝ) := by
    exact_mod_cast (show C = 96*K*A from rfl)
  have Nscale : (N : ℝ) = 96*(K : ℝ)*p^q := by
    unfold p
    exact_mod_cast (show N = 96*K*((2 : Nat)^h)^q from rfl)
  have powStep : p^q = p^(q-1)*p := by rw [←pow_succ,show q-1+1=q by omega]
  have exponent : (N : ℝ)/(9216*(K : ℝ)^2*(A : ℝ)*(2 : ℝ)^h) = p^(q-1)/(C : ℝ) := by
    change (N : ℝ)/(9216*(K : ℝ)^2*(A : ℝ)*p) = _
    rw [Nscale,powStep,Cscale]
    field_simp [Kreal.ne',Areal.ne',ppos.ne']
    ring
  have capReal : (B.card : ℝ) ≤ (C : ℝ)*p^(q+1) := by
    unfold p
    exact_mod_cast cap
  have normalize : c*(B.card : ℝ)^(((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ)) ≤
      (N : ℝ)/(9216*(K : ℝ)^2*(A : ℝ)*(2 : ℝ)^h) := by
    calc
      _ ≤ c*((C : ℝ)*p^(q-1)) :=
        mul_le_mul_of_nonneg_left (parity_rows_rpow_le q (by positivity) ppos Cone capReal) cpos.le
      _ = p^(q-1)/(C : ℝ) := by
        unfold c
        field_simp [Creal.ne']
      _ = _ := exponent.symm
  intro π refutation
  exact (Real.exp_le_exp.mpr normalize).trans (len π refutation).1

end PEqualNP.ResolutionCover.PerfectCover
