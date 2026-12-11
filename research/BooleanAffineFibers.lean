import Mathlib

namespace PEqualNP.Research.BooleanAffineFibers

open scoped BigOperators

variable {F C D T : Type*} [Field F] [Fintype C] [Fintype D]

def bit (b : Bool) : F := if b then 1 else 0

theorem bit_injective : Function.Injective (bit (F := F)) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [bit]

open scoped Classical in
/-- A full-row-rank system of d equations in k Boolean variables has at most 2^(k-d)
solutions, over any field. -/
theorem system_card_le
    (A : Matrix C D F) (hA : LinearIndependent F A.row) (rhs : C → F) :
    Fintype.card {r : D → Bool // A.mulVec (bit ∘ r) = rhs} ≤
      2 ^ (Fintype.card D - Fintype.card C) := by
  classical
  have hRank := hA.rank_matrix
  rw [A.rank_eq_finrank_span_cols] at hRank
  obtain ⟨f, hf, _, hInd⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq F (Set.range A.col)
  choose p hp using hf
  have hInjective : Function.Injective p := by
    intro i j hij
    apply hInd.injective
    rw [← hp i, ← hp j, hij]
  let _ : Fintype (Set.range p) := Subtype.fintype (fun j => j ∈ Set.range p)
  let e := Equiv.ofInjective p hInjective
  have hPivot : LinearIndependent F (fun j : Set.range p => A.col j.val) := by
    apply (linearIndependent_equiv e).mp
    have hEq : (fun j : Set.range p => A.col j.val) ∘ e = f := funext hp
    simpa only [hEq] using hInd
  let project (r : {r : D → Bool // A.mulVec (bit ∘ r) = rhs}) :
      {j : D // j ∉ Set.range p} → Bool := fun j => r.val j
  have hProject : Function.Injective project := by
    intro a b hab
    have hSum := a.property.trans b.property.symm
    simp only [Matrix.mulVec_eq_sum, Function.comp_apply, op_smul_eq_smul] at hSum
    change (∑ j, bit (F := F) (a.val j) • A.col j) =
      ∑ j, bit (F := F) (b.val j) • A.col j at hSum
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ Set.range p)
        (fun j => bit (F := F) (a.val j) • A.col j),
      ← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ Set.range p)
        (fun j => bit (F := F) (b.val j) • A.col j)] at hSum
    have hFree (j : {j : D // j ∉ Set.range p}) : a.val j = b.val j := congrFun hab j
    simp only [hFree] at hSum
    have hBits := Fintype.linearIndependent_iffₛ.mp hPivot _ _ (add_right_cancel hSum)
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ Set.range p
    · exact bit_injective (hBits ⟨j, hj⟩)
    · exact hFree ⟨j, hj⟩
  calc
    _ ≤ Fintype.card ({j : D // j ∉ Set.range p} → Bool) :=
      Fintype.card_le_of_injective project hProject
    _ = _ := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl]
      congr 2
      rw [Fintype.card_congr e.symm, Fintype.card_fin, hRank]

open scoped Classical in
/-- Equation systems on separate Boolean rows may use different subsets and ranks. -/
theorem row_systems_card_le [Fintype T]
    {E : T → Type*} [∀ i, Fintype (E i)]
    (A : ∀ i, Matrix (E i) D F) (rhs : ∀ i, E i → F)
    (hA : ∀ i, LinearIndependent F (A i).row) :
    Fintype.card {Z : T → D → Bool // ∀ i, (A i).mulVec (bit ∘ Z i) = rhs i} ≤
      ∏ i, 2 ^ (Fintype.card D - Fintype.card (E i)) := by
  classical
  let split (Z : {Z : T → D → Bool // ∀ i, (A i).mulVec (bit ∘ Z i) = rhs i}) :
      ∀ i, {r : D → Bool // (A i).mulVec (bit ∘ r) = rhs i} :=
    fun i => ⟨Z.val i, Z.property i⟩
  calc
    _ ≤ Fintype.card (∀ i, {r : D → Bool // (A i).mulVec (bit ∘ r) = rhs i}) :=
      Fintype.card_le_of_injective split fun a b h =>
        Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
    _ = ∏ i, Fintype.card {r : D → Bool // (A i).mulVec (bit ∘ r) = rhs i} :=
      Fintype.card_pi
    _ ≤ _ := Finset.prod_le_prod fun i _ => system_card_le (A i) (hA i) (rhs i)

#print axioms system_card_le
#print axioms row_systems_card_le

end PEqualNP.Research.BooleanAffineFibers
