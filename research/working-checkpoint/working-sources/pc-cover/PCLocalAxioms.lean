import PCIndicators
import PEqualNP.Defs.ProofComplexityGeneral
import PEqualNP.ProofComplexity.Helpers.BoolVanish

namespace PEqualNP.ResolutionCover.PCLocal

open MvPolynomial PEqualNP.ProofComplexity PEqualNP.ProofComplexity.Helpers

variable {V W : Type}

def literalEmbedding (S : Finset V) : Literal ↥S ↪ Literal V where
  toFun l := (l.1.val, l.2)
  inj' := by
    intro l l' h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun k : Literal V => k.2) h)

/-- View a clause on a local set of variables as a clause on all variables. -/
def mapClause (S : Finset V) (C : Clause ↥S) : Clause V := C.map (literalEmbedding S)

/-- Restrict a falsified clause to any scope containing all of its variables. -/
theorem falsifies_on_scope [DecidableEq V] {F : Set (Clause V)} {S : Finset V} {C : Clause V}
    (hC : C ∈ F) (scope : C.image Prod.fst ⊆ S) {a : V → Bool} {b : ↥S → Bool}
    (agree : ∀ v : ↥S, a v.val = b v) (hfalse : ¬ ClauseSat a C) :
    ∃ C' : Clause ↥S, mapClause S C' ∈ F ∧ ¬ ClauseSat b C' := by
  let restrictLiteral : ↥C ↪ Literal ↥S :=
    ⟨fun l => (⟨l.val.1, scope (Finset.mem_image_of_mem Prod.fst l.property)⟩, l.val.2), by
      intro l r h
      apply Subtype.ext
      exact Prod.ext (congrArg (fun k : Literal ↥S => k.1.val) h)
        (congrArg (fun k : Literal ↥S => k.2) h)⟩
  let C' := C.attach.map restrictLiteral
  have hmap : mapClause S C' = C := by
    apply Finset.ext
    intro l
    constructor
    · intro hl
      obtain ⟨k, hk, heq⟩ := Finset.mem_map.mp hl
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hk
      change z.val = l at heq
      exact heq ▸ z.property
    · intro hl
      let z : ↥C := ⟨l, hl⟩
      exact Finset.mem_map.mpr ⟨restrictLiteral z,
        Finset.mem_map.mpr ⟨z, Finset.mem_attach C z, rfl⟩, rfl⟩
  refine ⟨C', hmap.symm ▸ hC, ?_⟩
  rintro ⟨l, hl, heq⟩
  apply hfalse
  refine ⟨literalEmbedding S l, ?_, (agree l.1).trans heq⟩
  rw [← hmap]
  exact Finset.mem_map_of_mem _ hl

theorem rename_clausePoly (S : Finset V) (C : Clause ↥S) :
    rename Subtype.val (clausePoly C) = clausePoly (mapClause S C) := by
  unfold clausePoly mapClause
  rw [map_prod, Finset.prod_map]
  refine Finset.prod_congr rfl fun l _ => ?_
  change rename Subtype.val (if l.2 = true then 1 + X l.1 else X l.1) =
    if l.2 = true then 1 + X l.1.val else X l.1.val
  by_cases h : l.2 = true <;> simp [h]

private theorem rename_derivation (F : Set (Clause V)) (S : Finset V) {B : ℕ}
    {p : MvPolynomial ↥S (ZMod 2)}
    (h : PCDerivable (cnfSystem {C : Clause ↥S | mapClause S C ∈ F}) B p) :
    PCDerivable (cnfSystem F) B (rename Subtype.val p) := by
  induction h with
  | @ax q hq hd =>
      refine .ax ?_ ((totalDegree_rename_le (Subtype.val : ↥S → V) q).trans hd)
      rcases hq with ⟨v, rfl⟩ | ⟨C, hC, rfl⟩
      · exact Or.inl ⟨v.val, by simp⟩
      · exact Or.inr ⟨mapClause S C, hC, rename_clausePoly S C⟩
  | zero =>
      rw [map_zero]
      exact .zero
  | add _ _ ih₁ ih₂ =>
      rw [map_add]
      exact .add ih₁ ih₂
  | @mulX j q _ hd ih =>
      have hdeg := (totalDegree_rename_le (Subtype.val : ↥S → V) (X j * q)).trans hd
      simp only [map_mul, rename_X] at hdeg ⊢
      exact .mulX j.val ih hdeg

noncomputable def indicator [Fintype W] (a : W → Bool) : MvPolynomial W (ZMod 2) :=
  ∏ j, fac a j

theorem indicator_degree [Fintype W] (a : W → Bool) :
    (indicator a).totalDegree ≤ Fintype.card W := by
  simpa [indicator] using totalDegree_prod_fac_le a Finset.univ

/-- Multiply the falsified clause by the missing factors of its assignment indicator. -/
theorem derive_indicator [Fintype W] {F : Set (Clause W)} {B : ℕ}
    (hB : Fintype.card W ≤ B) {a : W → Bool} {C : Clause W}
    (hC : C ∈ F) (hfalse : ¬ ClauseSat a C) :
    PCDerivable (cnfSystem F) B (indicator a) := by
  classical
  have hsign : ∀ l ∈ C, a l.1 = !l.2 := by
    intro l hl
    have hne : a l.1 ≠ l.2 := fun h => hfalse ⟨l, hl, h⟩
    revert hne
    cases a l.1 <;> cases l.2 <;> simp
  have hinj : Set.InjOn (fun l : Literal W => l.1) (C : Set (Literal W)) := by
    intro l hl l' hl' h
    have h' : l.1 = l'.1 := h
    have hleft := hsign l hl
    rw [h'] at hleft
    have heq : (!l.2) = !l'.2 := hleft.symm.trans (hsign l' hl')
    exact Prod.ext h' (by simpa using heq)
  let vars : Finset W := C.image Prod.fst
  have hcl : clausePoly C = ∏ j ∈ vars, fac a j := by
    rw [show vars = C.image Prod.fst from rfl, Finset.prod_image hinj]
    unfold clausePoly
    refine Finset.prod_congr rfl fun l hl => ?_
    unfold fac
    rw [hsign l hl]
    cases l.2 <;> simp
  have hsplit : indicator a = (∏ j ∈ varsᶜ, fac a j) * clausePoly C := by
    rw [indicator, hcl, Finset.prod_compl_mul_prod]
  have hdegree : (∏ j ∈ varsᶜ, fac a j).totalDegree + (clausePoly C).totalDegree ≤ B := by
    rw [hcl]
    have h := Nat.add_le_add (totalDegree_prod_fac_le a varsᶜ) (totalDegree_prod_fac_le a vars)
    rw [Nat.add_comm varsᶜ.card vars.card, Finset.card_add_card_compl] at h
    exact h.trans hB
  have hax : PCDerivable (cnfSystem F) B (clausePoly C) :=
    .ax (Or.inr ⟨C, hC, rfl⟩) (by omega)
  rw [hsplit]
  exact pcDerivable_mono (pcDerivable_mul_left hax _) (max_le le_rfl hdegree) subset_rfl

def cubePoint (a : W → Bool) (j : W) : ZMod 2 := if a j then 1 else 0

private theorem zmod_two_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

theorem cubePoint_of_value (x : W → ZMod 2) : cubePoint (fun j => decide (x j = 1)) = x := by
  funext j
  rcases zmod_two_cases (x j) with h | h <;> simp [cubePoint, h]

theorem eval_indicator [Fintype W] (x : W → ZMod 2) (a : W → Bool) :
    eval x (indicator a) = if a = (fun j => decide (x j = 1)) then 1 else 0 := by
  classical
  have h : (∀ j, x j = 1 ↔ a j = true) ↔ a = (fun j => decide (x j = 1)) := by
    constructor
    · intro hall
      funext j
      have := hall j
      cases ha : a j <;> simp_all
    · rintro rfl
      simp
  simp only [indicator, map_prod, eval_fac, Finset.prod_boole, Finset.mem_univ, true_implies, h]

private noncomputable def interpolant [Fintype W] (p : MvPolynomial W (ZMod 2)) :
    MvPolynomial W (ZMod 2) := by
  classical
  exact ∑ a : W → Bool, if eval (cubePoint a) p = 0 then 0 else indicator a

private theorem eval_interpolant [Fintype W] (p : MvPolynomial W (ZMod 2)) (x : W → ZMod 2) :
    eval x (interpolant p) = eval x p := by
  classical
  unfold interpolant
  rw [map_sum, Finset.sum_eq_single (fun j => decide (x j = 1))]
  · rw [cubePoint_of_value]
    rcases zmod_two_cases (eval x p) with hp | hp <;> simp [hp, eval_indicator]
  · intro a _ ha
    split_ifs <;> simp [eval_indicator, ha]
  · simp

/-- A degree-bounded consequence of the CNF on a finite set of variables. -/
theorem derive_finite [Fintype W] (F : Set (Clause W)) (p : MvPolynomial W (ZMod 2))
    (h : ∀ x : W → ZMod 2, eval x p ≠ 0 →
      ∃ C ∈ F, ¬ ClauseSat (fun j => decide (x j = 1)) C) :
    PCDerivable (cnfSystem F) (max p.totalDegree (Fintype.card W)) p := by
  classical
  let B := max p.totalDegree (Fintype.card W)
  have hlocal : Fintype.card W ≤ B := le_max_right _ _
  have hind : PCDerivable (cnfSystem F) B (interpolant p) := by
    unfold interpolant
    refine pcDerivable_sum _ _ fun a _ => ?_
    split_ifs with ha
    · exact .zero
    · obtain ⟨C, hC, hf⟩ := h (cubePoint a) ha
      have heq : (fun j => decide (cubePoint a j = 1)) = a := by
        funext j
        cases h : a j <;> simp [cubePoint, h]
      rw [heq] at hf
      exact derive_indicator hlocal hC hf
  have hinterp : (interpolant p).totalDegree ≤ B := by
    unfold interpolant
    refine totalDegree_finsetSum_le fun a _ => ?_
    split_ifs
    · simp
    · exact (indicator_degree a).trans hlocal
  have hvan : PCDerivable (cnfSystem F) B (p + interpolant p) := by
    refine BoolVanish.vanish_derivable W (cnfSystem F) B _ ?_ ?_ ?_
    · intro j
      exact Or.inl ⟨j, rfl⟩
    · exact (totalDegree_add _ _).trans (max_le (le_max_left _ _) hinterp)
    · intro x
      rw [map_add, eval_interpolant]
      rcases zmod_two_cases (eval x p) with hp | hp <;> rw [hp] <;> decide
  have hsum := PCDerivable.add hvan hind
  rw [add_assoc, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul, add_zero] at hsum
  exact hsum

/-- Use only clauses whose variables all belong to `S`, preserving the local degree bound. -/
theorem derive (F : Set (Clause V)) (S : Finset V) (p : MvPolynomial ↥S (ZMod 2))
    (h : ∀ x : ↥S → ZMod 2, eval x p ≠ 0 →
      ∃ C : Clause ↥S, mapClause S C ∈ F ∧ ¬ ClauseSat (fun j => decide (x j = 1)) C) :
    PCDerivable (cnfSystem F) (max p.totalDegree S.card) (rename Subtype.val p) := by
  apply rename_derivation F S
  simpa using derive_finite {C : Clause ↥S | mapClause S C ∈ F} p h

end PEqualNP.ResolutionCover.PCLocal
