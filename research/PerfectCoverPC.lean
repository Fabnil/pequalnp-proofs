import BalancedPerfectCoverResolution
import PEqualNP.ProofComplexity.L043
import PEqualNP.ProofComplexity.L046
import PEqualNP.ProofComplexity.Helpers.ThreeCnf

/-!
# Polynomial calculus for balanced perfect three-dimensional matching

A local Boolean encoding replays a target refutation of degree D in degree at
most max (d * D) (max (2 * d) (a + d * w)), for coordinate support d, local
guard size a, and target clause width w.

Apply this to bounded-degree graph pigeonhole CNFs after the accepted
width-three reduction, then to the high-girth tripartite board. Deleting
forbidden rows preserves the polynomial-calculus lower bound and leaves
ordinary perfect matching with three equally large nonempty parts.

Check the prior resolution-cover modules in dependency order before checking
this file under the project's Lean toolchain.
-/
/-! The assignment-indicator lemmas from `PEqualNP/ProofComplexity/Helpers/DegSizeArith.lean`. -/

namespace PEqualNP.ProofComplexity.DegSizeArith

open MvPolynomial

variable {V : Type}

/-- The factor of the indicator polynomial of the assignment `a` at the variable `v`. -/
noncomputable def fac (a : V → Bool) (v : V) : MvPolynomial V (ZMod 2) :=
  if a v = true then X v else 1 + X v

theorem totalDegree_fac_le (a : V → Bool) (v : V) : (fac a v).totalDegree ≤ 1 := by
  unfold fac
  split_ifs
  · rw [totalDegree_X]
  · refine (totalDegree_add _ _).trans ?_
    rw [totalDegree_one, totalDegree_X]
    simp

theorem totalDegree_prod_fac_le (a : V → Bool) (S : Finset V) :
    (∏ v ∈ S, fac a v).totalDegree ≤ S.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ S, (fac a v).totalDegree ≤ ∑ _v ∈ S, 1 :=
        Finset.sum_le_sum fun v _ => totalDegree_fac_le a v
    _ = S.card := by simp

theorem eval_fac (a : V → Bool) (x : V → ZMod 2) (v : V) :
    eval x (fac a v) = if (x v = 1 ↔ a v = true) then 1 else 0 := by
  unfold fac
  have hx : x v = 0 ∨ x v = 1 := by
    generalize x v = c
    revert c
    decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hx with h | h <;> cases a v <;> simp [h, h11]

end PEqualNP.ProofComplexity.DegSizeArith

namespace PEqualNP.ResolutionCover.PCLocal

open MvPolynomial PEqualNP.ProofComplexity PEqualNP.ProofComplexity.Helpers
open PEqualNP.ProofComplexity.DegSizeArith (fac totalDegree_prod_fac_le eval_fac)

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

namespace PEqualNP.ResolutionCover.LocalEncoding

open MvPolynomial PEqualNP.ProofComplexity PEqualNP.ProofComplexity.Helpers

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private noncomputable def truthPolynomial {V : Type} [Fintype V] (f : (V → Bool) → Bool) :
    MvPolynomial V (ZMod 2) := by
  classical
  exact ∑ b : V → Bool, if f b then PCLocal.indicator b else 0

private theorem truthPolynomial_degree {V : Type} [Fintype V] (f : (V → Bool) → Bool) :
    (truthPolynomial f).totalDegree ≤ Fintype.card V := by
  classical
  unfold truthPolynomial
  refine totalDegree_finsetSum_le fun b _ => ?_
  split
  · exact PCLocal.indicator_degree b
  · simp

private theorem eval_truthPolynomial {V : Type} [Fintype V] (f : (V → Bool) → Bool)
    (x : V → ZMod 2) :
    eval x (truthPolynomial f) = bit (f (fun i => decide (x i = 1))) := by
  classical
  let b₀ (i : V) := decide (x i = 1)
  have hb₀ : (fun i => decide (x i = 1)) = b₀ := rfl
  rw [hb₀, truthPolynomial, map_sum, Finset.sum_eq_single b₀]
  · by_cases hf : f b₀ = true <;> simp [hf, bit, PCLocal.eval_indicator, hb₀]
  · intro b _ hb
    by_cases hf : f b = true <;> simp [hf, PCLocal.eval_indicator, hb₀, hb]
  · simp

variable {U V : Type} [DecidableEq U]
variable {F : Set (Clause U)} {G : Set (Clause V)} {d a : Nat}

private def extend {β : Type} {S : Finset U} (x : ↥S → β) (fallback : β) (u : U) : β :=
  if h : u ∈ S then x ⟨u,h⟩ else fallback

@[simp] private theorem extend_val {β : Type} {S : Finset U} (x : ↥S → β)
    (fallback : β) (u : ↥S) : extend x fallback u.val = x u := by simp [extend, u.property]

private noncomputable def coordinate (E : LocalEncoding F G d a) (j : V) :
    MvPolynomial ↥(E.support j) (ZMod 2) :=
  truthPolynomial (fun b => E.assign (extend b false) j)

private noncomputable def substitution (E : LocalEncoding F G d a) (j : V) :
    MvPolynomial U (ZMod 2) :=
  rename Subtype.val (E.coordinate j)

private theorem coordinate_degree (E : LocalEncoding F G d a) (j : V) :
    (E.coordinate j).totalDegree ≤ d :=
  (truthPolynomial_degree _).trans (by simpa using E.bounded j)

private theorem substitution_degree (E : LocalEncoding F G d a) (j : V) :
    (E.substitution j).totalDegree ≤ d :=
  (totalDegree_rename_le _ _).trans (E.coordinate_degree j)

private theorem eval_substitution (E : LocalEncoding F G d a) (j : V) (x : U → ZMod 2) :
    eval x (E.substitution j) = bit (E.assign (fun i => decide (x i = 1)) j) := by
  rw [substitution, eval_rename, coordinate, eval_truthPolynomial]
  congr 1
  apply E.depends j
  intro i hi
  have present : i ∈ E.support j := hi
  simp [extend, present]

private noncomputable def inScope (E : LocalEncoding F G d a) (S : Finset U) (j : V) :
    MvPolynomial ↥S (ZMod 2) := by
  classical
  exact if h : E.support j ⊆ S then
    rename (fun i : ↥(E.support j) => ⟨i.val, h i.property⟩) (E.coordinate j)
  else 0

private theorem inScope_degree (E : LocalEncoding F G d a) (S : Finset U) (j : V) :
    (E.inScope S j).totalDegree ≤ d := by
  unfold inScope
  split
  · exact (totalDegree_rename_le _ _).trans (E.coordinate_degree j)
  · simp

private theorem rename_inScope (E : LocalEncoding F G d a) {S : Finset U} {j : V}
    (h : E.support j ⊆ S) :
    rename Subtype.val (E.inScope S j) = E.substitution j := by
  rw [inScope, dite_eq_left h, rename_rename]
  rfl

private theorem boolean_degree (j : V) :
    (X j * X j + X j : MvPolynomial V (ZMod 2)).totalDegree ≤ 2 := by
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_mul _ _).trans ?_) ?_ <;> simp

private theorem clause_degree (C : Clause V) : (clausePoly C).totalDegree ≤ C.card := by
  classical
  unfold clausePoly
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ C, 1 := Finset.sum_le_sum fun l _ => by
      split
      · exact (totalDegree_add _ _).trans (by simp)
      · simp
    _ = C.card := by simp

private theorem derive_boolean (E : LocalEncoding F G d a) (j : V) :
    PCDerivable (cnfSystem F) (d * 2)
      (bind₁ E.substitution (X j * X j + X j)) := by
  apply BoolVanish.vanish_derivable
  · intro i
    exact Or.inl ⟨i,rfl⟩
  · exact (totalDegree_bind₁_le _ E.substitution_degree _).trans
      (Nat.mul_le_mul_left _ (boolean_degree j))
  · intro x
    simp only [map_mul, map_add, bind₁_X_right, eval_substitution]
    cases E.assign (fun i => decide (x i = 1)) j <;> decide

private theorem eval_substituted_clause (E : LocalEncoding F G d a) (x : U → ZMod 2)
    {C : Clause V} (hC : ClauseSat (E.assign (fun i => decide (x i = 1))) C) :
    eval x (bind₁ E.substitution (clausePoly C)) = 0 := by
  classical
  obtain ⟨⟨j,b⟩,hl,value⟩ := hC
  simp only [clausePoly, map_prod]
  apply Finset.prod_eq_zero hl
  change E.assign (fun i => decide (x i = 1)) j = b at value
  simp only [apply_ite, map_add, map_one, bind₁_X_right, eval_substitution, value]
  cases b <;> decide

private theorem derive_clause (E : LocalEncoding F G d a) {C : Clause V} (hC : C ∈ G) :
    PCDerivable (cnfSystem F) (a + d * C.card) (bind₁ E.substitution (clausePoly C)) := by
  classical
  obtain ⟨guard,guardSize,localSat⟩ := E.axiom_local C hC
  let footprint := C.biUnion (fun l => E.support l.1)
  let S := guard ∪ footprint
  have hFoot : footprint.card ≤ d * C.card := by
    simpa [footprint, Nat.mul_comm] using
      (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum (s := C) (g := fun _ => d) (fun l _ => E.bounded l.1)))
  have hScope : S.card ≤ a + d * C.card :=
    (Finset.card_union_le guard footprint).trans (Nat.add_le_add guardSize hFoot)
  have hSub (l : Literal V) (hl : l ∈ C) : E.support l.1 ⊆ S :=
    fun _ hi => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,hl,hi⟩)
  let p := bind₁ (E.inScope S) (clausePoly C)
  have image : rename Subtype.val p = bind₁ E.substitution (clausePoly C) := by
    dsimp only [p]
    rw [rename_bind₁]
    simp only [clausePoly, map_prod]
    apply Finset.prod_congr rfl
    intro l hl
    split <;> simp [bind₁_X_right, E.rename_inScope (hSub l hl)]
  have degree : p.totalDegree ≤ d * C.card :=
    (totalDegree_bind₁_le _ (E.inScope_degree S) _).trans
      (Nat.mul_le_mul_left _ (clause_degree C))
  rw [← image]
  refine pcDerivable_mono (PCLocal.derive F S p ?_) (max_le (by omega) hScope) subset_rfl
  intro x hx
  let x' := extend x 0
  let α (u : U) := decide (x' u = 1)
  have falsified : ∃ D ∈ F, D.image Prod.fst ⊆ guard ∧ ¬ ClauseSat α D := by
    by_contra hn
    have holds : ClauseSat (E.assign α) C :=
      localSat α fun D hD sub => by
        by_contra hfalse
        exact hn ⟨D,hD,sub,hfalse⟩
    have hzero := E.eval_substituted_clause x' holds
    rw [← image, eval_rename] at hzero
    have agrees : (x' ∘ (Subtype.val : ↥S → U)) = x := by
      funext i
      simp [x']
    exact hx (agrees ▸ hzero)
  obtain ⟨D,hD,sub,hfalse⟩ := falsified
  exact PCLocal.falsifies_on_scope hD (sub.trans Finset.subset_union_left)
    (fun i => by simp [α,x']) hfalse

/-- Replay a polynomial-calculus refutation under a local Boolean encoding.
The target degree is multiplied by d, with a floor for the substituted Boolean
axioms and for target clauses of width bounded by w. -/
theorem replay_pc_refutation (E : LocalEncoding F G d a) {D w : Nat}
    (width : ∀ C ∈ G, C.card ≤ w) (refutes : PCRefutable (cnfSystem G) D) :
    PCRefutable (cnfSystem F) (max (d * D) (max (d * 2) (a + d * w))) := by
  let B := max (d * D) (max (d * 2) (a + d * w))
  let slack := B - d * D
  have rewind : d * D + slack = B := Nat.add_sub_of_le (le_max_left _ _)
  have replay := pcDerivable_replay (D := D) (s := slack) E.substitution
    E.substitution_degree 1 (by simp) (G := cnfSystem F) (F := cnfSystem G)
    (by
      intro p hp _
      rw [rewind, one_mul]
      rcases hp with ⟨j,rfl⟩ | ⟨C,hC,rfl⟩
      · exact pcDerivable_mono (E.derive_boolean j)
          ((le_max_left _ _).trans (le_max_right _ _)) subset_rfl
      · exact pcDerivable_mono (E.derive_clause hC)
          ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (width C hC)) _).trans
            ((le_max_right _ _).trans (le_max_right _ _))) subset_rfl)
    (show PCDerivable (cnfSystem G) D 1 from refutes)
  change PCDerivable (cnfSystem F) B 1
  simpa only [map_one, one_mul, rewind] using replay

end PEqualNP.ResolutionCover.LocalEncoding

namespace PEqualNP.ResolutionCover.PC

open PEqualNP.ProofComplexity
open PEqualNP.Expanders
open PEqualNP.ProofComplexity.Helpers
open PEqualNP.ProofComplexity.Helpers.ThreeCnf
open MvPolynomial

-- Graph PHP counting lemmas from PEqualNP.ProofComplexity.Helpers.PhpFinal.
/-- A graph of left degree at most `b` has at most `m * b` edges. -/
private theorem card_gedge_le {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hb : LeftDegLe G b) :
    Fintype.card (GEdge G) ≤ m * b := by
  classical
  rw [Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ((Finset.univ.filter (fun e : Fin m × Fin N => e.2 ∈ G e.1)).filter
        (fun e => e.1 = i)).card ≤ b := by
    intro i _
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_) (hb i)
    · intro e he
      have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      have h1 := (Finset.mem_filter.mp he'.1).2
      rw [he'.2] at h1
      exact Finset.mem_coe.mpr h1
    · intro e he e' he' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2
      exact Prod.ext (h1.trans h2.symm) h
  calc _ ≤ ∑ _i : Fin m, b := Finset.sum_le_sum hfib
    _ = m * b := by simp

/-- The clauses of the pigeonhole formula on a graph of left degree at most `b` have at most
`max b 2` literals. -/
private theorem graphPHP_width {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hb : LeftDegLe G b) :
    ∀ C ∈ graphPHP G, C.card ≤ max b 2 := by
  classical
  intro C hC
  rcases hC with ⟨i, rfl⟩ | ⟨e, e', -, -, rfl⟩
  · refine le_trans (le_trans
      (Finset.card_le_card_of_injOn (fun l : Literal (GEdge G) => l.1.1.2) ?_ ?_) (hb i))
      (le_max_left _ _)
    · intro l hl
      have hl' := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
      have h1 : l.1.1.2 ∈ G l.1.1.1 := l.1.2
      rw [hl'.1] at h1
      exact Finset.mem_coe.mpr h1
    · intro l hl l' hl' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hl')).2
      exact Prod.ext (Subtype.ext (Prod.ext (h1.1.trans h2.1.symm) h)) (h1.2.trans h2.2.symm)
  · exact le_trans Finset.card_le_two (le_max_right _ _)

-- Satisfiability and clause counting lemmas from
-- PEqualNP.ProofComplexity.Helpers.ThreeCnfFamily.
/-- With more pigeons than holes, the pigeonhole formula on a graph is unsatisfiable. -/
private theorem graphPHP_unsat {m N : ℕ} (G : BipGraph m N) (h : N < m) :
    ¬ Satisfiable (graphPHP G) := by
  classical
  rintro ⟨a, ha⟩
  have hp : ∀ i : Fin m, ∃ e : GEdge G, e.1.1 = i ∧ a e = true := by
    intro i
    obtain ⟨l, hl, hal⟩ := ha _ (Or.inl ⟨i, rfl⟩)
    have h2 := (Finset.mem_filter.mp hl).2
    exact ⟨l.1, h2.1, by rw [hal, h2.2]⟩
  choose g hg1 hg2 using hp
  obtain ⟨i, i', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (g i).1.2)
    (by simpa using h)
  obtain ⟨l, hl, hal⟩ := ha _ (Or.inr ⟨g i, g i', heq, by rw [hg1, hg1]; exact hne, rfl⟩)
  rcases Finset.mem_insert.mp hl with rfl | hl
  · simp [hg2] at hal
  · rw [Finset.mem_singleton] at hl
    subst hl
    simp [hg2] at hal

/-- With right degree at most `b`, there are at most `b` times the number of edges many pairs
of edges into the same hole. -/
private theorem card_pairs_le {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hR : RightDegLe G b) :
    ((Finset.univ : Finset (GEdge G × GEdge G)).filter (fun p => p.1.1.2 = p.2.1.2)).card
      ≤ Fintype.card (GEdge G) * b := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ e ∈ (Finset.univ : Finset (GEdge G)),
      (((Finset.univ : Finset (GEdge G × GEdge G)).filter
        (fun p => p.1.1.2 = p.2.1.2)).filter (fun p => p.1 = e)).card ≤ b := by
    intro e _
    refine le_trans (Finset.card_le_card_of_injOn (t := rightNbrs G e.1.2)
      (fun p : GEdge G × GEdge G => p.2.1.1) ?_ ?_) (hR e.1.2)
    · intro p hp
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have h1 := (Finset.mem_filter.mp hp'.1).2
      have h2 : p.2.1.2 ∈ G p.2.1.1 := p.2.2
      rw [← h1, hp'.2] at h2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · intro p hp p' hp' h
      have hq := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
      have h1 := (Finset.mem_filter.mp hq.1).2
      have h1' := (Finset.mem_filter.mp hq'.1).2
      have e1 : p.1 = p'.1 := hq.2.trans hq'.2.symm
      have e2 : p.2.1.2 = p'.2.1.2 := by rw [← h1, ← h1', e1]
      exact Prod.ext e1 (Subtype.ext (Prod.ext h e2))
  calc _ ≤ ∑ _e : GEdge G, b := Finset.sum_le_sum hfib
    _ = Fintype.card (GEdge G) * b := by simp

/-- With left and right degrees at most `b`, the pigeonhole formula on a graph has at most
`m + m * b * b` clauses. -/
private theorem card_graphPHP_le {m N : ℕ} (G : BipGraph m N) (b : ℕ) (hL : LeftDegLe G b)
    (hR : RightDegLe G b) [Fintype ↥(graphPHP G)] :
    Fintype.card ↥(graphPHP G) ≤ m + m * b * b := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (GEdge G × GEdge G),
      S = Finset.univ.filter (fun p => p.1.1.2 = p.2.1.2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Clause (GEdge G)),
      T = (Finset.univ : Finset (Fin m)).image
          (fun i => Finset.univ.filter (fun l : Literal (GEdge G) => l.1.1.1 = i ∧ l.2 = true))
        ∪ S.image (fun p => {(p.1, false), (p.2, false)}) := ⟨_, rfl⟩
  have hsub : ∀ C, C ∈ graphPHP G → C ∈ T := by
    rintro C (⟨i, rfl⟩ | ⟨e, e', h, -, rfl⟩)
    · rw [hT]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · rw [hT]
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e, e'), ?_, rfl⟩)
      rw [hS]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hinj : Function.Injective
      (fun x : ↥(graphPHP G) => (⟨x.1, hsub x.1 x.2⟩ : {C // C ∈ T})) :=
    fun x y h => Subtype.ext (congrArg (fun z : {C // C ∈ T} => z.1) h)
  have hSc : S.card ≤ m * b * b := by
    rw [hS]
    exact le_trans (card_pairs_le G b hR)
      (Nat.mul_le_mul_right _ (card_gedge_le G b hL))
  have hTc : T.card ≤ m + S.card := by
    rw [hT]
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ Finset.card_image_le)
    refine le_trans Finset.card_image_le ?_
    simp
  calc Fintype.card ↥(graphPHP G) ≤ Fintype.card {C // C ∈ T} :=
        Fintype.card_le_of_injective _ hinj
    _ = T.card := Fintype.card_coe T
    _ ≤ m + S.card := hTc
    _ ≤ m + m * b * b := Nat.add_le_add_left hSc _

private theorem to3_nonempty {V : Type} (F : Set (Clause V)) (w : Nat) :
    ∀ C ∈ to3 F w, C.Nonempty := by
  classical
  rintro C ⟨D, rfl | ⟨i, l, _, rfl⟩ | rfl⟩ <;> simp

/-- A width-`w` clause contributes two end clauses and at most `w` transition clauses. -/
private theorem finite_to3 {V : Type} [Fintype V] (F : Set (Clause V))
    [Fintype ↥F] (w : Nat) (width : ∀ C ∈ F, C.card ≤ w) :
    ∃ H : Finset (Clause (V ⊕ (↥F × Fin (w + 1)))),
      (↑H : Set (Clause (V ⊕ (↥F × Fin (w + 1))))) = to3 F w ∧
      H.card ≤ Fintype.card ↥F * (w + 2) := by
  classical
  let atSlot (p : ↥F × (Fin w ⊕ Bool)) : Clause (V ⊕ (↥F × Fin (w + 1))) :=
    match p.2 with
    | Sum.inl i =>
      match p.1.1.toList[i.val]? with
      | none => ∅
      | some l =>
        {(Sum.inr (p.1, idx w i.val), false), (Sum.inl l.1, l.2),
          (Sum.inr (p.1, idx w (i.val + 1)), true)}
    | Sum.inr false => {(Sum.inr (p.1, idx w 0), true)}
    | Sum.inr true => {(Sum.inr (p.1, idx w p.1.1.card), false)}
  have finite : (to3 F w).Finite := Set.toFinite _
  refine ⟨finite.toFinset, finite.coe_toFinset, ?_⟩
  have included : finite.toFinset ⊆ Finset.univ.image atSlot := by
    intro C hC
    rcases finite.mem_toFinset.mp hC with ⟨D, rfl | ⟨i, l, hget, rfl⟩ | rfl⟩
    · exact Finset.mem_image.mpr ⟨(D, Sum.inr false), Finset.mem_univ _, rfl⟩
    · obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hget
      have iw : i < w := (by simpa only [Finset.length_toList] using hi :
        i < D.1.card).trans_le (width _ D.2)
      refine Finset.mem_image.mpr ⟨(D, Sum.inl ⟨i, iw⟩), Finset.mem_univ _, ?_⟩
      simp [atSlot, hget]
    · exact Finset.mem_image.mpr ⟨(D, Sum.inr true), Finset.mem_univ _, rfl⟩
  calc
    finite.toFinset.card ≤ (Finset.univ.image atSlot).card := Finset.card_le_card included
    _ ≤ (Finset.univ : Finset (↥F × (Fin w ⊕ Bool))).card := Finset.card_image_le
    _ = Fintype.card ↥F * (w + 2) := by simp [Fintype.card_prod, Fintype.card_sum]

-- Clause renaming follows ThreeCnfFamily; degree preservation follows
-- PEqualNP.ProofComplexity.Helpers.LiftRankSmall.
private def ren {V W : Type} [DecidableEq W] (e : V ≃ W) (C : Clause V) : Clause W :=
  C.image (fun l => (e l.1, l.2))

private theorem ren_inverse {V W : Type} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (C : Clause V) : ren e.symm (ren e C) = C := by
  unfold ren
  rw [Finset.image_image]
  change C.image (fun l : Literal V => (e.symm (e l.1), l.2)) = C
  simp

private theorem ren_unsat {V W : Type} [DecidableEq W] (e : V ≃ W)
    (F : Set (Clause V)) (h : ¬ Satisfiable F) : ¬ Satisfiable (ren e '' F) := by
  rintro ⟨a, ha⟩
  refine h ⟨fun v => a (e v), fun C hC => ?_⟩
  obtain ⟨l', hl', hal⟩ := ha _ ⟨C, hC, rfl⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
  exact ⟨l, hl, hal⟩

private theorem rename_clausePoly {V W : Type} [DecidableEq W] (e : V ≃ W) (C : Clause V) :
    MvPolynomial.rename e (clausePoly C) = clausePoly (ren e C) := by
  unfold clausePoly ren
  rw [map_prod, Finset.prod_image]
  · refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs <;> simp
  · intro l _ l' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) h.2

private theorem rename_pc {V W : Type} [DecidableEq W] (e : V ≃ W) (F : Set (Clause V))
    (d : Nat) (h : PCRefutable (cnfSystem F) d) :
    PCRefutable (cnfSystem (ren e '' F)) d := by
  have hr := pcDerivable_replay (F := cnfSystem F) (G := cnfSystem (ren e '' F))
    (T := 1) (D := d) (s := 0) (fun v => MvPolynomial.X (e v)) (fun j => by simp)
    1 (by simp) ?_ h
  · simpa [PCRefutable] using hr
  · intro a ha hdeg
    have hb : MvPolynomial.bind₁ (fun v => (MvPolynomial.X (e v) : MvPolynomial W (ZMod 2))) a
        = MvPolynomial.rename e a := by
      have := MvPolynomial.bind₁_rename (R := ZMod 2) MvPolynomial.X e a
      rw [MvPolynomial.bind₁_X_left] at this
      exact this.symm
    rw [one_mul, hb, one_mul, add_zero]
    have hdeg' := (MvPolynomial.totalDegree_rename_le e a).trans hdeg
    refine .ax ?_ hdeg'
    rcases ha with ⟨v, rfl⟩ | ⟨C, hC, rfl⟩
    · exact Or.inl ⟨e v, by simp⟩
    · exact Or.inr ⟨ren e C, ⟨C, hC, rfl⟩, rename_clausePoly e C⟩

private theorem ren_pc_lower {V W : Type} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (F : Set (Clause V)) (d : Nat)
    (h : ¬ PCRefutable (cnfSystem F) d) :
    ¬ PCRefutable (cnfSystem (ren e '' F)) d := by
  intro renamed
  apply h
  have back := rename_pc e.symm (ren e '' F) d renamed
  have eq : ren e.symm '' (ren e '' F) = F := by
    rw [Set.image_image]
    have comp : (fun C => ren e.symm (ren e C)) = id := funext (ren_inverse e)
    rw [comp, Set.image_id]
  rwa [eq] at back

/-- Unsatisfiable nonempty-clause 3-CNFs with linearly many variables and clauses and a linear
polynomial-calculus degree lower bound over `ZMod 2`. -/
theorem hard_3cnf_family :
    ∃ K A : Nat, 0 < K ∧ 0 < A ∧ ∀ N : Nat, 2 * K ≤ N →
      ∃ (n : Nat) (F : Finset (Clause (Fin n))),
        (∀ C ∈ F, C.Nonempty ∧ C.card ≤ 3) ∧
        ¬ Satisfiable (↑F : Set (Clause (Fin n))) ∧
        ¬ PCRefutable (cnfSystem (↑F : Set (Clause (Fin n)))) (N / K) ∧
        n + F.card ≤ A * N := by
  classical
  obtain ⟨b, s₀, n₀, spos, graphs⟩ := L043
  let w := max b 2
  have wtwo : 2 ≤ w := le_max_right _ _
  have bw : b ≤ w := le_max_left _ _
  let K := max (4 * s₀ * w) (max n₀ ((4 * w + 2) * s₀))
  let A₀ := w + (1 + w * w) * (2 * w + 3)
  have kbase : 4 * s₀ * w ≤ K := le_max_left _ _
  have kpos : 0 < K := by
    have positive : 0 < 4 * s₀ * w :=
      Nat.mul_pos (Nat.mul_pos (by decide) spos) (by omega)
    exact positive.trans_le kbase
  have apos : 0 < 2 * A₀ := by unfold A₀; omega
  refine ⟨K, 2 * A₀, kpos, apos, ?_⟩
  intro N large
  have npos : 1 ≤ N := by omega
  have max_le_K : max n₀ ((4 * w + 2) * s₀) ≤ K := le_max_right _ _
  have start : n₀ ≤ N := (le_max_left _ _).trans (max_le_K.trans (by omega))
  have extra : 2 * ((4 * w + 2) * s₀) ≤ N :=
    (Nat.mul_le_mul_left 2 ((le_max_right _ _).trans max_le_K)).trans large
  obtain ⟨G, left, right, expands⟩ := graphs N start
  let D := N / K
  have degree : 2 * (w * D + 2 * w + 1) ≤ N / s₀ := by
    rw [Nat.le_div_iff_mul_le spos]
    have limit : 4 * (s₀ * w * D) ≤ N := calc
      4 * (s₀ * w * D) = (4 * s₀ * w) * D := by ring
      _ ≤ K * D := Nat.mul_le_mul_right D kbase
      _ = D * K := Nat.mul_comm _ _
      _ ≤ N := Nat.div_mul_le_self N K
    have eq : 2 * (w * D + 2 * w + 1) * s₀ =
        2 * (s₀ * w * D) + (4 * w + 2) * s₀ := by ring
    rw [eq]
    omega
  let F₀ := graphPHP G
  have wide : ∀ C ∈ F₀, C.card ≤ w := graphPHP_width G b left
  have hard : ¬ PCRefutable (cnfSystem (to3 F₀ w)) D :=
    to3_pc_lower F₀ w D (by omega) wide (L046 (N + 1) N G (N / s₀) _ expands degree)
  let instF : Fintype ↥F₀ := Fintype.ofFinite _
  let V := GEdge G ⊕ (↥F₀ × Fin (w + 1))
  let e := Fintype.equivFin V
  obtain ⟨F₃, exact3, card3⟩ := finite_to3 F₀ w wide
  let F := F₃.image (ren e)
  have renamed : (↑F : Set (Clause (Fin (Fintype.card V)))) = ren e '' to3 F₀ w := by
    unfold F
    rw [Finset.coe_image, exact3]
  refine ⟨Fintype.card V, F, ?_, ?_, ?_, ?_⟩
  · intro C hc
    obtain ⟨C₃, hc₃, rfl⟩ := Finset.mem_image.mp hc
    have hmem : C₃ ∈ to3 F₀ w := exact3 ▸ (show C₃ ∈ (↑F₃ : Set _) from hc₃)
    obtain ⟨l, hl⟩ := to3_nonempty F₀ w C₃ hmem
    exact ⟨⟨(e l.1, l.2), Finset.mem_image_of_mem _ hl⟩,
      Finset.card_image_le.trans (to3_width F₀ w C₃ hmem)⟩
  · rw [renamed]
    exact ren_unsat e _ (to3_unsat F₀ w (graphPHP_unsat G (Nat.lt_succ_self N)))
  · rw [renamed]
    exact ren_pc_lower e _ D hard
  · have edges : Fintype.card (GEdge G) ≤ (N + 1) * w :=
      (card_gedge_le G b left).trans (Nat.mul_le_mul_left _ bw)
    have clauses : Fintype.card ↥F₀ ≤ (N + 1) * (1 + w * w) := calc
      Fintype.card ↥F₀ ≤ (N + 1) + (N + 1) * b * b := card_graphPHP_le G b left right
      _ ≤ (N + 1) + (N + 1) * w * w :=
        Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ bw) bw) _
      _ = (N + 1) * (1 + w * w) := by ring
    have varCount : Fintype.card V ≤
        (N + 1) * w + ((N + 1) * (1 + w * w)) * (w + 1) := by
      rw [show Fintype.card V = Fintype.card (GEdge G) + Fintype.card ↥F₀ * (w + 1)
        from to3_card F₀ w]
      exact Nat.add_le_add edges (Nat.mul_le_mul_right _ clauses)
    have finalClauses : F.card ≤ ((N + 1) * (1 + w * w)) * (w + 2) :=
      (Finset.card_image_le.trans card3).trans (Nat.mul_le_mul_right _ clauses)
    calc
      Fintype.card V + F.card ≤
          (N + 1) * w + ((N + 1) * (1 + w * w)) * (w + 1) +
          ((N + 1) * (1 + w * w)) * (w + 2) :=
        Nat.add_le_add varCount finalClauses
      _ = (N + 1) * A₀ := by unfold A₀; ring
      _ ≤ (2 * N) * A₀ := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * A₀) * N := by ring

end PEqualNP.ResolutionCover.PC

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.ProofComplexity.Helpers
  (pcDerivable_mono pcDerivable_mul_left pcDerivable_replay totalDegree_bind₁_le)
open MvPolynomial

private theorem clause_degree {V : Type} (C : Clause V) : (clausePoly C).totalDegree ≤ C.card := by
  unfold clausePoly
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ C, (1 : Nat) := by
      apply Finset.sum_le_sum
      intro l _
      split
      · exact (totalDegree_add _ _).trans (by rw [totalDegree_one, totalDegree_X]; decide)
      · rw [totalDegree_X]
    _ = _ := by simp

private theorem clause_axiom {V : Type} {F : Set (Clause V)} {D : Nat} {C : Clause V}
    (mem : C ∈ F) (width : C.card ≤ D) : PCDerivable (cnfSystem F) D (clausePoly C) :=
  .ax (Or.inr ⟨C,mem,rfl⟩) ((clause_degree C).trans width)

private theorem twice_zero {V : Type} : (2 : MvPolynomial V (ZMod 2)) = 0 := by
  rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

/-- A unit setting a variable to zero removes its positive literal without raising degree. -/
private theorem filter_positive {V : Type} [DecidableEq V] {F : Set (Clause V)} {D : Nat}
    (keep : Literal V → Prop) [DecidablePred keep] (A : Clause V) (width : A.card ≤ D)
    (given : PCDerivable (cnfSystem F) D (clausePoly A))
    (units : ∀ l ∈ A, ¬ keep l → l.2 = true ∧ PCDerivable (cnfSystem F) D (X l.1)) :
    PCDerivable (cnfSystem F) D (clausePoly (A.filter keep)) := by
  classical
  by_cases all : ∀ l ∈ A, keep l
  · rwa [Finset.filter_eq_self.mpr all]
  obtain ⟨l,failure⟩ := not_forall.mp all
  obtain ⟨present,removed⟩ := not_imp.mp failure
  obtain ⟨positive,unit⟩ := units l present removed
  let R := A.erase l
  have shrinks : R.card < A.card := Finset.card_erase_lt_of_mem present
  have cost : (clausePoly R).totalDegree + (X l.1 : MvPolynomial V (ZMod 2)).totalDegree ≤ D := by
    rw [totalDegree_X]
    exact (Nat.add_le_add_right (clause_degree R) 1).trans (by omega)
  have correction := pcDerivable_mul_left unit (clausePoly R)
  rw [max_eq_left cost] at correction
  have factor : clausePoly A = (1+X l.1)*clausePoly R := by
    calc
      clausePoly A = clausePoly (insert l R) := congrArg clausePoly (Finset.insert_erase present).symm
      _ = _ := by
        unfold clausePoly
        rw [Finset.prod_insert (Finset.notMem_erase _ _), ite_eq_left positive]
  have sum := PCDerivable.add given correction
  rw [factor] at sum
  have cancel : (1+X l.1)*clausePoly R + clausePoly R*X l.1 = clausePoly R := by
    rw [add_mul, one_mul, mul_comm (clausePoly R) (X l.1), add_assoc,
      ← two_mul, twice_zero, zero_mul, add_zero]
  rw [cancel] at sum
  have same : R.filter keep = A.filter keep := by
    ext u
    simp only [R, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun eq => removed (eq ▸ h.2),h.1⟩,h.2⟩⟩
  rw [← same]
  exact filter_positive keep R (shrinks.le.trans width) sum
    (fun u member => units u (Finset.mem_of_mem_erase member))
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem present

private def pcFiber (B : Finset Triple) (p : Label) : Finset ↥B :=
  Finset.univ.filter (fun t : ↥B => t.val p.1 = p.2)

private theorem mem_pcFiber {B : Finset Triple} {p : Label} {t : ↥B} :
    t ∈ pcFiber B p ↔ t.val p.1 = p.2 := by simp [pcFiber]

private theorem need_of_trim_incident {B : Finset Triple} {need : Label → Prop} {p : Label}
    (hit : incident (trimBoard B need) p) : need p := by
  obtain ⟨t,present,atLabel⟩ := hit
  rcases p with ⟨i,j⟩
  have needed := (mem_trimBoard.mp present).2 i
  change t i = j at atLabel
  rwa [← atLabel]

private theorem pc_removed_unit (B : Finset Triple) (need : Label → Prop) {t : ↥B}
    (removed : t.val ∉ trimBoard B need) : ({(t,false)} : Clause ↥B) ∈ boardCNF B need := by
  classical
  have bad : ¬ ∀ i, need (i,t.val i) :=
    fun all => removed (mem_trimBoard.mpr ⟨t.property,all⟩)
  obtain ⟨i,missing⟩ := not_forall.mp bad
  exact ⟨(i,t.val i),Or.inr (Or.inl ⟨missing,t,mem_pcFiber.mpr rfl,rfl⟩)⟩

private theorem lift_pc_alo_eq_filter (B : Finset Triple) (need : Label → Prop) (p : Label) :
    liftClause B need ((pcFiber (trimBoard B need) p).image (fun t => (t,true))) =
      ((pcFiber B p).image (fun t => (t,true))).filter (fun l => l.1.val ∈ trimBoard B need) := by
  apply Finset.ext
  intro l
  change l ∈ ((pcFiber (trimBoard B need) p).image (fun t => (t,true))).map (embedLiteral B need) ↔ _
  constructor
  · intro hl
    obtain ⟨l₀,mem,rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨t,atLabel,rfl⟩ := Finset.mem_image.mp mem
    have hit : t.val p.1 = p.2 := (mem_pcFiber (p := p) (t := t)).mp atLabel
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨embedRow B need t,mem_pcFiber.mpr hit,rfl⟩,t.property⟩
  · intro hl
    obtain ⟨mem,kept⟩ := Finset.mem_filter.mp hl
    obtain ⟨t,atLabel,rfl⟩ := Finset.mem_image.mp mem
    let t₀ : ↥(trimBoard B need) := ⟨t.val,kept⟩
    have same : embedRow B need t₀ = t := Subtype.ext rfl
    have hit : t.val p.1 = p.2 := (mem_pcFiber (p := p) (t := t)).mp atLabel
    exact Finset.mem_map.mpr ⟨(t₀,true),Finset.mem_image.mpr
      ⟨t₀,mem_pcFiber.mpr hit,rfl⟩,Prod.ext same rfl⟩

private theorem pc_alo (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3) (p : Label) (needed : need p) :
    PCDerivable (cnfSystem (boardCNF B need)) 3
      (clausePoly (liftClause B need ((pcFiber (trimBoard B need) p).image (fun t => (t,true))))) := by
  let A := (pcFiber B p).image (fun t => (t,true))
  have ax : A ∈ boardCNF B need := ⟨p,Or.inl ⟨needed,rfl⟩⟩
  rw [lift_pc_alo_eq_filter]
  apply filter_positive _ A (width3 A ax) (clause_axiom ax (width3 A ax))
  intro l member dropped
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp member
  refine ⟨rfl,?_⟩
  have axUnit := pc_removed_unit B need (t := t) dropped
  simpa [clausePoly] using clause_axiom axUnit (width3 _ axUnit)

/-- A degree-three PC lower bound ensures every required label survives trimming. -/
theorem trim_required_iff_of_pc (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3)
    (noDegree3 : ¬ PCRefutable (cnfSystem (boardCNF B need)) 3) (p : Label) :
    incident (trimBoard B need) p ↔ need p := by
  classical
  refine ⟨need_of_trim_incident,fun needed => ?_⟩
  by_contra missing
  have empty : pcFiber (trimBoard B need) p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t member
    exact missing ⟨t.val,t.property,mem_pcFiber.mp member⟩
  have derived := pc_alo B need width3 p needed
  rw [empty] at derived
  exact noDegree3 (by simpa [PCRefutable,liftClause,clausePoly] using derived)

/-- Renamed clause axioms of the trimmed perfect board are derivable in degree three. -/
theorem trim_axiom_pc (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3) (C : Clause ↥(trimBoard B need))
    (ax : C ∈ perfectCNF (trimBoard B need)) :
    PCDerivable (cnfSystem (boardCNF B need)) 3 (clausePoly (liftClause B need C)) := by
  obtain ⟨p,clause⟩ := ax
  rcases clause with required | banned | conflict
  · obtain ⟨needed,rfl⟩ := required
    exact pc_alo B need width3 p (need_of_trim_incident needed)
  · obtain ⟨notIncident,t,member,_⟩ := banned
    exact (notIncident ⟨t.val,t.property,mem_pcFiber.mp member⟩).elim
  · obtain ⟨t,inT,u,inU,different,rfl⟩ := conflict
    have hitT : t.val p.1 = p.2 := (mem_pcFiber (p := p) (t := t)).mp inT
    have hitU : u.val p.1 = p.2 := (mem_pcFiber (p := p) (t := u)).mp inU
    have original : ({(embedRow B need t,false),(embedRow B need u,false)} : Clause ↥B) ∈
        boardCNF B need :=
      ⟨p,Or.inr (Or.inr ⟨embedRow B need t,mem_pcFiber.mpr hitT,
        embedRow B need u,mem_pcFiber.mpr hitU,
        fun e => different ((embedRow B need).injective e),rfl⟩)⟩
    simpa [liftClause] using clause_axiom original (width3 _ original)

private theorem bind_liftClause (B : Finset Triple) (need : Label → Prop)
    (C : Clause ↥(trimBoard B need)) :
    bind₁ (fun r => X (embedRow B need r)) (clausePoly C) = clausePoly (liftClause B need C) := by
  unfold clausePoly liftClause
  rw [map_prod,Finset.prod_map]
  refine Finset.prod_congr rfl ?_
  rintro ⟨r,b⟩ _
  cases b <;> simp [bind₁_X_right]

/-- A refutation of the trimmed board replays with degree at most `max D 3`. -/
theorem lift_trim_pc_refutation (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3) (D : Nat)
    (proof : PCRefutable (cnfSystem (perfectCNF (trimBoard B need))) D) :
    PCRefutable (cnfSystem (boardCNF B need)) (max D 3) := by
  let H := cnfSystem (perfectCNF (trimBoard B need))
  let G := cnfSystem (boardCNF B need)
  let cap := max D 3
  let φ : ↥(trimBoard B need) → MvPolynomial ↥B (ZMod 2) := fun r => X (embedRow B need r)
  have rename_degree (r : ↥(trimBoard B need)) : (φ r).totalDegree ≤ 1 := by simp [φ]
  have source : PCDerivable H cap 1 := pcDerivable_mono proof (le_max_left D 3) subset_rfl
  have axioms : ∀ a ∈ H, a.totalDegree ≤ cap →
      PCDerivable G (1 * cap + 0) (1 * bind₁ φ a) := by
    intro a mem deg
    simp only [one_mul,Nat.add_zero]
    rcases mem with ⟨r,rfl⟩ | ⟨C,inC,rfl⟩
    · refine .ax (Or.inl ⟨embedRow B need r,by simp [φ]⟩) ?_
      exact (totalDegree_bind₁_le φ rename_degree _).trans (by simpa using deg)
    · change PCDerivable G cap (bind₁ (fun r => X (embedRow B need r)) (clausePoly C))
      rw [bind_liftClause]
      exact pcDerivable_mono (trim_axiom_pc B need width3 C inC) (le_max_right D 3) subset_rfl
  have replay := pcDerivable_replay (T := 1) (D := cap) (s := 0) φ rename_degree 1 (by simp) axioms source
  change PCDerivable G cap 1
  simpa only [Nat.one_mul,Nat.add_zero,map_one,one_mul] using replay

end PEqualNP.ResolutionCover.PerfectCover

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity PEqualNP.ProofComplexity.Helpers
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree
  coverBoard_long cover_axiom_width cover_satisfiable_source localEncoding)
open PEqualNP.SparseTriples (Formula budget slots occurrences)
open PEqualNP.SparseDegree (count)

private theorem indexed_source {n : Nat} (F : Finset (Clause (Fin n))) :
    sourceCNF (ClauseIndex.formula F) = (F : Set (Clause (Fin n))) := by
  ext C
  change (∃ h, Finset.univ.image (ClauseIndex.formula F h) = C) ↔ C ∈ F
  constructor
  · rintro ⟨h,rfl⟩
    simpa only [← ClauseIndex.row_eq_image] using ClauseIndex.row_mem F h
  · intro h
    obtain ⟨j,rfl⟩ := (ClauseIndex.mem_family_iff F C).mp h
    exact ⟨j,(ClauseIndex.row_eq_image F j).symm⟩

private theorem finite_pc_complete {V : Type} [Fintype V] {F : Set (Clause V)}
    (unsat : ¬ Satisfiable F) : PCRefutable (cnfSystem F) (Fintype.card V) := by
  classical
  have derive := PCLocal.derive_finite F (1 : MvPolynomial V (ZMod 2)) (by
    intro x _
    by_contra h
    apply unsat
    refine ⟨fun j => decide (x j = 1),?_⟩
    intro C hc
    by_contra no
    exact h ⟨C,hc,no⟩)
  change PCDerivable (cnfSystem F) (Fintype.card V) 1
  simpa only [MvPolynomial.totalDegree_one, zero_max] using derive

set_option maxHeartbeats 900000 in
/-- Polynomial-calculus degree lower bounds over F₂ for unsatisfiable perfect 3DM.
The instance is three-partite and balanced, has maximum vertex degree three,
and has no incidence cycle of length at most twice the girth parameter. -/
theorem balanced_perfect_cover_pc_family :
    ∃ K A : Nat, 0 < K ∧ 0 < A ∧ ∀ h N : Nat, 2 ≤ h → 12*K ≤ N →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        N/(3*K) < B.card ∧ B.card ≤ A*2^h*N ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ perfectCNF B, C.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
        ¬ PCRefutable (cnfSystem (perfectCNF B)) (N/(3*K)) := by
  classical
  obtain ⟨K,A,Kpos,Apos,hard⟩ := PC.hard_3cnf_family
  refine ⟨K,882*A,Kpos,by positivity,?_⟩
  intro h N two large
  obtain ⟨n,C,small,unsat,lower,sourceSize⟩ := hard N (by omega)
  let len := ClauseIndex.lengths C
  let F := ClauseIndex.formula C
  have hPositive (j : Fin C.card) : 0 < len j :=
    Finset.card_pos.mpr (small _ (ClauseIndex.row_mem C j)).1
  have hWidth (j : Fin C.card) : len j ≤ 3 :=
    (small _ (ClauseIndex.row_mem C j)).2
  obtain ⟨s,hs,upper,⟨switch⟩⟩ := switch_exists h two
  let B := coverBoard hs switch F
  let need := coverDemand s F
  let P := trimBoard B need
  have degreeB := coverBoard_degree hs switch F
  have axiomB := cover_axiom_width B need degreeB
  let E := localEncoding hs switch F hPositive hWidth
  have budget12 : 12 ≤ N/K := (Nat.le_div_iff_mul_le Kpos).mpr large
  have rawLower (D : Nat) (budget : 3*D ≤ N/K)
      (refutes : PCRefutable (cnfSystem (boardCNF B need)) D) : False := by
    have rewound := E.replay_pc_refutation axiomB refutes
    have sourceCap : max (3*D) (max (3*2) (3+3*3)) ≤ N/K := by omega
    have sourceRefutes := pcDerivable_mono rewound sourceCap subset_rfl
    change PCRefutable (cnfSystem (sourceCNF (ClauseIndex.formula C))) (N/K) at sourceRefutes
    rw [indexed_source] at sourceRefutes
    exact lower sourceRefutes
  have noSmall : ¬ PCRefutable (cnfSystem (boardCNF B need)) 3 :=
    rawLower 3 (by omega)
  have full : ∀ p, incident P p ↔ need p := trim_required_iff_of_pc B need axiomB noSmall
  have noPC : ¬ PCRefutable (cnfSystem (perfectCNF P)) (N/(3*K)) := by
    intro proof
    apply rawLower (max (N/(3*K)) 3) ?_ (lift_trim_pc_refutation B need axiomB _ proof)
    have scale : 3*(N/(3*K)) ≤ N/K := by
      apply (Nat.le_div_iff_mul_le Kpos).mpr
      calc
        (3*(N/(3*K)))*K = (N/(3*K))*(3*K) := by ring
        _ ≤ N := Nat.div_mul_le_self N (3*K)
    omega
  have unsatP : ¬ Satisfiable (perfectCNF P) := by
    intro sat
    apply unsat
    rw [← indexed_source C]
    exact cover_satisfiable_source hs switch F (trim_satisfiable_source B need full sat)
  have degreeP := degree_trim B need degreeB
  have minSize : N/(3*K) < P.card := by
    by_contra! tiny
    apply noPC
    exact pcDerivable_mono (finite_pc_complete unsatP) (by simpa using tiny) subset_rfl
  let k := budget n len + 3*s*count ∅ F
  have bank (i : Fin 3) : (P.image (fun t => t i)).card = k := by
    have same : P.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F hPositive i
  have kpos : 0 < k := by
    obtain ⟨t,ht⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt minSize)
    rw [← bank 0]
    exact Finset.card_pos.mpr ⟨t 0, Finset.mem_image_of_mem _ ht⟩
  have occ : occurrences len ≤ 3*C.card := by
    unfold occurrences
    calc
      _ ≤ ∑ _ : Fin C.card, 3 := Finset.sum_le_sum fun j _ => hWidth j
      _ = 3*C.card := by simp [Nat.mul_comm]
  have nRows : count ∅ F ≤ 18*(A*N) := by
    have raw : count ∅ F ≤ 6 * slots n len := PEqualNP.SparseTriples.board_card ∅ F
    unfold slots at raw
    omega
  have switchBound : 6*s+1 ≤ 49*2^h := by
    have positive : 0 < (2:Nat)^h := by positivity
    omega
  have size : P.card ≤ (882*A)*2^h*N := by
    calc
      P.card ≤ B.card := Finset.card_le_card (trim_subset B need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs switch F
      _ ≤ (49*2^h)*(18*(A*N)) := Nat.mul_le_mul switchBound nRows
      _ = (882*A)*2^h*N := by ring
  exact ⟨P,k,minSize,size,noShort_trim (coverBoard_long hs switch F) need,kpos,bank,
    degreeP,cover_axiom_width P (incident P) degreeP,unsatP,noPC⟩

end PEqualNP.ResolutionCover.PerfectCover
