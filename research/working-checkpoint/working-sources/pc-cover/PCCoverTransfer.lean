import ResolutionWidthTripleCover
import PCLocalAxioms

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
