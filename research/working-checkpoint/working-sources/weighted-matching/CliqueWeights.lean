import CliqueMatching
import HighGirthWeights
import ArithmeticProjection

namespace PEqualNP.WeightedMatching

open PEqualNP.MonotoneMatching
open PEqualNP.Outside.L_meta_61145 (Triple Switch BoardValid)
open PEqualNP.WeightedMatching.Arithmetic (SLP)
open scoped BigOperators

variable {n h s : Nat}

noncomputable def cliqueEdgeEmbedding (n : Nat) (k : Fin (n+1)) : Edge n ↪ Triple :=
  ⟨edgeMark n k,edgeMark_injective n k⟩

def inducedEdges (S : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter (fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S)

private theorem restrict_all (B : Finset Triple) {α : Type*} (mark : α → Triple) :
    restrictBoard B mark (fun _ => true) = B := by
  ext t
  simp [mem_restrictBoard]

private theorem marked_clique_cover (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (W : {W // W ⊆ restrictBoard (cliqueBoard hs K n k) (edgeMark n k) (fun _ => true) ∧
      BoardValid (clauseAnnex n s k) (cliqueMenu n k) W}) :
    markedIn (cliqueEdgeEmbedding n k) W.val =
      inducedEdges (Selected ((clique_covers_equiv hs K k (fun _ => true)) W).val) := by
  let Y := readBits ∅ (CliqueFormula.formula n k) W.val
  let S := ((clique_covers_equiv hs K k (fun _ => true)) W).val
  have ok : RestrictedCover hs K ∅ (CliqueFormula.formula n k) (fun _ => false)
      (edgeIndex n) (fun _ => true) W.val := W.property
  have sat := (CliqueFormula.sat_iff k (fun _ => false) Y).mp (restricted_reads ok).1
  have both (e : Edge n) : Y (edgeIndex n e) = (S e.val.1 && S e.val.2) :=
    ((CliqueFormula.holds_clauses k (Y ∘ CliqueFormula.encode n)).mp sat).2.2 e
  ext e
  rw [mem_markedIn]
  change edgeMark n k e ∈ W.val ↔ e ∈ inducedEdges (Selected S)
  have read : edgeMark n k e ∈ W.val ↔ Y (edgeIndex n e) = true :=
    (readBits_true ∅ (CliqueFormula.formula n k) W.val (edgeIndex n e)).symm
  rw [read]
  simp [both e, inducedEdges, Selected]

private noncomputable def completeCliqueSets (k : Fin (n+1)) :
    {S // IsClique k (fun _ => true) S} ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard k.val) where
  toFun S := ⟨Selected S.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,S.property.1⟩⟩
  invFun S := ⟨fun i => decide (i ∈ S.val),by
    refine ⟨?_,fun _ _ _ => rfl⟩
    have eq : Selected (fun i => decide (i ∈ S.val)) = S.val := by ext i; simp [Selected]
    rw [eq]
    exact (Finset.mem_powersetCard.mp S.property).2⟩
  left_inv := by
    intro S
    apply Subtype.ext
    funext i
    apply Bool.eq_iff_iff.mpr
    change decide (i ∈ Selected S.val) = true ↔ S.val i = true
    simp [Selected]
  right_inv := by
    intro S
    apply Subtype.ext
    change Selected (fun i => decide (i ∈ S.val)) = S.val
    ext i
    simp [Selected]

/-- The full board has one weighted monomial for each `k`-subset. -/
theorem clique_weight_sum {A : Type*} [CommSemiring A] (hs : 0 < s) (K : Switch h s)
    (k : Fin (n+1)) (w : Edge n → A) :
    weightSum (cliqueBoard hs K n k) (clauseAnnex n s k) (cliqueMenu n k)
      (extendWeight (cliqueEdgeEmbedding n k) w) =
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k.val, ∏ e ∈ inducedEdges S, w e := by
  classical
  let B := cliqueBoard hs K n k
  let C := validCovers B (clauseAnnex n s k) (cliqueMenu n k)
  let sets := (Finset.univ : Finset (Fin n)).powersetCard k.val
  let unrestricted : ↥C ≃ {W // W ⊆ restrictBoard B (edgeMark n k) (fun _ => true) ∧
      BoardValid (clauseAnnex n s k) (cliqueMenu n k) W} :=
    Equiv.subtypeEquivRight (fun W => by
      rw [restrict_all]
      exact mem_validCovers)
  let eq := (unrestricted.trans (clique_covers_equiv hs K k (fun _ => true))).trans
    (completeCliqueSets k)
  change (∑ W ∈ C, ∏ t ∈ W, extendWeight (cliqueEdgeEmbedding n k) w t) =
    ∑ S ∈ sets, ∏ e ∈ inducedEdges S, w e
  rw [← Finset.sum_attach C,← Finset.sum_attach sets,← Finset.univ_eq_attach,← Finset.univ_eq_attach]
  apply Fintype.sum_equiv eq
  intro W
  have mark : markedIn (cliqueEdgeEmbedding n k) W.val = inducedEdges (eq W).val :=
    marked_clique_cover hs K k (unrestricted W)
  rw [prod_extendWeight,mark]

/-- Substituting marked variables by edge variables and all other variables by one. -/
theorem clique_cover_polynomial (R : Type*) [CommSemiring R] (hs : 0 < s) (K : Switch h s)
    (k : Fin (n+1)) :
    let B := cliqueBoard hs K n k
    MvPolynomial.bind₁ (fun t : ↥B => extendWeight (cliqueEdgeEmbedding n k)
      (MvPolynomial.X (R := R)) t.val) (coverPolynomial R B (clauseAnnex n s k) (cliqueMenu n k)) =
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k.val,
      ∏ e ∈ inducedEdges S, MvPolynomial.X e := by
  rintro B
  rw [coverPolynomial_marked_subst]
  exact clique_weight_sum hs K k MvPolynomial.X


theorem clique_arithmetic_transfer {R : Type*} [CommSemiring R]
    (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : SLP ↥(cliqueBoard hs K n k) R)
    (correct : C.polynomial =
      coverPolynomial R (cliqueBoard hs K n k) (clauseAnnex n s k) (cliqueMenu n k)) :
    ∃ D : SLP (Edge n) R, D.size = C.size ∧ D.mulCount = C.mulCount ∧
      D.polynomial = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k.val,
        ∏ e ∈ inducedEdges S, MvPolynomial.X e := by
  let σ : ↥(cliqueBoard hs K n k) → Edge n ⊕ R :=
    fun t => labelOrOne (cliqueEdgeEmbedding n k) t.val
  refine ⟨C.rewire σ,by simp,by simp,?_⟩
  rw [SLP.polynomial_rewire,correct]
  simpa only [σ,labelOrOne_substitution] using clique_cover_polynomial R hs K k


end PEqualNP.WeightedMatching
