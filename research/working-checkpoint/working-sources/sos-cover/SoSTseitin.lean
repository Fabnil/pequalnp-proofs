import SoSCNF
import PEqualNP.Library.L115
import PEqualNP.Search.Helpers.Hierarchy.TseitinWidth
import ExpanderResolutionTripleCover

namespace PEqualNP.ResolutionCover.SoS

open MvPolynomial PEqualNP.ProofComplexity
open PEqualNP.Search.Helpers (EdgeGraph tseitin tseitinClause mem_tseitin tseitin_unsat tseitin_width)
open PEqualNP.Search.Helpers.HierarchyDraft (tseitinXor tseitinXorWidth xorDerivable_of_root)

variable {V : Type} {m n D : ℕ}

/-- Combine the width lower bound for Tseitin with the parity-system SoS lower bound. -/
theorem tseitin_xor_no_sos (G : EdgeGraph m n) (v₀ : Fin m) (hm : 2 ≤ m)
    (big : ∀ S : Finset (Fin n), S.card ≤ 4*D → ∃ v, G.BigComp S v)
    (charge : G.BigComp ∅ v₀) :
    ¬ Search.SoSRefutable (Search.xorSystem (tseitinXor G v₀)) D := by
  refine Library.L115 (Fin n) (tseitinXor G v₀) (2*D) D le_rfl ?_
  intro refutes
  exact tseitinXorWidth m n G v₀ (2*D) hm (fun S hS => big S (by omega)) charge
    (xorDerivable_of_root refutes)

private theorem tseitinClause_card (G : EdgeGraph m n) (v : Fin m) (T : Finset (Fin n)) :
    (tseitinClause G v T).card = (G.incident v).card := by
  unfold tseitinClause
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

private theorem tseitinClause_poly (G : EdgeGraph m n) (v : Fin m) (T : Finset (Fin n)) :
    clausePoly (tseitinClause G v T) = ∏ j ∈ G.incident v, factor (decide (j ∈ T)) j := by
  unfold clausePoly tseitinClause
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ T <;> simp [hj]
  · exact fun _ _ _ _ h => congrArg Prod.fst h

private theorem product_sign_pattern [DecidableEq V] {S T : Finset V} (sub : T ⊆ S) :
    (∏ j ∈ S, sign (decide (j ∈ T))) = (-1 : ℝ)^T.card := by
  have selected : S.filter (fun j => j ∈ T) = T := by
    apply Finset.ext
    intro j
    exact ⟨fun hj => (Finset.mem_filter.mp hj).2, fun hj => Finset.mem_filter.mpr ⟨sub hj,hj⟩⟩
  simp only [sign, decide_eq_true_eq]
  rw [Finset.prod_ite]
  simp [selected]

private theorem bad_pattern_sign (r : ℕ) (b : Prop) [Decidable b] (bad : (r % 2 = 1) ≠ b) :
    (-1 : ℝ)^r = -sign (decide b) := by
  rcases Nat.even_or_odd r with even | odd
  · have notOdd : ¬ r % 2 = 1 := fun h => Nat.not_odd_iff_even.2 even (Nat.odd_iff.2 h)
    have hb : b := by
      by_contra hb
      exact bad (propext (iff_of_false notOdd hb))
    rw [even.neg_one_pow]
    simp [sign,hb]
  · have hb : ¬ b := fun h => bad (propext (iff_of_true (Nat.odd_iff.1 odd) h))
    rw [odd.neg_one_pow]
    simp [sign,hb]

private theorem parity_degree (e : LinEq V) : (Search.xorPoly e).totalDegree ≤ e.1.card := by
  unfold Search.xorPoly
  apply (totalDegree_sub_C_le _ _).trans
  exact (totalDegree_finsetProd _ _).trans (by simp)

private theorem signAx_xor_mem (F : Set (LinEq V)) (j : V) : signAx j ∈ Search.xorSystem F :=
  Or.inl ⟨j,rfl⟩

/-- The penalty of a falsified parity pattern is a bounded-degree consequence of the
parity equation and the sign equations. -/
theorem tseitin_clause_mem_xor (G : EdgeGraph m n) (v₀ : Fin m) {C : Clause (Fin n)}
    (hC : C ∈ tseitin G v₀) : clausePoly C ∈
      eqSpan (Search.xorSystem (tseitinXor G v₀)) (2*C.card) := by
  obtain ⟨v,T,sub,bad,rfl⟩ := mem_tseitin.mp hC
  let P := Search.xorSystem (tseitinXor G v₀)
  let b := decide (v = v₀)
  let e : LinEq (Fin n) := (G.incident v,b)
  let p := clausePoly (tseitinClause G v T)
  let q := MvPolynomial.C (-sign b / 2) * p
  let r := p - q * Search.xorPoly e
  let k := (tseitinClause G v T).card
  have pDeg : p.totalDegree = k := clause_degree_eq _
  have qDeg : q.totalDegree ≤ k :=
    (totalDegree_mul (MvPolynomial.C (-sign b / 2)) p).trans (by simp [pDeg])
  have xorDeg : (Search.xorPoly e).totalDegree ≤ k :=
    (parity_degree e).trans_eq ((tseitinClause_card G v T).symm)
  have termDeg : (q * Search.xorPoly e).totalDegree ≤ 2*k :=
    (totalDegree_mul _ _).trans (by omega)
  have residualDeg : r.totalDegree ≤ 2*k :=
    (totalDegree_sub _ _).trans (max_le (by omega) termDeg)
  have zero_on_cube (x : Fin n → Bool) : eval (fun j => sign (x j)) r = 0 := by
    by_cases agrees : ∀ j ∈ G.incident v, x j = decide (j ∈ T)
    · have parity : eval (fun j => sign (x j)) (Search.xorPoly e) = -2 * sign b := by
        simp only [Search.xorPoly, map_sub, map_prod, eval_X, eval_C]
        change (∏ j ∈ G.incident v, sign (x j)) - sign b = -2 * sign b
        have product : (∏ j ∈ G.incident v, sign (x j)) = ∏ j ∈ G.incident v, sign (decide (j ∈ T)) :=
          Finset.prod_congr rfl (fun j hj => congrArg sign (agrees j hj))
        rw [product, product_sign_pattern sub, bad_pattern_sign _ _ bad]
        change -sign b - sign b = -2 * sign b
        ring
      simp only [r, q, map_sub, map_mul, eval_C, parity]
      cases hb : b <;> norm_num [hb, sign] <;> ring
    · push Not at agrees
      obtain ⟨j,hj,wrong⟩ := agrees
      have pzero : eval (fun i => sign (x i)) p = 0 := by
        simp only [p, tseitinClause_poly, map_prod]
        refine Finset.prod_eq_zero hj ?_
        rw [eval_factor]
        simp [Ne.symm wrong]
      simp [r, q, pzero]
  have residualMem : r ∈ eqSpan P (2*k) :=
    eqSpan_mono subset_rfl residualDeg (vanish_mem (signAx_xor_mem _) r zero_on_cube)
  have termMem : q * Search.xorPoly e ∈ eqSpan P (2*k) :=
    mem_eqSpan_mul (Or.inr ⟨e, ⟨v,rfl⟩, rfl⟩) q termDeg
  have joined := Submodule.add_mem _ residualMem termMem
  change p - q * Search.xorPoly e + q * Search.xorPoly e ∈ eqSpan P (2*k) at joined
  rwa [sub_add_cancel] at joined

/-- The cubic Tseitin CNF in sign variables has the same SoS obstruction,
with two additional half-degrees allowed on the parity side. -/
theorem tseitin_signCNF_no_sos (G : EdgeGraph m n) (v₀ : Fin m) (hm : 2 ≤ m)
    (degree : ∀ v, (G.incident v).card ≤ 3)
    (big : ∀ S : Finset (Fin n), S.card ≤ 4*(D+2) → ∃ v, G.BigComp S v)
    (charge : G.BigComp ∅ v₀) :
    ¬ Search.SoSRefutable (signCNF (↑(tseitin G v₀) : Set (Clause (Fin n)))) D := by
  intro refutes
  apply tseitin_xor_no_sos (D := D+2) G v₀ hm big charge
  refine replay (D := D) (d := 1) (slack := 3) X (by simp) (by omega) ?_ refutes
  intro p hp
  simp only [bind₁_X_left, AlgHom.id_apply, one_mul]
  rcases hp with ⟨j,rfl⟩ | ⟨C,hC,rfl⟩
  · exact axiom_mem_eqSpan (signAx_xor_mem _ j) (Nat.le_add_right _ _)
  · refine eqSpan_mono subset_rfl ?_ (tseitin_clause_mem_xor G v₀ hC)
    have small := tseitin_width G v₀ degree C hC
    rw [clause_degree_eq]
    omega

/-- A linear-size finite family of unsatisfiable cubic Tseitin CNFs with a real SoS bound. -/
theorem cubic_tseitin_signCNF_family (N : ℕ) (positive : 0 < N) :
    ∃ (G : EdgeGraph (4*N) (6*N)) (v₀ : Fin (4*N)),
      (∀ v, (G.incident v).card ≤ 3) ∧
      (∀ C ∈ tseitin G v₀, C.card ≤ 3) ∧
      ¬ Satisfiable (↑(tseitin G v₀) : Set (Clause (Fin (6*N)))) ∧
      ∀ D : ℕ, 256*(D+2) < N →
        ¬ Search.SoSRefutable (signCNF (↑(tseitin G v₀) : Set (Clause (Fin (6*N))))) D := by
  obtain ⟨G, degree, expand⟩ := CubicFamily.exists_expands N positive
  obtain ⟨v₀, charge⟩ := Expansion.majority_of_expansion expand ∅ (by simp; omega)
  refine ⟨G,v₀,degree,tseitin_width G v₀ degree,tseitin_unsat G v₀,?_⟩
  intro D small
  apply tseitin_signCNF_no_sos G v₀ (by omega) degree ?_ charge
  intro S hS
  apply Expansion.majority_of_expansion expand S
  omega

end PEqualNP.ResolutionCover.SoS
