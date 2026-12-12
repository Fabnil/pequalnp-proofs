import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.QueryTreeMonomialExpansion

inductive ReadTree (ι : Type*)
  | leaf (value : ℤ)
  | branch (index : ι) (zero one : ReadTree ι)

def ReadTree.depth {ι : Type*} : ReadTree ι → ℕ
  | .leaf _ => 0
  | .branch _ zero one => max zero.depth one.depth + 1

def ReadTree.evaluate {ι : Type*} (input : ι → Bool) : ReadTree ι → ℤ
  | .leaf value => value
  | .branch i zero one => if input i then one.evaluate input else zero.evaluate input

abbrev Term (ι : Type*) := ℤ × Finset ι

private def bit {ι : Type*} (input : ι → Bool) (i : ι) : ℤ :=
  if input i then 1 else 0

def evaluateTerm {ι : Type*} (input : ι → Bool) (term : Term ι) : ℤ :=
  term.1 * ∏ i ∈ term.2, bit input i

def ReadTree.terms {ι : Type*} [DecidableEq ι] : ReadTree ι → List (Term ι)
  | .leaf value => [(value, ∅)]
  | .branch i zero one =>
    zero.terms ++ zero.terms.map (fun t => (-t.1, insert i t.2)) ++
      one.terms.map (fun t => (t.1, insert i t.2))

private theorem insert_bit_product {ι : Type*} [DecidableEq ι]
    (input : ι → Bool) (i : ι) (indices : Finset ι) :
    (∏ j ∈ insert i indices, bit input j) = bit input i * ∏ j ∈ indices, bit input j := by
  by_cases hi : i ∈ indices
  · rw [Finset.insert_eq_of_mem hi]
    cases h : input i with
    | false =>
      have hz : (∏ j ∈ indices, bit input j) = 0 :=
        Finset.prod_eq_zero hi (by simp [bit, h])
      rw [hz, mul_zero]
    | true => simp [bit, h]
  · rw [Finset.prod_insert hi]

private theorem evaluate_mapped {ι : Type*} [DecidableEq ι]
    (input : ι → Bool) (i : ι) (scale : ℤ) (terms : List (Term ι)) :
    (((terms.map fun t => (scale * t.1, insert i t.2)).map (evaluateTerm input)).sum) =
      (scale * bit input i) * (terms.map (evaluateTerm input)).sum := by
  induction terms with
  | nil => simp
  | cons term terms ih =>
    simp only [List.map_cons, List.sum_cons, ih, evaluateTerm, insert_bit_product]
    ring

/-- Expanding a raw-query decision tree yields the same value on all Boolean
inputs. A branch inserts its query variable in a set, so repeated reads do
not increase the degree of the monomial. -/
theorem evaluate_eq_sum_terms {ι : Type*} [DecidableEq ι]
    (input : ι → Bool) (tree : ReadTree ι) :
    tree.evaluate input = (tree.terms.map (evaluateTerm input)).sum := by
  induction tree with
  | leaf value => simp [ReadTree.evaluate, ReadTree.terms, evaluateTerm]
  | branch index zero one hz ho =>
    simp only [ReadTree.evaluate, ReadTree.terms, List.map_append, List.sum_append]
    have hneg := evaluate_mapped input index (-1) zero.terms
    have hpos := evaluate_mapped input index 1 one.terms
    simp only [neg_one_mul, one_mul] at hneg hpos
    rw [hneg, hpos, ← hz, ← ho]
    cases hbit : input index <;> simp [bit, hbit]

/-- Each query combines two copies of the zero branch and one copy of the
one branch. This bounds the number of distinct multilinear monomials before
coefficient cancellation by the number of listed terms. -/
theorem terms_length_le {ι : Type*} [DecidableEq ι] (tree : ReadTree ι) :
    tree.terms.length ≤ 3 ^ tree.depth := by
  induction tree with
  | leaf value => simp [ReadTree.terms, ReadTree.depth]
  | branch i zero one hz ho =>
    let d := max zero.depth one.depth
    have hz' : zero.terms.length ≤ 3 ^ d :=
      hz.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have ho' : one.terms.length ≤ 3 ^ d :=
      ho.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    change (zero.terms ++ zero.terms.map _ ++ one.terms.map _).length ≤ 3 ^ (d + 1)
    simp only [List.length_append, List.length_map, pow_succ]
    omega

end PEqualNP.Research.QueryTreeMonomialExpansion

#print axioms PEqualNP.Research.QueryTreeMonomialExpansion.evaluate_eq_sum_terms
#print axioms PEqualNP.Research.QueryTreeMonomialExpansion.terms_length_le
