import RobustAssignmentPolicies

/-!
# Exchanging affine terms in approximate binary assignment circuits

The checked lemmas concern a circuit with nonnegative affine weights, real
biases and binary maxima. A fixed choice of maximum branches gives an affine
form. Cutting at a gate h separates this form into a context and a local term
multiplied by a nonnegative scale. The context accepts another choice of
branches below h and the resulting form stays below the circuit.

Let P and Q be permutations and select branches that attain the circuit at
their binary masks. Suppose the context scale at h for P is at most the one
for Q. Keep the edges of P with context coefficient at least theta, and the
edges of Q with scaled local coefficient at least theta. The union has a
matching of size at least n - 4 epsilon - 2 theta n. To see this, insert the
local form for P into the context for Q, and evaluate at the all-one matrix.
The value is at most n + epsilon. The context for Q and the local form for P
are monotone, so on their respective permutation masks this bounds their
combined value by n + epsilon as well. Since Q attains at least n - epsilon,
replacing the local form for P by that for Q at the smaller scale costs at
most 2 epsilon. Trimming the two support sets costs at most 2 theta n. The
upper approximation inequality on the union adds the last epsilon.

## Application to circuits with disjoint variable sets at affine sums

The following counting argument is analytical. For n >= 4, let the allowed
error be at most n/4096. At each affine gate require the predecessor circuits
with positive coefficients to have pairwise disjoint sets of input
variables. A predecessor's variable set counts both sides of a maximum and
only positive-coefficient inputs at affine gates. First assume that every
affine gate has at most two positive coefficients.

For each permutation P, fix an attaining policy and expand its computation
as a tree of the chosen maximum branches and the positive affine summands.
Each variable occurs at most once in this tree. Indeed, a divergence into
two occurrences of the same variable must happen at an affine gate, where
the two predecessor variable sets are disjoint. Mark an edge of P when its
coefficient at the output is at least theta = 1/4096. The row deficit lemma
bounds the number of unmarked rows by 2 epsilon / (1 - theta), so there are
more than n/3 marked edges. Descend to a subtree with more than n/3 marked
edges until neither child has that many. The stopping subtree has between
n/3 and 2n/3 marked edges, with a strict lower inequality. Its root h occurs
once in the tree, since it contains a marked variable. The context scale is
the product on its output path. The scaled local form has precisely those
marked edges of P in the subtree, and the context omits all of them.

Group the permutations by their selected gate h. In a nonempty group
choose P of smallest context scale. Let W be the rows omitted by the
thresholded context for P, so |W| > n/3. For any Q in the group, use the
exchange theorem. The theorem common_cut_boundary supplies a set J of rows
where the matching uses Q-edges. It satisfies |J| <= 2n/3, |W \ J| <= t and
|sigma(J) \ J| <= t, where sigma = P^{-1}Q and
t = floor(4 epsilon + 2 theta n) <= n/512.

Write B = sum_{i=0}^t binom(n,i). Among uniform k-subsets J, the fraction
with |W \ J| <= t is at most B (2/3)^{|W|-t}. Choose up to t exceptions in W
and require the remaining specified rows to lie in J. A uniform k-subset
contains any fixed u-set with probability at most (k/n)^u. For a fixed J
with size k and a uniform permutation Q, sigma(J) is a uniform k-subset.
At most sum_{i=0}^t binom(k,i) binom(n-k,i) <= B^2 of those k-subsets have at
most t exits from J. Summing over J cancels the denominator binom(n,k).
Summing over k shows the group occupies at most
(n+1) B^3 (2/3)^{|W|-t} of all n! permutations.

The binomial theorem at x = 1/128 gives B <= (1+x)^n x^{-t} <= 2^{n/64+7t}.
The last inequality follows from (1+1/128)^64 <= sum_{j>=0} (1/2)^j = 2.
Since 2/3 <= 2^{-1/2}, the group fraction is at most
(n+1) 2^{3n/64+(43/2)t-n/6} <= (n+1) 2^{-n/16}. Thus at least
2^{n/16}/(n+1) gates are needed.

For general affine fan-in, flatten affine regions at the two inputs of
each maximum and at the output. The leaves of such a region are raw
coordinates or earlier maximum outputs. Two distinct nonconstant leaves
have disjoint variable sets by separating them at their first affine
divergence. Constant leaves contribute to the real bias. Replace each
flattened sum by a binary tree of weighted sums to preserve disjointness.
With a maxima there are at most 2a+1 sums of at most n^2+a leaves, so the
binary circuit has at most n^2+a+(2a+1)(n^2+a+1) gates. It follows that
a = 2^{Omega(n)} is required. The result applies to the usual subset
dynamic program for assignment, whose sums combine one row with a
subproblem on preceding rows, and to other circuits satisfying the same
disjointness condition.

Hertrich and Stargalla obtain an exact real-input lower bound for scalar
tropical circuits by decomposing the Birkhoff polytope into rectangles.
Here the cut exchange and its error bound use only binary matrices and
allow signed biases. The paper is at https://arxiv.org/abs/2607.11540.
-/

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly child child_lt eval eval_max_of_gate)

variable {V : Type} {s : ℕ}

/-- A real affine function with nonnegative variable coefficients. -/
structure AffinePiece (V : Type) where
  bias : ℝ
  weight : V → ℝ
  nonneg : ∀ v, 0 ≤ weight v

noncomputable def AffinePiece.eval [Fintype V] (L : AffinePiece V) (w : V → ℝ) : ℝ :=
  L.bias + ∑ v, L.weight v * w v

theorem AffinePiece.eval_mono [Fintype V] (L : AffinePiece V) : Monotone L.eval := by
  intro x y le
  unfold AffinePiece.eval
  exact add_le_add le_rfl (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le v) (L.nonneg v))

private noncomputable def AffinePiece.coordinate (v : V) : AffinePiece V := by
  classical
  exact ⟨0, fun u => if u = v then 1 else 0, fun u => by split <;> norm_num⟩

private theorem AffinePiece.eval_coordinate [Fintype V] (v : V) (w : V → ℝ) :
    (AffinePiece.coordinate v).eval w = w v := by
  classical
  unfold AffinePiece.eval
  rw [Finset.sum_eq_single v]
  · simp [AffinePiece.coordinate]
  · intro u _ different
    simp [AffinePiece.coordinate, different]
  · simp

private noncomputable def AffinePiece.combine {I : Type} [Fintype I]
    (bias : ℝ) (a : I → ℝ) (nonnegative : ∀ i, 0 ≤ a i) (L : I → AffinePiece V) : AffinePiece V where
  bias := bias + ∑ i, a i * (L i).bias
  weight v := ∑ i, a i * (L i).weight v
  nonneg v := Finset.sum_nonneg fun i _ => mul_nonneg (nonnegative i) ((L i).nonneg v)

private theorem AffinePiece.eval_combine {I : Type} [Fintype I] [Fintype V]
    (bias : ℝ) (a : I → ℝ) (nonnegative : ∀ i, 0 ≤ a i) (L : I → AffinePiece V)
    (w : V → ℝ) : (AffinePiece.combine bias a nonnegative L).eval w =
    bias + ∑ i, a i * (L i).eval w := by
  simp only [AffinePiece.eval, AffinePiece.combine, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, add_assoc]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V))]

private def AffinePiece.forget (L : AffinePiece (Option V)) : AffinePiece V where
  bias := L.bias
  weight v := L.weight (some v)
  nonneg v := L.nonneg (some v)

private theorem AffinePiece.eval_fill [Fintype V] (L : AffinePiece (Option V))
    (w : V → ℝ) (z : ℝ) : L.eval (fun v => v.elim z w) = L.forget.eval w + L.weight none * z := by
  simp only [AffinePiece.eval, AffinePiece.forget, Fintype.sum_option, Option.elim]
  ring

private def policyPick (C : Circuit V s) (p : MaxPolicy C) (g : Fin s) : Bool :=
  if member : g ∈ C.nonlinearGates then p ⟨g, member⟩ else false

/-- The extra coordinate `none` represents the value supplied at the cut. -/
private noncomputable def expandedPiece (C : Circuit V s) (p : MaxPolicy C)
    (stop : Option (Fin s)) (g : Fin s) : AffinePiece (Option V) :=
  if stop = some g then AffinePiece.coordinate none else
    match C.gates g with
    | .input i => AffinePiece.coordinate (some i)
    | .affine bias a nonnegative =>
      AffinePiece.combine bias a nonnegative (fun i => expandedPiece C p stop (child g i))
    | .nonlinear _ _ l r => expandedPiece C p stop (child g (if policyPick C p g then l else r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem expanded_eval_eq [Fintype V] (C : Circuit V s) (p : MaxPolicy C)
    (stop : Option (Fin s)) (w : V → ℝ) (z : ℝ)
    (fill : ∀ j, stop = some j → z = policyEval C p w j) (g : Fin s) :
    (expandedPiece C p stop g).eval (fun v => v.elim z w) = policyEval C p w g := by
  rw [expandedPiece]
  split
  · rename_i stopped
    rw [AffinePiece.eval_coordinate]
    exact fill g stopped
  · rw [policyEval]
    cases C.gates g with
    | input i => exact AffinePiece.eval_coordinate _ _
    | affine bias a nonnegative =>
      rw [AffinePiece.eval_combine]
      apply congrArg (fun x : ℝ => bias + x)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expanded_eval_eq C p stop w z fill (child g i)]
    | nonlinear _ _ l r =>
      exact expanded_eval_eq C p stop w z fill (child g (if policyPick C p g then l else r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem expanded_eval_le [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C)
    (p : MaxPolicy C) (stop : Option (Fin s)) (w : V → ℝ) (z : ℝ)
    (fill : ∀ j, stop = some j → z ≤ eval C w j) (g : Fin s) :
    (expandedPiece C p stop g).eval (fun v => v.elim z w) ≤ eval C w g := by
  rw [expandedPiece]
  split
  · rename_i stopped
    rw [AffinePiece.eval_coordinate]
    exact fill g stopped
  · cases gate : C.gates g with
    | input i =>
      rw [AffinePiece.eval_coordinate, eval, gate]
      exact le_rfl
    | affine bias a nonnegative =>
      rw [AffinePiece.eval_combine, eval, gate]
      exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (expanded_eval_le C maxOnly p stop w z fill (child g i)) (nonnegative i))
    | nonlinear f mono l r =>
      rw [eval_max_of_gate C maxOnly w g gate]
      cases choose : policyPick C p g with
      | false =>
        simpa [choose] using (expanded_eval_le C maxOnly p stop w z fill (child g r)).trans
          (le_max_right (eval C w (child g l)) _)
      | true =>
        simpa [choose] using (expanded_eval_le C maxOnly p stop w z fill (child g l)).trans
          (le_max_left _ (eval C w (child g r)))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- The affine form selected by a fixed policy at a gate. -/
noncomputable def policyPiece (C : Circuit V s) (p : MaxPolicy C) (g : Fin s) : AffinePiece V :=
  (expandedPiece C p none g).forget

/-- The policy context cut at `h`, with zero supplied in place of that gate. -/
noncomputable def contextPiece (C : Circuit V s) (p : MaxPolicy C) (h g : Fin s) : AffinePiece V :=
  (expandedPiece C p (some h) g).forget

noncomputable def contextScale (C : Circuit V s) (p : MaxPolicy C) (h g : Fin s) : ℝ :=
  (expandedPiece C p (some h) g).weight none

theorem contextScale_nonneg (C : Circuit V s) (p : MaxPolicy C) (h g : Fin s) :
    0 ≤ contextScale C p h g := (expandedPiece C p (some h) g).nonneg none

theorem policyPiece_eval [Fintype V] (C : Circuit V s) (p : MaxPolicy C) (w : V → ℝ) (g : Fin s) :
    (policyPiece C p g).eval w = policyEval C p w g := by
  have exactValue := expanded_eval_eq C p none w 0 (by simp) g
  simpa [AffinePiece.eval_fill, policyPiece] using exactValue

theorem context_at_cut [Fintype V] (C : Circuit V s) (p : MaxPolicy C) (h : Fin s) (w : V → ℝ) :
    (contextPiece C p h h).eval w = 0 ∧ contextScale C p h h = 1 := by
  have atCut : expandedPiece C p (some h) h = AffinePiece.coordinate none := by
    rw [expandedPiece]
    simp
  simp [contextPiece, contextScale, atCut, AffinePiece.coordinate, AffinePiece.forget, AffinePiece.eval]

theorem context_recovers_policy [Fintype V] (C : Circuit V s) (p : MaxPolicy C)
    (h g : Fin s) (w : V → ℝ) :
    (contextPiece C p h g).eval w + contextScale C p h g * (policyPiece C p h).eval w =
      (policyPiece C p g).eval w := by
  rw [policyPiece_eval C p w h, policyPiece_eval C p w g]
  have fill (j : Fin s) (same : some h = some j) : policyEval C p w h = policyEval C p w j :=
    congrArg (policyEval C p w) (Option.some.inj same)
  have exactValue := expanded_eval_eq C p (some h) w (policyEval C p w h) fill g
  simpa [AffinePiece.eval_fill, contextPiece, contextScale] using exactValue

/-- A policy context can take its cut value from a different policy. -/
theorem context_swap_le [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C)
    (p q : MaxPolicy C) (h g : Fin s) (w : V → ℝ) :
    (contextPiece C p h g).eval w + contextScale C p h g * (policyPiece C q h).eval w ≤ eval C w g := by
  rw [policyPiece_eval C q w h]
  have fill (j : Fin s) (same : some h = some j) : policyEval C q w h ≤ eval C w j := by
    rw [← Option.some.inj same]
    exact policyEval_le C maxOnly q w h
  have lower := expanded_eval_le C maxOnly p (some h) w (policyEval C q w h) fill g
  simpa [AffinePiece.eval_fill, contextPiece, contextScale] using lower

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

variable {n : ℕ}

/-- Enable the P-edges on A and the Q-edges on B in a single block. -/
def swapMask (P Q : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (v : Input n 1) : ℝ :=
  if (v.2.1 ∈ A ∧ v.2.2 = P v.2.1) ∨ (v.2.1 ∈ B ∧ v.2.2 = Q v.2.1) then 1 else 0

theorem swapMask_binary (P Q : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (v : Input n 1) :
    swapMask P Q A B v = 0 ∨ swapMask P Q A B v = 1 := by
  unfold swapMask
  split <;> simp

def swapMatchedRows (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i ∈ A ∧ R i = P i) ∨ (i ∈ B ∧ R i = Q i)

theorem mem_swapMatchedRows {P Q R : Equiv.Perm (Fin n)} {A B : Finset (Fin n)} {i : Fin n} :
    i ∈ swapMatchedRows P Q R A B ↔ (i ∈ A ∧ R i = P i) ∨ (i ∈ B ∧ R i = Q i) := by
  simp [swapMatchedRows]

theorem score_swapMask (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    score (swapMask P Q A B) (fun _ => R) = ((swapMatchedRows P Q R A B).card : ℝ) := by
  simp only [score, Fin.sum_univ_one, swapMask]
  rw [← Finset.sum_filter]
  simp [swapMatchedRows]

def swapUsedQ (Q R : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => i ∈ B ∧ R i = Q i

theorem mem_swapUsedQ {Q R : Equiv.Perm (Fin n)} {B : Finset (Fin n)} {i : Fin n} :
    i ∈ swapUsedQ Q R B ↔ i ∈ B ∧ R i = Q i := by
  simp [swapUsedQ]

def swapBoundary (P Q : Equiv.Perm (Fin n)) (J : Finset (Fin n)) : Finset (Fin n) :=
  (J.image fun i => P.symm (Q i)) \ J

/-- Missing rows include both those with neither an enabled P-edge nor a used
Q-edge and those whose P-column is taken by another row's used Q-edge. -/
theorem swap_missing_rows (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    let J := swapUsedQ Q R B
    (Aᶜ \ J) ∪ swapBoundary P Q J ⊆ (swapMatchedRows P Q R A B)ᶜ := by
  dsimp only
  intro j hj
  apply Finset.mem_compl.mpr
  intro matched
  have used := mem_swapMatchedRows.mp matched
  rcases Finset.mem_union.mp hj with absent | boundary
  · obtain ⟨outside, notUsed⟩ := Finset.mem_sdiff.mp absent
    exact used.elim (fun byP => Finset.mem_compl.mp outside byP.1)
      (fun byQ => notUsed (mem_swapUsedQ.mpr byQ))
  · obtain ⟨image, notUsed⟩ := Finset.mem_sdiff.mp boundary
    obtain ⟨i, usedI, returns⟩ := Finset.mem_image.mp image
    have sameColumn : P j = Q i := (congrArg P returns.symm).trans (P.apply_symm_apply _)
    rcases used with byP | byQ
    · have sameRow : j = i := R.injective
        (byP.2.trans (sameColumn.trans (mem_swapUsedQ.mp usedI).2.symm))
      exact notUsed (sameRow.symm ▸ usedI)
    · exact notUsed (mem_swapUsedQ.mpr byQ)

theorem swap_near_perfect_union (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (t : ℕ)
    (near : n - t ≤ (swapMatchedRows P Q R A B).card) :
    let J := swapUsedQ Q R B
    J ⊆ B ∧ ((Aᶜ \ J) ∪ swapBoundary P Q J).card ≤ t := by
  refine ⟨fun _ hi => (mem_swapUsedQ.mp hi).1, ?_⟩
  have missing : ((swapMatchedRows P Q R A B)ᶜ).card ≤ t := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact (Finset.card_le_card (swap_missing_rows P Q R A B)).trans missing

theorem swap_near_perfect (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (t : ℕ)
    (near : n - t ≤ (swapMatchedRows P Q R A B).card) :
    let J := swapUsedQ Q R B
    J ⊆ B ∧ (Aᶜ \ J).card ≤ t ∧ (swapBoundary P Q J).card ≤ t := by
  obtain ⟨included, bound⟩ := swap_near_perfect_union P Q R A B t near
  exact ⟨included, (Finset.card_le_card Finset.subset_union_left).trans bound,
    (Finset.card_le_card Finset.subset_union_right).trans bound⟩

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval)

variable {n s : ℕ}

/-- The chosen assignment edges whose scaled affine coefficient reaches the cutoff. -/
noncomputable def rowsAbove (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (P : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => cutoff ≤ scale * a.weight (0, (i, P i))

abbrev singleMask (P : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Input n 1 → ℝ :=
  swapMask P P A ∅

private theorem singleMask_full (P : Equiv.Perm (Fin n)) :
    singleMask P Finset.univ = permutationMask (fun _ => P) := by
  funext v
  simp [swapMask, permutationMask, eq_comm]

private theorem piece_eval_single (a : AffinePiece (Input n 1)) (P : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) :
    a.eval (singleMask P A) = a.bias + ∑ i ∈ A, a.weight (0, (i, P i)) := by
  classical
  rw [AffinePiece.eval, Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_prod_type]
  congr 1
  calc
    _ = ∑ i : Fin n, if i ∈ A then a.weight (0, (i, P i)) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A
      · rw [Finset.sum_eq_single (P i)]
        · simp [swapMask, hi]
        · intro j _ hj
          simp [swapMask, hi, hj]
        · simp
      · simp [swapMask, hi]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp

/-- Trimming low coefficients on a permutation mask discards at most the
cutoff times the number of discarded rows, with any real bias. -/
theorem piece_trim_loss (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (P : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (keeps : ∀ i ∉ A, scale * a.weight (0, (i, P i)) ≤ cutoff) :
    scale * (a.eval (permutationMask (fun _ => P)) - a.eval (singleMask P A))
      ≤ cutoff * ((Aᶜ).card : ℝ) := by
  classical
  rw [← singleMask_full, piece_eval_single, piece_eval_single]
  have split := Finset.sum_compl_add_sum A (fun i => a.weight (0, (i, P i)))
  rw [← split]
  have cancel : scale * ((a.bias +
      ((∑ i ∈ Aᶜ, a.weight (0, (i, P i))) + ∑ i ∈ A, a.weight (0, (i, P i)))) -
      (a.bias + ∑ i ∈ A, a.weight (0, (i, P i)))) =
      scale * (∑ i ∈ Aᶜ, a.weight (0, (i, P i))) := by ring
  rw [cancel, Finset.mul_sum]
  calc
    (∑ i ∈ Aᶜ, scale * a.weight (0, (i, P i))) ≤ ∑ _ ∈ Aᶜ, cutoff :=
      Finset.sum_le_sum fun i hi => keeps i (Finset.mem_compl.mp hi)
    _ = cutoff * ((Aᶜ).card : ℝ) := by simp [nsmul_eq_mul, mul_comm]

private theorem omitted_le (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (P : Equiv.Perm (Fin n)) {i : Fin n} (h : i ∉ rowsAbove a scale cutoff P) :
    scale * a.weight (0, (i, P i)) ≤ cutoff := by
  classical
  have fail : ¬ cutoff ≤ scale * a.weight (0, (i, P i)) := by
    simpa [rowsAbove] using h
  exact (lt_of_not_ge fail).le

private theorem trim_le_n (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (nonneg : 0 ≤ cutoff) (P : Equiv.Perm (Fin n)) :
    scale * (a.eval (permutationMask (fun _ => P)) -
      a.eval (singleMask P (rowsAbove a scale cutoff P))) ≤ cutoff * n := by
  have trim := piece_trim_loss a scale cutoff P (rowsAbove a scale cutoff P)
    (fun _ h => omitted_le a scale cutoff P h)
  apply trim.trans
  apply mul_le_mul_of_nonneg_left _ nonneg
  have cap : ((rowsAbove a scale cutoff P)ᶜ).card ≤ n := by
    simpa only [Fintype.card_fin] using ((rowsAbove a scale cutoff P)ᶜ).card_le_univ
  exact_mod_cast cap

private theorem single_le_swap (P Q : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    singleMask P A ≤ swapMask P Q A B ∧ singleMask Q B ≤ swapMask P Q A B := by
  constructor <;> intro v
  · by_cases on : v.2.1 ∈ A ∧ v.2.2 = P v.2.1
    · simp [swapMask, on]
    · simp only [singleMask, swapMask, on, Finset.notMem_empty, false_and, or_false, ite_false]
      split <;> norm_num
  · by_cases on : v.2.1 ∈ B ∧ v.2.2 = Q v.2.1
    · simp [swapMask, on]
    · simp only [singleMask, swapMask, on, Finset.notMem_empty, false_and, or_false, ite_false]
      split <;> norm_num

private theorem full_score (P : Equiv.Perm (Fin n)) :
    score (permutationMask (fun (_ : Fin 1) => P)) (fun _ => P) = (n : ℝ) := by
  simp [score, permutationMask, nsmul_eq_mul]

private theorem full_binary (P : Equiv.Perm (Fin n)) (v : Input n 1) :
    permutationMask (fun (_ : Fin 1) => P) v = 0 ∨
      permutationMask (fun (_ : Fin 1) => P) v = 1 := by
  unfold permutationMask
  split <;> simp

private theorem full_le_one (P : Equiv.Perm (Fin n)) :
    permutationMask (fun (_ : Fin 1) => P) ≤ (fun _ => (1 : ℝ)) := by
  intro v
  exact (full_binary P v).elim (fun h => h.trans_le zero_le_one) (fun h => h.le)

/-- An attaining affine term must give almost every edge of its permutation
a coefficient above any cutoff less than one. -/
theorem attaining_piece_row_deficit (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (P : Equiv.Perm (Fin n)) (p : MaxPolicy C)
    (hit : policyEval C p (permutationMask (fun _ => P)) C.output =
      eval C (permutationMask (fun _ => P)) C.output)
    (cutoff : ℝ) :
    (1 - cutoff) * (((rowsAbove (policyPiece C p C.output) 1 cutoff P)ᶜ).card : ℝ)
      ≤ 2 * ε := by
  classical
  let a := policyPiece C p C.output
  let A := rowsAbove a 1 cutoff P
  have hin := (approx _ (full_binary P)).1 (fun _ => P)
  rw [full_score] at hin
  change (n : ℝ) ≤ eval C (permutationMask (fun _ => P)) C.output + ε at hin
  rw [← hit, ← policyPiece_eval] at hin
  obtain ⟨R, hR⟩ := (approx (singleMask P A) (swapMask_binary P P A ∅)).2
  have card_bound : (swapMatchedRows P P (R 0) A ∅).card ≤ A.card := by
    apply Finset.card_le_card
    intro i hi
    rcases mem_swapMatchedRows.mp hi with hit | hit
    · exact hit.1
    · exact (Finset.notMem_empty _ hit.1).elim
  have upper : a.eval (singleMask P A) ≤ (A.card : ℝ) + ε := by
    have below := policyEval_le C maxOnly p (singleMask P A) C.output
    rw [← policyPiece_eval] at below
    have Rconv : R = fun _ => R 0 := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
    rw [Rconv, score_swapMask] at hR
    have cast_bound : ((swapMatchedRows P P (R 0) A ∅).card : ℝ) ≤ (A.card : ℝ) :=
      Nat.cast_le.mpr card_bound
    exact below.trans (hR.trans (add_le_add cast_bound le_rfl))
  have trim := piece_trim_loss a 1 cutoff P A (fun _ h => omitted_le a 1 cutoff P h)
  rw [one_mul] at trim
  have card_split : ((Aᶜ).card : ℝ) + (A.card : ℝ) = n := by
    exact_mod_cast (by simp : (Aᶜ).card + A.card = n)
  change (1-cutoff) * ((Aᶜ).card : ℝ) ≤ 2*ε
  rw [sub_mul, one_mul]
  linarith only [hin, upper, trim, card_split]

/-- Replacing a gate's term in the smaller-scale context by its term from
the larger-scale context yields a near-perfect matching from retained edges. -/
theorem ordered_scale_swap_score (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (error_nonneg : 0 ≤ ε)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (P Q : Equiv.Perm (Fin n)) (p q : MaxPolicy C) (h : Fin s)
    (hitP : policyEval C p (permutationMask (fun _ => P)) C.output =
      eval C (permutationMask (fun _ => P)) C.output)
    (hitQ : policyEval C q (permutationMask (fun _ => Q)) C.output =
      eval C (permutationMask (fun _ => Q)) C.output)
    (order : contextScale C p h C.output ≤ contextScale C q h C.output)
    (cutoff : ℝ) (cutoff_nonneg : 0 ≤ cutoff) :
    let A := rowsAbove (contextPiece C p h C.output) 1 cutoff P
    let B := rowsAbove (policyPiece C q h) (contextScale C q h C.output) cutoff Q
    ∃ R : Equiv.Perm (Fin n),
      (n : ℝ) - (4 * ε + 2 * cutoff * n) ≤ score (swapMask P Q A B) (fun _ => R) := by
  classical
  let A := rowsAbove (contextPiece C p h C.output) 1 cutoff P
  let B := rowsAbove (policyPiece C q h) (contextScale C q h C.output) cutoff Q
  let wP := permutationMask (fun (_ : Fin 1) => P)
  let wQ := permutationMask (fun (_ : Fin 1) => Q)
  let w := swapMask P Q A B
  let x := contextScale C p h C.output
  let y := contextScale C q h C.output
  let R₁ := contextPiece C p h C.output
  let R₂ := contextPiece C q h C.output
  let U₁ := policyPiece C p h
  let U₂ := policyPiece C q h
  have x_nonneg : 0 ≤ x := contextScale_nonneg C p h C.output
  have y_nonneg : 0 ≤ y := contextScale_nonneg C q h C.output
  have topP : (n : ℝ) ≤ R₁.eval wP + x * U₁.eval wP + ε := by
    have low := (approx wP (full_binary P)).1 (fun _ => P)
    rw [full_score] at low
    change (n : ℝ) ≤ eval C (permutationMask (fun _ => P)) C.output + ε at low
    rw [← hitP, ← policyPiece_eval, ← context_recovers_policy] at low
    exact low
  have topQ : (n : ℝ) ≤ R₂.eval wQ + y * U₂.eval wQ + ε := by
    have low := (approx wQ (full_binary Q)).1 (fun _ => Q)
    rw [full_score] at low
    change (n : ℝ) ≤ eval C (permutationMask (fun _ => Q)) C.output + ε at low
    rw [← hitQ, ← policyPiece_eval, ← context_recovers_policy] at low
    exact low
  have all_upper : eval C (fun _ => 1) C.output ≤ (n : ℝ) + ε := by
    obtain ⟨R, bound⟩ := (approx (fun _ => 1) (fun _ => Or.inr rfl)).2
    simpa [score, nsmul_eq_mul] using bound
  have reverse : R₂.eval wQ + y * U₁.eval wP ≤ (n : ℝ) + ε := by
    exact (add_le_add (R₂.eval_mono (full_le_one Q))
      (mul_le_mul_of_nonneg_left (U₁.eval_mono (full_le_one P)) y_nonneg)).trans
      ((context_swap_le C maxOnly q p h C.output (fun _ => 1)).trans all_upper)
  have local_bound : y * (U₁.eval wP - U₂.eval wQ) ≤ 2 * ε := by
    rw [mul_sub]
    linarith only [topQ, reverse]
  have ordered_bound : x * (U₁.eval wP - U₂.eval wQ) ≤ 2 * ε := by
    by_cases positive : 0 ≤ U₁.eval wP - U₂.eval wQ
    · exact (mul_le_mul_of_nonneg_right order positive).trans local_bound
    · exact (mul_nonpos_of_nonneg_of_nonpos x_nonneg (le_of_not_ge positive)).trans
        (by positivity)
  rw [mul_sub] at ordered_bound
  have Atrim := trim_le_n R₁ 1 cutoff cutoff_nonneg P
  rw [one_mul] at Atrim
  have Btrim := trim_le_n U₂ y cutoff cutoff_nonneg Q
  have Bordered : x * (U₂.eval wQ - U₂.eval (singleMask Q B)) ≤ cutoff * n := by
    have mono : singleMask Q B ≤ wQ := by
      change singleMask Q B ≤ permutationMask (fun _ => Q)
      rw [← singleMask_full Q]
      intro v
      by_cases edge : v.2.2 = Q v.2.1 <;> by_cases hi : v.2.1 ∈ B <;>
        simp [singleMask, swapMask, edge, hi]
    exact (mul_le_mul_of_nonneg_right order (sub_nonneg.mpr (U₂.eval_mono mono))).trans Btrim
  rw [mul_sub] at Bordered
  obtain ⟨R, upper⟩ := (approx w (swapMask_binary P Q A B)).2
  have lower : R₁.eval (singleMask P A) + x * U₂.eval (singleMask Q B) ≤
      score w R + ε := by
    apply le_trans _ ((context_swap_le C maxOnly p q h C.output w).trans upper)
    exact add_le_add (R₁.eval_mono (single_le_swap P Q A B).1)
      (mul_le_mul_of_nonneg_left (U₂.eval_mono (single_le_swap P Q A B).2) x_nonneg)
  have Rconv : R = fun _ => R 0 := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  refine ⟨R 0, ?_⟩
  rw [← Rconv]
  change (n : ℝ) - (4 * ε + 2 * cutoff * n) ≤ score w R
  change R₁.eval wP - R₁.eval (singleMask P A) ≤ cutoff * n at Atrim
  linarith only [topP, ordered_bound, Atrim, Bordered, lower]

/-- A common gate used by a family of attaining choices has a reference
permutation minimizing the context scale. The exchanged partial matchings
restrict every other member through an almost invariant row set. -/
theorem common_cut_boundary (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (error_nonneg : 0 ≤ ε)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (S : Finset (Equiv.Perm (Fin n))) (nonempty : S.Nonempty)
    (choosePolicy : Equiv.Perm (Fin n) → MaxPolicy C) (h : Fin s)
    (hit : ∀ P ∈ S, policyEval C (choosePolicy P) (permutationMask (fun _ => P)) C.output =
      eval C (permutationMask (fun _ => P)) C.output)
    (cutoff : ℝ) (cutoff_nonneg : 0 ≤ cutoff) (t : ℕ)
    (radius : 4 * ε + 2 * cutoff * n < (t : ℝ) + 1) :
    ∃ P ∈ S, ∀ Q ∈ S,
      let A := rowsAbove (contextPiece C (choosePolicy P) h C.output) 1 cutoff P
      let B := rowsAbove (policyPiece C (choosePolicy Q) h) (contextScale C (choosePolicy Q) h C.output)
        cutoff Q
      ∃ J ⊆ B, ((Aᶜ \ J) ∪ swapBoundary P Q J).card ≤ t := by
  classical
  obtain ⟨P, memP, least⟩ := S.exists_min_image
    (fun P => contextScale C (choosePolicy P) h C.output) nonempty
  refine ⟨P, memP, fun Q memQ => ?_⟩
  let A := rowsAbove (contextPiece C (choosePolicy P) h C.output) 1 cutoff P
  let B := rowsAbove (policyPiece C (choosePolicy Q) h)
    (contextScale C (choosePolicy Q) h C.output) cutoff Q
  change ∃ J ⊆ B, ((Aᶜ \ J) ∪ swapBoundary P Q J).card ≤ t
  obtain ⟨R, near⟩ := ordered_scale_swap_score C maxOnly ε error_nonneg approx P Q
    (choosePolicy P) (choosePolicy Q) h (hit P memP) (hit Q memQ) (least Q memQ)
    cutoff cutoff_nonneg
  change (n : ℝ) - (4 * ε + 2 * cutoff * n) ≤ score (swapMask P Q A B) (fun _ => R) at near
  rw [score_swapMask] at near
  have distance : n < (swapMatchedRows P Q R A B).card + t + 1 := by
    exact_mod_cast (show (n : ℝ) < ((swapMatchedRows P Q R A B).card : ℝ) + (t : ℝ) + 1 by
      linarith only [near, radius])
  exact ⟨swapUsedQ Q R B, swap_near_perfect_union P Q R A B t (by omega)⟩

end PEqualNP.ResolutionCover.Assignment

/-!
## Formal counting and a gate bound

The lemmas below formalize balanced cut selection and the permutation
count. The binary affine model requires disjoint supports only within
each fixed choice of maximum branches. For dimension `n = 512*t` and
an integer exchange radius `r ≤ 4*t`, the gate lower bound is
`2^(104*t-22*r) ≤ (n+1)*s` when `4*ε+t/4 < r+1`.
Here `s` is the total number of gates. At error at most `n/4096`
the exponent is `82*t`. At error at most `15*n/8192`
the exponent is `16*t`.
-/

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit child child_lt)

variable {V : Type} {n s : ℕ}

/-- A fixed policy uses at most two positive summands at an affine gate.
Distinct positive summands of that gate use disjoint variable supports. -/
structure PolicyDisjointBinary (C : Circuit V s) (p : MaxPolicy C) : Prop where
  arity : ∀ (g : Fin s) bias (a : Fin g.val → ℝ) (nn : ∀ i, 0 ≤ a i),
    C.gates g = .affine bias a nn →
    ((Finset.univ : Finset (Fin g.val)).filter (fun i => 0 < a i)).card ≤ 2
  disjoint : ∀ (g : Fin s) bias (a : Fin g.val → ℝ) (nn : ∀ i, 0 ≤ a i),
    C.gates g = .affine bias a nn → ∀ i j, i ≠ j → 0 < a i → 0 < a j → ∀ v,
    (policyPiece C p (child g i)).weight v = 0 ∨ (policyPiece C p (child g j)).weight v = 0

private theorem expanded_weight_step (C : Circuit V s) (p : MaxPolicy C)
    (stop : Option (Fin s)) (g : Fin s) (v : Option V) :
    (expandedPiece C p stop g).weight v =
      if stop = some g then (AffinePiece.coordinate none).weight v else
        match C.gates g with
        | .input i => (AffinePiece.coordinate (some i)).weight v
        | .affine _ a _ => ∑ j, a j * (expandedPiece C p stop (child g j)).weight v
        | .nonlinear _ _ l r =>
          (expandedPiece C p stop (child g (if policyPick C p g then l else r))).weight v := by
  rw [expandedPiece]
  by_cases cut : stop = some g
  · simp [cut]
  · simp only [cut, ↓reduceIte]
    cases C.gates g <;> rfl

private theorem policy_weight_step (C : Circuit V s) (p : MaxPolicy C) (g : Fin s) (v : V) :
    (policyPiece C p g).weight v = match C.gates g with
      | .input i => (AffinePiece.coordinate (some i)).weight (some v)
      | .affine _ a _ => ∑ j, a j * (policyPiece C p (child g j)).weight v
      | .nonlinear _ _ l r =>
        (policyPiece C p (child g (if policyPick C p g then l else r))).weight v := by
  change (expandedPiece C p none g).weight (some v) = _
  rw [expanded_weight_step]
  have absent : (none : Option (Fin s)) ≠ some g := by simp
  simp only [absent, ↓reduceIte]
  cases C.gates g <;> rfl

private theorem context_weight_step (C : Circuit V s) (p : MaxPolicy C) (h g : Fin s) (v : V) :
    (contextPiece C p h g).weight v = if h = g then 0 else match C.gates g with
      | .input i => (AffinePiece.coordinate (some i)).weight (some v)
      | .affine _ a _ => ∑ j, a j * (contextPiece C p h (child g j)).weight v
      | .nonlinear _ _ l r =>
        (contextPiece C p h (child g (if policyPick C p g then l else r))).weight v := by
  change (expandedPiece C p (some h) g).weight (some v) = _
  rw [expanded_weight_step]
  by_cases same : h = g
  · subst h
    simp [AffinePiece.coordinate]
  · simp only [Option.some.injEq, same, ↓reduceIte]
    cases C.gates g <;> rfl

private theorem context_scale_step (C : Circuit V s) (p : MaxPolicy C) (h g : Fin s) :
    contextScale C p h g = if h = g then 1 else match C.gates g with
      | .input _ => 0
      | .affine _ a _ => ∑ j, a j * contextScale C p h (child g j)
      | .nonlinear _ _ l r => contextScale C p h (child g (if policyPick C p g then l else r)) := by
  change (expandedPiece C p (some h) g).weight none = _
  rw [expanded_weight_step]
  by_cases same : h = g
  · subst h
    simp [AffinePiece.coordinate]
  · simp only [Option.some.injEq, same, ↓reduceIte]
    cases C.gates g <;> simp [AffinePiece.coordinate, contextScale]

private theorem context_scale_self (C : Circuit V s) (p : MaxPolicy C) (h : Fin s) :
    contextScale C p h h = 1 := by
  rw [context_scale_step]
  simp

private theorem piece_eval_basis [Fintype V] (L : AffinePiece V) (v : V) :
    L.eval (AffinePiece.coordinate v).weight = L.bias + L.weight v := by
  classical
  unfold AffinePiece.eval
  rw [Finset.sum_eq_single v]
  · simp [AffinePiece.coordinate]
  · intro u _ different
    simp [AffinePiece.coordinate, different]
  · simp

theorem context_weight_recovers [Fintype V] (C : Circuit V s) (p : MaxPolicy C)
    (h g : Fin s) (v : V) :
    (policyPiece C p g).weight v =
      (contextPiece C p h g).weight v + contextScale C p h g * (policyPiece C p h).weight v := by
  have offsets := context_recovers_policy C p h g (fun _ => 0)
  simp only [AffinePiece.eval, mul_zero, Finset.sum_const_zero, add_zero] at offsets
  have coeffs := context_recovers_policy C p h g (AffinePiece.coordinate v).weight
  simp only [piece_eval_basis, mul_add] at coeffs
  linarith only [offsets, coeffs]

private theorem positive_context_trans (C : Circuit V s) (p : MaxPolicy C) (h k g : Fin s)
    (inMiddle : 0 < contextScale C p h k) (inOuter : 0 < contextScale C p k g) :
    0 < contextScale C p h g := by
  by_cases atInner : h = g
  · subst g
    rw [context_scale_self]
    norm_num
  by_cases atMiddle : k = g
  · rwa [← atMiddle]
  rw [context_scale_step C p k g] at inOuter
  rw [context_scale_step C p h g]
  simp only [atInner, atMiddle, ↓reduceIte] at inOuter ⊢
  cases gate : C.gates g with
  | input i => simp [gate] at inOuter
  | affine bias a nn =>
    rw [gate] at inOuter
    have positiveSum : 0 < ∑ j : Fin g.val, a j * contextScale C p k (child g j) := inOuter
    obtain ⟨j, member, term⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_nonneg (nn j) (contextScale_nonneg C p k (child g j)))).mp positiveSum
    have first := pos_of_mul_pos_left term (contextScale_nonneg C p k (child g j))
    have second := pos_of_mul_pos_right term (nn j)
    exact (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_nonneg (nn j) (contextScale_nonneg C p h (child g j)))).mpr
      ⟨j, member, mul_pos first (positive_context_trans C p h k (child g j) inMiddle second)⟩
  | nonlinear _ _ l r =>
    rw [gate] at inOuter
    exact positive_context_trans C p h k (child g (if policyPick C p g then l else r)) inMiddle inOuter
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem positive_context_weight_disjoint [Fintype V] (C : Circuit V s) (p : MaxPolicy C)
    (shape : PolicyDisjointBinary C p) (h g : Fin s) (v : V)
    (positive : 0 < contextScale C p h g * (policyPiece C p h).weight v) :
    (contextPiece C p h g).weight v = 0 := by
  by_cases atCut : h = g
  · subst g
    rw [context_weight_step]
    simp
  have gainPositive := pos_of_mul_pos_left positive ((policyPiece C p h).nonneg v)
  have coeffPositive := pos_of_mul_pos_right positive (contextScale_nonneg C p h g)
  rw [context_scale_step C p h g] at gainPositive
  rw [context_weight_step C p h g v]
  simp only [atCut, ↓reduceIte] at gainPositive ⊢
  cases gate : C.gates g with
  | input i => simp [gate] at gainPositive
  | affine bias a nn =>
    rw [gate] at gainPositive
    have positiveSum : 0 < ∑ j : Fin g.val, a j * contextScale C p h (child g j) := gainPositive
    obtain ⟨i, _, term⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_nonneg (nn j) (contextScale_nonneg C p h (child g j)))).mp positiveSum
    have ai := pos_of_mul_pos_left term (contextScale_nonneg C p h (child g i))
    have hit := pos_of_mul_pos_right term (nn i)
    have childPositive : 0 < (policyPiece C p (child g i)).weight v := by
      rw [context_weight_recovers C p h (child g i)]
      exact add_pos_of_nonneg_of_pos ((contextPiece C p h (child g i)).nonneg v) (mul_pos hit coeffPositive)
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases same : i = j
    · subst j
      rw [positive_context_weight_disjoint C p shape h (child g i) v (mul_pos hit coeffPositive), mul_zero]
    · by_cases aj : 0 < a j
      · have zero := (shape.disjoint g bias a nn gate i j same ai aj v).resolve_left (ne_of_gt childPositive)
        have recovers := context_weight_recovers C p h (child g j) v
        have nonnegative := (contextPiece C p h (child g j)).nonneg v
        have scaled := mul_nonneg (contextScale_nonneg C p h (child g j)) ((policyPiece C p h).nonneg v)
        have residual : (contextPiece C p h (child g j)).weight v = 0 := by
          linarith only [zero, recovers, nonnegative, scaled]
        rw [residual, mul_zero]
      · have zero : a j = 0 := le_antisymm (le_of_not_gt aj) (nn j)
        rw [zero, zero_mul]
  | nonlinear _ _ l r =>
    rw [gate] at gainPositive
    exact positive_context_weight_disjoint C p shape h
      (child g (if policyPick C p g then l else r)) v (mul_pos gainPositive coeffPositive)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem positive_affine_child (C : Circuit V s) (p : MaxPolicy C) (g : Fin s)
    {bias : ℝ} {a : Fin g.val → ℝ} {nn : ∀ j, 0 ≤ a j}
    (gate : C.gates g = .affine bias a nn) (j : Fin g.val) (active : 0 < a j) :
    0 < contextScale C p (child g j) g := by
  have distinct : child g j ≠ g := fun same => (ne_of_lt (child_lt g j)) (congrArg Fin.val same)
  rw [context_scale_step]
  simp only [distinct, ↓reduceIte, gate]
  exact (Finset.sum_pos_iff_of_nonneg
    (fun i _ => mul_nonneg (nn i) (contextScale_nonneg C p (child g j) (child g i)))).mpr
    ⟨j, Finset.mem_univ _, by simpa only [context_scale_self, mul_one] using active⟩

private theorem positive_nonlinear_child (C : Circuit V s) (p : MaxPolicy C) (g : Fin s)
    {f : ℝ × ℝ → ℝ} {mono : Monotone f} {l r : Fin g.val}
    (gate : C.gates g = .nonlinear f mono l r) :
    0 < contextScale C p (child g (if policyPick C p g then l else r)) g := by
  let j := if policyPick C p g then l else r
  have distinct : child g j ≠ g := fun same => (ne_of_lt (child_lt g j)) (congrArg Fin.val same)
  change 0 < contextScale C p (child g j) g
  rw [context_scale_step]
  simp only [distinct, ↓reduceIte, gate]
  change 0 < contextScale C p (child g j) (child g j)
  rw [context_scale_self]
  norm_num

private theorem mem_rowsAbove (L : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (P : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ rowsAbove L scale cutoff P ↔ cutoff ≤ scale * L.weight (0, (i, P i)) := by
  simp [rowsAbove]

private noncomputable def cutRows (C : Circuit (Input n 1) s) (p : MaxPolicy C) (g : Fin s)
    (cutoff : ℝ) (P : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  rowsAbove (policyPiece C p g) (contextScale C p g C.output) cutoff P

private theorem mem_cutRows (C : Circuit (Input n 1) s) (p : MaxPolicy C)
    (shape : PolicyDisjointBinary C p) (g : Fin s) (cutoff : ℝ) (positive : 0 < cutoff)
    (P : Equiv.Perm (Fin n)) (used : 0 < contextScale C p g C.output) (i : Fin n) :
    i ∈ cutRows C p g cutoff P ↔
      i ∈ rowsAbove (policyPiece C p C.output) 1 cutoff P ∧
        0 < (policyPiece C p g).weight (0, (i, P i)) := by
  let edge : Input n 1 := (0, (i, P i))
  simp only [cutRows, mem_rowsAbove, one_mul]
  have decompose := context_weight_recovers C p g C.output edge
  constructor
  · intro above
    refine ⟨?_, pos_of_mul_pos_right (positive.trans_le above) used.le⟩
    have nonnegative := (contextPiece C p g C.output).nonneg edge
    linarith only [above, decompose, nonnegative]
  · rintro ⟨above, weight⟩
    have zero := positive_context_weight_disjoint C p shape g C.output edge (mul_pos used weight)
    linarith only [above, decompose, zero]

private theorem balanced_from_gate (C : Circuit (Input n 1) s) (p : MaxPolicy C)
    (shape : PolicyDisjointBinary C p) (cutoff : ℝ) (positive : 0 < cutoff)
    (P : Equiv.Perm (Fin n)) (nLarge : 4 ≤ n) (g : Fin s)
    (used : 0 < contextScale C p g C.output) (heavy : n / 4 < (cutRows C p g cutoff P).card) :
    ∃ h : Fin s, 0 < contextScale C p h C.output ∧
      n / 4 < (cutRows C p h cutoff P).card ∧ (cutRows C p h cutoff P).card ≤ n / 2 := by
  by_cases balanced : (cutRows C p g cutoff P).card ≤ n / 2
  · exact ⟨g, used, heavy, balanced⟩
  cases gate : C.gates g with
  | input v =>
    have tiny : cutRows C p g cutoff P ⊆ ({v.2.1} : Finset (Fin n)) := by
      intro i member
      have present := ((mem_cutRows C p shape g cutoff positive P used i).mp member).2
      rw [policy_weight_step, gate] at present
      have edge : (0, (i, P i)) = v := by
        by_contra different
        simp [AffinePiece.coordinate, different] at present
      exact Finset.mem_singleton.mpr (congrArg (fun x : Input n 1 => x.2.1) edge)
    have cap : (cutRows C p g cutoff P).card ≤ 1 := by simpa using Finset.card_le_card tiny
    omega
  | affine bias a nn =>
    let J := (Finset.univ : Finset (Fin g.val)).filter (fun j => 0 < a j)
    have arity : J.card ≤ 2 := shape.arity g bias a nn gate
    have childUsed (j : Fin g.val) (active : 0 < a j) : 0 < contextScale C p (child g j) C.output :=
      positive_context_trans C p (child g j) g C.output (positive_affine_child C p g gate j active) used
    have sub : cutRows C p g cutoff P ⊆ J.biUnion (fun j => cutRows C p (child g j) cutoff P) := by
      intro i member
      obtain ⟨above, present⟩ := (mem_cutRows C p shape g cutoff positive P used i).mp member
      rw [policy_weight_step, gate] at present
      have sumPositive : 0 < ∑ j : Fin g.val, a j * (policyPiece C p (child g j)).weight (0, (i, P i)) :=
        present
      obtain ⟨j, _, term⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun j _ => mul_nonneg (nn j) ((policyPiece C p (child g j)).nonneg _))).mp sumPositive
      have active := pos_of_mul_pos_left term ((policyPiece C p (child g j)).nonneg _)
      have found := pos_of_mul_pos_right term (nn j)
      exact Finset.mem_biUnion.mpr ⟨j, by simp [J, active],
        (mem_cutRows C p shape _ cutoff positive P (childUsed j active) i).mpr ⟨above, found⟩⟩
    have heavyChild : ∃ j ∈ J, n / 4 < (cutRows C p (child g j) cutoff P).card := by
      by_contra! allSmall
      have cap := Finset.card_biUnion_le_card_mul J (fun j => cutRows C p (child g j) cutoff P) (n / 4) allSmall
      have count := (Finset.card_le_card sub).trans (cap.trans (Nat.mul_le_mul_right (n / 4) arity))
      omega
    obtain ⟨j, member, childHeavy⟩ := heavyChild
    have active : 0 < a j := (Finset.mem_filter.mp member).2
    exact balanced_from_gate C p shape cutoff positive P nLarge (child g j) (childUsed j active) childHeavy
  | nonlinear f mono l r =>
    let j := if policyPick C p g then l else r
    have childUsed : 0 < contextScale C p (child g j) C.output :=
      positive_context_trans C p (child g j) g C.output (positive_nonlinear_child C p g gate) used
    have equal : cutRows C p (child g j) cutoff P = cutRows C p g cutoff P := by
      ext i
      rw [mem_cutRows C p shape (child g j) cutoff positive P childUsed,
        mem_cutRows C p shape g cutoff positive P used, policy_weight_step C p g, gate]
    exact balanced_from_gate C p shape cutoff positive P nLarge (child g j) childUsed (equal ▸ heavy)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- A heavy permutation trace in a binary disjoint-support policy has an
intermediate cut whose robust rows are absent from the residual context. -/
theorem balanced_policy_cut (C : Circuit (Input n 1) s) (p : MaxPolicy C)
    (shape : PolicyDisjointBinary C p) (cutoff : ℝ) (positive : 0 < cutoff)
    (P : Equiv.Perm (Fin n)) (nLarge : 4 ≤ n)
    (total : n / 4 < (rowsAbove (policyPiece C p C.output) 1 cutoff P).card) :
    ∃ h : Fin s,
      let B := rowsAbove (policyPiece C p h) (contextScale C p h C.output) cutoff P
      n / 4 < B.card ∧ B.card ≤ n / 2 ∧
        B ⊆ (rowsAbove (contextPiece C p h C.output) 1 cutoff P)ᶜ := by
  have used : 0 < contextScale C p C.output C.output := by
    rw [context_scale_self]
    norm_num
  have heavy : n / 4 < (cutRows C p C.output cutoff P).card := by
    simpa only [cutRows, context_scale_self] using total
  obtain ⟨h, _, low, high⟩ := balanced_from_gate C p shape cutoff positive P nLarge C.output used heavy
  refine ⟨h, low, high, ?_⟩
  intro i member
  apply Finset.mem_compl.mpr
  intro residualMember
  have inCut := (mem_rowsAbove _ _ _ _ _).mp member
  have zero := positive_context_weight_disjoint C p shape h C.output (0, (i, P i))
    (positive.trans_le inCut)
  have inResidual := (mem_rowsAbove _ _ _ _ _).mp residualMember
  rw [zero, mul_zero] at inResidual
  exact (not_le_of_gt positive) inResidual

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit child child_lt)

variable {V : Type} {s : ℕ}

/-- Variables reachable from a gate through positive affine dependencies or
either operand of a nonlinear gate. -/
def rawVariableSupport (C : Circuit V s) (g : Fin s) : Set V :=
  match C.gates g with
  | .input i => {i}
  | .affine _ a _ => {v | ∃ j : Fin g.val, 0 < a j ∧ v ∈ rawVariableSupport C (child g j)}
  | .nonlinear _ _ l r => rawVariableSupport C (child g l) ∪ rawVariableSupport C (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem policy_weight_zero_outside_rawSupport (C : Circuit V s) (p : MaxPolicy C)
    (g : Fin s) (v : V) (outside : v ∉ rawVariableSupport C g) :
    (policyPiece C p g).weight v = 0 := by
  rw [policy_weight_step]
  rw [rawVariableSupport] at outside
  cases gate : C.gates g with
  | input i =>
    have different : v ≠ i := by simpa [gate] using outside
    simp [AffinePiece.coordinate, different]
  | affine bias a nn =>
    rw [gate] at outside
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases active : 0 < a j
    · have omitted : v ∉ rawVariableSupport C (child g j) := fun member => outside ⟨j, active, member⟩
      rw [policy_weight_zero_outside_rawSupport C p (child g j) v omitted, mul_zero]
    · have zero : a j = 0 := le_antisymm (le_of_not_gt active) (nn j)
      rw [zero, zero_mul]
  | nonlinear f mono l r =>
    rw [gate] at outside
    by_cases left : policyPick C p g = true
    · simp only [left, ↓reduceIte]
      exact policy_weight_zero_outside_rawSupport C p (child g l) v
        (fun member => outside (Or.inl member))
    · simp only [left]
      exact policy_weight_zero_outside_rawSupport C p (child g r) v
        (fun member => outside (Or.inr member))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem policyDisjointBinary_of_raw_supports (C : Circuit V s) (p : MaxPolicy C)
    (arity : ∀ (g : Fin s) bias (a : Fin g.val → ℝ) (nn : ∀ i, 0 ≤ a i),
      C.gates g = .affine bias a nn →
      ((Finset.univ : Finset (Fin g.val)).filter (fun i => 0 < a i)).card ≤ 2)
    (disjoint : ∀ (g : Fin s) bias (a : Fin g.val → ℝ) (nn : ∀ i, 0 ≤ a i),
      C.gates g = .affine bias a nn → ∀ i j, i ≠ j → 0 < a i → 0 < a j →
        Disjoint (rawVariableSupport C (child g i)) (rawVariableSupport C (child g j))) :
    PolicyDisjointBinary C p := by
  refine ⟨arity, ?_⟩
  intro g bias a nn gate i j distinct ai aj v
  by_cases first : v ∈ rawVariableSupport C (child g i)
  · have apart := Set.disjoint_left.mp (disjoint g bias a nn gate i j distinct ai aj)
    exact Or.inr (policy_weight_zero_outside_rawSupport C p (child g j) v (apart first))
  · exact Or.inl (policy_weight_zero_outside_rawSupport C p (child g i) v first)

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

def smallSets (n t : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun U => U.card ≤ t

theorem mem_smallSets {n t : ℕ} {U : Finset (Fin n)} : U ∈ smallSets n t ↔ U.card ≤ t := by
  simp [smallSets]

private theorem mem_perm_image {n : ℕ} (J : Finset (Fin n)) (P : Equiv.Perm (Fin n))
    (i : Fin n) : P i ∈ J.image P ↔ i ∈ J := by
  constructor
  · intro mem
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp mem
    exact (P.injective eq) ▸ hj
  · intro hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

/-- Within a fixed-image class, compose with the inverse of a representative.
The resulting map is determined by independent permutations of `J` and `Jᶜ`. -/
theorem fixed_image_permutation_count {n : ℕ} (J Y : Finset (Fin n)) :
    (Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => J.image Q = Y)).card ≤
      J.card.factorial * (n - J.card).factorial := by
  classical
  let fiber := Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => J.image Q = Y)
  change fiber.card ≤ _
  by_cases present : fiber.Nonempty
  · obtain ⟨T, hT⟩ := present
    let relative (R : ↥fiber) := R.val.trans T.symm
    have sameImage (R : ↥fiber) : J.image R.val = J.image T :=
      (Finset.mem_filter.mp R.property).2.trans (Finset.mem_filter.mp hT).2.symm
    have preserves (R : ↥fiber) (i : Fin n) : i ∈ J ↔ relative R i ∈ J := by
      calc
        i ∈ J ↔ R.val i ∈ J.image R.val := (mem_perm_image J R.val i).symm
        _ ↔ R.val i ∈ J.image T := by rw [sameImage R]
        _ ↔ relative R i ∈ J := by
          simpa only [relative, Equiv.trans_apply, T.apply_symm_apply] using
            mem_perm_image J T (T.symm (R.val i))
    let encode (R : ↥fiber) : Equiv.Perm ↥J × Equiv.Perm ↥(Jᶜ) :=
      ((relative R).subtypeEquiv (preserves R), (relative R).subtypeEquiv fun i => by
        simpa only [Finset.mem_compl] using not_congr (preserves R i))
    have injective : Function.Injective encode := by
      intro R S equal
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply T.symm.injective
      change relative R i = relative S i
      by_cases hi : i ∈ J
      · exact congrArg (fun e : Equiv.Perm ↥J => (e ⟨i, hi⟩).val) (congrArg Prod.fst equal)
      · have outside : i ∈ Jᶜ := Finset.mem_compl.mpr hi
        exact congrArg (fun e : Equiv.Perm ↥(Jᶜ) => (e ⟨i, outside⟩).val)
          (congrArg Prod.snd equal)
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_perm, Finset.card_compl,
      Fintype.card_fin] using Fintype.card_le_of_injective encode injective
  · have empty := Finset.not_nonempty_iff_eq_empty.mp present
    simp [empty]

/-- The two set differences with `J` determine a permutation's image of `J`.
Since the image has the same cardinality, both differences are small. -/
theorem small_exit_permutation_count {n : ℕ} (J : Finset (Fin n)) (t : ℕ) :
    (Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => ((J.image Q) \ J).card ≤ t)).card ≤
      (smallSets n t).card ^ 2 * (J.card.factorial * (n - J.card).factorial) := by
  classical
  let keys := smallSets n t ×ˢ smallSets n t
  let fiber (c : Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => J.image Q = (J \ c.2) ∪ c.1)
  have cover : (Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => ((J.image Q) \ J).card ≤ t)) ⊆
      keys.biUnion fiber := by
    intro Q hQ
    let Y := J.image Q
    have smallOut : (Y \ J).card ≤ t := (Finset.mem_filter.mp hQ).2
    have same : Y.card = J.card := Finset.card_image_of_injective J Q.injective
    have diffs : (J \ Y).card = (Y \ J).card := Finset.card_sdiff_eq_card_sdiff_iff.mpr same.symm
    have rebuild : (J \ (J \ Y)) ∪ (Y \ J) = Y := by
      ext i
      by_cases hi : i ∈ J <;> simp [Finset.mem_union, Finset.mem_sdiff, hi]
    refine Finset.mem_biUnion.mpr ⟨(Y \ J, J \ Y), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨mem_smallSets.mpr smallOut,
        mem_smallSets.mpr (diffs.trans_le smallOut)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rebuild.symm⟩
  calc
    _ ≤ (keys.biUnion fiber).card := Finset.card_le_card cover
    _ ≤ ∑ c ∈ keys, (fiber c).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ keys, J.card.factorial * (n - J.card).factorial :=
      Finset.sum_le_sum fun c _ => fixed_image_permutation_count J ((J \ c.2) ∪ c.1)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, keys, Finset.card_product, pow_two]

theorem relative_small_exit_permutation_count {n : ℕ} (P : Equiv.Perm (Fin n))
    (J : Finset (Fin n)) (t : ℕ) :
    (Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => (swapBoundary P Q J).card ≤ t)).card ≤
      (smallSets n t).card ^ 2 * (J.card.factorial * (n - J.card).factorial) := by
  let near := Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => (swapBoundary P Q J).card ≤ t)
  let shift : Equiv.Perm (Fin n) ↪ Equiv.Perm (Fin n) :=
    ⟨fun Q => Q.trans P.symm, fun Q R eq => Equiv.ext fun i =>
      P.symm.injective (congrArg (fun T : Equiv.Perm (Fin n) => T i) eq)⟩
  have mapped : near.map shift ⊆
      Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => ((J.image Q) \ J).card ≤ t) := by
    intro Q hQ
    obtain ⟨R, hR, rfl⟩ := Finset.mem_map.mp hQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hR).2⟩
  have le := Finset.card_le_card mapped
  rw [Finset.card_map] at le
  exact le.trans (small_exit_permutation_count J t)

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

private theorem smallSets_card_sum_choose (n t : ℕ) :
    (smallSets n t).card = ∑ k ∈ Finset.range (t + 1), n.choose k := by
  have intoRange : ((smallSets n t : Finset (Finset (Fin n))) : Set (Finset (Fin n))).MapsTo
      Finset.card (Finset.range (t + 1) : Set ℕ) := by
    intro U hU
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_smallSets.mp hU))
  rw [Finset.card_eq_sum_card_fiberwise intoRange]
  apply Finset.sum_congr rfl
  intro k hk
  have hkt := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have fiber : (smallSets n t).filter (fun U => U.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext U
    simp only [Finset.mem_filter, mem_smallSets, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
  rw [fiber, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem smallSets_card_weighted (n t : ℕ) (ht : t ≤ n) :
    (smallSets n t).card * 128 ^ (n - t) ≤ 129 ^ n := by
  calc
    _ = ∑ k ∈ Finset.range (t + 1), n.choose k * 128 ^ (n - t) := by
      rw [smallSets_card_sum_choose, Finset.sum_mul]
    _ ≤ ∑ k ∈ Finset.range (t + 1), 128 ^ (n - k) * n.choose k := by
      apply Finset.sum_le_sum
      intro k hk
      have hkt := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [Nat.mul_comm (n.choose k)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hkt n))
    _ ≤ ∑ k ∈ Finset.range (n + 1), 128 ^ (n - k) * n.choose k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ ht)) (fun _ _ _ => Nat.zero_le _)
    _ = 129 ^ n := by
      simpa only [one_pow, one_mul, Nat.cast_id, Nat.reduceAdd] using (add_pow (1 : ℕ) 128 n).symm

/-- A binomial bound for sparse subsets of a board of size `512*t`. -/
theorem smallSets_card_512 (t r : ℕ) (radius : r ≤ 512 * t) :
    (smallSets (512 * t) r).card ≤ 2 ^ (8 * t + 7 * r) := by
  have base : (129 : ℕ) ^ 64 ≤ 2 * 128 ^ 64 := by norm_num
  have powers : (129 : ℕ) ^ (512 * t) ≤ 2 ^ (8 * t) * 128 ^ (512 * t) := by
    have exponent : 64 * (8 * t) = 512 * t := by omega
    simpa only [mul_pow, ← pow_mul, exponent] using Nat.pow_le_pow_left base (8 * t)
  have split : (128 : ℕ) ^ (512 * t) = 128 ^ r * 128 ^ (512 * t - r) := by
    rw [← pow_add]
    congr 1
    omega
  have weighted : (smallSets (512 * t) r).card * 128 ^ (512 * t - r) ≤
      2 ^ (8 * t + 7 * r) * 128 ^ (512 * t - r) := calc
    _ ≤ 129 ^ (512 * t) := smallSets_card_weighted (512 * t) r radius
    _ ≤ 2 ^ (8 * t) * 128 ^ (512 * t) := powers
    _ = _ := by
      have scale : (128 : ℕ) ^ r = 2 ^ (7 * r) := by
        rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul]
      rw [split, ← Nat.mul_assoc, scale, ← pow_add]
  exact Nat.le_of_mul_le_mul_right weighted (by positivity)

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

variable {n : ℕ}

private def supersetsOfSize (U : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun J => J.card = k ∧ U ⊆ J

private theorem supersetsOfSize_card_le (U : Finset (Fin n)) (k : ℕ) :
    (supersetsOfSize U k).card ≤ (n - U.card).choose (k - U.card) := by
  have removed : (supersetsOfSize U k).card ≤ (Uᶜ.powersetCard (k - U.card)).card := by
    apply Finset.card_le_card_of_injOn (fun J => J \ U)
    · intro J hj
      obtain ⟨size, includes⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_powersetCard.mpr ⟨fun i hi => ?_, ?_⟩
      · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
      · rw [Finset.card_sdiff_of_subset includes, size]
    · intro J hj K hk same
      change J \ U = K \ U at same
      have huJ := (Finset.mem_filter.mp hj).2.2
      have huK := (Finset.mem_filter.mp hk).2.2
      calc
        J = (J \ U) ∪ U := (Finset.sdiff_union_of_subset huJ).symm
        _ = (K \ U) ∪ U := by rw [same]
        _ = K := Finset.sdiff_union_of_subset huK
  simpa only [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin] using removed

/-- Number of half-size sets containing a fixed subset, as a scaled
binomial inequality over the natural numbers. -/
theorem half_subset_choose_bound (n k u : ℕ) (half : 2 * k ≤ n) (size : u ≤ k) :
    2 ^ u * (n - u).choose (k - u) ≤ n.choose k := by
  induction u generalizing n k with
  | zero => simp
  | succ u ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases k with
      | zero => omega
      | succ k =>
        have prev := ih n k (by omega) (by omega)
        have step : 2 * n.choose k ≤ (n + 1).choose (k + 1) := by
          have multiplied : (2 * n.choose k) * (k + 1) ≤
              ((n + 1).choose (k + 1)) * (k + 1) := by
            calc
              _ = (2 * (k + 1)) * n.choose k := by ring
              _ ≤ (n + 1) * n.choose k := Nat.mul_le_mul_right _ half
              _ = _ := Nat.add_one_mul_choose_eq n k
          exact Nat.le_of_mul_le_mul_right multiplied (by omega)
        simp only [Nat.succ_sub_succ_eq_sub, pow_succ]
        calc
          _ = 2 * (2 ^ u * (n - u).choose (k - u)) := by ring
          _ ≤ 2 * n.choose k := Nat.mul_le_mul_left _ prev
          _ ≤ _ := step

private theorem omitted_rows_card (W D : Finset (Fin n)) (t : ℕ) (small : D.card ≤ t) :
    W.card - t ≤ (W \ D).card := by
  have sub : W ⊆ (W \ D) ∪ D := by
    intro i hi
    by_cases hD : i ∈ D
    · exact Finset.mem_union_right _ hD
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hD⟩)
  have card := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

private theorem retained_rows_card_le (W D : Finset (Fin n)) (k t : ℕ)
    (half : 2 * k ≤ n) (small : D.card ≤ t) :
    2 ^ (W.card - t) * (supersetsOfSize (W \ D) k).card ≤ n.choose k := by
  by_cases feasible : (W \ D).card ≤ k
  · have exp_le := omitted_rows_card W D t small
    calc
      _ ≤ 2 ^ ((W \ D).card) * (supersetsOfSize (W \ D) k).card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) exp_le)
      _ ≤ 2 ^ ((W \ D).card) * (n - (W \ D).card).choose (k - (W \ D).card) :=
        Nat.mul_le_mul_left _ (supersetsOfSize_card_le (W \ D) k)
      _ ≤ _ := half_subset_choose_bound n k (W \ D).card half feasible
  · have empty : supersetsOfSize (W \ D) k = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro J hj
      obtain ⟨sz, sub⟩ := (Finset.mem_filter.mp hj).2
      apply feasible
      simpa [sz] using Finset.card_le_card sub
    simp [empty]

private def nearlyContainingRows (W : Finset (Fin n)) (k t : ℕ) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun J => J.card = k ∧ (W \ J).card ≤ t

private theorem nearlyContainingRows_scaled_le (W : Finset (Fin n)) (k t : ℕ)
    (half : 2 * k ≤ n) :
    2 ^ (W.card - t) * (nearlyContainingRows W k t).card ≤
      (smallSets n t).card * n.choose k := by
  classical
  let contain (D : Finset (Fin n)) := supersetsOfSize (W \ D) k
  have sub : nearlyContainingRows W k t ⊆ (smallSets n t).biUnion contain := by
    intro J hj
    obtain ⟨size, small⟩ := (Finset.mem_filter.mp hj).2
    apply Finset.mem_biUnion.mpr
    refine ⟨W \ J, by simp [smallSets, small], Finset.mem_filter.mpr ⟨Finset.mem_univ _, size, ?_⟩⟩
    intro i hi
    obtain ⟨inW, notDiff⟩ := Finset.mem_sdiff.mp hi
    by_contra notJ
    exact notDiff (Finset.mem_sdiff.mpr ⟨inW, notJ⟩)
  calc
    _ ≤ 2 ^ (W.card - t) * ∑ D ∈ smallSets n t, (contain D).card :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ = ∑ D ∈ smallSets n t, 2 ^ (W.card - t) * (contain D).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ smallSets n t, n.choose k := by
      apply Finset.sum_le_sum
      intro D hD
      exact retained_rows_card_le W D k t half ((Finset.mem_filter.mp hD).2)
    _ = _ := by simp

/-- Count permutation families admitting a half-size row set that nearly
contains W and is nearly invariant under the relative permutation P⁻¹Q. -/
theorem near_invariant_permutation_count (P : Equiv.Perm (Fin n)) (W : Finset (Fin n))
    (t : ℕ) (S : Finset (Equiv.Perm (Fin n)))
    (witness : ∀ Q ∈ S, ∃ J : Finset (Fin n), 2 * J.card ≤ n ∧
      (W \ J).card ≤ t ∧ (swapBoundary P Q J).card ≤ t) :
    2 ^ (W.card - t) * S.card ≤ (n + 1) * (smallSets n t).card ^ 3 * n.factorial := by
  classical
  let permutations (J : Finset (Fin n)) :=
    Finset.univ.filter fun Q : Equiv.Perm (Fin n) => (swapBoundary P Q J).card ≤ t
  let cover (k : ℕ) := (nearlyContainingRows W k t).biUnion permutations
  let K := Finset.range (n / 2 + 1)
  have sub : S ⊆ K.biUnion cover := by
    intro Q hQ
    obtain ⟨J, half, miss, boundary⟩ := witness Q hQ
    refine Finset.mem_biUnion.mpr ⟨J.card, by
      apply Finset.mem_range.mpr
      omega, Finset.mem_biUnion.mpr ⟨J, ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, miss⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, boundary⟩
  have at_k (k : ℕ) (hk : k ∈ K) :
      2 ^ (W.card - t) * (cover k).card ≤ (smallSets n t).card ^ 3 * n.factorial := by
    have hk' := Finset.mem_range.mp hk
    change k < n / 2 + 1 at hk'
    have half : 2 * k ≤ n := by omega
    let cap := (smallSets n t).card ^ 2 * (k.factorial * (n-k).factorial)
    have perJ (J : Finset (Fin n)) (hJ : J ∈ nearlyContainingRows W k t) :
        (permutations J).card ≤ cap := by
      have size := (Finset.mem_filter.mp hJ).2.1
      simpa [cap, size] using relative_small_exit_permutation_count P J t
    calc
      _ ≤ 2 ^ (W.card - t) * ((nearlyContainingRows W k t).card * cap) :=
        Nat.mul_le_mul_left _ (Finset.card_biUnion_le_card_mul _ _ _ perJ)
      _ = (2 ^ (W.card - t) * (nearlyContainingRows W k t).card) * cap := by ring
      _ ≤ ((smallSets n t).card * n.choose k) * cap :=
        Nat.mul_le_mul_right _ (nearlyContainingRows_scaled_le W k t half)
      _ = (smallSets n t).card ^ 3 * n.factorial := by
        calc
          _ = (smallSets n t).card ^ 3 * (n.choose k * k.factorial * (n-k).factorial) := by
            dsimp [cap]
            ring
          _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
  calc
    _ ≤ 2 ^ (W.card - t) * ∑ k ∈ K, (cover k).card :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ = ∑ k ∈ K, 2 ^ (W.card - t) * (cover k).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ K, (smallSets n t).card ^ 3 * n.factorial := Finset.sum_le_sum at_k
    _ = K.card * ((smallSets n t).card ^ 3 * n.factorial) := by simp
    _ ≤ (n+1) * (smallSets n t).card ^ 3 * n.factorial := by
      rw [mul_assoc]
      apply Nat.mul_le_mul_right
      simp only [K, Finset.card_range]
      omega

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval)

variable {s : ℕ}

/-- A balanced cut for each permutation forces exponentially many possible
cut locations. The integer radius bounds the row discrepancies in an exchange. -/
theorem balanced_assignment_gate_bound (t r : ℕ) (sparse : r ≤ 4 * t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (error_nonneg : 0 ≤ ε) (radius : 4 * ε + (t : ℝ) / 4 < (r : ℝ) + 1)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε)
    (cuts : ∀ P : Equiv.Perm (Fin (512 * t)), ∃ (p : MaxPolicy C) (h : Fin s),
      policyEval C p (permutationMask (fun _ => P)) C.output =
        eval C (permutationMask (fun _ => P)) C.output ∧
      128 * t < ((rowsAbove (contextPiece C p h C.output) 1 (1/4096) P)ᶜ).card ∧
      (rowsAbove (policyPiece C p h) (contextScale C p h C.output) (1/4096) P).card ≤ 256 * t) :
    2 ^ (104 * t - 22 * r) ≤ (512 * t + 1) * s := by
  classical
  choose pick gate witness using cuts
  let S (h : Fin s) := Finset.univ.filter fun P => gate P = h
  let capacity := (512 * t + 1) * (2 ^ (24 * t + 21 * r) * (512 * t).factorial)
  have exchangeRadius : 4 * ε + 2 * (1/4096 : ℝ) * ((512 * t : ℕ) : ℝ) < (r : ℝ) + 1 := by
    push_cast
    linarith only [radius]
  have classBound (h : Fin s) : 2 ^ (128 * t - r) * (S h).card ≤ capacity := by
    by_cases nonempty : (S h).Nonempty
    · obtain ⟨P, inP, relatives⟩ := common_cut_boundary C maxOnly ε error_nonneg approx
        (S h) nonempty pick h (fun Q _ => (witness Q).1) (1/4096) (by positivity) r exchangeRadius
      let W := (rowsAbove (contextPiece C (pick P) h C.output) 1 (1/4096) P)ᶜ
      have atP : gate P = h := (Finset.mem_filter.mp inP).2
      have wide : 128 * t < W.card := by
        simpa only [W, atP] using (witness P).2.1
      have enough : 128 * t - r ≤ W.card - r := by omega
      have near : ∀ Q ∈ S h, ∃ J : Finset (Fin (512 * t)), 2 * J.card ≤ 512 * t ∧
          (W \ J).card ≤ r ∧ (swapBoundary P Q J).card ≤ r := by
        intro Q inQ
        obtain ⟨J, included, unionBound⟩ := relatives Q inQ
        have atQ : gate Q = h := (Finset.mem_filter.mp inQ).2
        have narrow := (witness Q).2.2
        rw [atQ] at narrow
        have subCard := Finset.card_le_card included
        exact ⟨J, by omega, (Finset.card_le_card Finset.subset_union_left).trans unionBound,
          (Finset.card_le_card Finset.subset_union_right).trans unionBound⟩
      have small : (smallSets (512 * t) r).card ^ 3 ≤ 2 ^ (24 * t + 21 * r) := by
        calc
          _ ≤ (2 ^ (8 * t + 7 * r)) ^ 3 := Nat.pow_le_pow_left (smallSets_card_512 t r (by omega)) _
          _ = _ := by rw [← pow_mul]; congr 1; omega
      calc
        _ ≤ 2 ^ (W.card - r) * (S h).card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) enough)
        _ ≤ (512 * t + 1) * (smallSets (512 * t) r).card ^ 3 * (512 * t).factorial :=
          near_invariant_permutation_count P W r (S h) near
        _ ≤ capacity := by
          unfold capacity
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
    · have empty : S h = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
      simp [empty]
  have cover : (Finset.univ : Finset (Fin s)).biUnion S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro P
    exact Finset.mem_biUnion.mpr ⟨gate P, Finset.mem_univ _, by simp [S]⟩
  have allCount : (512 * t).factorial ≤ ∑ h : Fin s, (S h).card := by
    have total := Finset.card_biUnion_le (s := Finset.univ) (t := S)
    simpa only [cover, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using total
  have total : 2 ^ (128 * t - r) * (512 * t).factorial ≤ s * capacity := by
    calc
      _ ≤ 2 ^ (128 * t - r) * ∑ h : Fin s, (S h).card := Nat.mul_le_mul_left _ allCount
      _ = ∑ h : Fin s, 2 ^ (128 * t - r) * (S h).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _ : Fin s, capacity := Finset.sum_le_sum fun h _ => classBound h
      _ = _ := by simp
  have pow_split : (2 : ℕ) ^ (128 * t - r) = 2 ^ (104 * t - 22 * r) * 2 ^ (24 * t + 21 * r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [pow_split] at total
  let common := 2 ^ (24 * t + 21 * r) * (512 * t).factorial
  have factored : 2 ^ (104 * t - 22 * r) * common ≤ ((512 * t + 1) * s) * common := by
    simpa only [capacity, common, mul_assoc, mul_comm, mul_left_comm] using total
  exact Nat.le_of_mul_le_mul_right factored
    (Nat.mul_pos (by positivity) (Nat.factorial_pos _))

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open AffineMonotone (Circuit MaxOnly eval)

variable {s : ℕ}

/-- A gate bound with explicit error tradeoff for disjoint binary affine
summands. The integer radius covers the exchange error at cutoff 1/4096. -/
theorem disjoint_binary_assignment_gate_bound (t r : ℕ) (positive : 0 < t)
    (sparse : r ≤ 4 * t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (error_nonneg : 0 ≤ ε) (radius : 4 * ε + (t : ℝ) / 4 < (r : ℝ) + 1)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε)
    (shape : ∀ p : MaxPolicy C, PolicyDisjointBinary C p) :
    2 ^ (104 * t - 22 * r) ≤ (512 * t + 1) * s := by
  apply balanced_assignment_gate_bound t r sparse C maxOnly ε error_nonneg radius approx
  intro P
  obtain ⟨p, attains⟩ := exists_exact_policy C maxOnly (permutationMask (fun _ => P))
  have hit := attains C.output
  let marked := rowsAbove (policyPiece C p C.output) 1 (1/4096) P
  have deficit := attaining_piece_row_deficit C maxOnly ε approx P p hit (1/4096)
  change (1 - (1/4096 : ℝ)) * ((markedᶜ).card : ℝ) ≤ 2 * ε at deficit
  have radius_cap : (r : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast sparse
  have size_pos : (1 : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (show 1 ≤ t by omega)
  have unmarked : (markedᶜ).card ≤ 4 * t := by
    exact_mod_cast (show ((markedᶜ).card : ℝ) ≤ 4 * (t : ℝ) by
      linarith only [deficit, radius, radius_cap, size_pos,
        Nat.cast_nonneg (α := ℝ) (markedᶜ).card])
  have card_compl : (markedᶜ).card = 512 * t - marked.card := by
    simp only [Finset.card_compl, Fintype.card_fin]
  have card_cap : marked.card ≤ 512 * t := by
    simpa only [Fintype.card_fin] using marked.card_le_univ
  have heavy : (512 * t) / 4 < marked.card := by omega
  obtain ⟨h, low, high, disjoint⟩ := balanced_policy_cut C p (shape p) (1/4096)
    (by norm_num) P (by omega) heavy
  have residual := Finset.card_le_card disjoint
  exact ⟨p, h, hit, by omega, by omega⟩

/-- At error at most n/4096 the exponential term is 2^(82t). -/
theorem disjoint_binary_assignment_small_error (t : ℕ) (positive : 0 < t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (error_nonneg : 0 ≤ ε) (error : ε ≤ (t : ℝ) / 8)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε)
    (shape : ∀ p : MaxPolicy C, PolicyDisjointBinary C p) :
    2 ^ (82 * t) ≤ (512 * t + 1) * s := by
  have bound := disjoint_binary_assignment_gate_bound t t positive (by omega) C maxOnly ε
    error_nonneg (by linarith only [error, Nat.cast_nonneg (α := ℝ) t]) approx shape
  rwa [show 104 * t - 22 * t = 82 * t by omega] at bound

/-- At error at most 15n/8192 the exponential term is 2^(16t). -/
theorem disjoint_binary_assignment_larger_error (t : ℕ) (positive : 0 < t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (error_nonneg : 0 ≤ ε) (error : ε ≤ 15 * (t : ℝ) / 16)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε)
    (shape : ∀ p : MaxPolicy C, PolicyDisjointBinary C p) :
    2 ^ (16 * t) ≤ (512 * t + 1) * s := by
  have radius : 4 * ε + (t : ℝ) / 4 < ((4 * t : ℕ) : ℝ) + 1 := by
    push_cast
    linarith only [error]
  have bound := disjoint_binary_assignment_gate_bound t (4 * t) positive le_rfl C maxOnly ε
    error_nonneg radius approx shape
  rwa [show 104 * t - 22 * (4 * t) = 16 * t by omega] at bound

end PEqualNP.ResolutionCover.Assignment
