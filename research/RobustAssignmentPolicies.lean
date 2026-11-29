import RelativeDeficitAssignment
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset

/-!
# Counting maxima in approximate binary assignment circuits

A fixed choice of branches at all maximum gates gives an affine function
below the circuit output. Every input has a choice attaining its output.
If two permutation masks attain the same choice, its modular identity at
their intersection and union bounds their row disagreement by four times
the approximation error.

Counting the Hamming neighborhoods covered by each choice yields a
factorial bound on the number of maxima. For order `4 * 2^k` and additive
error at most one eighth of the order, the lower bound is `(k - 10) * 2^k`.
-/

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly child child_lt eval eval_max_of_gate)

variable {V : Type} {s : ℕ}

/-- A choice of one parent at every counted maximum. -/
abbrev MaxPolicy (C : Circuit V s) := ↥C.nonlinearGates → Bool

private def policyBit (C : Circuit V s) (p : MaxPolicy C) (g : Fin s) : Bool :=
  if h : g ∈ C.nonlinearGates then p ⟨g, h⟩ else false

/-- Evaluate the affine computation obtained by fixing the maximum choices. -/
noncomputable def policyEval (C : Circuit V s) (p : MaxPolicy C) (w : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input i => w i
  | .affine bias weight _ => bias + ∑ j : Fin g.val, weight j * policyEval C p w (child g j)
  | .nonlinear _ _ l r => policyEval C p w (child g (if policyBit C p g then l else r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem policyEval_step (C : Circuit V s) (p : MaxPolicy C) (w : V → ℝ) (g : Fin s) :
    policyEval C p w g = match C.gates g with
      | .input i => w i
      | .affine bias weight _ => bias + ∑ j : Fin g.val, weight j * policyEval C p w (child g j)
      | .nonlinear _ _ l r => policyEval C p w (child g (if policyBit C p g then l else r)) := by
  rw [policyEval]

theorem policyEval_le (C : Circuit V s) (maxOnly : MaxOnly C) (p : MaxPolicy C)
    (w : V → ℝ) (g : Fin s) : policyEval C p w g ≤ eval C w g := by
  rw [policyEval]
  cases gate : C.gates g with
  | input i => rw [eval, gate]
  | affine bias weight nonneg =>
    rw [eval, gate]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (policyEval_le C maxOnly p w (child g j)) (nonneg j))
  | nonlinear f mono l r =>
    rw [eval_max_of_gate C maxOnly w g gate]
    cases choose : policyBit C p g with
    | false =>
      simpa [choose] using
        (policyEval_le C maxOnly p w (child g r)).trans (le_max_right (eval C w (child g l)) _)
    | true =>
      simpa [choose] using
        (policyEval_le C maxOnly p w (child g l)).trans (le_max_left _ (eval C w (child g r)))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private noncomputable def maximizingPolicy (C : Circuit V s) (w : V → ℝ) : MaxPolicy C :=
  fun g => match C.gates g.val with
    | .input _ | .affine _ _ _ => false
    | .nonlinear _ _ l r => decide (eval C w (child g.val r) ≤ eval C w (child g.val l))

private theorem policyEval_maximizing (C : Circuit V s) (maxOnly : MaxOnly C)
    (w : V → ℝ) (g : Fin s) : policyEval C (maximizingPolicy C w) w g = eval C w g := by
  rw [policyEval]
  cases gate : C.gates g with
  | input i => rw [eval, gate]
  | affine bias weight nonneg =>
    rw [eval, gate]
    apply congrArg (fun z : ℝ => bias + z)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [policyEval_maximizing C maxOnly w (child g j)]
  | nonlinear f mono l r =>
    have counted : g ∈ C.nonlinearGates := (C.mem_nonlinearGates g).mpr
      (by simp [Circuit.isNonlinear, gate])
    have choice : policyBit C (maximizingPolicy C w) g =
        decide (eval C w (child g r) ≤ eval C w (child g l)) := by
      simp [policyBit, counted, maximizingPolicy, gate]
    rw [choice, eval_max_of_gate C maxOnly w g gate]
    by_cases left : eval C w (child g r) ≤ eval C w (child g l)
    · simpa [left, max_eq_left left] using policyEval_maximizing C maxOnly w (child g l)
    · have right : eval C w (child g l) ≤ eval C w (child g r) := le_of_not_ge left
      simpa [left, max_eq_right right] using policyEval_maximizing C maxOnly w (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem exists_exact_policy (C : Circuit V s) (maxOnly : MaxOnly C) (w : V → ℝ) :
    ∃ p : MaxPolicy C, ∀ g, policyEval C p w g = eval C w g :=
  ⟨maximizingPolicy C w, policyEval_maximizing C maxOnly w⟩

/-- Fixing all choices leaves an affine function, which preserves pairwise sums
of inputs in this four-evaluation identity. -/
theorem policyEval_modular (C : Circuit V s) (p : MaxPolicy C) (g : Fin s)
    {x y i u : V → ℝ} (same : ∀ v, x v + y v = i v + u v) :
    policyEval C p x g + policyEval C p y g = policyEval C p i g + policyEval C p u g := by
  rw [policyEval_step C p x g, policyEval_step C p y g,
    policyEval_step C p i g, policyEval_step C p u g]
  cases C.gates g with
  | input v => exact same v
  | affine bias weight nonneg =>
    have sums :
        (∑ j : Fin g.val, weight j * (policyEval C p x (child g j) + policyEval C p y (child g j))) =
        (∑ j : Fin g.val, weight j * (policyEval C p i (child g j) + policyEval C p u (child g j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [policyEval_modular C p (child g j) same]
    simp only [mul_add, Finset.sum_add_distrib] at sums
    linarith only [sums]
  | nonlinear f mono l r =>
    exact policyEval_modular C p (child g (if policyBit C p g then l else r)) same
termination_by g.val
decreasing_by all_goals exact child_lt _ _

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval)

variable {n r s : ℕ}

abbrev BlockPermutation (n r : ℕ) := Fin r → Equiv.Perm (Fin n)

def permutationMask (P : BlockPermutation n r) (v : Input n r) : ℝ :=
  if P v.1 v.2.1 = v.2.2 then 1 else 0

private def intersectionMask (P Q : BlockPermutation n r) (v : Input n r) : ℝ :=
  if P v.1 v.2.1 = v.2.2 ∧ Q v.1 v.2.1 = v.2.2 then 1 else 0

private def unionMask (P Q : BlockPermutation n r) (v : Input n r) : ℝ :=
  if P v.1 v.2.1 = v.2.2 ∨ Q v.1 v.2.1 = v.2.2 then 1 else 0

/-- Count the rows, across all blocks, where two assignments choose different columns. -/
def disagreementCount (P Q : BlockPermutation n r) : ℕ :=
  ∑ b : Fin r, (Finset.univ.filter fun i => P b i ≠ Q b i).card

private theorem masks_add (P Q : BlockPermutation n r) (v : Input n r) :
    permutationMask P v + permutationMask Q v =
      intersectionMask P Q v + unionMask P Q v := by
  by_cases hP : P v.1 v.2.1 = v.2.2 <;> by_cases hQ : Q v.1 v.2.1 = v.2.2 <;>
    simp [permutationMask, intersectionMask, unionMask, hP, hQ]

private theorem real_bit (p : Prop) [Decidable p] :
    (if p then (1 : ℝ) else 0) = 0 ∨ (if p then (1 : ℝ) else 0) = 1 := by
  split <;> simp

private theorem own_score (P : BlockPermutation n r) :
    score (permutationMask P) P = (r : ℝ) * n := by
  simp [score, permutationMask, nsmul_eq_mul]

private theorem union_score_le (P Q R : BlockPermutation n r) :
    score (unionMask P Q) R ≤ (r : ℝ) * n := by
  calc
    _ ≤ ∑ _ : Fin r, ∑ _ : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => ?_
      exact (real_bit (_ ∨ _)).elim (fun h => h.trans_le zero_le_one) (fun h => h.le)
    _ = _ := by simp [nsmul_eq_mul]

private theorem intersection_score_le (P Q R : BlockPermutation n r) :
    score (intersectionMask P Q) R + (disagreementCount P Q : ℝ) ≤ (r : ℝ) * n := by
  have block (b : Fin r) :
      (∑ i : Fin n, intersectionMask P Q (b, (i, R b i))) +
        ((Finset.univ.filter fun i => P b i ≠ Q b i).card : ℝ) ≤ n := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases eq : P b i = Q b i
        · simp only [eq, ne_eq, not_true_eq_false, ite_false, add_zero]
          exact (real_bit (_ ∧ _)).elim (fun h => h.trans_le zero_le_one) (fun h => h.le)
        · have absent : ¬ (P b i = R b i ∧ Q b i = R b i) :=
            fun same => eq (same.1.trans same.2.symm)
          simp [intersectionMask, eq, absent]
      _ = _ := by simp
  calc
    _ = ∑ b : Fin r, ((∑ i : Fin n, intersectionMask P Q (b, (i, R b i))) +
        ((Finset.univ.filter fun i => P b i ≠ Q b i).card : ℝ)) := by
      simp only [score, disagreementCount, Nat.cast_sum, Finset.sum_add_distrib]
    _ ≤ ∑ _ : Fin r, (n : ℝ) := Finset.sum_le_sum fun b _ => block b
    _ = _ := by simp [nsmul_eq_mul]

/-- A single maximizing choice of maximum branches can only serve permutations
that differ in at most four times the additive approximation error. -/
theorem shared_policy_disagreement (C : Circuit (Input n r) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (approx : Approximates n r (fun w => eval C w C.output) ε)
    (P Q : BlockPermutation n r) (p : MaxPolicy C)
    (hitP : policyEval C p (permutationMask P) C.output = eval C (permutationMask P) C.output)
    (hitQ : policyEval C p (permutationMask Q) C.output = eval C (permutationMask Q) C.output) :
    (disagreementCount P Q : ℝ) ≤ 4 * ε := by
  have lowP := (approx (permutationMask P) (fun _ => real_bit _)).1 P
  have lowQ := (approx (permutationMask Q) (fun _ => real_bit _)).1 Q
  rw [own_score] at lowP lowQ
  obtain ⟨RI, highI⟩ := (approx (intersectionMask P Q) (fun _ => real_bit _)).2
  obtain ⟨RU, highU⟩ := (approx (unionMask P Q) (fun _ => real_bit _)).2
  have intersection := intersection_score_le P Q RI
  have union := union_score_le P Q RU
  have belowI := policyEval_le C maxOnly p (intersectionMask P Q) C.output
  have belowU := policyEval_le C maxOnly p (unionMask P Q) C.output
  have modular := policyEval_modular C p C.output (masks_add P Q)
  rw [hitP, hitQ] at modular
  linarith only [lowP, lowQ, highI, highU, intersection, union, belowI, belowU, modular]

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval)

variable {I V : Type} {s : ℕ}

theorem policy_count (C : Circuit V s) : Fintype.card (MaxPolicy C) = 2 ^ C.nonlinearGates.card := by
  simp only [MaxPolicy, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Choose a policy attaining the output for each input. The choices are
injective if distinct inputs in the family cannot share an attaining policy. -/
theorem exists_policy_injection (C : Circuit V s) (maxOnly : MaxOnly C)
    (S : Finset I) (weights : I → V → ℝ)
    (separated : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ p : MaxPolicy C,
      policyEval C p (weights i) C.output = eval C (weights i) C.output →
      policyEval C p (weights j) C.output = eval C (weights j) C.output → False) :
    ∃ pick : ↥S → MaxPolicy C, Function.Injective pick ∧ ∀ i : ↥S,
      policyEval C (pick i) (weights i.val) C.output = eval C (weights i.val) C.output := by
  have available (i : ↥S) : ∃ p : MaxPolicy C,
      policyEval C p (weights i.val) C.output = eval C (weights i.val) C.output := by
    obtain ⟨p, exactPolicy⟩ := exists_exact_policy C maxOnly (weights i.val)
    exact ⟨p, exactPolicy C.output⟩
  choose pick fits using available
  refine ⟨pick, ?_, fits⟩
  intro i j same
  apply Subtype.ext
  by_contra different
  have fitJ := fits j
  rw [← same] at fitJ
  exact separated i.val i.property j.val j.property different (pick i) (fits i) fitJ

theorem policy_packing (C : Circuit V s) (maxOnly : MaxOnly C)
    (S : Finset I) (weights : I → V → ℝ)
    (separated : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ p : MaxPolicy C,
      policyEval C p (weights i) C.output = eval C (weights i) C.output →
      policyEval C p (weights j) C.output = eval C (weights j) C.output → False) :
    S.card ≤ 2 ^ C.nonlinearGates.card := by
  obtain ⟨pick, injective, _⟩ := exists_policy_injection C maxOnly S weights separated
  simpa only [Fintype.card_coe, policy_count] using Fintype.card_le_of_injective pick injective

/-- Each policy's attaining inputs fit in a neighborhood about any one of
them. The neighborhoods bound the size of an arbitrary finite input family. -/
theorem policy_cover_count (C : Circuit V s) (maxOnly : MaxOnly C)
    (S : Finset I) (weights : I → V → ℝ) (near : I → I → Prop) [DecidableRel near] (B : ℕ)
    (cap : ∀ i ∈ S, (S.filter (near i)).card ≤ B)
    (samePolicy : ∀ i ∈ S, ∀ j ∈ S, ∀ p : MaxPolicy C,
      policyEval C p (weights i) C.output = eval C (weights i) C.output →
      policyEval C p (weights j) C.output = eval C (weights j) C.output → near i j) :
    S.card ≤ 2 ^ C.nonlinearGates.card * B := by
  classical
  let covered (p : MaxPolicy C) := S.filter (fun i =>
    policyEval C p (weights i) C.output = eval C (weights i) C.output)
  have mem_covered {p : MaxPolicy C} {i : I} : i ∈ covered p ↔ i ∈ S ∧
      policyEval C p (weights i) C.output = eval C (weights i) C.output := Finset.mem_filter
  have cover : Finset.univ.biUnion covered = S := by
    ext i
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, _, hi⟩
      exact (mem_covered.mp hi).1
    · intro hi
      obtain ⟨p, exactPolicy⟩ := exists_exact_policy C maxOnly (weights i)
      exact ⟨p, Finset.mem_univ p, mem_covered.mpr ⟨hi, exactPolicy C.output⟩⟩
  have covered_bound (p : MaxPolicy C) : (covered p).card ≤ B := by
    by_cases present : (covered p).Nonempty
    · obtain ⟨i, hi⟩ := present
      obtain ⟨inS, fitI⟩ := mem_covered.mp hi
      have included : covered p ⊆ S.filter (near i) := by
        intro j hj
        obtain ⟨inS', fitJ⟩ := mem_covered.mp hj
        exact Finset.mem_filter.mpr ⟨inS', samePolicy i inS j inS' p fitI fitJ⟩
      exact (Finset.card_le_card included).trans (cap i inS)
    · have empty := Finset.not_nonempty_iff_eq_empty.mp present
      simp [empty]
  calc
    S.card = (Finset.univ.biUnion covered).card := congrArg Finset.card cover.symm
    _ ≤ ∑ p : MaxPolicy C, (covered p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : MaxPolicy C, B := Finset.sum_le_sum fun p _ => covered_bound p
    _ = 2 ^ C.nonlinearGates.card * B := by
      simp only [Finset.sum_const, Finset.card_univ, policy_count, nsmul_eq_mul, Nat.cast_id]

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

def permutationDistance {n : ℕ} (P Q : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => P i ≠ Q i)).card

/-- A permutation in a Hamming ball is determined by its disagreement set
and its values on that set. -/
theorem permutation_ball_card_le {n : ℕ} (P : Equiv.Perm (Fin n)) (d : ℕ) :
    (Finset.univ.filter fun Q => permutationDistance P Q ≤ d).card ≤ 2 ^ n * (n + 1) ^ d := by
  classical
  let diff (Q : Equiv.Perm (Fin n)) := Finset.univ.filter (fun i => P i ≠ Q i)
  let ball : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun Q => (diff Q).card ≤ d)
  let Supports := {T : Finset (Fin n) // T.card ≤ d}
  let Code := Σ T : Supports, ↥T.val → Fin n
  let encode (Q : ↥ball) : Code :=
    ⟨⟨diff Q.val, (Finset.mem_filter.mp Q.property).2⟩, fun i => Q.val i.val⟩
  let decode (a : Code) (i : Fin n) : Fin n :=
    if hi : i ∈ a.1.val then a.2 ⟨i, hi⟩ else P i
  have decoded (Q : ↥ball) : decode (encode Q) = (Q.val : Fin n → Fin n) := by
    funext i
    by_cases eq : P i = Q.val i <;> simp [decode, encode, diff, eq]
  have injective : Function.Injective encode := by
    intro Q R same
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact congrFun ((decoded Q).symm.trans ((congrArg decode same).trans (decoded R))) i
  have supports_bound : Fintype.card Supports ≤ 2 ^ n := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using
      Fintype.card_le_of_injective (fun t : Supports => t.val) Subtype.val_injective
  have values_bound (T : Supports) : Fintype.card (↥T.val → Fin n) ≤ (n + 1) ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.pow_le_pow_left (Nat.le_succ n) T.val.card).trans
      (Nat.pow_le_pow_right (Nat.zero_lt_succ n) T.property)
  change ball.card ≤ _
  calc
    ball.card ≤ Fintype.card Code := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode injective
    _ = ∑ T : Supports, Fintype.card (↥T.val → Fin n) := Fintype.card_sigma
    _ ≤ ∑ _ : Supports, (n + 1) ^ d := Finset.sum_le_sum fun T _ => values_bound T
    _ = Fintype.card Supports * (n + 1) ^ d := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    _ ≤ 2 ^ n * (n + 1) ^ d := Nat.mul_le_mul_right _ supports_bound

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

/-- At dimension `4 * 2 ^ k`, the permutation count forces the explicit budget below. -/
theorem power_assignment_budget (k a : ℕ)
    (count : (4 * 2 ^ k).factorial ≤
      2 ^ a * (2 ^ (4 * 2 ^ k) * ((4 * 2 ^ k) + 1) ^ (2 * 2 ^ k))) :
    (k - 10) * 2 ^ k ≤ a := by
  let m : ℕ := 2 ^ k
  have mPos : 0 < m := Nat.pow_pos (by decide)
  change (4 * m).factorial ≤ 2 ^ a * (2 ^ (4 * m) * (4 * m + 1) ^ (2 * m)) at count
  change (k - 10) * m ≤ a
  have factorialLower : m ^ (3 * m) ≤ (4 * m).factorial := by
    calc
      _ ≤ m.factorial * (m + 1) ^ (3 * m) := by
        have positive : 1 ≤ m.factorial := Nat.factorial_pos m
        simpa only [one_mul] using Nat.mul_le_mul positive
          (Nat.pow_le_pow_left (Nat.le_succ m) (3 * m))
      _ ≤ (m + 3 * m).factorial := Nat.factorial_mul_pow_le_factorial
      _ = _ := by
        congr 1
        omega
  have base : 4 * m + 1 ≤ (2 : ℕ) ^ (k + 3) := by
    calc
      _ ≤ 8 * m := by omega
      _ = _ := by simp [m, pow_add, Nat.mul_comm]
  have powers : (2 : ℕ) ^ (k * (3 * m)) ≤ 2 ^ (a + (2 * k + 10) * m) := by
    calc
      _ = m ^ (3 * m) := by rw [pow_mul]
      _ ≤ (4 * m).factorial := factorialLower
      _ ≤ 2 ^ a * (2 ^ (4 * m) * (4 * m + 1) ^ (2 * m)) := count
      _ ≤ 2 ^ a * (2 ^ (4 * m) * (2 ^ (k + 3)) ^ (2 * m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _))
      _ = _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
  have exponents := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp powers
  have leftExponent : k * (3 * m) = 3 * (k * m) := by ring
  have rightExponent : (2 * k + 10) * m = 2 * (k * m) + 10 * m := by ring
  rw [leftExponent, rightExponent] at exponents
  rw [Nat.sub_mul]
  omega

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open AffineMonotone (Circuit MaxOnly eval)

variable {n r s : ℕ}

theorem binary_assignment_packing (C : Circuit (Input n r) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (approx : Approximates n r (fun w => eval C w C.output) ε)
    (S : Finset (BlockPermutation n r))
    (separated : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → 4 * ε < (disagreementCount P Q : ℝ)) :
    S.card ≤ 2 ^ C.nonlinearGates.card := by
  apply policy_packing C maxOnly S permutationMask
  intro P memP Q memQ ne p hitP hitQ
  exact (not_lt_of_ge (shared_policy_disagreement C maxOnly ε approx P Q p hitP hitQ))
    (separated P memP Q memQ ne)

private abbrev oneBlock (P : Equiv.Perm (Fin n)) : BlockPermutation n 1 := fun _ => P

private theorem disagreement_one (P Q : Equiv.Perm (Fin n)) :
    disagreementCount (oneBlock P) (oneBlock Q) = permutationDistance P Q := by
  simp [disagreementCount, permutationDistance]

/-- An unconditional counting bound on the maxima of any circuit uniformly
approximating the binary assignment optimum. -/
theorem binary_assignment_factorial_bound (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (d : ℕ) (error : 4 * ε ≤ (d : ℝ)) :
    n.factorial ≤ 2 ^ C.nonlinearGates.card * (2 ^ n * (n + 1) ^ d) := by
  classical
  have cover := policy_cover_count C maxOnly (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun P => permutationMask (oneBlock P)) (fun P Q => permutationDistance P Q ≤ d)
    (2 ^ n * (n + 1) ^ d) (fun P _ => permutation_ball_card_le P d) (by
      intro P _ Q _ p hitP hitQ
      have close := shared_policy_disagreement C maxOnly ε approx (oneBlock P) (oneBlock Q) p hitP hitQ
      rw [disagreement_one] at close
      exact Nat.cast_le.mp (close.trans error))
  simpa only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using cover

/-- At side length `4 * 2^k`, additive error at most one eighth of the side
length requires at least `(k - 10) * 2^k` maximum gates. -/
theorem binary_assignment_power_max_lower (k : ℕ) (C : Circuit (Input (4 * 2 ^ k) 1) s)
    (maxOnly : MaxOnly C) (ε : ℝ) (error : ε ≤ ((4 * 2 ^ k : ℕ) : ℝ) / 8)
    (approx : Approximates (4 * 2 ^ k) 1 (fun w => eval C w C.output) ε) :
    (k - 10) * 2 ^ k ≤ C.nonlinearGates.card := by
  apply power_assignment_budget k C.nonlinearGates.card
  refine binary_assignment_factorial_bound C maxOnly ε approx (2 * 2 ^ k) ?_
  push_cast at error ⊢
  linarith

end PEqualNP.ResolutionCover.Assignment
