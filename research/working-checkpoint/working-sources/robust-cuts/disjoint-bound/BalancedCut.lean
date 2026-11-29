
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
