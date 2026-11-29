import InternalNotMatchingLowerBound

/-!
# Lower bounds for relative 3DM approximation at bounded NOT depth

The NOT depth of a wire is the maximum number of NOT gates on a path
to that wire. Affine edges with zero coefficient are omitted. Fixing
the NOT outputs of smaller depth makes each NOT at the next depth
antitone on comparable inputs. Boolean values at the endpoints give
a downward inclusion of the sets of true NOT outputs in that layer.

For a layer of capacity p_i, the number of true values has p_i+1
possibilities. Equal tuples of these counts on comparable endpoints
force all NOT outputs to agree by induction on depth. The adjacent
interval argument therefore needs N = product_i (p_i+1) intervals.
This is the layer count used in the extension of Markov's theorem
by Sung and Tanaka (https://doi.org/10.1016/j.ipl.2004.01.003).
Here it applies to the NOT outputs of circuits with ordinary real
monotone gates and gives an interval where pinning preserves the
gate count.

The preceding marked-copy construction gives a relative error of
1/(100*N) on N equally sized single-copy intervals. Grouping copies
in sizes 1,2,4,... gives relative error 1/200 on 2^N-1 copies.
Every board is balanced, has incidence degree at most three, and
retains the base incidence girth. The separator lower bound L and
the counted binary nondecreasing gates g satisfy
L ≤ 2*(g+1)*(u+g+1)+1, where u is the compact number of test bits.

## Application

Use the four-palette expanding lists already described in
BudgetedComplementMatchingLowerBound. For c colors take
m = Θ(c log c) and h = floor(log₂(c)/2). The base board has
O(c^(7/2)*(log c)^2) triples. De Rezende and Vinyals give
L = 2^Ω(c) via Theorems 11 and 28 and Lemma 20
(https://doi.org/10.4230/LIPIcs.CCC.2025.36).

For fixed NOT depth d ≥ 1, allow b = floor((log₂ c)^(1/d))-1
NOT gates per layer. Then N = (b+1)^d ≤ log₂ c and the geometric
construction uses at most c copies. At error 1/200 this yields
2^Ω(T^(2/9)/(log T)^(4/9)) counted gates on T triples,
with b = Θ((log T)^(1/d)) and logarithmic incidence girth.
At depth one, b = floor(sqrt(c)) in the geometric construction
instead gives b = log₂ T-O(log log T), error 1/200, and
2^Ω((log T)^2) counted gates with doubly logarithmic incidence
girth. The finite transfer is verified below. Source list existence
and the numerical lower bound enter externally.
-/

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

variable {V : Type} {s : ℕ}

/-- The largest number of NOT gates on a dependency path ending at a wire.
An affine gate depends only on predecessors with positive coefficients. -/
noncomputable def wireNotDepth (C : Circuit V s) (g : Fin s) : ℕ :=
  match C.gates g with
  | .mono (.input _) => 0
  | .mono (.affine _ weight _) =>
    (Finset.univ.filter (fun a : Fin g.val => 0 < weight a)).sup (fun a => wireNotDepth C (child g a))
  | .mono (.nonlinear _ _ l r) => max (wireNotDepth C (child g l)) (wireNotDepth C (child g r))
  | .neg a => wireNotDepth C (child g a) + 1
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

theorem wireNotDepth_neg (C : Circuit V s) (g : Fin s) (a : Fin g.val) (gate : C.gates g = .neg a) :
    wireNotDepth C g = wireNotDepth C (child g a) + 1 := by
  conv_lhs => rw [wireNotDepth, gate]

theorem wireNotDepth_pos_of_not (C : Circuit V s) (g : Fin s) (hg : g ∈ C.notGates) :
    0 < wireNotDepth C g := by
  obtain ⟨a, gate⟩ := (C.mem_notGates_iff g).mp hg
  rw [wireNotDepth_neg C g a gate]
  exact Nat.zero_lt_succ _

private theorem wireNotDepth_affine_child_le (C : Circuit V s) (g : Fin s) (bias : ℝ)
    (weight : Fin g.val → ℝ) (nonneg : ∀ a, 0 ≤ weight a)
    (gate : C.gates g = .mono (.affine bias weight nonneg))
    (a : Fin g.val) (positive : 0 < weight a) : wireNotDepth C (child g a) ≤ wireNotDepth C g := by
  conv_rhs => rw [wireNotDepth, gate]
  exact Finset.le_sup (f := fun p : Fin g.val => wireNotDepth C (child g p))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a, positive⟩)

/-- Once all relevant NOT values agree, the remaining gates compare monotonically. -/
theorem eval_le_of_notDepth_eq (C : Circuit V s) (w z : V → ℝ) (ordered : w ≤ z) (g : Fin s)
    (agree : ∀ j ∈ C.notGates, wireNotDepth C j ≤ wireNotDepth C g → eval C w j = eval C z j) :
    eval C w g ≤ eval C z g := by
  cases gate : C.gates g with
  | neg a => exact (agree g ((C.mem_notGates_iff g).mpr ⟨a,gate⟩) le_rfl).le
  | mono op =>
    have agreesAt (a : Fin g.val) (depth_le : wireNotDepth C (child g a) ≤ wireNotDepth C g)
        (j : Fin s) (member : j ∈ C.notGates) (depth_j : wireNotDepth C j ≤ wireNotDepth C (child g a)) :
        eval C w j = eval C z j := agree j member (depth_j.trans depth_le)
    conv_lhs => rw [eval, gate]
    conv_rhs => rw [eval, gate]
    cases op with
    | input i => exact ordered i
    | affine bias weight nonneg =>
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro a _
      by_cases positive : 0 < weight a
      · have shallow := wireNotDepth_affine_child_le C g bias weight nonneg gate a positive
        exact mul_le_mul_of_nonneg_left
          (eval_le_of_notDepth_eq C w z ordered (child g a) (agreesAt a shallow)) (nonneg a)
      · have zero : weight a = 0 := le_antisymm (le_of_not_gt positive) (nonneg a)
        simp [zero]
    | nonlinear f mono l r =>
      have depth : wireNotDepth C g = max (wireNotDepth C (child g l)) (wireNotDepth C (child g r)) := by
        conv_lhs => rw [wireNotDepth, gate]
      have shallowL : wireNotDepth C (child g l) ≤ wireNotDepth C g := by rw [depth]; exact le_max_left _ _
      have shallowR : wireNotDepth C (child g r) ≤ wireNotDepth C g := by rw [depth]; exact le_max_right _ _
      exact mono ⟨eval_le_of_notDepth_eq C w z ordered (child g l) (agreesAt l shallowL),
        eval_le_of_notDepth_eq C w z ordered (child g r) (agreesAt r shallowR)⟩
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

theorem eval_not_antitone_of_depth_eq (C : Circuit V s) (w z : V → ℝ) (ordered : w ≤ z)
    (g : Fin s) (hg : g ∈ C.notGates)
    (earlier : ∀ j ∈ C.notGates, wireNotDepth C j < wireNotDepth C g → eval C w j = eval C z j) :
    eval C z g ≤ eval C w g := by
  obtain ⟨a, gate⟩ := (C.mem_notGates_iff g).mp hg
  have shallow : wireNotDepth C (child g a) < wireNotDepth C g := by
    rw [wireNotDepth_neg C g a gate]
    exact Nat.lt_succ_self _
  have operand := eval_le_of_notDepth_eq C w z ordered (child g a)
    (fun j member hj => earlier j member (lt_of_le_of_lt hj shallow))
  conv_lhs => rw [eval, gate]
  conv_rhs => rw [eval, gate]
  exact sub_le_sub_left operand 1

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

private theorem induction_on_layer {I : Type} {d : ℕ} (layer : I → Fin d) (P : I → Prop)
    (step : ∀ g, (∀ u, layer u < layer g → P u) → P g) : ∀ g, P g := by
  intro g
  refine (measure (fun u : I => (layer u).val)).wf.induction (C := P) g ?_
  exact fun u ih => step u (fun v lower => ih v lower)

/-- Record the sum of the ranks in each layer. Equal sums determine every
rank along the chain, since ranks decrease while earlier layers agree. -/
theorem exists_equal_adjacent_layer_ranks {I : Type} [Fintype I] {d r : ℕ}
    (layer : I → Fin d) (states : Fin (r+1) → I → ℕ) (width : I → ℕ) (cap : Fin d → ℕ)
    (valid : ∀ a g, states a g ≤ width g)
    (bounded : ∀ i, (∑ g ∈ Finset.univ.filter (fun g => layer g = i), width g) ≤ cap i)
    (descending : ∀ a b, a ≤ b → ∀ i, (∀ g, layer g < i → states a g = states b g) →
      ∀ g, layer g = i → states b g ≤ states a g)
    (enough : (∏ i, (cap i+1)) ≤ r) :
    ∃ j : Fin r, states j.castSucc = states j.succ := by
  classical
  let members (i : Fin d) := (Finset.univ : Finset I).filter (fun g => layer g = i)
  have limited (a : Fin (r+1)) (i : Fin d) : (∑ g ∈ members i, states a g) ≤ cap i :=
    (Finset.sum_le_sum (fun g _ => valid a g)).trans (bounded i)
  let code (a : Fin (r+1)) (i : Fin d) : Fin (cap i+1) :=
    ⟨∑ g ∈ members i, states a g, Nat.lt_succ_of_le (limited a i)⟩
  have equalOfCode (a b : Fin (r+1)) (order : a ≤ b) (same : code a = code b) :
      states a = states b := by
    apply funext
    refine induction_on_layer layer (fun g => states a g = states b g) ?_
    intro g earlier
    let i := layer g
    have termwise (u : I) (member : u ∈ members i) : states b u ≤ states a u :=
      descending a b order i earlier u (Finset.mem_filter.mp member).2
    have count : (∑ u ∈ members i, states b u) = (∑ u ∈ members i, states a u) :=
      congrArg (fun z : Fin (cap i+1) => z.val) (congrFun same.symm i)
    have member : g ∈ members i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact ((Finset.sum_eq_sum_iff_of_le termwise).mp count g member).symm
  have convex (a b c : Fin (r+1)) (ab : a ≤ b) (bc : b ≤ c) (same : states a = states c) :
      states a = states b := by
    apply funext
    refine induction_on_layer layer (fun g => states a g = states b g) ?_
    intro g earlier
    have decreasesAB := descending a b ab (layer g) earlier g rfl
    have earlierBC (u : I) (before : layer u < layer g) : states b u = states c u :=
      (earlier u before).symm.trans (congrFun same u)
    have decreasesBC := descending b c bc (layer g) earlierBC g rfl
    refine le_antisymm ?_ decreasesAB
    rw [congrFun same g]
    exact decreasesBC
  by_contra noAdjacent
  have equalIndex (a b : Fin (r+1)) (order : a ≤ b) (same : code a = code b) : a = b := by
    by_contra different
    have earlierFin : a < b := lt_of_le_of_ne order different
    have earlier : a.val < b.val := earlierFin
    have bFits := b.isLt
    let j : Fin r := ⟨a.val, by omega⟩
    have first : j.castSucc = a := Fin.ext rfl
    have after : a ≤ j.succ := by
      change a.val ≤ a.val+1
      exact Nat.le_succ _
    have before : j.succ ≤ b := by
      change a.val+1 ≤ b.val
      omega
    have sameNext := convex a j.succ b after before (equalOfCode a b order same)
    exact noAdjacent ⟨j, by simpa only [first] using sameNext⟩
  have injective : Function.Injective code := by
    intro a b same
    rcases le_total a b with ordered | ordered
    · exact equalIndex a b ordered same
    · exact (equalIndex b a ordered same.symm).symm
  have count := Fintype.card_le_of_injective code injective
  simp only [Fintype.card_pi, Fintype.card_fin] at count
  omega

/-- Boolean states are ranks of width one. -/
theorem exists_equal_adjacent_layer_states {I : Type} [Fintype I] {d r : ℕ}
    (layer : I → Fin d) (states : Fin (r+1) → I → Bool) (cap : Fin d → ℕ)
    (bounded : ∀ i, (Finset.univ.filter (fun g => layer g = i)).card ≤ cap i)
    (descending : ∀ a b, a ≤ b → ∀ i, (∀ g, layer g < i → states a g = states b g) →
      ∀ g, layer g = i → states b g ≤ states a g)
    (enough : (∏ i, (cap i+1)) ≤ r) :
    ∃ j : Fin r, states j.castSucc = states j.succ := by
  let toRank (x : Bool) : ℕ := if x then 1 else 0
  have rankBound (x : Bool) : toRank x ≤ 1 := by cases x <;> simp [toRank]
  have rankMono : Monotone toRank := by
    intro x y ordered
    cases x <;> cases y <;> simp_all [toRank, Bool.le_iff_imp]
  have rankInj : Function.Injective toRank := by
    intro x y equal
    cases x <;> cases y <;> simp_all [toRank]
  let ranks (a : Fin (r+1)) (g : I) := toRank (states a g)
  obtain ⟨j, same⟩ := exists_equal_adjacent_layer_ranks layer ranks (fun _ => 1) cap
    (fun a g => rankBound (states a g)) (fun i => by simpa using bounded i)
    (fun a b ordered i earlier g member => rankMono
      (descending a b ordered i (fun u before => rankInj (earlier u before)) g member))
    enough
  exact ⟨j, funext fun g => rankInj (congrFun same g)⟩

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.ResolutionCover.InternalNot

variable {V : Type} {s d r : ℕ}

/-- Maximum wire depth and a separate bound on each layer of NOT gates. -/
noncomputable def Circuit.respectsNotDepthBudget (C : Circuit V s)
    (cap : Fin d → ℕ) : Prop := by
  classical
  exact (∀ g ∈ C.notGates, wireNotDepth C g ≤ d) ∧
    ∀ i : Fin d, (C.notGates.filter (fun g => wireNotDepth C g = i.val+1)).card ≤ cap i

theorem notDepthBudget_of_total (C : Circuit V s) (b : ℕ)
    (depth : ∀ g ∈ C.notGates, wireNotDepth C g ≤ d) (count : C.notGates.card ≤ b) :
    C.respectsNotDepthBudget (fun _ : Fin d => b) := by
  classical
  exact ⟨depth, fun i => (Finset.card_filter_le _ _).trans count⟩

theorem notDepthBudget_one_iff (C : Circuit V s) (b : ℕ) :
    C.respectsNotDepthBudget (fun _ : Fin 1 => b) ↔
      (∀ g ∈ C.notGates, wireNotDepth C g ≤ 1) ∧ C.notGates.card ≤ b := by
  classical
  constructor
  · rintro ⟨depth, cap⟩
    have whole : (C.notGates.filter (fun g => wireNotDepth C g = (0 : Fin 1).val+1)) = C.notGates :=
      Finset.filter_eq_self.mpr (fun g gNot => by
        have positive := wireNotDepth_pos_of_not C g gNot
        have upper := depth g gNot
        change wireNotDepth C g = 1
        omega)
    exact ⟨depth, by simpa only [whole] using cap 0⟩
  · rintro ⟨depth,count⟩
    exact notDepthBudget_of_total C b depth count

noncomputable def notLayer (C : Circuit V s)
    (depth : ∀ g ∈ C.notGates, wireNotDepth C g ≤ d) (g : ↥C.notGates) : Fin d :=
  ⟨wireNotDepth C g.val-1, by
    have positive := wireNotDepth_pos_of_not C g.val g.property
    have upper := depth g.val g.property
    omega⟩

theorem notLayer_depth (C : Circuit V s)
    (depth : ∀ g ∈ C.notGates, wireNotDepth C g ≤ d) (g : ↥C.notGates) :
    (notLayer C depth g).val+1 = wireNotDepth C g.val := by
  have positive := wireNotDepth_pos_of_not C g.val g.property
  change wireNotDepth C g.val-1+1 = wireNotDepth C g.val
  omega

private theorem notLayer_card (C : Circuit V s)
    (depth : ∀ g ∈ C.notGates, wireNotDepth C g ≤ d) (i : Fin d) :
    (Finset.univ.filter (fun g : ↥C.notGates => notLayer C depth g = i)).card =
      (C.notGates.filter (fun g => wireNotDepth C g = i.val+1)).card := by
  classical
  let includeGate : ↥C.notGates ↪ Fin s := ⟨Subtype.val, Subtype.val_injective⟩
  let layer := Finset.univ.filter (fun g : ↥C.notGates => notLayer C depth g = i)
  have eq : layer.map includeGate = C.notGates.filter (fun g => wireNotDepth C g = i.val+1) := by
    ext g
    constructor
    · intro inside
      obtain ⟨t, present, rfl⟩ := Finset.mem_map.mp inside
      have atLayer := (Finset.mem_filter.mp present).2
      have same := notLayer_depth C depth t
      rw [atLayer] at same
      exact Finset.mem_filter.mpr ⟨t.property, same.symm⟩
    · intro inside
      obtain ⟨present, atDepth⟩ := Finset.mem_filter.mp inside
      let t : ↥C.notGates := ⟨g, present⟩
      have atLayer : notLayer C depth t = i := by
        apply Fin.ext
        have same := notLayer_depth C depth t
        change (notLayer C depth t).val+1 = wireNotDepth C g at same
        omega
      exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,atLayer⟩, rfl⟩
  rw [← eq, Finset.card_map]

private noncomputable def notBit (C : Circuit V s) (w : V → ℝ) (g : ↥C.notGates) : Bool := by
  classical
  exact decide (eval C w g.val = 1)

private theorem eval_eq_of_notBit_eq (C : Circuit V s) (w z : V → ℝ) (g : ↥C.notGates)
    (wBit : eval C w g.val = 0 ∨ eval C w g.val = 1)
    (zBit : eval C z g.val = 0 ∨ eval C z g.val = 1)
    (same : notBit C w g = notBit C z g) : eval C w g.val = eval C z g.val := by
  rcases wBit with zeroW | oneW <;> rcases zBit with zeroZ | oneZ <;>
    simp_all [notBit]

private theorem notBit_le_of_eval_le (C : Circuit V s) (w z : V → ℝ) (g : ↥C.notGates)
    (wBit : eval C w g.val = 0 ∨ eval C w g.val = 1)
    (zBit : eval C z g.val = 0 ∨ eval C z g.val = 1)
    (lower : eval C z g.val ≤ eval C w g.val) : notBit C z g ≤ notBit C w g := by
  rcases wBit with zeroW | oneW <;> rcases zBit with zeroZ | oneZ <;>
    simp_all [notBit]
  norm_num at lower

/-- Layer capacities replace the number of all Boolean signatures in the
pinned-interval argument. -/
theorem exists_pinned_depth_box (C : Circuit V s) (endpoints : Fin (r+1) → V → ℝ)
    (ordered : Monotone endpoints) (cap : Fin d → ℕ)
    (budget : C.respectsNotDepthBudget cap)
    (bits : ∀ i g, g ∈ C.notGates → eval C (endpoints i) g = 0 ∨ eval C (endpoints i) g = 1)
    (enough : (∏ i, (cap i+1)) ≤ r) :
    ∃ (i : Fin r) (D : AffineMonotone.Circuit V s),
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w, endpoints i.castSucc ≤ w → w ≤ endpoints i.succ →
        ∀ g, AffineMonotone.eval D w g = eval C w g := by
  classical
  obtain ⟨depth, layerCap⟩ := budget
  let layer := notLayer C depth
  let states : Fin (r+1) → ↥C.notGates → Bool := fun a => notBit C (endpoints a)
  have bounded (i : Fin d) : (Finset.univ.filter (fun g => layer g = i)).card ≤ cap i := by
    change (Finset.univ.filter (fun g => notLayer C depth g = i)).card ≤ cap i
    rw [notLayer_card]
    exact layerCap i
  have descending (a b : Fin (r+1)) (ab : a ≤ b) (i : Fin d)
      (earlier : ∀ g, layer g < i → states a g = states b g)
      (g : ↥C.notGates) (atLayer : layer g = i) : states b g ≤ states a g := by
    apply notBit_le_of_eval_le C _ _ g (bits a g.val g.property) (bits b g.val g.property)
    apply eval_not_antitone_of_depth_eq C _ _ (ordered ab) g.val g.property
    intro j jNot shallower
    let t : ↥C.notGates := ⟨j,jNot⟩
    have earlierLayer : layer t < i := by
      have tDepth := notLayer_depth C depth t
      have gDepth := notLayer_depth C depth g
      change (layer t).val+1 = wireNotDepth C j at tDepth
      change (layer g).val+1 = wireNotDepth C g.val at gDepth
      rw [atLayer] at gDepth
      change (layer t).val < i.val
      omega
    exact eval_eq_of_notBit_eq C _ _ t (bits a j jNot) (bits b j jNot) (earlier t earlierLayer)
  obtain ⟨i, same⟩ := exists_equal_adjacent_layer_states layer states cap bounded descending enough
  have agreement (g : Fin s) (gNot : g ∈ C.notGates) :
      eval C (endpoints i.castSucc) g = eval C (endpoints i.succ) g :=
    eval_eq_of_notBit_eq C _ _ ⟨g,gNot⟩ (bits i.castSucc g gNot) (bits i.succ g gNot)
      (congrFun same ⟨g,gNot⟩)
  obtain ⟨D, dCount, dOutput, fixed⟩ := pin_box_of_endpoint_agreement C endpoints i agreement
  exact ⟨i,D,dCount,dOutput,fixed⟩

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies)
open BinaryWeights (RelativeApproximates copies_satisfiable)

variable {k c m h n r s d : ℕ} {N : Fin k → Finset (Fin c)}

theorem relative_not_depth_band_separator (B : PartiteMarkedBoard (pairs N m) h)
    (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends)
    (C : InternalNot.Circuit ↥(matchingCopies r B.board) s)
    (bits : C.BooleanNots) (cap : Fin d → ℕ) (budget : C.respectsNotDepthBudget cap)
    (enough : (∏ i, (cap i+1)) ≤ n) (η : ℝ)
    (etaNonneg : 0 ≤ η) (cPos : 0 < c) (gap : CopyBandMargin N ends η)
    (approx : RelativeApproximates (matchingCopies r B.board) (fun w => InternalNot.eval C w C.output) η) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1) := by
  let endpoints := copyPrefixWeight B r ∘ ends
  have monotone : Monotone endpoints := (copyPrefixWeight_mono B r).comp ordered
  have binaryAt (j : Fin (n+1)) := bits (endpoints j) (copyPrefixWeight_binary B r (ends j))
  exact relative_not_band_separator_of_pinned B ends ordered C η etaNonneg cPos gap approx
    (InternalNot.exists_pinned_depth_box C endpoints monotone cap budget binaryAt enough)

/-- A fixed board with a lower bound for the specified successive layers of NOT gates. -/
def HasRelativeNotDepthBound (N : Fin (2*c) → Finset (Fin c)) (m h L r : ℕ)
    (cap : Fin d → ℕ) (η : ℝ) : Prop :=
  let u := collisionPairCount N*m*m
  ∃ (B : Finset Triple) (q : ℕ),
    r*(4*c*m+2*c+u) ≤ B.card ∧ B.card ≤ r*(294*2^h*(22*c*m+6*c+8*u)) ∧
    NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
    0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
    ∀ (s : ℕ) (C : InternalNot.Circuit ↥B s),
      C.BooleanNots → C.respectsNotDepthBudget cap →
      RelativeApproximates B (fun w => InternalNot.eval C w C.output) η →
      L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1

theorem relative_not_depth_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ) (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends)
    (enough : (∏ i, (cap i+1)) ≤ n)
    (cPos : 0 < c) (mPos : 0 < m) (rPos : 0 < r) (hTwo : 2 ≤ h)
    (η : ℝ) (etaNonneg : 0 ≤ η) (gap : CopyBandMargin N ends η)
    (lower : ListLower N m L) :
    HasRelativeNotDepthBound N m h L r cap η := by
  obtain ⟨B⟩ := sparse_partite_marked_board (pairs N m) (by omega) mPos h hTwo
  let copies := matchingCopies r B.board
  have source := list_lower_of_color_separator N m L lower
  refine ⟨copies,r*B.q,?_,?_,noShort_matchingCopies r B.girth,
    degree_matchingCopies r B.board B.degree,copies_satisfiable r B.board B.satisfiable,
    Nat.mul_pos rPos B.qPos,?_,?_⟩
  · change _ ≤ (matchingCopies r B.board).card
    rw [card_matchingCopies]
    apply Nat.mul_le_mul_left
    simpa only [card_test, ← Nat.mul_assoc] using B.lower
  · change (matchingCopies r B.board).card ≤ _
    rw [card_matchingCopies]
    apply Nat.mul_le_mul_left
    simpa only [card_test, ← Nat.mul_assoc] using B.size
  · intro i
    change ((matchingCopies r B.board).image (fun t => t i)).card = r*B.q
    rw [card_matchingCopies_shore, B.balanced i]
  · intro _ C binaryNots budget approx
    have bound := source _ (relative_not_depth_band_separator B ends ordered C binaryNots cap budget
      enough η etaNonneg cPos gap approx)
    simpa only [card_test] using bound

/-- Single-copy intervals spend the layer product in copies rather than
in bundles, with the corresponding reciprocal error. -/
theorem uniform_not_depth_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    let r := ∏ i, (cap i+1)
    HasRelativeNotDepthBound N m h L r cap (1/(100*(r : ℝ))) := by
  let r := ∏ i, (cap i+1)
  have positive : 0 < r := by dsimp only [r]; positivity
  exact relative_not_depth_family N m h L cap (fun j : Fin (r+1) => j)
    monotone_id (by rfl) cPos mPos positive hTwo (1/(100*(r : ℝ))) (by positivity)
    (uniform_copy_band_margin N r positive cPos small) lower

/-- Geometric copy groups retain error 1/200 with a layer-dependent copy budget. -/
theorem geometric_not_depth_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    let groups := ∏ i, (cap i+1)
    HasRelativeNotDepthBound N m h L (2^groups-1) cap (1/200) := by
  let groups := ∏ i, (cap i+1)
  have groupsPos : 0 < groups := by dsimp only [groups]; positivity
  have two : 2 ≤ 2^groups := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) groupsPos
  have positive : 0 < 2^groups-1 := by omega
  exact relative_not_depth_family N m h L cap (geometricCopyEnds groups)
    (geometricCopyEnds_mono groups) (by rfl) cPos mPos positive hTwo (1/200) (by norm_num)
    (geometric_copy_band_margin N groups cPos small) lower

/-- A uniform capacity of b in each layer suffices for depth d and at most
b NOT gates overall, with at most 2^((b+1)^d)-1 copies. -/
theorem geometric_bounded_not_depth_family (N : Fin (2*c) → Finset (Fin c))
    (m h L d b : ℕ) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasRelativeNotDepthBound N m h L (2^((b+1)^d)-1) (fun _ : Fin d => b) (1/200) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    geometric_not_depth_family N m h L (fun _ : Fin d => b) cPos mPos hTwo small lower

/-- One layer of b possibly internal NOT gates keeps the constant-error
copy budget single exponential in b. -/
theorem parallel_not_relative_family (N : Fin (2*c) → Finset (Fin c)) (m h L b : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasRelativeNotDepthBound N m h L (2^(b+1)-1) (fun _ : Fin 1 => b) (1/200) := by
  simpa only [pow_one] using geometric_bounded_not_depth_family N m h L 1 b cPos mPos hTwo small lower

end PEqualNP.SparsePartite.Collision
