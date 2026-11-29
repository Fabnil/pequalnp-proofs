import BudgetedComplementMatchingLowerBound
import PEqualNP.Outside.L_lib_1196

/-!
# Relative lower bounds with internal Boolean NOT gates

A circuit may use its NOT gates at internal wires, where their values
on legal binary weights are Boolean. All other operations are either
nonnegative affine combinations with signed biases or binary nondecreasing
real gates. The latter gates are counted.

On a nondecreasing chain of input vectors, equal endpoint NOT signatures
fix every NOT output throughout the interval. The accepted L-lib-1196
signature count then gives one such interval when there are at least
2^b consecutive intervals for b NOT gates. Replacing its NOT nodes
by constants preserves the counted gate budget and the output there.

Take disjoint copies of a sparse partite perfect-3DM board. Keep unmarked
weights zero. The marked weights of the copies before the chosen interval
are one, those inside it are the binary test inputs, and those after it
are zero. For an interval of a copies ending after copy j, a positive
instance has maximum score j*I and a colored negative has score at most
j*I-a*c, where I is the number of intersecting list pairs and there
are 2*c parts and c colors. A threshold after affine compression gives
a real monotone separator with at most 2*(g+1)*(u+g+1)+1 vertices,
where g counts the binary nondecreasing gates and u = I*m^2.

Equal single-copy intervals yield relative error 1/(100*2^b) on 2^b
copies. Intervals of sizes 1,2,4,... instead use 2^(2^b)-1 copies with
relative error 1/200: each active interval has at least half the
copies present at its upper endpoint.

## Application

Use the four-palette expanding lists of
BudgetedComplementMatchingLowerBound, with c divisible by four,
I ≤ 28*c, and m = Θ(c log c). De Rezende–Vinyals, Theorems 11 and
28 and Lemma 20, give a real separator lower bound L = 2^Ω(c)
(https://doi.org/10.4230/LIPIcs.CCC.2025.36). Set
h = floor(log₂(c)/2), so the base board has at most
O(c^(7/2)*(log c)^2) triples and log-scale incidence girth.

For b = floor(log₂(log₂(c))), the geometric construction uses at
most c copies. It yields a lower bound 2^Ω(T^(2/9)/(log T)^(4/9))
with b = log₂(log₂(T)) - O(1) internal NOT gates and constant
relative error. For b = floor(log₂(c)/2), the uniform construction uses
O(sqrt(c)) copies and gives 2^Ω(T^(1/4)/(log T)^(1/2)) counted
gates at the allowed relative error 1/(100*2^b). Here T counts
triples. Lean verifies the finite transfer and the two error bounds.
The list existence and numerical source lower bound enter externally.
-/

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

variable {V : Type} {s : ℕ}

/-- A monotone affine circuit may also complement an earlier wire. -/
inductive Gate (V : Type) (j : ℕ) where
  | mono (op : AffineMonotone.Gate V j)
  | neg (a : Fin j)

structure Circuit (V : Type) (s : ℕ) where
  gates : (g : Fin s) → Gate V g.val
  output : Fin s

abbrev child (g : Fin s) (a : Fin g.val) : Fin s := AffineMonotone.child g a

theorem child_lt (g : Fin s) (a : Fin g.val) : child g a < g := AffineMonotone.child_lt g a

noncomputable def eval (C : Circuit V s) (w : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .mono (.input i) => w i
  | .mono (.affine bias weight _) => bias + ∑ p : Fin g.val, weight p * eval C w (child g p)
  | .mono (.nonlinear f _ l r) => f (eval C w (child g l), eval C w (child g r))
  | .neg a => 1 - eval C w (child g a)
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

def Circuit.isNot (C : Circuit V s) (g : Fin s) : Bool :=
  match C.gates g with
  | .neg _ => true
  | .mono _ => false

def Circuit.notGates (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter fun g => C.isNot g = true

@[simp] theorem Circuit.mem_notGates (C : Circuit V s) (g : Fin s) :
    g ∈ C.notGates ↔ C.isNot g = true := by
  simp [Circuit.notGates]

theorem Circuit.mem_notGates_iff (C : Circuit V s) (g : Fin s) :
    g ∈ C.notGates ↔ ∃ a, C.gates g = .neg a := by
  cases gate : C.gates g <;> simp [Circuit.isNot, gate]

def Circuit.isNonlinear (C : Circuit V s) (g : Fin s) : Bool :=
  match C.gates g with
  | .mono (.nonlinear _ _ _ _) => true
  | _ => false

def Circuit.nonlinearGates (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter fun g => C.isNonlinear g = true

@[simp] theorem Circuit.mem_nonlinearGates (C : Circuit V s) (g : Fin s) :
    g ∈ C.nonlinearGates ↔ C.isNonlinear g = true := by
  simp [Circuit.nonlinearGates]

/-- Fix each complement's output by replacing that gate with a constant. -/
noncomputable def Circuit.pin (C : Circuit V s) (pins : Fin s → ℝ) : AffineMonotone.Circuit V s where
  gates g := match C.gates g with
    | .mono op => op
    | .neg _ => .constant (pins g)
  output := C.output

@[simp] theorem pin_output (C : Circuit V s) (pins : Fin s → ℝ) : (C.pin pins).output = C.output := rfl

@[simp] theorem pin_nonlinearGates (C : Circuit V s) (pins : Fin s → ℝ) :
    (C.pin pins).nonlinearGates = C.nonlinearGates := by
  ext g
  cases gate : C.gates g with
  | mono op =>
    cases op <;> simp [Circuit.pin, Circuit.isNonlinear, AffineMonotone.Circuit.isNonlinear, gate]
  | neg a =>
    simp [Circuit.pin, Circuit.isNonlinear, AffineMonotone.Circuit.isNonlinear,
      AffineMonotone.Gate.constant, gate]

theorem eval_pin_of_prefix (C : Circuit V s) (pins : Fin s → ℝ) (w : V → ℝ) (g : Fin s)
    (agree : ∀ j, j ≤ g → j ∈ C.notGates → eval C w j = pins j) :
    AffineMonotone.eval (C.pin pins) w g = eval C w g := by
  cases gate : C.gates g with
  | mono op =>
    have pinned : (C.pin pins).gates g = op := by simp [Circuit.pin, gate]
    have agreesEarlier (a : Fin g.val) (j : Fin s) (hj : j ≤ child g a) (member : j ∈ C.notGates) :
        eval C w j = pins j :=
      agree j (hj.trans (child_lt g a).le) member
    rw [AffineMonotone.eval, pinned, eval, gate]
    cases op with
    | input i => rfl
    | affine bias weight nonneg =>
      change bias + (∑ a : Fin g.val, weight a * AffineMonotone.eval (C.pin pins) w (child g a)) =
        bias + ∑ a : Fin g.val, weight a * eval C w (child g a)
      apply congrArg (fun total : ℝ => bias + total)
      apply Finset.sum_congr rfl
      intro a _
      rw [eval_pin_of_prefix C pins w (child g a) (agreesEarlier a)]
    | nonlinear f mono l r =>
      change f (AffineMonotone.eval (C.pin pins) w (child g l),
        AffineMonotone.eval (C.pin pins) w (child g r)) = f (eval C w (child g l), eval C w (child g r))
      rw [eval_pin_of_prefix C pins w (child g l) (agreesEarlier l),
        eval_pin_of_prefix C pins w (child g r) (agreesEarlier r)]
  | neg a =>
    have pinned : (C.pin pins).gates g = .constant (pins g) := by simp [Circuit.pin, gate]
    rw [AffineMonotone.eval_constant (C.pin pins) w g (pins g) pinned]
    exact (agree g le_rfl ((C.mem_notGates_iff g).mpr ⟨a,gate⟩)).symm
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

theorem eval_pin (C : Circuit V s) (pins : Fin s → ℝ) (w : V → ℝ)
    (agree : ∀ j ∈ C.notGates, eval C w j = pins j) (g : Fin s) :
    AffineMonotone.eval (C.pin pins) w g = eval C w g :=
  eval_pin_of_prefix C pins w g (fun j _ => agree j)

theorem eval_le_of_nots_eq (C : Circuit V s) (w z : V → ℝ) (ordered : w ≤ z) (g : Fin s)
    (agree : ∀ j, j ≤ g → j ∈ C.notGates → eval C w j = eval C z j) : eval C w g ≤ eval C z g := by
  cases gate : C.gates g with
  | mono op =>
    have agreesEarlier (a : Fin g.val) (j : Fin s) (hj : j ≤ child g a) (member : j ∈ C.notGates) :
        eval C w j = eval C z j :=
      agree j (hj.trans (child_lt g a).le) member
    conv_lhs => rw [eval, gate]
    conv_rhs => rw [eval, gate]
    cases op with
    | input i => exact ordered i
    | affine bias weight nonneg =>
      exact add_le_add le_rfl (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (eval_le_of_nots_eq C w z ordered (child g a) (agreesEarlier a)) (nonneg a))
    | nonlinear f mono l r =>
      exact mono ⟨eval_le_of_nots_eq C w z ordered (child g l) (agreesEarlier l),
        eval_le_of_nots_eq C w z ordered (child g r) (agreesEarlier r)⟩
  | neg a => exact (agree g le_rfl ((C.mem_notGates_iff g).mpr ⟨a,gate⟩)).le
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

theorem eval_not_antitone_of_earlier_eq (C : Circuit V s) (w z : V → ℝ) (ordered : w ≤ z)
    (g : Fin s) (neg : g ∈ C.notGates)
    (earlier : ∀ j, j < g → j ∈ C.notGates → eval C w j = eval C z j) : eval C z g ≤ eval C w g := by
  obtain ⟨a, gate⟩ := (C.mem_notGates_iff g).mp neg
  have operand := eval_le_of_nots_eq C w z ordered (child g a)
    (fun j before member => earlier j (lt_of_le_of_lt before (child_lt g a)) member)
  conv_lhs => rw [eval, gate]
  conv_rhs => rw [eval, gate]
  exact sub_le_sub_left operand 1

def BinaryInput (w : V → ℝ) : Prop := ∀ i, w i = 0 ∨ w i = 1

/-- Complement wires remain Boolean on binary inputs, even if other wires are real. -/
def Circuit.BooleanNots (C : Circuit V s) : Prop :=
  ∀ w, BinaryInput w → ∀ g ∈ C.notGates, eval C w g = 0 ∨ eval C w g = 1

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.ResolutionCover.InternalNot

variable {V : Type} {s r : ℕ}

/-- Equal endpoint values of all NOT nodes fix each of them throughout the
whole order interval. The intervening ordinary gates remain nondecreasing. -/
theorem not_eval_fixed_in_interval (C : Circuit V s) (lo w hi : V → ℝ)
    (below : lo ≤ w) (above : w ≤ hi)
    (same : ∀ j ∈ C.notGates, eval C lo j = eval C hi j)
    (g : Fin s) (neg : g ∈ C.notGates) : eval C w g = eval C lo g := by
  have earlier (j : Fin s) (before : j < g) (isNot : j ∈ C.notGates) :
      eval C w j = eval C lo j :=
    not_eval_fixed_in_interval C lo w hi below above same j isNot
  have left := eval_not_antitone_of_earlier_eq C lo w below g neg
    (fun j before isNot => (earlier j before isNot).symm)
  have right := eval_not_antitone_of_earlier_eq C w hi above g neg
    (fun j before isNot => (earlier j before isNot).trans (same j isNot))
  rw [← same g neg] at right
  exact le_antisymm left right
termination_by g.val
decreasing_by exact before

/-- Agreement of all complement gates at the endpoints permits pinning them throughout the interval. -/
theorem pin_box_of_endpoint_agreement (C : Circuit V s) (endpoints : Fin (r+1) → V → ℝ)
    (i : Fin r) (same : ∀ g ∈ C.notGates, eval C (endpoints i.castSucc) g = eval C (endpoints i.succ) g) :
    ∃ D : AffineMonotone.Circuit V s,
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w, endpoints i.castSucc ≤ w → w ≤ endpoints i.succ →
        ∀ g, AffineMonotone.eval D w g = eval C w g := by
  let pins := eval C (endpoints i.castSucc)
  refine ⟨C.pin pins, pin_nonlinearGates C pins, rfl, ?_⟩
  intro w below above g
  exact eval_pin C pins w (not_eval_fixed_in_interval C _ w _ below above same) g

private noncomputable def notSignature (C : Circuit V s) (w : V → ℝ) :
    Fin C.notGates.card → Bool := by
  classical
  exact fun i => decide (eval C w (C.notGates.orderEmbOfFin rfl i) = 1)

private theorem notSignature_congr (C : Circuit V s) (w z : V → ℝ)
    (same : ∀ g ∈ C.notGates, eval C w g = eval C z g) :
    notSignature C w = notSignature C z := by
  funext i
  unfold notSignature
  rw [same _ (C.notGates.orderEmbOfFin_mem rfl i)]

private theorem notSignature_reads (C : Circuit V s) (w z : V → ℝ)
    (binaryW : ∀ g ∈ C.notGates, eval C w g = 0 ∨ eval C w g = 1)
    (binaryZ : ∀ g ∈ C.notGates, eval C z g = 0 ∨ eval C z g = 1)
    (same : notSignature C w = notSignature C z) (g : Fin s) (neg : g ∈ C.notGates) :
    eval C w g = eval C z g := by
  let i := (C.notGates.orderIsoOfFin rfl).symm ⟨g, neg⟩
  have atGate : C.notGates.orderEmbOfFin rfl i = g := by
    change ((C.notGates.orderIsoOfFin rfl) i : Fin s) = g
    rw [show (C.notGates.orderIsoOfFin rfl) i = ⟨g, neg⟩ from OrderIso.apply_symm_apply _ _]
  have bit := congrFun same i
  simp only [notSignature, atGate] at bit
  rcases binaryW g neg with zeroW | oneW <;> rcases binaryZ g neg with zeroZ | oneZ <;>
    simp_all

/-- At least one of \(2^b\) adjacent input intervals is stable for a
circuit with \(b\) NOT nodes taking Boolean values at the endpoints.
Pinning the NOT values on that interval preserves all wire evaluations. -/
theorem exists_pinned_box (C : Circuit V s) (endpoints : Fin (r+1) → V → ℝ)
    (ordered : Monotone endpoints)
    (bits : ∀ i g, g ∈ C.notGates → eval C (endpoints i) g = 0 ∨ eval C (endpoints i) g = 1)
    (enough : 2^C.notGates.card ≤ r) :
    ∃ (i : Fin r) (D : AffineMonotone.Circuit V s),
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w, endpoints i.castSucc ≤ w → w ≤ endpoints i.succ →
        ∀ g, AffineMonotone.eval D w g = eval C w g := by
  classical
  let state := fun i => notSignature C (endpoints i)
  have convex (a b c : Fin (r+1)) (ab : a ≤ b) (bc : b ≤ c)
      (same : state a = state c) : state a = state b := by
    have fixed (g : Fin s) (neg : g ∈ C.notGates) : eval C (endpoints a) g = eval C (endpoints c) g :=
      notSignature_reads C _ _ (bits a) (bits c) same g neg
    apply notSignature_congr
    intro g neg
    exact (not_eval_fixed_in_interval C _ _ _ (ordered ab) (ordered bc) fixed g neg).symm
  have adjacent : ∃ i : Fin r, state i.castSucc = state i.succ := by
    by_contra! different
    have few := PEqualNP.Outside.L_lib_1196.AltChain1196.signature_bound r C.notGates.card state
      convex different
    omega
  obtain ⟨i, same⟩ := adjacent
  exact ⟨i, pin_box_of_endpoint_agreement C endpoints i
    (notSignature_reads C _ _ (bits i.castSucc) (bits i.succ) same)⟩

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.SparsePartite.Collision

open scoped BigOperators
open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover
open PerfectCover (matchingCopies copyRows perfectCNF satisfies_matchingCopies_iff)
open Polytope (point weightedScore)
open MonotoneReal (binary bitValue)
open BinaryWeights (RelativeApproximates markedZeroProjection markedZeroProjection_binary)

variable {k c m h : ℕ} {N : Fin k → Finset (Fin c)}

private noncomputable def copyBlockWeight (B : PartiteMarkedBoard (pairs N m) h)
    (x : Test N m → Bool) (t : ↥B.board) : ℝ :=
  (markedZeroProjection B.mark t).elim id (binary x)

private theorem bit_nonneg {z : ℝ} (bit : z = 0 ∨ z = 1) : 0 ≤ z := by
  rcases bit with rfl | rfl <;> norm_num

private theorem copyBlockWeight_binary (B : PartiteMarkedBoard (pairs N m) h)
    (x : Test N m → Bool) (t : ↥B.board) :
    copyBlockWeight B x t = 0 ∨ copyBlockWeight B x t = 1 :=
  markedZeroProjection_binary B.mark (binary x)
    (fun e => by cases bit : x e <;> simp [binary, bitValue, bit]) t

private theorem copyBlockWeight_bounds (B : PartiteMarkedBoard (pairs N m) h)
    (x : Test N m → Bool) (t : ↥B.board) :
    0 ≤ copyBlockWeight B x t ∧ copyBlockWeight B x t ≤ copyBlockWeight B (fun _ => true) t := by
  refine ⟨bit_nonneg (copyBlockWeight_binary B x t), ?_⟩
  unfold copyBlockWeight
  cases markedZeroProjection B.mark t with
  | inl z => exact le_rfl
  | inr e => cases bit : x e <;> simp [binary, bitValue, bit]

/-- Turn on all marked weights in the first `j` copies. -/
noncomputable def copyPrefixWeight (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin (r+1)) (t : ↥(matchingCopies r B.board)) : ℝ :=
  let row := (copyRows r B.board).symm t
  if row.1.val < j.val then copyBlockWeight B (fun _ => true) row.2 else 0

/-- Fill earlier copies, project copies in `[lo, hi)` to the same tests, and zero later copies. -/
noncomputable def copyActiveWires (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (t : ↥(matchingCopies r B.board)) : ℝ ⊕ Test N m :=
  let row := (copyRows r B.board).symm t
  if row.1.val < lo.val then .inl (copyBlockWeight B (fun _ => true) row.2)
  else if row.1.val < hi.val then markedZeroProjection B.mark row.2 else .inl 0

noncomputable def copyActiveWeight (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (x : Test N m → Bool) (t : ↥(matchingCopies r B.board)) : ℝ :=
  (copyActiveWires B r lo hi t).elim id (binary x)

private theorem copyPrefixWeight_at (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin (r+1)) (i : Fin r) (t : ↥B.board) :
    copyPrefixWeight B r j (copyRows r B.board (i,t)) =
      if i.val < j.val then copyBlockWeight B (fun _ => true) t else 0 := by
  simp only [copyPrefixWeight, Equiv.symm_apply_apply]

private theorem copyActiveWeight_at (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (x : Test N m → Bool) (i : Fin r) (t : ↥B.board) :
    copyActiveWeight B r lo hi x (copyRows r B.board (i,t)) =
      if i.val < lo.val then copyBlockWeight B (fun _ => true) t
      else if i.val < hi.val then copyBlockWeight B x t else 0 := by
  simp only [copyActiveWeight, copyActiveWires, Equiv.symm_apply_apply]
  split_ifs <;> rfl

theorem copyPrefixWeight_mono (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) :
    Monotone (copyPrefixWeight B r) := by
  intro i j ij t
  obtain ⟨⟨l,u⟩,rfl⟩ := (copyRows r B.board).surjective t
  simp only [copyPrefixWeight_at]
  by_cases earlier : l.val < i.val
  · have beforeEnd : l.val < j.val := lt_of_lt_of_le earlier ij
    simp [earlier, beforeEnd]
  · rw [ite_eq_right earlier]
    split
    · exact bit_nonneg (copyBlockWeight_binary B (fun _ => true) u)
    · exact le_rfl

theorem copyPrefixWeight_binary (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (j : Fin (r+1)) (t : ↥(matchingCopies r B.board)) :
    copyPrefixWeight B r j t = 0 ∨ copyPrefixWeight B r j t = 1 := by
  obtain ⟨⟨i,u⟩,rfl⟩ := (copyRows r B.board).surjective t
  rw [copyPrefixWeight_at]
  split
  · exact copyBlockWeight_binary B _ u
  · exact Or.inl rfl

theorem copyActiveWeight_binary (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (x : Test N m → Bool) (t : ↥(matchingCopies r B.board)) :
    copyActiveWeight B r lo hi x t = 0 ∨ copyActiveWeight B r lo hi x t = 1 := by
  obtain ⟨⟨i,u⟩,rfl⟩ := (copyRows r B.board).surjective t
  rw [copyActiveWeight_at]
  split
  · exact copyBlockWeight_binary B _ u
  · split
    · exact copyBlockWeight_binary B x u
    · exact Or.inl rfl

theorem copyActiveWeight_between (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (ordered : lo ≤ hi) (x : Test N m → Bool) :
    copyPrefixWeight B r lo ≤ copyActiveWeight B r lo hi x ∧
      copyActiveWeight B r lo hi x ≤ copyPrefixWeight B r hi := by
  have atRow (t : ↥(matchingCopies r B.board)) :
      copyPrefixWeight B r lo t ≤ copyActiveWeight B r lo hi x t ∧
        copyActiveWeight B r lo hi x t ≤ copyPrefixWeight B r hi t := by
    obtain ⟨⟨i,u⟩,rfl⟩ := (copyRows r B.board).surjective t
    simp only [copyPrefixWeight_at, copyActiveWeight_at]
    by_cases earlier : i.val < lo.val
    · have beforeEnd : i.val < hi.val := lt_of_lt_of_le earlier ordered
      simp [earlier, beforeEnd]
    · by_cases beforeEnd : i.val < hi.val
      · simpa only [ite_eq_right earlier, ite_eq_left beforeEnd] using copyBlockWeight_bounds B x u
      · simp [earlier, beforeEnd]
  exact ⟨fun t => (atRow t).1, fun t => (atRow t).2⟩

private def copiesBefore (r : ℕ) (j : Fin (r+1)) : Finset (Fin r) :=
  Finset.univ.filter fun i => i.val < j.val

private def activeCopies (r : ℕ) (lo hi : Fin (r+1)) : Finset (Fin r) :=
  Finset.univ.filter fun i => lo.val ≤ i.val ∧ i.val < hi.val

private theorem card_copiesBefore (r : ℕ) (j : Fin (r+1)) : (copiesBefore r j).card = j.val := by
  let embed : Fin j.val ↪ Fin r := Fin.castLEEmb (Nat.le_of_lt_succ j.isLt)
  have rows : copiesBefore r j = Finset.univ.map embed := by
    ext i
    simp only [copiesBefore, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro before
      exact ⟨⟨i.val, before⟩, Fin.ext rfl⟩
    · rintro ⟨l,rfl⟩
      exact l.isLt
  rw [rows, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem card_activeCopies (r : ℕ) (lo hi : Fin (r+1)) (ordered : lo ≤ hi) :
    (activeCopies r lo hi).card = hi.val - lo.val := by
  have rows : activeCopies r lo hi = copiesBefore r hi \ copiesBefore r lo := by
    ext i
    simp only [activeCopies, copiesBefore, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, Nat.not_lt.mpr h.1⟩, fun h => ⟨Nat.le_of_not_gt h.2, h.1⟩⟩
  have subset : copiesBefore r lo ⊆ copiesBefore r hi := by
    intro i before
    simp only [copiesBefore, Finset.mem_filter, Finset.mem_univ, true_and] at before ⊢
    exact lt_of_lt_of_le before ordered
  simp only [rows, Finset.card_sdiff_of_subset subset, card_copiesBefore]

private theorem copyActiveScore (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (ordered : lo ≤ hi) (x : Test N m → Bool)
    (b : ↥(matchingCopies r B.board) → Bool) (choice : Fin r → Fin k → Fin m)
    (reads : ∀ i e, b (copyRows r B.board (i,B.mark e)) = fill (pairs N m) (choice i) (signal e)) :
    weightedScore (copyActiveWeight B r lo hi x) (point b) =
      (hi.val : ℝ)*(collisionPairCount N : ℝ) -
        ∑ i ∈ activeCopies r lo hi, ((lostTests (pairs N m) x (choice i)).card : ℝ) := by
  let I := (collisionPairCount N : ℝ)
  let loss (i : Fin r) := ((lostTests (pairs N m) x (choice i)).card : ℝ)
  have full (i : Fin r) : weightedScore (copyBlockWeight B (fun _ => true))
      (point (fun t => b (copyRows r B.board (i,t)))) = I := by
    unfold copyBlockWeight
    simpa [lostTests, I] using
      zero_projected_partite_score N m B (fun _ => true) _ (choice i) (reads i)
  have beforeTotal : (∑ i : Fin r, if i.val < hi.val then I else 0) = (hi.val : ℝ)*I := by
    rw [← Finset.sum_filter]
    change (∑ _ ∈ copiesBefore r hi, I) = _
    rw [Finset.sum_const, card_copiesBefore, nsmul_eq_mul]
  calc
    weightedScore (copyActiveWeight B r lo hi x) (point b) =
        ∑ i : Fin r, ((if i.val < hi.val then I else 0) -
          (if lo.val ≤ i.val ∧ i.val < hi.val then loss i else 0)) := by
      unfold weightedScore
      rw [← Equiv.sum_comp (copyRows r B.board), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [copyActiveWeight_at]
      by_cases earlier : i.val < lo.val
      · have beforeEnd : i.val < hi.val := lt_of_lt_of_le earlier ordered
        simp only [ite_eq_left earlier, ite_eq_left beforeEnd, Nat.not_le_of_gt earlier, false_and, ite_false,
          sub_zero]
        exact full i
      · by_cases beforeEnd : i.val < hi.val
        · have afterStart : lo.val ≤ i.val := Nat.le_of_not_gt earlier
          simp only [ite_eq_right earlier, ite_eq_left beforeEnd, ite_eq_left (And.intro afterStart beforeEnd)]
          exact zero_projected_partite_score N m B x _ (choice i) (reads i)
        · simp [earlier, beforeEnd]
    _ = (hi.val : ℝ)*I - ∑ i ∈ activeCopies r lo hi, loss i := by
      rw [Finset.sum_sub_distrib, beforeTotal]
      simp only [activeCopies, Finset.sum_filter]

/-- A feasible input reaches the full score through `hi`. A coloring incurs the deficit in each active copy. -/
theorem copy_relative_color_caps (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ)
    (lo hi : Fin (r+1)) (ordered : lo ≤ hi)
    (F : (↥(matchingCopies r B.board) → ℝ) → ℝ) (eta : ℝ)
    (etaNonneg : 0 ≤ eta) (cPos : 0 < c)
    (approx : RelativeApproximates (matchingCopies r B.board) F eta) (x : Test N m → Bool) :
    let value := F (copyActiveWeight B r lo hi x)
    let I := (hi.val : ℝ)*(collisionPairCount N : ℝ)
    let D := ((hi.val - lo.val : ℕ) : ℝ)*CliqueValue.colorDeficit k c
    (Feasible (pairs N m) x → (1-eta)*I ≤ value) ∧
      (ColorObstruction (pairs N m) c x → value ≤ (1+eta)*(I-D)) := by
  obtain ⟨lower, upper⟩ := approx _ (copyActiveWeight_binary B r lo hi x)
  constructor
  · intro yes
    obtain ⟨choice, zero⟩ := feasible_lostTests_zero (pairs N m) x yes
    obtain ⟨b, valid, reads⟩ := B.lifts choice
    let flags : ↥(matchingCopies r B.board) → Bool := fun t => b ((copyRows r B.board).symm t).2
    have glued : Satisfies flags (perfectCNF (matchingCopies r B.board)) :=
      (satisfies_matchingCopies_iff r B.board flags).mpr fun _ => by
        simpa only [flags, Equiv.symm_apply_apply] using valid
    have score := copyActiveScore B r lo hi ordered x flags (fun _ => choice) (fun _ e => by
      simpa only [flags, Equiv.symm_apply_apply] using reads e)
    have bound := lower flags glued
    simpa only [score, zero, Nat.cast_zero, Finset.sum_const_zero, sub_zero] using bound
  · intro no
    obtain ⟨b, valid, bound⟩ := upper
    have choices (i : Fin r) : ∃ choose : Fin k → Fin m,
        ∀ e, b (copyRows r B.board (i,B.mark e)) = fill (pairs N m) choose (signal e) :=
      B.reads _ ((satisfies_matchingCopies_iff r B.board b).mp valid i)
    choose choice reads using choices
    have lossBound : ((hi.val - lo.val : ℕ) : ℝ)*CliqueValue.colorDeficit k c ≤
        ∑ i ∈ activeCopies r lo hi, ((lostTests (pairs N m) x (choice i)).card : ℝ) := by
      calc
        _ = ∑ _ ∈ activeCopies r lo hi, CliqueValue.colorDeficit k c := by
          rw [Finset.sum_const, card_activeCopies r lo hi ordered, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => color_lostTests_lower (pairs N m) x (choice i) no cPos
    rw [copyActiveScore B r lo hi ordered x b choice reads] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left lossBound _)
      (by linarith only [etaNonneg]))

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover

variable {k c r n : ℕ}

/-- A band of identical active copies leaves a gap after accounting for
all full earlier copies and two-sided relative error. -/
def CopyBandMargin (N : Fin k → Finset (Fin c)) (ends : Fin (n+1) → Fin (r+1))
    (η : ℝ) : Prop :=
  ∀ j : Fin n,
    2*η*((ends j.succ).val : ℝ)*(collisionPairCount N : ℝ) <
      (((ends j.succ).val-(ends j.castSucc).val : ℕ) : ℝ)*CliqueValue.colorDeficit k c

theorem uniform_copy_band_margin (N : Fin (2*c) → Finset (Fin c)) (r : ℕ)
    (rPos : 0 < r) (cPos : 0 < c) (small : collisionPairCount N ≤ 28*c) :
    CopyBandMargin N (fun j : Fin (r+1) => j) (1/(100*(r : ℝ))) := by
  intro j
  let I := (collisionPairCount N : ℝ)
  have count : I ≤ 28*(c : ℝ) := by
    dsimp only [I]
    exact_mod_cast small
  have rReal : (0 : ℝ) < r := by exact_mod_cast rPos
  have hi : (j.succ.val : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (show j.succ.val ≤ r from Nat.le_of_lt_succ j.succ.isLt)
  have nonnegative : 0 ≤ I := Nat.cast_nonneg _
  have width : (j.succ.val-j.castSucc.val : ℕ) = 1 := by simp
  change 2*(1/(100*(r : ℝ)))*(j.succ.val : ℝ)*I <
    ((j.succ.val-j.castSucc.val : ℕ) : ℝ)*CliqueValue.colorDeficit (2*c) c
  rw [width, Nat.cast_one, one_mul, balanced_color_deficit cPos]
  calc
    _ = (2*(1/(100*(r : ℝ)))*I)*(j.succ.val : ℝ) := by ring
    _ ≤ (2*(1/(100*(r : ℝ)))*I)*(r : ℝ) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = I/50 := by field_simp [ne_of_gt rReal]; ring
    _ < (c : ℝ) := by
      have positive : (0 : ℝ) < c := by exact_mod_cast cPos
      linarith only [count, positive]

def geometricCopyEnds (n : ℕ) (j : Fin (n+1)) : Fin ((2^n-1)+1) :=
  ⟨2^j.val-1, by
    have cap : 2^j.val ≤ 2^n :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ j.isLt)
    omega⟩

theorem geometricCopyEnds_mono (n : ℕ) : Monotone (geometricCopyEnds n) := by
  intro a b order
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) order) 1

theorem geometric_copy_band_width (n : ℕ) (j : Fin n) :
    (geometricCopyEnds n j.succ).val-(geometricCopyEnds n j.castSucc).val = 2^j.val ∧
    (geometricCopyEnds n j.succ).val ≤ 2*(2^j.val) := by
  have positive : 0 < (2 : ℕ)^j.val := by positivity
  simp only [geometricCopyEnds, Fin.val_succ, Fin.val_castSucc, pow_succ]
  omega

theorem geometric_copy_band_margin (N : Fin (2*c) → Finset (Fin c)) (n : ℕ)
    (cPos : 0 < c) (small : collisionPairCount N ≤ 28*c) :
    CopyBandMargin N (geometricCopyEnds n) (1/200) := by
  intro j
  let I := (collisionPairCount N : ℝ)
  let copies := (2 : ℕ)^j.val
  have count : I ≤ 28*(c : ℝ) := by
    dsimp only [I]
    exact_mod_cast small
  have cReal : (0 : ℝ) < c := by exact_mod_cast cPos
  have copiesReal : (0 : ℝ) < (copies : ℝ) := by exact_mod_cast (show 0 < copies by positivity)
  have nonnegative : 0 ≤ I := Nat.cast_nonneg _
  obtain ⟨width, hi⟩ := geometric_copy_band_width n j
  have upper : ((geometricCopyEnds n j.succ).val : ℝ) ≤ 2*(copies : ℝ) := by
    exact_mod_cast hi
  change 2*(1/200 : ℝ)*((geometricCopyEnds n j.succ).val : ℝ)*I <
    (((geometricCopyEnds n j.succ).val-(geometricCopyEnds n j.castSucc).val : ℕ) : ℝ)*
      CliqueValue.colorDeficit (2*c) c
  rw [width, balanced_color_deficit cPos]
  calc
    _ = (2*(1/200 : ℝ)*I)*((geometricCopyEnds n j.succ).val : ℝ) := by ring
    _ ≤ (2*(1/200 : ℝ)*I)*(2*(copies : ℝ)) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ = ((I/50)*(copies : ℝ)) := by ring
    _ < (copies : ℝ)*(c : ℝ) := by
      have lt : I/50 < (c : ℝ) := by linarith only [count, cReal]
      simpa only [mul_comm] using mul_lt_mul_of_pos_right lt copiesReal

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open PerfectCover (matchingCopies)
open MonotoneReal (binary)
open BinaryWeights (RelativeApproximates)
open Assignment (specializeAffine specializeAffine_eval
  specializeAffine_nonlinearGates)

variable {k c m h n r s : ℕ} {N : Fin k → Finset (Fin c)}

/-- A pinned interval of copies gives a monotone separator with the same compression budget. -/
theorem relative_not_band_separator_of_pinned (B : PartiteMarkedBoard (pairs N m) h)
    (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends)
    (C : InternalNot.Circuit ↥(matchingCopies r B.board) s) (η : ℝ)
    (etaNonneg : 0 ≤ η) (cPos : 0 < c) (gap : CopyBandMargin N ends η)
    (approx : RelativeApproximates (matchingCopies r B.board) (fun w => InternalNot.eval C w C.output) η)
    (pinned : ∃ (i : Fin n) (D : AffineMonotone.Circuit ↥(matchingCopies r B.board) s),
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w, copyPrefixWeight B r (ends i.castSucc) ≤ w → w ≤ copyPrefixWeight B r (ends i.succ) →
        ∀ g, AffineMonotone.eval D w g = InternalNot.eval C w g) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1) := by
  obtain ⟨j,D,dCount,dOutput,fixed⟩ := pinned
  let lo := ends j.castSucc
  let hi := ends j.succ
  have interval : lo ≤ hi := ordered (by change j.val ≤ j.val+1; omega)
  let σ := copyActiveWires B r lo hi
  let D' := specializeAffine D σ
  obtain ⟨t,E,size,same⟩ := AffineMonotone.compress_to_monotone_real D'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card := by
    simpa only [D', specializeAffine_nonlinearGates, dCount] using size
  have value (x : Test N m → Bool) :
      E.eval (binary x) E.output = InternalNot.eval C (copyActiveWeight B r lo hi x) C.output := by
    obtain ⟨lower,upper⟩ := copyActiveWeight_between B r lo hi interval x
    rw [same]
    have proj := specializeAffine_eval D σ (binary x) D.output
    change AffineMonotone.eval D' (binary x) D.output = _ at proj
    change AffineMonotone.eval D' (binary x) D.output = _
    rw [proj]
    change AffineMonotone.eval D (copyActiveWeight B r lo hi x) D.output = _
    rw [← dOutput]
    exact fixed _ lower upper D.output
  let mass := (hi.val : ℝ)*(collisionPairCount N : ℝ)
  let deficit := ((hi.val-lo.val : ℕ) : ℝ)*CliqueValue.colorDeficit k c
  let high := (1-η)*mass
  let low := (1+η)*(mass-deficit)
  have strict : 2*η*mass < deficit := by
    simpa only [mass, deficit, lo, hi, mul_assoc] using gap j
  have nonnegative : 0 ≤ mass := by dsimp only [mass]; positivity
  have deficitPos : 0 < deficit :=
    (mul_nonneg (mul_nonneg (by norm_num) etaNonneg) nonnegative).trans_lt strict
  have margins : low < high := by
    have extra := mul_nonneg etaNonneg deficitPos.le
    dsimp only [high, low]
    nlinarith only [strict, extra]
  let θ := (low+high)/2
  refine ⟨t+1, E.withThreshold θ, Nat.add_le_add_right size' 1, ?_, ?_⟩
  · intro x feasible
    have cap := (copy_relative_color_caps B r lo hi interval _ η etaNonneg cPos approx x).1 feasible
    have above : θ ≤ E.eval (binary x) E.output := by
      rw [value x]
      exact (show θ ≤ high by dsimp only [θ]; linarith only [margins]).trans cap
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left above]
  · intro x colored
    have cap := (copy_relative_color_caps B r lo hi interval _ η etaNonneg cPos approx x).2 colored
    have below : E.eval (binary x) E.output < θ := by
      rw [value x]
      exact cap.trans_lt (show low < θ by dsimp only [θ]; linarith only [margins])
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt below)]

/-- One interval of copies can be specialized to an ordinary monotone circuit
without increasing the nonlinear gate count. -/
theorem relative_not_band_separator (B : PartiteMarkedBoard (pairs N m) h)
    (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends)
    (C : InternalNot.Circuit ↥(matchingCopies r B.board) s)
    (bits : C.BooleanNots) (enough : 2^C.notGates.card ≤ n) (η : ℝ)
    (etaNonneg : 0 ≤ η) (cPos : 0 < c) (gap : CopyBandMargin N ends η)
    (approx : RelativeApproximates (matchingCopies r B.board) (fun w => InternalNot.eval C w C.output) η) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1) := by
  let endpoints := copyPrefixWeight B r ∘ ends
  have monotone : Monotone endpoints := (copyPrefixWeight_mono B r).comp ordered
  have binaryAt (j : Fin (n+1)) := bits (endpoints j) (copyPrefixWeight_binary B r (ends j))
  exact relative_not_band_separator_of_pinned B ends ordered C η etaNonneg cPos gap approx
    (InternalNot.exists_pinned_box C endpoints monotone binaryAt enough)

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies)
open BinaryWeights (RelativeApproximates copies_satisfiable)

variable {c r n : ℕ}

/-- A fixed board in the family has a lower bound against all circuits with
the stated budget of internal Boolean NOT gates. -/
def HasRelativeNotBound (N : Fin (2*c) → Finset (Fin c)) (m h L b r : ℕ) (η : ℝ) : Prop :=
  let u := collisionPairCount N*m*m
  ∃ (B : Finset Triple) (q : ℕ),
    r*(4*c*m+2*c+u) ≤ B.card ∧ B.card ≤ r*(294*2^h*(22*c*m+6*c+8*u)) ∧
    NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
    0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
    ∀ (s : ℕ) (C : InternalNot.Circuit ↥B s),
      C.BooleanNots → C.notGates.card ≤ b →
      RelativeApproximates B (fun w => InternalNot.eval C w C.output) η →
      L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1

theorem relative_not_family (N : Fin (2*c) → Finset (Fin c)) (m h L b : ℕ)
    (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends) (enough : 2^b ≤ n)
    (cPos : 0 < c) (mPos : 0 < m) (rPos : 0 < r) (hTwo : 2 ≤ h)
    (η : ℝ) (etaNonneg : 0 ≤ η) (gap : CopyBandMargin N ends η)
    (lower : ListLower N m L) :
    HasRelativeNotBound N m h L b r η := by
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
  · intro _ C binaryNots few approx
    have boxes : 2^C.notGates.card ≤ n := (Nat.pow_le_pow_right (by decide) few).trans enough
    have bound := source _ (relative_not_band_separator B ends ordered C binaryNots boxes
      η etaNonneg cPos gap approx)
    simpa only [card_test] using bound

/-- At most b internal NOT gates, using one copy per interval. -/
theorem uniform_relative_not_family (N : Fin (2*c) → Finset (Fin c)) (m h L b : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    let r := 2^b
    HasRelativeNotBound N m h L b r (1/(100*(r : ℝ))) := by
  let r : ℕ := 2^b
  have positive : 0 < r := by dsimp only [r]; positivity
  exact relative_not_family N m h L b (fun j : Fin (r+1) => j) monotone_id (by rfl)
    cPos mPos positive hTwo (1/(100*(r : ℝ))) (by positivity)
    (uniform_copy_band_margin N r positive cPos small) lower

/-- Geometrically sized intervals maintain constant relative error even as
the permitted number of internal NOT gates grows. -/
theorem geometric_relative_not_family (N : Fin (2*c) → Finset (Fin c)) (m h L b : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasRelativeNotBound N m h L b (2^(2^b)-1) (1/200) := by
  let n : ℕ := 2^b
  have nPos : 0 < n := by dsimp only [n]; positivity
  have two : 2 ≤ 2^n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) nPos
  have positive : 0 < 2^n-1 := by omega
  exact relative_not_family N m h L b (geometricCopyEnds n) (geometricCopyEnds_mono n) (by rfl)
    cPos mPos positive hTwo (1/200) (by norm_num)
    (geometric_copy_band_margin N n cPos small) lower

end PEqualNP.SparsePartite.Collision
