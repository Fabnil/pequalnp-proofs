import InternalNotCircuit
import PEqualNP.Outside.L_lib_1196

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
  let pins := eval C (endpoints i.castSucc)
  refine ⟨i, C.pin pins, pin_nonlinearGates C pins, rfl, ?_⟩
  intro w below above g
  apply eval_pin C pins w _ g
  intro j neg
  apply not_eval_fixed_in_interval C _ w _ below above _ j neg
  exact notSignature_reads C _ _ (bits i.castSucc) (bits i.succ) same

end PEqualNP.ResolutionCover.InternalNot
