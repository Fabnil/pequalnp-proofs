import ResidualSupport
import CircuitRemap

namespace PnpResearch.L18878Residual

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity CircuitFrontier

private theorem value_le (f : Expr) {first second : Wire → Bool}
    (le : ∀ w ∈ f.vars, first w ≤ second w) : f.evalWith first ≤ f.evalWith second := by
  induction f with
  | var x => exact le x (by simp [Formula.vars])
  | conj f g ihf ihg | disj f g ihf ihg =>
    have hf := ihf (fun x hx => le x (Finset.mem_union_left _ hx))
    have hg := ihg (fun x hx => le x (Finset.mem_union_right _ hx))
    dsimp only [Formula.evalWith]
    first
    | exact Bool.le_and (le_trans (Bool.and_le_left _ _) hf) (le_trans (Bool.and_le_right _ _) hg)
    | exact Bool.or_le (le_trans hf (Bool.left_le_or _ _)) (le_trans hg (Bool.right_le_or _ _))

private theorem input_mono {n : Nat} (C : Circuit) (mono : Monotone2 C)
    {a b : Fin n → Bool} (le : ∀ i, a i ≤ b i) :
    C.eval (List.ofFn a) ≤ C.eval (List.ofFn b) := by
  obtain ⟨f, scope, agrees, _, _⟩ := exists_formula C n mono
  rw [← agrees _ (by simp), ← agrees _ (by simp)]
  apply value_le
  intro key mem
  cases key with
  | inr x => exact le_rfl
  | inl i =>
    have bound := scope i mem
    simpa [values, List.getD_eq_getElem?_getD, List.getElem?_ofFn, bound] using le ⟨i, bound⟩

def signalInput (sources : List Nat) (r : Nat) : Fin sources.length → Bool :=
  fun i => activeBit (sources.get i) r

private theorem row_eq (p : Plan) (r : Nat) :
    rowInput p r = List.ofFn (signalInput p.stock r) := by
  unfold rowInput signalInput bit
  congr 1
  funext i
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
  rfl

abbrev CanRemap (C : Circuit) (m n : Nat) : Prop :=
  ∀ map : Fin m → Fin n, ∃ D : Circuit, Monotone2 D ∧ D.size = C.size ∧
    ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn fun i => x (map i))

theorem no_eight_with_remapping (k : Fin 15) (sources : List Nat)
    (allowed : ∀ z ∈ sources, z ∈ available (plan k)) (C : Circuit) (mono : Monotone2 C)
    (size : C.size ≤ 8) (remap : CanRemap C sources.length (plan k).stock.length)
    (yes : ∀ r : Nat, BitVec.ofNat 17 r ∈ positives (plan k) →
      C.eval (List.ofFn (signalInput sources r)) = true)
    (no : ∀ r : Nat, BitVec.ofNat 17 r ∈ negatives →
      C.eval (List.ofFn (signalInput sources r)) = false) : False := by
  classical
  let p := plan k
  have legal (i : Fin sources.length) : sources.get i ∈ available p :=
    allowed _ (List.get_mem sources i)
  have each (i : Fin sources.length) : ∃ j : Fin p.stock.length,
      p.stock.get j = replacement p (sources.get i) :=
    List.mem_iff_get.mp (available_replacement k (sources.get i) (legal i)).1
  let map : Fin sources.length → Fin p.stock.length := fun i => Classical.choose (each i)
  have lookup (i : Fin sources.length) : p.stock.get (map i) = replacement p (sources.get i) :=
    Classical.choose_spec (each i)
  obtain ⟨D, pure, sameSize, pullback⟩ := remap map
  apply no_eight_gate_residual k D pure (sameSize ▸ size)
  · intro r good
    change D.eval (rowInput p r) = true
    rw [row_eq, pullback]
    have steps (i : Fin sources.length) :
        signalInput sources r i ≤ signalInput p.stock r (map i) := by
      have cert := (available_replacement k (sources.get i) (legal i)).2
      simp only [dominates, Bool.and_eq_true] at cert
      have on := List.all_eq_true.mp cert.1 (BitVec.ofNat 17 r) good
      change activeBit (sources.get i) r ≤ activeBit (p.stock.get (map i)) r
      rw [lookup, Bool.le_iff_imp]
      intro value
      simpa only [activeBit_ofNat, value, Bool.not_true, Bool.false_or] using on
    have h := input_mono C mono steps
    rw [yes r good] at h
    exact Bool.le_iff_imp.mp h rfl
  · intro r bad
    change D.eval (rowInput p r) = false
    rw [row_eq, pullback]
    have steps (i : Fin sources.length) :
        signalInput p.stock r (map i) ≤ signalInput sources r i := by
      have cert := (available_replacement k (sources.get i) (legal i)).2
      simp only [dominates, Bool.and_eq_true] at cert
      have off := List.all_eq_true.mp cert.2 (BitVec.ofNat 17 r) bad
      change activeBit (p.stock.get (map i)) r ≤ activeBit (sources.get i) r
      rw [lookup, Bool.le_iff_imp]
      intro value
      change activeBit (replacement (plan k) (sources.get i)) r = true at value
      simpa only [activeBit_ofNat, value, Bool.not_true, Bool.false_or] using off
    have h := input_mono C mono steps
    rw [no r bad] at h
    cases same : C.eval (List.ofFn fun i => signalInput p.stock r (map i)) <;>
      simp [same, Bool.le_iff_imp] at h ⊢

/-- The certificate table covers every pair of centres left to the residual. -/
theorem all_star_pairs : ∀ u v : Fin 6, u < v →
    ∃ k : Fin 15, (plan k).left = u.val ∧ (plan k).right = v.val := by
  decide +kernel

/-- Every choice of four fixed stars leaves a residual problem requiring at least nine gates,
even if every OR of a subset of a fixed star's leaves is made available to the residual. -/
theorem nine_gate_residual_floor (k : Fin 15) (sources : List Nat)
    (allowed : ∀ z ∈ sources, z ∈ available (plan k)) (C : Circuit) (mono : Monotone2 C)
    (yes : ∀ r : Nat, BitVec.ofNat 17 r ∈ positives (plan k) →
      C.eval (List.ofFn (signalInput sources r)) = true)
    (no : ∀ r : Nat, BitVec.ofNat 17 r ∈ negatives →
      C.eval (List.ofFn (signalInput sources r)) = false) : 9 ≤ C.size := by
  by_contra! small
  have remapping : CanRemap C sources.length (plan k).stock.length := by
    intro map
    exact ⟨CircuitRemap.remapTerm C map, CircuitRemap.remap_mono C map mono,
      CircuitRemap.remap_size C map, CircuitRemap.remap_eval C map⟩
  exact no_eight_with_remapping k sources allowed C mono (by omega) remapping yes no

end PnpResearch.L18878Residual

#print axioms PnpResearch.L18878Residual.all_star_pairs
#print axioms PnpResearch.L18878Residual.nine_gate_residual_floor
