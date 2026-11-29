import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker
import PEqualNP.Library.LRAT.PromiseN

namespace PEqualNP.Outside.L_meta_61133

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT

def rows : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12]

def target (r : Nat) : Bool := (278 : Nat).testBit r

private def remap (overflow : Nat) : Nat → Nat
  | 0 => overflow
  | i + 1 => i

private def gateMap (overflow : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (remap overflow)⟩

private def restrictFirst (C : Circuit) : Circuit :=
  ⟨C.gates.map (gateMap (4 + C.size)), remap (4 + C.size) C.output⟩

private theorem getD_remap {xs : List Bool} {overflow : Nat} (h : xs.length ≤ overflow)
    (i : Nat) : (false :: xs).getD i false = xs.getD (remap overflow i) false := by
  cases i with
  | zero => simp [remap, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr h]
  | succ i => rfl

private theorem wireLength (C : Circuit) (xs : List Bool) :
    (C.wires xs).length = xs.length + C.size := by
  rcases C with ⟨gs, out⟩
  induction gs generalizing xs with
  | nil => simp [Circuit.wires, Circuit.size]
  | cons g gs ih =>
    simp only [Circuit.wires, Circuit.size, List.foldl_cons, List.length_cons] at *
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem remapFold (overflow : Nat) (gs : List Gate) (xs : List Bool)
    (h : xs.length + gs.length ≤ overflow) :
    (Circuit.mk gs 0).wires (false :: xs) =
      false :: (Circuit.mk (gs.map (gateMap overflow)) 0).wires xs := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    let v := (gateMap overflow g).op.eval
      ((gateMap overflow g).inputs.map fun i => xs.getD i false)
    have hxs : xs.length ≤ overflow := by
      simp only [List.length_cons] at h
      omega
    have gateEq : g.op.eval (g.inputs.map fun i => (false :: xs).getD i false) = v := by
      simp only [v, gateMap, List.map_map, Function.comp_def, getD_remap hxs]
    simp only [Circuit.wires, List.map_cons, List.foldl_cons, gateEq, List.cons_append]
    apply ih
    simp only [List.length_cons, List.length_append, List.length_nil] at *
    omega

private theorem restrict_size (C : Circuit) : (restrictFirst C).size = C.size := by
  simp [restrictFirst, Circuit.size]

private theorem restrict_fan (C : Circuit) (hC : FanInTwo C) :
    FanInTwo (restrictFirst C) := by
  intro g hg
  change g ∈ C.gates.map (gateMap (4 + C.size)) at hg
  rcases List.mem_map.mp hg with ⟨a, ha, rfl⟩
  simpa [gateMap] using hC a ha

private theorem restrict_eval (C : Circuit) (xs : List Bool) (hx : xs.length = 4) :
    (restrictFirst C).eval xs = C.eval (false :: xs) := by
  have hfold : C.wires (false :: xs) = false :: (restrictFirst C).wires xs :=
    remapFold (4 + C.size) C.gates xs (by simp [Circuit.size, hx])
  have hw : ((restrictFirst C).wires xs).length ≤ 4 + C.size := by
    rw [wireLength, restrict_size, hx]
  unfold Circuit.eval
  rw [hfold, getD_remap hw]
  rfl

private theorem rowsBound : ∀ r ∈ rows, r < 2 ^ 4 := by
  have checked : rows.all (fun r => decide (r < 2 ^ 4)) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr)

private theorem rowPair (r : Nat) (hr : r ∈ rows) :
    ∃ i j : Fin 5,
      false :: (List.ofFn fun k : Fin 4 => r.testBit k.val) =
        (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) ∧
      (17043551 : Nat).testBit (5 * min i.val j.val + max i.val j.val) = target r := by
  have checked : rows.all (fun q => decide (∃ i j : Fin 5,
      false :: (List.ofFn fun k : Fin 4 => q.testBit k.val) =
        (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) ∧
      (17043551 : Nat).testBit (5 * min i.val j.val + max i.val j.val) = target q)) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r hr)

theorem finish (hU : ¬ FormulaSat (LinkN.enc2 4 7 target rows)) :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 7 ∧ ∀ i j : Fin 5,
        C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) =
          (17043551 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, hFan, hCap, hEval⟩
  have ev (r : Nat) (hr : r ∈ rows) :
      (restrictFirst C).eval (List.ofFn fun k : Fin 4 => r.testBit k.val) = target r := by
    rcases rowPair r hr with ⟨i, j, hrow, hout⟩
    rw [restrict_eval C _ (by simp), hrow, hEval i j, hout]
  have lower := PromiseN.promiseN_lower 4 7 target rows rowsBound hU
    (restrictFirst C) (restrict_fan C hFan) ev
  rw [restrict_size] at lower
  exact (Nat.not_succ_le_self 7) (lower.trans hCap)

end PEqualNP.Outside.L_meta_61133
