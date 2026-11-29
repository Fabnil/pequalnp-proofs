import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit

namespace PnpResearch.CircuitRemap

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

/-- Move a raw input by `φ` and translate all gate indices by the changed input width. -/
def remapWire {m n : ℕ} (φ : Fin m → Fin n) (i : ℕ) : ℕ :=
  if h : i < m then (φ ⟨i, h⟩).val else n + (i - m)

private def remapGate {m n : ℕ} (φ : Fin m → Fin n) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (remapWire φ)⟩

def remapTerm {m n : ℕ} (C : Circuit) (φ : Fin m → Fin n) : Circuit :=
  ⟨C.gates.map (remapGate φ), remapWire φ C.output⟩

@[simp] theorem remap_size {m n : ℕ} (C : Circuit) (φ : Fin m → Fin n) :
    (remapTerm C φ).size = C.size := by
  simp [remapTerm, Circuit.size]

theorem remap_mono {m n : ℕ} (C : Circuit) (φ : Fin m → Fin n) (mono : Monotone2 C) :
    Monotone2 (remapTerm C φ) := by
  intro g hg
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
  simpa [remapGate] using mono h hh

theorem remapWire_in_range {m n : ℕ} (φ : Fin m → Fin n) (i k : ℕ) :
    remapWire φ i < n + k ↔ i < m + k := by
  by_cases h : i < m
  · have hφ := (φ ⟨i, h⟩).isLt
    simp only [remapWire, dite_eq_left h]
    omega
  · simp only [remapWire, dite_eq_right h]
    omega

theorem remap_readsBack {m n : ℕ} (C : Circuit) (φ : Fin m → Fin n) (h : ReadsBack m C) :
    ReadsBack n (remapTerm C φ) := by
  intro j hj i hi
  have hjC : j < C.gates.length := by simpa [remapTerm] using hj
  unfold gateAt at hi
  rw [List.getD_eq_getElem _ _ hj] at hi
  simp only [remapTerm, List.getElem_map, remapGate, List.mem_map] at hi
  obtain ⟨a, ha, rfl⟩ := hi
  apply (remapWire_in_range φ a j).mpr
  apply h j hjC a
  unfold gateAt
  rwa [List.getD_eq_getElem _ _ hjC]

-- The fold invariant specializes the accepted L_meta_8409_aux.step and .main.
private theorem append_values {m n : ℕ} (φ : Fin m → Fin n) (k : ℕ)
    (old new : List Bool) (ha : old.length = m + k) (hb : new.length = n + k)
    (equal : ∀ i, new.getD (remapWire φ i) false = old.getD i false) (v : Bool) (i : ℕ) :
    (new ++ [v]).getD (remapWire φ i) false = (old ++ [v]).getD i false := by
  have range : remapWire φ i < new.length ↔ i < old.length := by
    simpa only [ha, hb] using remapWire_in_range φ i k
  by_cases hi : i < old.length
  · rw [List.getD_append _ _ _ _ (range.mpr hi), List.getD_append _ _ _ _ hi]
    exact equal i
  · have hj : new.length ≤ remapWire φ i := Nat.le_of_not_gt fun hj => hi (range.mp hj)
    have hnot : ¬ i < m := by omega
    have offset : remapWire φ i - new.length = i - old.length := by
      simp only [remapWire, dite_eq_right hnot]
      omega
    rw [List.getD_append_right _ _ _ _ hj, List.getD_append_right _ _ _ _ (Nat.le_of_not_gt hi),
      offset]

private def extend (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem fold_values {m n : ℕ} (φ : Fin m → Fin n) (gs : List Gate) :
    ∀ (old new : List Bool) (k : ℕ), old.length = m + k → new.length = n + k →
      (∀ i, new.getD (remapWire φ i) false = old.getD i false) → ∀ i,
      ((gs.map (remapGate φ)).foldl extend new).getD (remapWire φ i) false =
        (gs.foldl extend old).getD i false := by
  induction gs with
  | nil => intro old new k _ _ agree i; exact agree i
  | cons g gs ih =>
    intro old new k ha hb agree i
    simp only [List.map_cons, List.foldl_cons]
    let v := g.op.eval (g.inputs.map fun j => old.getD j false)
    have append_new : extend new (remapGate φ g) = new ++ [v] := by
      simp only [extend, remapGate, List.map_map, Function.comp_def, agree, v]
    change ((gs.map (remapGate φ)).foldl extend (extend new (remapGate φ g))).getD
          (remapWire φ i) false =
        (gs.foldl extend (old ++ [v])).getD i false
    rw [append_new]
    exact ih _ _ (k + 1) (by simp [ha, Nat.add_assoc]) (by simp [hb, Nat.add_assoc])
      (append_values φ k old new ha hb agree v) i

/-- The values of every remapped wire agree, including absent wires that read as false. -/
theorem remap_wires {m n : ℕ} (C : Circuit) (φ : Fin m → Fin n) (x : Fin n → Bool) (i : ℕ) :
    ((remapTerm C φ).wires (List.ofFn x)).getD (remapWire φ i) false =
      (C.wires (List.ofFn fun a => x (φ a))).getD i false := by
  have start (j : ℕ) : (List.ofFn x).getD (remapWire φ j) false =
      (List.ofFn fun a => x (φ a)).getD j false := by
    by_cases hj : j < m
    · simp [remapWire, hj, List.getD_eq_getElem?_getD]
    · simp only [remapWire, dite_eq_right hj]
      rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
  exact fold_values φ C.gates _ _ 0 (by simp) (by simp) start i

theorem remap_eval {m n : ℕ} (C : Circuit) (φ : Fin m → Fin n) (x : Fin n → Bool) :
    (remapTerm C φ).eval (List.ofFn x) = C.eval (List.ofFn fun i => x (φ i)) :=
  remap_wires C φ x C.output

end PnpResearch.CircuitRemap
