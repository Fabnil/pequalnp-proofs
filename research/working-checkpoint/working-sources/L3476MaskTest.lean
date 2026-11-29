import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic

namespace Refute2003
def input {n : Nat} (X Y : Finset (Fin n)) : Fin (n+n) → Bool :=
  Fin.append (fun p : Fin n => decide (p ∈ X)) (fun l : Fin n => decide (l ∈ Y))
theorem pairMaskLines {n : Nat} (p l : Fin n) :
    (((List.range (n + n)).map fun i => i == p.val || i == n + l.val).zipIdx.map
      fun (b, i) => if decide (n ≤ i) then false else b) = List.ofFn (input {p} ∅) := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add,
    List.getElem_ofFn]
  let j : Fin (n + n) := ⟨i, by simpa using hi⟩
  change (if decide (n ≤ j.val) then false else (j.val == p.val || j.val == n + l.val)) =
    input {p} ∅ j
  refine Fin.addCases ?_ ?_ j
  · intro r
    have different : r.val ≠ n + l.val := by
      have bound := r.isLt
      omega
    simp [input, Fin.append_left, Nat.not_le_of_lt r.isLt, different,
      Bool.beq_eq_decide_eq, Fin.ext_iff]
  · intro r
    rw [input, Fin.append_right, Fin.val_natAdd]
    simp

theorem pairMaskPoints {n : Nat} (p l : Fin n) :
    (((List.range (n + n)).map fun i => i == p.val || i == n + l.val).zipIdx.map
      fun (b, i) => if decide (i < n) then false else b) = List.ofFn (input ∅ {l}) := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add,
    List.getElem_ofFn]
  let j : Fin (n + n) := ⟨i, by simpa using hi⟩
  change (if decide (j.val < n) then false else (j.val == p.val || j.val == n + l.val)) =
    input ∅ {l} j
  refine Fin.addCases ?_ ?_ j
  · intro r
    simp [input, Fin.append_left, r.isLt]
  · intro r
    have different : n + r.val ≠ p.val := by
      have bound := p.isLt
      omega
    rw [input, Fin.append_right, Fin.val_natAdd]
    simp [different, Bool.beq_eq_decide_eq, Fin.ext_iff]

#print axioms pairMaskLines
#print axioms pairMaskPoints
end Refute2003
