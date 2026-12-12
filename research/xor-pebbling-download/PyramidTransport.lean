import Mathlib

/-! Legal paths and the shared top fork in a finite triangular pyramid. -/

namespace PyramidTransport

abbrev Pos := ℕ × ℕ

def Fits (H : ℕ) (v : Pos) : Prop := v.1 + v.2 ≤ H

/-- A child one row up reads the same-index and next-index parents. -/
def Edge (H : ℕ) (u v : Pos) : Prop :=
  Fits H u ∧ Fits H v ∧ u.1 + 1 = v.1 ∧ (u.2 = v.2 ∨ u.2 = v.2 + 1)

/-- Move left until the target column is reached, then keep the column. -/
def pathColumn (start target s : ℕ) : ℕ := max target (start - s)

def pathAt (startRow startCol targetCol s : ℕ) : Pos :=
  (startRow + s, pathColumn startCol targetCol s)

theorem path_begin {r j k : ℕ} (h : k ≤ j) : pathAt r j k 0 = (r, j) := by
  simp [pathAt, pathColumn, max_eq_right h]

theorem path_end {r j k len : ℕ} (h : j ≤ k + len) : pathAt r j k len = (r + len, k) := by
  have hcol : j - len ≤ k := by omega
  simp [pathAt, pathColumn, max_eq_left hcol]

theorem path_columns_adjacent (j k s : ℕ) :
    pathColumn j k (s + 1) ≤ pathColumn j k s ∧ pathColumn j k s ≤ pathColumn j k (s + 1) + 1 := by
  unfold pathColumn
  omega

theorem path_at_fits {H r j k len s : ℕ} (start : Fits H (r, j))
    (finish : Fits H (r + len, k)) (hs : s ≤ len) : Fits H (pathAt r j k s) := by
  change r + j ≤ H at start
  change r + len + k ≤ H at finish
  change r + s + max k (j - s) ≤ H
  omega

theorem path_at_edge {H r j k len s : ℕ} (start : Fits H (r, j))
    (finish : Fits H (r + len, k)) (hs : s < len) :
    Edge H (pathAt r j k s) (pathAt r j k (s + 1)) := by
  refine ⟨path_at_fits start finish (by omega), path_at_fits start finish (by omega), ?_, ?_⟩
  · simp [pathAt, Nat.add_assoc]
  · have h := path_columns_adjacent j k s
    change pathColumn j k s = pathColumn j k (s + 1) ∨
      pathColumn j k s = pathColumn j k (s + 1) + 1
    omega

theorem reaches_along_path {H r j k len : ℕ} (start : Fits H (r, j))
    (finish : Fits H (r + len, k)) (hk : k ≤ j) (hj : j ≤ k + len) :
    Relation.ReflTransGen (Edge H) (r, j) (r + len, k) := by
  have path : ∀ s ≤ len, Relation.ReflTransGen (Edge H) (r, j) (pathAt r j k s) := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [path_begin hk]
    | succ s ih =>
      intro hs
      exact (ih (by omega)).tail (path_at_edge start finish (by omega))
  simpa only [path_end hj] using path len le_rfl

/-- The cone of the extreme left source consists of column zero. -/
theorem left_cone_iff (H : ℕ) (v : Pos) :
    Relation.ReflTransGen (Edge H) (0, 0) v ↔ v.2 = 0 ∧ Fits H v := by
  constructor
  · intro path
    induction path with
    | refl => simp [Fits]
    | tail _ edge ih =>
      refine ⟨?_, edge.2.1⟩
      have col := edge.2.2.2
      rcases col with h | h <;> omega
  · rcases v with ⟨r, i⟩
    rintro ⟨hi, fit⟩
    change i = 0 at hi
    subst i
    simpa only [Nat.zero_add] using reaches_along_path (r := 0) (j := 0) (k := 0)
      (len := r) (by simp [Fits]) (by simpa only [Nat.zero_add] using fit) (by simp) (by simp)

/-- All the early inputs at columns `2..V+1` can reach either of the two
exterior endpoints in row `H-2`. -/
theorem input_reaches_exterior_target {H t0 V j k : ℕ} (room : t0 + V + 2 ≤ H)
    (hj0 : 2 ≤ j) (hj1 : j ≤ V + 1) (hk0 : 1 ≤ k) (hk1 : k ≤ 2) :
    Relation.ReflTransGen (Edge H) (t0, j) (H - 2, k) := by
  let len := H - 2 - t0
  have hr : t0 + len = H - 2 := by dsimp [len]; omega
  have start : Fits H (t0, j) := by change t0 + j ≤ H; omega
  have finish : Fits H (t0 + len, k) := by change t0 + len + k ≤ H; omega
  have span : j ≤ k + len := by dsimp [len]; omega
  simpa only [hr] using reaches_along_path start finish (by omega) span

/-- Each selected edge is legal and both parents lie outside the guard cone.
The coordinates depend only on the input column, target column and row. -/
theorem exterior_path_step {H t0 V j k s : ℕ} (room : t0 + V + 2 ≤ H)
    (hj : j ≤ V + 1) (hk0 : 1 ≤ k) (hk1 : k ≤ 2) (hs : s < H - 2 - t0) :
    let child := pathAt t0 j k (s + 1)
    Edge H (pathAt t0 j k s) child ∧
      Fits H (t0 + s, child.2) ∧ Fits H (t0 + s, child.2 + 1) ∧
      ¬ Relation.ReflTransGen (Edge H) (0, 0) (t0 + s, child.2) ∧
      ¬ Relation.ReflTransGen (Edge H) (0, 0) (t0 + s, child.2 + 1) := by
  intro child
  have start : Fits H (t0, j) := by change t0 + j ≤ H; omega
  have finish : Fits H (t0 + (H - 2 - t0), k) := by change t0 + (H - 2 - t0) + k ≤ H; omega
  have edge := path_at_edge start finish hs
  have childFits : Fits H child := edge.2.1
  change t0 + (s + 1) + child.2 ≤ H at childFits
  have outside : 1 ≤ child.2 := by change 1 ≤ max k (j - (s + 1)); omega
  refine ⟨edge, ?_, ?_, ?_, ?_⟩
  · change t0 + s + child.2 ≤ H
    omega
  · change t0 + s + (child.2 + 1) ≤ H
    omega
  · intro h
    have hc := ((left_cone_iff H _).mp h).1
    omega
  · intro h
    have hc := ((left_cone_iff H _).mp h).1
    omega

/-- Both top gates and the final sink are actual vertices of the pyramid. -/
theorem final_fork {H : ℕ} (hH : 2 ≤ H) :
    Edge H (H - 2, 0) (H - 1, 0) ∧ Edge H (H - 2, 1) (H - 1, 0) ∧
    Edge H (H - 2, 1) (H - 1, 1) ∧ Edge H (H - 2, 2) (H - 1, 1) ∧
    Edge H (H - 1, 0) (H, 0) ∧ Edge H (H - 1, 1) (H, 0) := by
  simp [Edge, Fits]; omega

end PyramidTransport
