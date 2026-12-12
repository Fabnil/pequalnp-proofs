import PyramidTransport

/-! Two square banks of exterior origins in a linear-size triangular pyramid. -/

namespace PyramidPacking

open PyramidTransport

def height (b : ℕ) : ℕ := 8 * b + 4

def early (b : ℕ) (index : Fin b × Fin b) : Pos :=
  (index.1.val, 3 * b + 2 + index.2.val)

def late (b : ℕ) (index : Fin b × Fin b) : Pos :=
  (5 * b + index.1.val, b + 2 + index.2.val)

theorem early_injective (b : ℕ) : Function.Injective (early b) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hr := congrArg Prod.fst h
  have hc := congrArg Prod.snd h
  change i.val = i'.val at hr
  change 3 * b + 2 + j.val = 3 * b + 2 + j'.val at hc
  exact Prod.ext (Fin.ext hr) (Fin.ext (Nat.add_left_cancel hc))

theorem late_injective (b : ℕ) : Function.Injective (late b) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hr := congrArg Prod.fst h
  have hc := congrArg Prod.snd h
  change 5 * b + i.val = 5 * b + i'.val at hr
  change b + 2 + j.val = b + 2 + j'.val at hc
  exact Prod.ext (Fin.ext (Nat.add_left_cancel hr)) (Fin.ext (Nat.add_left_cancel hc))

theorem banks_disjoint (b : ℕ) (i j : Fin b × Fin b) : early b i ≠ late b j := by
  intro h
  have hr := congrArg Prod.fst h
  have hi := i.1.isLt
  change i.1.val = 5 * b + j.1.val at hr
  omega

theorem early_fits (b : ℕ) (i : Fin b × Fin b) : Fits (height b) (early b i) := by
  have hr := i.1.isLt
  have hc := i.2.isLt
  simp only [Fits, height, early]
  omega

theorem late_fits (b : ℕ) (i : Fin b × Fin b) : Fits (height b) (late b i) := by
  have hr := i.1.isLt
  have hc := i.2.isLt
  simp only [Fits, height, late]
  omega

def ExteriorEdge (H : ℕ) (u v : Pos) : Prop := Edge H u v ∧
    Fits H (u.1, v.2) ∧ Fits H (u.1, v.2 + 1) ∧
    ¬ Relation.ReflTransGen (Edge H) (0, 0) (u.1, v.2) ∧
    ¬ Relation.ReflTransGen (Edge H) (0, 0) (u.1, v.2 + 1)

private theorem exterior_edge {H : ℕ} {u v : Pos} (he : Edge H u v) (hcol : 1 ≤ v.2) :
    ExteriorEdge H u v := by
  have hfits : v.1 + v.2 ≤ H := he.2.1
  have hrow := he.2.2.1
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · change u.1 + v.2 ≤ H
    omega
  · change u.1 + (v.2 + 1) ≤ H
    omega
  · intro h
    have hz : v.2 = 0 := ((left_cone_iff H _).mp h).1
    omega
  · intro h
    have hz : v.2 + 1 = 0 := ((left_cone_iff H _).mp h).1
    omega

theorem reaches_exterior_path {H : ℕ} {u v : Pos} (hstart : Fits H u) (hfinish : Fits H v)
    (hr : u.1 ≤ v.1) (hc : v.2 ≤ u.2) (hspan : u.1 + u.2 ≤ v.1 + v.2) (hout : 1 ≤ v.2) :
    Relation.ReflTransGen (ExteriorEdge H) u v := by
  obtain ⟨r, j⟩ := u
  obtain ⟨r', k⟩ := v
  let len := r' - r
  have hrow : r + len = r' := by dsimp [len]; omega
  have hend : Fits H (r + len, k) := by simpa only [hrow] using hfinish
  have hreach (s : ℕ) (hs : s ≤ len) :
      Relation.ReflTransGen (ExteriorEdge H) (r, j) (pathAt r j k s) := by
    induction s with
    | zero => rw [path_begin hc]
    | succ s ih =>
      have hs' : s < len := hs
      have he := path_at_edge hstart hend hs'
      refine (ih (by omega)).tail (exterior_edge he ?_)
      change 1 ≤ max k (j - (s + 1))
      omega
  have hlength : j ≤ k + len := by dsimp [len]; omega
  simpa only [path_end hlength, hrow] using hreach len le_rfl

theorem early_reaches_late (b : ℕ) (i j : Fin b × Fin b) :
    Relation.ReflTransGen (ExteriorEdge (height b)) (early b i) (late b j) := by
  have hi₁ := i.1.isLt
  have hi₂ := i.2.isLt
  have hj₂ := j.2.isLt
  apply reaches_exterior_path (early_fits b i) (late_fits b j) <;>
    simp only [early, late] <;> omega

theorem early_reaches_final (b : ℕ) (i : Fin b × Fin b) {k : ℕ} (hk₀ : 1 ≤ k) (hk₁ : k ≤ 2) :
    Relation.ReflTransGen (ExteriorEdge (height b)) (early b i) (height b - 2, k) := by
  have hi₁ := i.1.isLt
  have hi₂ := i.2.isLt
  apply reaches_exterior_path (early_fits b i) <;>
    simp only [early, height, Fits] <;> omega

theorem late_reaches_final (b : ℕ) (i : Fin b × Fin b) {k : ℕ} (hk₀ : 1 ≤ k) (hk₁ : k ≤ 2) :
    Relation.ReflTransGen (ExteriorEdge (height b)) (late b i) (height b - 2, k) := by
  have hi₁ := i.1.isLt
  have hi₂ := i.2.isLt
  apply reaches_exterior_path (late_fits b i) <;>
    simp only [late, height, Fits] <;> omega

#print axioms early_injective
#print axioms late_injective
#print axioms banks_disjoint
#print axioms early_reaches_late
#print axioms early_reaches_final
#print axioms late_reaches_final

end PyramidPacking
