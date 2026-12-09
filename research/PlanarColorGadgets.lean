import Mathlib

namespace PEqualNP.Research.PlanarColorGadgets

def Proper {n : ℕ} (edges : List (Fin n × Fin n)) (color : Fin n → Fin 3) : Prop :=
  ∀ e ∈ edges, color e.1 ≠ color e.2

def crossEdges : List (Fin 13 × Fin 13) :=
  [(0, 4), (4, 1), (1, 6), (6, 2), (2, 12), (12, 3), (3, 10), (10, 0),
    (0, 7), (1, 5), (2, 9), (3, 11), (4, 5), (6, 9), (10, 7), (12, 11),
    (5, 7), (7, 11), (11, 9), (9, 5), (8, 5), (8, 7), (8, 9), (8, 11)]

def splitEdges : List (Fin 8 × Fin 8) :=
  [(0, 3), (3, 1), (1, 4), (4, 2), (2, 6), (6, 5), (5, 0),
    (3, 5), (4, 6), (7, 3), (7, 4), (7, 5), (7, 6)]

private theorem third_unique (a b x y : Fin 3) (ab : a ≠ b)
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) : x = y := by
  omega

private theorem no_four_colors (a b c u : Fin 3) (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) : False := by
  omega

private theorem choose_other_pair (x : Fin 3) :
    ∃ a b : Fin 3, a ≠ b ∧ a ≠ x ∧ b ≠ x := by
  fin_cases x <;> decide

private theorem choose_third (x y : Fin 3) :
    x ≠ y → ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

theorem cross_forces_equal {c : Fin 13 → Fin 3} (h : Proper crossEdges c) :
    c 0 = c 2 ∧ c 1 = c 3 := by
  have e (u v : Fin 13) (hm : (u, v) ∈ crossEdges) := h (u, v) hm
  have h57 := e 5 7 (by decide)
  have h58 := (e 8 5 (by decide)).symm
  have h78 := (e 8 7 (by decide)).symm
  have h511 : c 5 = c 11 :=
    third_unique (c 7) (c 8) (c 5) (c 11) h78 h57 h58
      (e 7 11 (by decide)).symm (e 8 11 (by decide)).symm
  have h79 : c 7 = c 9 :=
    third_unique (c 5) (c 8) (c 7) (c 9) h58 h57.symm h78
      (e 9 5 (by decide)) (e 8 9 (by decide)).symm
  have x_notB := e 0 7 (by decide)
  have xr_notB : c 2 ≠ c 7 := h79 ▸ e 2 9 (by decide)
  have y_notA := e 1 5 (by decide)
  have yr_notA : c 3 ≠ c 5 := h511 ▸ e 3 11 (by decide)
  have x_y (hx : c 0 = c 8) : c 1 = c 8 := by
    by_contra hy
    have hyB := third_unique (c 5) (c 8) (c 1) (c 7) h58 y_notA hy h57.symm h78
    exact no_four_colors (c 5) (c 7) (c 8) (c 4) h57 h58 h78
      (e 4 5 (by decide)) (hyB ▸ e 4 1 (by decide)) (hx ▸ (e 0 4 (by decide)).symm)
  have y_xr (hy : c 1 = c 8) : c 2 = c 8 := by
    by_contra hxr
    have hxrA := third_unique (c 7) (c 8) (c 2) (c 5) h78 xr_notB hxr h57 h58
    exact no_four_colors (c 5) (c 7) (c 8) (c 6) h57 h58 h78
      (hxrA ▸ e 6 2 (by decide)) (h79 ▸ e 6 9 (by decide)) (hy ▸ (e 1 6 (by decide)).symm)
  have xr_yr (hxr : c 2 = c 8) : c 3 = c 8 := by
    by_contra hyr
    have hyrB := third_unique (c 5) (c 8) (c 3) (c 7) h58 yr_notA hyr h57.symm h78
    exact no_four_colors (c 5) (c 7) (c 8) (c 12) h57 h58 h78
      (h511 ▸ e 12 11 (by decide)) (hyrB ▸ e 12 3 (by decide))
      (hxr ▸ (e 2 12 (by decide)).symm)
  have yr_x (hyr : c 3 = c 8) : c 0 = c 8 := by
    by_contra hx
    have hxA := third_unique (c 7) (c 8) (c 0) (c 5) h78 x_notB hx h57 h58
    exact no_four_colors (c 5) (c 7) (c 8) (c 10) h57 h58 h78
      (hxA ▸ e 10 0 (by decide)) (e 10 7 (by decide)) (hyr ▸ (e 3 10 (by decide)).symm)
  by_cases hx : c 0 = c 8
  · have hy := x_y hx
    have hxr := y_xr hy
    exact ⟨hx.trans hxr.symm, hy.trans (xr_yr hxr).symm⟩
  · have hyr : c 3 ≠ c 8 := fun h' => hx (yr_x h')
    have hxr : c 2 ≠ c 8 := fun h' => hyr (xr_yr h')
    have hy : c 1 ≠ c 8 := fun h' => hxr (y_xr h')
    exact ⟨third_unique (c 7) (c 8) (c 0) (c 2) h78 x_notB hx xr_notB hxr,
      third_unique (c 5) (c 8) (c 1) (c 3) h58 y_notA hy yr_notA hyr⟩

theorem cross_extension (x y : Fin 3) :
    ∃ c : Fin 13 → Fin 3, Proper crossEdges c ∧
      c 0 = x ∧ c 1 = y ∧ c 2 = x ∧ c 3 = y := by
  by_cases hxy : x = y
  · subst y
    obtain ⟨a, b, hab, hax, hbx⟩ := choose_other_pair x
    let c : Fin 13 → Fin 3 := ![x, x, x, x, b, a, a, b, x, b, a, a, b]
    refine ⟨c, ?_, rfl, rfl, rfl, rfl⟩
    simp [Proper, crossEdges, c, hab, hab.symm, hax, hax.symm, hbx, hbx.symm]
  · obtain ⟨z, hzx, hzy⟩ := choose_third x y hxy
    have hyx : y ≠ x := Ne.symm hxy
    let c : Fin 13 → Fin 3 := ![x, y, x, y, z, x, z, y, z, y, z, x, z]
    refine ⟨c, ?_, rfl, rfl, rfl, rfl⟩
    simp [Proper, crossEdges, c, hxy, hyx, hzx, hzx.symm, hzy, hzy.symm]

theorem split_forces_equal {c : Fin 8 → Fin 3} (h : Proper splitEdges c) :
    c 0 = c 1 ∧ c 1 = c 2 := by
  have e (u v : Fin 8) (hm : (u, v) ∈ splitEdges) := h (u, v) hm
  have h57 := (e 7 5 (by decide)).symm
  have h35 := e 3 5 (by decide)
  have h37 := (e 7 3 (by decide)).symm
  have h36 : c 3 = c 6 := third_unique (c 5) (c 7) (c 3) (c 6) h57 h35 h37
    (e 6 5 (by decide)) (e 7 6 (by decide)).symm
  have h45 : c 4 = c 5 := third_unique (c 6) (c 7) (c 4) (c 5)
    (e 7 6 (by decide)).symm (e 4 6 (by decide)) (e 7 4 (by decide)).symm
    (e 6 5 (by decide)).symm h57
  have hz0 : c 0 = c 7 := third_unique (c 3) (c 5) (c 0) (c 7) h35
    (e 0 3 (by decide)) (e 5 0 (by decide)).symm h37.symm h57.symm
  have hz1 : c 1 = c 7 := third_unique (c 3) (c 5) (c 1) (c 7) h35
    (e 3 1 (by decide)).symm (h45 ▸ e 1 4 (by decide)) h37.symm h57.symm
  have hz2 : c 2 = c 7 := third_unique (c 3) (c 5) (c 2) (c 7) h35
    (h36 ▸ e 2 6 (by decide)) (h45 ▸ (e 4 2 (by decide)).symm) h37.symm h57.symm
  exact ⟨hz0.trans hz1.symm, hz1.trans hz2.symm⟩

theorem split_extension (x : Fin 3) :
    ∃ c : Fin 8 → Fin 3, Proper splitEdges c ∧ c 0 = x ∧ c 1 = x ∧ c 2 = x := by
  obtain ⟨a, b, hab, hax, hbx⟩ := choose_other_pair x
  let c : Fin 8 → Fin 3 := ![x, x, x, a, b, b, a, x]
  refine ⟨c, ?_, rfl, rfl, rfl⟩
  simp [Proper, splitEdges, c, hab, hab.symm, hax, hax.symm, hbx, hbx.symm]

end PEqualNP.Research.PlanarColorGadgets

#print axioms PEqualNP.Research.PlanarColorGadgets.cross_forces_equal
#print axioms PEqualNP.Research.PlanarColorGadgets.cross_extension
#print axioms PEqualNP.Research.PlanarColorGadgets.split_forces_equal
#print axioms PEqualNP.Research.PlanarColorGadgets.split_extension
