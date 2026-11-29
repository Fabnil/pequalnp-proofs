namespace PEqualNP.Outside.L_meta_61162.Classify

open Base Recovery Donor.Co61155Cut

variable {N : Nat} {D E : Finset (Fin N × Fin N)} {U V : Finset (Fin N)}

private theorem holes_le : holes D U V ≤ D.card :=
  Finset.card_le_card Finset.inter_subset_left

private theorem minor_eq_avoid (M : Nat) (hD : Rook D) (equal : U.card = V.card) :
    Observe.minor M D U V = Base.avoid U.card (holes D U V) % M :=
  congrArg (fun a => a % M) (Normalize.minor_avoid hD U V equal)

private theorem minor_zero {M d : Nat} (hD : Rook D) (equal : U.card = V.card)
    (hd : M ∣ d.factorial) (width : holes D U V + d ≤ U.card) : Observe.minor M D U V = 0 := by
  rw [minor_eq_avoid M hD equal]
  exact Nat.dvd_iff_mod_eq_zero.mp (Modular.vanish hd width)

private theorem critical_minor {M d k : Nat} (hD : Rook D) (equal : U.card = V.card)
    (hd : M ∣ d.factorial) (pos : 0 < d) (hmin : ∀ i < d, ¬ M ∣ i.factorial)
    (upper : holes D U V ≤ k) (width : k + d = U.card + 1) :
    Observe.minor M D U V ≠ 0 ↔ holes D U V = k := by
  classical
  constructor
  · intro nonzero
    by_contra unequal
    exact nonzero (minor_zero hD equal hd (by omega))
  · intro total
    rw [minor_eq_avoid M hD equal, total]
    exact fun zero => (Modular.critical hd pos hmin width) (Nat.dvd_iff_mod_eq_zero.mpr zero)

theorem classify (A : Finset (Fin N)) (hD : Rook D) (hE : Rook E)
    (subD : D ⊆ A ×ˢ A) (subE : E ⊆ A ×ˢ A) {r M d : Nat}
    (cardD : D.card = r) (cardE : E.card = r) (hM : 2 ≤ M) (hd : M ∣ d.factorial)
    (hmin : ∀ k < d, ¬ M ∣ k.factorial) (room : r + d ≤ A.card) :
    ((∀ Y, Observe.count A M D Y = Observe.count A M E Y) ↔
      if r + d ≤ A.card + A.card - N then True
      else if A.card + A.card - N = r+d-1 then rows D = rows E ∧ cols D = cols E
      else D = E) ∧
    (r + d ≤ A.card + A.card - N → ∀ Y, Observe.count A M D Y = 0) := by
  classical
  let q := A.card + A.card - N
  have dtwo := Modular.d_ge_two hM hd
  have dpos : 0 < d := by omega
  have upperD (U V : Finset (Fin N)) : holes D U V ≤ r := holes_le.trans cardD.le
  have upperE (U V : Finset (Fin N)) : holes E U V ≤ r := holes_le.trans cardE.le
  have zero (F : Finset (Fin N × Fin N)) (rook : Rook F) (cardF : F.card = r)
      (big : r+d ≤ q) : ∀ Y, Observe.count A M F Y = 0 := by
    apply Observe.observation_zero
    intro U V good
    have upper : holes F U V ≤ r := holes_le.trans cardF.le
    have sub : q ≤ U.card := good.2.2.2
    exact minor_zero rook good.2.2.1 hd (by omega)
  have projections (wide : q ≤ r+d-1)
      (h : ∀ U V, Admissible A A U V → Observe.minor M D U V = Observe.minor M E U V) :
      rows D = rows E ∧ cols D = cols E := by
    apply Recovery.projection_recovery hD hE subD subE cardD cardE dtwo room
    intro U V uA vA uc vc
    have equal := uc.trans vc.symm
    have same := h U V ⟨uA, vA, equal, by omega⟩
    have width : r+d = U.card+1 := by omega
    rw [← critical_minor hD equal hd dpos hmin (upperD U V) width,
      ← critical_minor hE equal hd dpos hmin (upperE U V) width, same]
  refine ⟨?_, zero D hD cardD⟩
  change (∀ Y, Observe.count A M D Y = Observe.count A M E Y) ↔
    if r+d ≤ q then True else if q = r+d-1 then rows D = rows E ∧ cols D = cols E else D = E
  by_cases big : r+d ≤ q
  · rw [ite_eq_left big]
    exact ⟨fun _ => trivial, fun _ Y => (zero D hD cardD big Y).trans (zero E hE cardE big Y).symm⟩
  · rw [ite_eq_right big, Observe.observation_iff A M D E]
    by_cases edge : q = r+d-1
    · rw [ite_eq_left edge]
      constructor
      · exact projections edge.le
      · intro proj U V good
        have equal := good.2.2.1
        have lo : q ≤ U.card := good.2.2.2
        by_cases size : U.card = r+d-1
        · have tests : holes D U V = r ↔ holes E U V = r := by
            calc
              holes D U V = r ↔ rows D ⊆ U ∧ cols D ⊆ V := by
                rw [← cardD, Recovery.holes_eq_total]
              _ ↔ rows E ⊆ U ∧ cols E ⊆ V := by rw [proj.1, proj.2]
              _ ↔ holes E U V = r := by rw [← cardE, Recovery.holes_eq_total]
          by_cases full : holes D U V = r
          · rw [minor_eq_avoid M hD equal, minor_eq_avoid M hE equal, full, tests.mp full]
          · have incomplete : holes E U V ≠ r := fun e => full (tests.mpr e)
            rw [minor_zero hD equal hd (by have := upperD U V; omega),
              minor_zero hE equal hd (by have := upperE U V; omega)]
        · rw [minor_zero hD equal hd (by have := upperD U V; omega),
            minor_zero hE equal hd (by have := upperE U V; omega)]
    · rw [ite_eq_right edge]
      constructor
      · intro equalAll
        have proj := projections (by omega) equalAll
        apply Recovery.placement_recovery hD hE subD cardD cardE dtwo room proj
        intro x hx y hy U V uA vA uc vc keepR keepC missX missY
        have rpos : 0 < r := by
          rw [← cardD, ← Grid.rows_card hD]
          exact Finset.card_pos.mpr ⟨x, hx⟩
        have upper1D : holes D U V ≤ r-1 := by
          rw [Recovery.omission_holes hD hx hy keepR keepC missX missY, cardD]
          split <;> omega
        have upper1E : holes E U V ≤ r-1 := by
          rw [Recovery.omission_holes hE (proj.1 ▸ hx) (proj.2 ▸ hy)
            (proj.1 ▸ keepR) (proj.2 ▸ keepC) missX missY, cardE]
          split <;> omega
        have equal := uc.trans vc.symm
        have same := equalAll U V ⟨uA, vA, equal, by omega⟩
        have width : (r-1)+d = U.card+1 := by omega
        rw [← critical_minor hD equal hd dpos hmin upper1D width,
          ← critical_minor hE equal hd dpos hmin upper1E width, same]
      · rintro rfl U V _
        rfl

end PEqualNP.Outside.L_meta_61162.Classify
