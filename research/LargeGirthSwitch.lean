import CubicMooreBound

namespace PEqualNP.Outside.L_meta_61145

open scoped ENat

private theorem colored_cubic {s : ℕ} (G : SimpleGraph (Fin s ⊕ Fin s))
    (e : Fin 3 → Equiv.Perm (Fin s))
    (adj : ∀ u v, G.Adj u v ↔ SwitchConstruction.Component.Colored e u v)
    (distinct : ∀ x, Function.Injective (fun i => e i x)) :
    ∀ u, (G.neighborSet u).ncard = 3 := by
  rintro (x | y)
  · let neighbor (i : Fin 3) : Fin s ⊕ Fin s := Sum.inr (e i x)
    have range : G.neighborSet (Sum.inl x) = Set.range neighbor := by
      ext u
      change G.Adj (Sum.inl x) u ↔ u ∈ Set.range neighbor
      rw [adj]
      constructor
      · rintro ⟨a, i, ⟨left, right⟩ | ⟨_, impossible⟩⟩
        · have same := Sum.inl.inj left
          subst a
          exact ⟨i, right.symm⟩
        · cases impossible
      · rintro ⟨i, rfl⟩
        exact ⟨x, i, Or.inl ⟨rfl, rfl⟩⟩
    have injective : Function.Injective neighbor := by
      intro i j eq
      exact distinct x (Sum.inr.inj eq)
    rw [range, Set.ncard_range_of_injective injective, Nat.card_fin]
  · let neighbor (i : Fin 3) : Fin s ⊕ Fin s := Sum.inl ((e i).symm y)
    have range : G.neighborSet (Sum.inr y) = Set.range neighbor := by
      ext u
      change G.Adj (Sum.inr y) u ↔ u ∈ Set.range neighbor
      rw [adj]
      constructor
      · rintro ⟨a, i, ⟨impossible, _⟩ | ⟨left, right⟩⟩
        · cases impossible
        · have same : y = e i a := Sum.inr.inj right
          refine ⟨i, ?_⟩
          change Sum.inl ((e i).symm y) = u
          rw [same, Equiv.symm_apply_apply]
          exact left.symm
      · rintro ⟨i, rfl⟩
        exact ⟨(e i).symm y, i,
          Or.inr ⟨rfl, congrArg Sum.inr ((e i).apply_symm_apply y).symm⟩⟩
    have injective : Function.Injective neighbor := by
      intro i j eq
      have same : (e i).symm y = (e j).symm y := Sum.inl.inj eq
      apply distinct ((e i).symm y)
      calc
        e i ((e i).symm y) = y := (e i).apply_symm_apply y
        _ = e j ((e i).symm y) := by rw [same, Equiv.apply_symm_apply]
    rw [range, Set.ncard_range_of_injective injective, Nat.card_fin]

/-- The colored graph used by the L-meta-61145 construction has enough vertices
for each of the resulting switch modes to have size at least `2^r`. -/
theorem switch_exists_with_moore (r : ℕ) (rPos : 0 < r) :
    ∃ s : ℕ, 2^r ≤ s ∧ s ≤ 8*2^(2*r) ∧ Nonempty (Switch (2*r) s) := by
  classical
  have cutoff : 2 ≤ 2*r := by omega
  obtain ⟨s, hs, cap, G, e, girth, connected, adj, distinct⟩ :=
    SwitchConstruction.Transfer.model (2*r) cutoff
  let _ : Nonempty (Fin s ⊕ Fin s) := ⟨Sum.inl ⟨0, hs⟩⟩
  have moore := PEqualNP.GirthDistance.moore_bound G (colored_cubic G e adj distinct) r girth
  have lower : 2^r ≤ s := by
    simp only [Fintype.card_sum, Fintype.card_fin] at moore
    have power : 2 ≤ 2^r := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ r by omega)
    omega
  obtain ⟨b, p, q, disjoint, partition, range, degree, ports⟩ :=
    SwitchConstruction.Board.exact_counts hs e distinct
  refine ⟨s, lower, cap, ⟨{
    board := SwitchConstruction.Board.B e
    passive := SwitchConstruction.Board.P
    active := SwitchConstruction.Board.Q e
    card_board := b
    card_passive := p
    card_active := q
    partition := by
      ext t
      rw [← partition]
      simp
    disjoint := disjoint
    in_range := range
    degrees := degree
    exact_modes := SwitchConstruction.Spectrum.exact_iff_raw hs e distinct connected adj
    port_counts := ports
    long := SwitchConstruction.Geometry.long hs e distinct adj girth
    far := SwitchConstruction.Geometry.far hs e distinct adj girth
  }⟩⟩

end PEqualNP.Outside.L_meta_61145
