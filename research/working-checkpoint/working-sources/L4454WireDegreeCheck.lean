import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_4454

def planeEdges {n : Nat} (S : Fin n → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 ∈ S e.2)

theorem mem_planeEdges {n : Nat} (S : Fin n → Finset (Fin n)) (e : Fin n × Fin n) :
    e ∈ planeEdges S ↔ e.1 ∈ S e.2 := by
  simp [planeEdges]

private theorem planePointWire_ne_lineWire {n : Nat} (p l : Fin n) :
    Fin.castAdd n p ≠ Fin.natAdd n l := by
  intro eq
  have values := congrArg Fin.val eq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at values
  have bound := p.isLt
  omega

private theorem planeLineWire_injective (n : Nat) : Function.Injective (@Fin.natAdd n n) := by
  intro i j eq
  have values := congrArg Fin.val eq
  simp only [Fin.val_natAdd] at values
  exact Fin.ext (Nat.add_left_cancel values)

theorem planeWireDegree {q n : Nat} (S : Fin n → Finset (Fin n))
    (points : ∀ p : Fin n, (Finset.univ.filter (fun l => p ∈ S l)).card = q + 1)
    (lines : ∀ l : Fin n, (S l).card = q + 1) (i : Fin (n + n)) :
    ((planeEdges S).filter (fun e => i = Fin.castAdd n e.1 ∨ i = Fin.natAdd n e.2)).card = q + 1 := by
  refine Fin.addCases ?_ ?_ i
  · intro p
    have fiber : (planeEdges S).filter
        (fun e => Fin.castAdd n p = Fin.castAdd n e.1 ∨ Fin.castAdd n p = Fin.natAdd n e.2) =
        (Finset.univ.filter (fun l => p ∈ S l)).image (fun l => (p, l)) := by
      ext e
      constructor
      · rcases e with ⟨r, l⟩
        intro he
        obtain ⟨edge, wire⟩ := Finset.mem_filter.mp he
        have same : p = r := Fin.castAdd_injective n n (wire.resolve_right (planePointWire_ne_lineWire p l))
        subst r
        exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_planeEdges S _).mp edge⟩, rfl⟩
      · intro he
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_filter.mpr ⟨(mem_planeEdges S _).mpr (Finset.mem_filter.mp hl).2, Or.inl rfl⟩
    rw [fiber, Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e), points p]
  · intro l
    have fiber : (planeEdges S).filter
        (fun e => Fin.natAdd n l = Fin.castAdd n e.1 ∨ Fin.natAdd n l = Fin.natAdd n e.2) =
        (S l).image (fun p => (p, l)) := by
      ext e
      constructor
      · rcases e with ⟨p, k⟩
        intro he
        obtain ⟨edge, wire⟩ := Finset.mem_filter.mp he
        have same : l = k := planeLineWire_injective n (wire.resolve_left (planePointWire_ne_lineWire p l).symm)
        subst k
        exact Finset.mem_image.mpr ⟨p, (mem_planeEdges S _).mp edge, rfl⟩
      · intro he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_filter.mpr ⟨(mem_planeEdges S _).mpr hp, Or.inr rfl⟩
    rw [fiber, Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e), lines l]

end PEqualNP.Outside.L_meta_4454
