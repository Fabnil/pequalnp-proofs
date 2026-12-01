import IndexedCutReadout
import Mathlib.Data.Finset.Card

namespace PEqualNP.ResolutionCover.SliceComparator.FirstNotCapacity

def bitCount {n : ℕ} (b : Bool) (x : LayeredWord n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun j => x j = b)).card

theorem bitCount_partition {n : ℕ} (x : LayeredWord n) :
    bitCount false x + bitCount true x = n := by
  have neg : ((Finset.univ : Finset (Fin n)).filter (fun j => ¬ x j = true)) =
      (Finset.univ.filter (fun j => x j = false)) := by
    ext j
    cases eq : x j <;> simp [eq]
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun j => x j = true)
  rw [neg] at partition
  simpa [bitCount, Nat.add_comm] using partition

/-- Every used input needs its own raw port. A port used on the given face
must lie among the coordinates free in the direction of that face. -/
theorem used_ports_capacity {n r : ℕ} (u : LayeredWord n) (b : Bool)
    (ports : Fin n → Fin r ⊕ Bool)
    (used : ∀ j : Fin r, ∃ i, ports i = Sum.inl j)
    (free : ∀ i j, ports i = Sum.inl j → u i = b) :
    r ≤ bitCount b u := by
  classical
  choose loc witness using used
  have injective : Function.Injective loc := by
    intro i j eq
    exact Sum.inl.inj ((witness i).symm.trans (eq ▸ witness j))
  have allowed :
      (Finset.univ : Finset (Fin r)).image loc ⊆
        (Finset.univ : Finset (Fin n)).filter (fun i => u i = b) := by
    intro i mem
    obtain ⟨j, _, same⟩ := Finset.mem_image.mp mem
    subst i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, free _ _ (witness j)⟩
  have bound := Finset.card_le_card allowed
  rw [Finset.card_image_of_injective _ injective] at bound
  simpa [bitCount] using bound

theorem upper_face_capacity {n r : ℕ} (u : LayeredWord n)
    (ports : Fin n → Fin r ⊕ Bool)
    (used : ∀ j : Fin r, ∃ i, ports i = Sum.inl j)
    (upper : ∀ x : LayeredWord r, u ≤ pinnedCutState ports x) :
    r ≤ bitCount false u := by
  apply used_ports_capacity u false ports used
  intro i j port
  have bound : u i ≤ false := by
    simpa [pinnedCutState, port] using upper (fun _ => false) i
  cases value : u i
  · rfl
  · cases ((Bool.le_iff_imp.mp bound) value)

theorem lower_face_capacity {n r : ℕ} (u : LayeredWord n)
    (ports : Fin n → Fin r ⊕ Bool)
    (used : ∀ j : Fin r, ∃ i, ports i = Sum.inl j)
    (lower : ∀ x : LayeredWord r, pinnedCutState ports x ≤ u) :
    r ≤ bitCount true u := by
  apply used_ports_capacity u true ports used
  intro i j port
  have bound : true ≤ u i := by
    simpa [pinnedCutState, port] using lower (fun _ => true) i
  exact (Bool.le_iff_imp.mp bound) rfl

/-- The monotone threshold agrees with either seed label wherever the face
required to exploit a disagreement has enough free coordinates. -/
theorem threshold_agrees_of_small_arity {n r : ℕ} (u : LayeredWord n)
    (small : n < 2 * r) (b : Bool) (ports : Fin n → Fin r ⊕ Bool)
    (used : ∀ j : Fin r, ∃ i, ports i = Sum.inl j)
    (face : ∀ x : LayeredWord r,
      if b then pinnedCutState ports x ≤ u else u ≤ pinnedCutState ports x) :
    decide (r ≤ bitCount true u) = b := by
  cases b
  · have upper : ∀ x : LayeredWord r, u ≤ pinnedCutState ports x := by
      simpa using face
    have zeros := upper_face_capacity u ports used upper
    have partition := bitCount_partition u
    exact decide_eq_false (by omega)
  · have lower : ∀ x : LayeredWord r, pinnedCutState ports x ≤ u := by
      simpa using face
    exact decide_eq_true (lower_face_capacity u ports used lower)

end PEqualNP.ResolutionCover.SliceComparator.FirstNotCapacity
