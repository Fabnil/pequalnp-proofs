import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite

namespace PEqualNP.ResolutionCover.OrderedRankEnvelope

open Function

noncomputable section

variable {m : ℕ}

/-- A nonidentity order-preserving transformation of a finite chain omits a point. -/
theorem exists_omitted (f : Fin (m + 1) → Fin (m + 1)) (mono : Monotone f)
    (nonidentity : f ≠ id) : ∃ hole, ∀ x, f x ≠ hole := by
  classical
  by_contra! onto
  have surjective : Surjective f := onto
  exact nonidentity (mono.strictMono_of_injective
    (surjective.injective_of_finite (Equiv.refl _))).eq_id

private def position (hole value : Fin (m + 1)) (present : value ≠ hole) : Fin m :=
  Classical.choose (Fin.exists_succAbove_eq present)

@[simp] private theorem decode_position (hole value : Fin (m + 1)) (present : value ≠ hole) :
    hole.succAbove (position hole value present) = value :=
  Classical.choose_spec (Fin.exists_succAbove_eq present)

/-- Express a transition relative to the ordered envelopes at its two ends. -/
def reducedStep (sourceHole targetHole : Fin (m + 1))
    (f : Fin (m + 1) → Fin (m + 1)) (omits : ∀ x, f x ≠ targetHole) (i : Fin m) : Fin m :=
  position targetHole (f (sourceHole.succAbove i)) (omits _)

theorem decode_reducedStep (sourceHole targetHole : Fin (m + 1))
    (f : Fin (m + 1) → Fin (m + 1)) (omits : ∀ x, f x ≠ targetHole) (i : Fin m) :
    targetHole.succAbove (reducedStep sourceHole targetHole f omits i) =
      f (sourceHole.succAbove i) := by
  simp [reducedStep]

theorem monotone_reducedStep (sourceHole targetHole : Fin (m + 1))
    (f : Fin (m + 1) → Fin (m + 1)) (omits : ∀ x, f x ≠ targetHole)
    (mono : Monotone f) :
    Monotone (reducedStep sourceHole targetHole f omits) := by
  intro i j ordered
  apply (Fin.strictMono_succAbove targetHole).le_iff_le.mp
  simp only [decode_reducedStep]
  exact mono ((Fin.strictMono_succAbove sourceHole).monotone ordered)

/-- A word after the first nonidentity update, with each chosen omission recorded. -/
inductive Word (m : ℕ) : Fin (m + 1) → Fin (m + 1) → Type
  | nil (hole : Fin (m + 1)) : Word m hole hole
  | cons {sourceHole nextHole lastHole : Fin (m + 1)}
      (f : Fin (m + 1) → Fin (m + 1)) (mono : Monotone f) (omits : ∀ x, f x ≠ nextHole)
      (rest : Word m nextHole lastHole) : Word m sourceHole lastHole

namespace Word

def original {h l : Fin (m + 1)} : Word m h l → Fin (m + 1) → Fin (m + 1)
  | .nil _ => id
  | .cons f _ _ rest => rest.original ∘ f

def reduced {h l : Fin (m + 1)} : Word m h l → Fin m → Fin m
  | .nil _ => id
  | @Word.cons _ sourceHole nextHole _ f _ omits rest =>
    rest.reduced ∘ reducedStep sourceHole nextHole f omits

theorem decode_reduced {h l : Fin (m + 1)} (word : Word m h l) (i : Fin m) :
    l.succAbove (word.reduced i) = word.original (h.succAbove i) := by
  induction word generalizing i with
  | nil => rfl
  | cons f mono omits rest ih =>
    simp only [reduced, original, comp_apply, ih, decode_reducedStep]

theorem monotone_reduced {h l : Fin (m + 1)} (word : Word m h l) : Monotone word.reduced := by
  induction word with
  | nil => exact (monotone_id : Monotone (id : Fin m → Fin m))
  | @cons sourceHole nextHole lastHole f mono omits rest ih =>
    exact ih.comp (monotone_reducedStep sourceHole nextHole f omits mono)

/-- The simulation preserves the number of output classes of every source set
inside the first envelope. -/
theorem reachable_card_eq {h l : Fin (m + 1)} (word : Word m h l) (starts : Finset (Fin m)) :
    ((starts.image h.succAbove).image word.original).card =
      (starts.image word.reduced).card := by
  have transport : word.original ∘ h.succAbove = l.succAbove ∘ word.reduced := by
    funext i
    exact (word.decode_reduced i).symm
  rw [Finset.image_image, transport, ← Finset.image_image,
    Finset.card_image_of_injective _ Fin.succAbove_right_injective]

end Word
end
end PEqualNP.ResolutionCover.OrderedRankEnvelope
