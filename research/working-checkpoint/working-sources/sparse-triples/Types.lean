import PEqualNP.Defs

namespace PEqualNP.SparseTriples

abbrev Formula (v m : Nat) (len : Fin m → Nat) :=
  (h : Fin m) → Fin (len h) → Fin v × Bool

abbrev Occurrence {m : Nat} (len : Fin m → Nat) := Σ h : Fin m, Fin (len h)
abbrev Slot (v : Nat) {m : Nat} (len : Fin m → Nat) := Fin v ⊕ Occurrence len

def occurrences {m : Nat} (len : Fin m → Nat) : Nat := ∑ h, len h
def slots (v : Nat) {m : Nat} (len : Fin m → Nat) : Nat := v + occurrences len
def budget (v : Nat) {m : Nat} (len : Fin m → Nat) : Nat := 2 * slots v len

def Satisfies {v m : Nat} {len : Fin m → Nat} (U : Finset (Fin v))
    (F : Formula v m len) (X Y : Fin v → Bool) : Prop :=
  (∀ i ∈ U, Y i = X i) ∧ ∀ h : Fin m, ∃ j : Fin (len h), Y (F h j).1 = (F h j).2

def owner {v m : Nat} {len : Fin m → Nat} (F : Formula v m len) :
    Slot v len → Fin v
  | .inl i => i
  | .inr ⟨h, j⟩ => (F h j).1

def literal {v m : Nat} {len : Fin m → Nat} (F : Formula v m len)
    (h : Fin m) (j : Fin (len h)) (y : Bool) : Bool :=
  decide (y = (F h j).2)

abbrev Left (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  Slot v len ⊕ ((Fin v × Bool) ⊕ (Occurrence len ⊕ Fin m))
abbrev Middle (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  Slot v len ⊕ (Fin v ⊕ Occurrence len)
abbrev Right (v : Nat) {m : Nat} (len : Fin m → Nat) := Slot v len × Bool
abbrev Triple (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  Left v len × Middle v len × Right v len

def pinPort {v m : Nat} {len : Fin m → Nat} (i : Fin v) (z : Bool) : Left v len :=
  .inr (.inl (i, z))

def clausePort {v m : Nat} {len : Fin m → Nat} (o : Occurrence len) : Left v len :=
  .inr (.inr (.inl o))

def emptyPort {v m : Nat} {len : Fin m → Nat} (h : Fin m) : Left v len :=
  .inr (.inr (.inr h))

def liftPort {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) : Middle v len → Left v len
  | .inl s => .inl s
  | .inr (.inl i) => pinPort i (X i)
  | .inr (.inr o) => clausePort o

def Required {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) : Left v len → Prop
  | .inl _ => True
  | .inr (.inl (i, z)) => z = X i
  | .inr (.inr (.inl _)) => True
  | .inr (.inr (.inr h)) => len h = 0

theorem liftPort_required {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool)
    (b : Middle v len) : Required X (liftPort X b) := by
  rcases b with s | (i | o) <;> simp [liftPort, Required, pinPort, clausePort]

theorem liftPort_injective {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) :
    Function.Injective (liftPort (len := len) X) := by
  intro a b h
  rcases a with s | (i | o) <;> rcases b with t | (j | p) <;>
    simp_all [liftPort, pinPort, clausePort]

theorem card_occurrences {m : Nat} (len : Fin m → Nat) :
    Fintype.card (Occurrence len) = occurrences len := by
  simp [occurrences, Occurrence, Fintype.card_sigma]

theorem card_parts {v m : Nat} {len : Fin m → Nat} :
    Fintype.card (Left v len) + Fintype.card (Middle v len) + Fintype.card (Right v len) =
      7*v + 6*occurrences len + m := by
  simp only [Left, Middle, Right, Slot, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, card_occurrences]
  omega

theorem card_middle {v m : Nat} {len : Fin m → Nat} :
    Fintype.card (Middle v len) = budget v len := by
  simp only [Middle, Slot, Fintype.card_sum, Fintype.card_fin, card_occurrences, budget, slots]
  omega

theorem card_right {v m : Nat} {len : Fin m → Nat} :
    Fintype.card (Right v len) = budget v len := by
  simp [Right, Slot, Fintype.card_prod, budget, slots, occurrences]
  omega

def Covers {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) (W : Finset (Triple v len)) : Prop :=
  W.card ≤ budget v len ∧
  (∀ a, Required X a ↔ ∃ t ∈ W, t.1 = a) ∧
  (∀ b, ∃ t ∈ W, t.2.1 = b) ∧
  (∀ c, ∃ t ∈ W, t.2.2 = c)

private theorem card_image_lower {α β ρ : Type} [Fintype ρ] {W : Finset α}
    {coord : α → β} [DecidableEq β] (place : ρ → β) (inj : Function.Injective place)
    (covers : ∀ i, ∃ t ∈ W, coord t = place i) :
    Fintype.card ρ ≤ (W.image coord).card := by
  have sub : Finset.univ.image place ⊆ W.image coord := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, ht, he⟩ := covers i
    exact Finset.mem_image.mpr ⟨t, ht, he⟩
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub

theorem cover_card {v m : Nat} {len : Fin m → Nat} {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : W.card = budget v len := by
  have h := card_image_lower id Function.injective_id cover.2.2.1
  rw [card_middle] at h
  exact le_antisymm cover.1 (h.trans Finset.card_image_le)

theorem separate_left {v m : Nat} {len : Fin m → Nat} {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : Set.InjOn (fun t : Triple v len => t.1) W := by
  have h := card_image_lower (liftPort X) (liftPort_injective X)
    (fun i => (cover.2.1 (liftPort X i)).1 (liftPort_required X i))
  rw [card_middle] at h
  exact Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le (cover.1.trans h))

theorem separate_middle {v m : Nat} {len : Fin m → Nat} {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : Set.InjOn (fun t : Triple v len => t.2.1) W := by
  have h := card_image_lower id Function.injective_id cover.2.2.1
  rw [card_middle] at h
  exact Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le (cover.1.trans h))

end PEqualNP.SparseTriples
