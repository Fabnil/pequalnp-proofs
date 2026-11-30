import OccurrenceModes

namespace PEqualNP.ResolutionCover.ConnectedGap

open PerfectCover (Triple incident)

/-- Incidence connectivity may be tested on rows, since each label
of the incidence graph appears in at least one row. -/
abbrev Label := Fin 3 × ℕ

def RowStep (B : Finset Triple) (x y : Triple) : Prop :=
  x∈B ∧ y∈B ∧ ∃ i, x i=y i

abbrev RowReach (B : Finset Triple) := Relation.ReflTransGen (RowStep B)

def BoardConnected (B : Finset Triple) : Prop :=
  B.Nonempty ∧ ∀ x∈B, ∀ y∈B, RowReach B x y

def PortsSeparated (B : Finset Triple) {c : ℕ} (port : Fin c → Label) : Prop :=
  ∀ i j, i≠j → ∀ x∈B, ∀ y∈B, x (port i).1=(port i).2 →
    y (port j).1=(port j).2 → ¬ RowReach B x y

def PortsCover (B : Finset Triple) {c : ℕ} (port : Fin c → Label) : Prop :=
  ∀ x∈B, ∃ i y, y∈B ∧ y (port i).1=(port i).2 ∧ RowReach B x y

def HasSpareComponents (B : Finset Triple) : Prop :=
  ∀ x∈B, ∃ y∈B, RowReach B x y ∧ ∃ i, (degreeFiber B i (y i)).card≤2

theorem rowReach_of_shared {B : Finset Triple} {x y : Triple} (hx : x∈B) (hy : y∈B)
    {i : Fin 3} (eq : x i=y i) : RowReach B x y :=
  Relation.ReflTransGen.single ⟨hx,hy,i,eq⟩

theorem rowReach_symm {B : Finset Triple} {x y : Triple} (path : RowReach B x y) :
    RowReach B y x := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    obtain ⟨hx,hy,i,eq⟩ := step
    exact (rowReach_of_shared hy hx eq.symm).trans ih

theorem rowReach_mono {B C : Finset Triple} (subset : B⊆C) {x y : Triple}
    (path : RowReach B x y) : RowReach C x y := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    obtain ⟨hx,hy,i,eq⟩ := step
    exact ih.tail ⟨subset hx,subset hy,i,eq⟩

end PEqualNP.ResolutionCover.ConnectedGap
