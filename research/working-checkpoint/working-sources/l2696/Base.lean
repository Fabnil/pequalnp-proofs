import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card

namespace PEqualNP.Outside.L_lib_2696.Base

open Finset

def cover {d : ℕ} (E : Finset (Fin d × Fin d)) (C : Finset (Fin d)) : Prop :=
  ∀ z ∈ E, z.1 ∈ C ∨ z.2 ∈ C

def minimum {d : ℕ} (E : Finset (Fin d × Fin d)) (C : Finset (Fin d)) : Prop :=
  cover E C ∧ ∀ V, cover E V → C.card ≤ V.card

def ideal {ι : Type} (R : ι → ι → Prop) (T : Finset ι) : Prop :=
  ∀ i j, R i j → j ∈ T → i ∈ T

noncomputable def boundary {ι : Type} [Fintype ι] (R : ι → ι → Prop) :
    Finset (ι × ι) := by
  classical
  exact univ.filter (fun z => z.1 ≠ z.2 ∧ R z.1 z.2 ∧
    ∀ u, R z.1 u → R u z.2 → u = z.1 ∨ u = z.2)

def inside (b : ℕ) : ℕ := b + (if b = 1 then 0 else b)

noncomputable def coverPattern {n d : ℕ} (p : Fin n → Fin d) (C : Finset (Fin d)) :
    Finset (Fin n) := by
  classical
  exact univ.filter (fun i => p i ∉ C)

noncomputable def idealPattern {n t : ℕ} (p : Fin n → Fin t) (flip : Finset (Fin n))
    (T : Finset (Fin t)) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i => (p i ∈ T ↔ i ∉ flip))

noncomputable def coverCount {n d : ℕ} (E : Finset (Fin d × Fin d)) (p : Fin n → Fin d)
    (X : Finset (Fin n)) : ℕ := by
  classical
  exact ((univ : Finset (Finset (Fin d))).filter
    (fun T => cover E T ∧ coverPattern p T = X ∧ ∀ V, cover E V → T.card ≤ V.card)).card

noncomputable def idealCount {n t : ℕ} (R : Fin t → Fin t → Prop) (p : Fin n → Fin t)
    (flip X : Finset (Fin n)) : ℕ := by
  classical
  exact ((univ : Finset (Finset (Fin t))).filter
    (fun T => ideal R T ∧ idealPattern p flip T = X)).card

def Host (n D k e : ℕ) (m : Finset (Fin n) → ℕ) : Prop :=
  ∃ (d : ℕ) (E : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (p : Fin n → Fin d),
    d ≤ k ∧ E.card ≤ e ∧ (∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) ∧
    (∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D) ∧
    Function.Injective p ∧ ∀ X, coverCount E p X = m X

def PosetData (n D k e : ℕ) (m : Finset (Fin n) → ℕ) : Prop :=
  ∃ (t : ℕ) (R : Fin t → Fin t → Prop) (p : Fin n → Fin t)
      (flip : Finset (Fin n)) (b : Fin t → ℕ),
    let H := boundary R
    (∀ i, R i i) ∧ (∀ i j u, R i j → R j u → R i u) ∧
    (∀ i j, R i j → R j i → i = j) ∧ Function.Injective p ∧
    (∀ i j, R (p i) (p j) → i = j) ∧ (∀ i, 0 < b i) ∧
    2 * univ.sum b ≤ k ∧ univ.sum (fun i => inside (b i)) + H.card ≤ e ∧
    (∀ i, inside (b i) + (H.filter (fun z => z.1 = i)).card ≤ D * b i ∧
      inside (b i) + (H.filter (fun z => z.2 = i)).card ≤ D * b i) ∧
    ∀ X, idealCount R p flip X = m X

theorem mem_boundary {ι : Type} [Fintype ι] {R : ι → ι → Prop} {i j : ι} :
    (i,j) ∈ boundary R ↔ i ≠ j ∧ R i j ∧
      ∀ u, R i u → R u j → u = i ∨ u = j := by
  classical
  simp [boundary]

theorem mem_coverPattern {n d : ℕ} {p : Fin n → Fin d} {C : Finset (Fin d)} {i : Fin n} :
    i ∈ coverPattern p C ↔ p i ∉ C := by
  classical
  simp [coverPattern]

theorem mem_idealPattern {n t : ℕ} {p : Fin n → Fin t} {flip : Finset (Fin n)}
    {T : Finset (Fin t)} {i : Fin n} :
    i ∈ idealPattern p flip T ↔ (p i ∈ T ↔ i ∉ flip) := by
  classical
  simp [idealPattern]

end PEqualNP.Outside.L_lib_2696.Base
