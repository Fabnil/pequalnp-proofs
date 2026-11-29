import PEqualNP.Defs
import Mathlib.GroupTheory.Perm.Fin

namespace PEqualNP.Outside.L_meta_61162.Base

def Rook {n : Nat} (D : Finset (Fin n × Fin n)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b

def rows {n : Nat} (D : Finset (Fin n × Fin n)) : Finset (Fin n) := D.image Prod.fst

def cols {n : Nat} (D : Finset (Fin n × Fin n)) : Finset (Fin n) := D.image Prod.snd

def Off {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  z.1 ∈ rows D ∧ z.2 ∈ cols D ∧ z ∉ D

def Blank {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  z.1 ∉ rows D ∧ z.2 ∉ cols D

def mask {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  Off D z ∨ Blank D z

noncomputable def avoid (s k : Nat) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun π : Equiv.Perm (Fin s) =>
    ∀ i : Fin s, i.val < k → π i ≠ i)).card

end PEqualNP.Outside.L_meta_61162.Base
