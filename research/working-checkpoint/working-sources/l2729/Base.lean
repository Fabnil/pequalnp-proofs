import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2729.Base

abbrev V (l r u : Nat) := Fin l ⊕ (Fin u ⊕ Fin r)
abbrev Edge (l r u : Nat) := V l r u × V l r u
abbrev Hid {l r u : Nat} (G : Finset (Edge l r u)) := Bool × (Fin u ⊕ ↥G)
abbrev World {l r u : Nat} (G : Finset (Edge l r u)) := (Fin l ⊕ Fin r) ⊕ Hid G

def src {l r u : Nat} (i : Fin l) : V l r u := Sum.inl i
def mid {l r u : Nat} (i : Fin u) : V l r u := Sum.inr (Sum.inl i)
def snk {l r u : Nat} (j : Fin r) : V l r u := Sum.inr (Sum.inr j)

def Boundary {l r u : Nat} (G : Finset (Edge l r u)) : Prop :=
  ∀ e ∈ G, (∀ i, e.2 ≠ src i) ∧ (∀ j, e.1 ≠ snk j)

def out {l r u : Nat} (F : Finset (Edge l r u)) (v : V l r u) : Nat :=
  (F.filter (fun e => e.1 = v)).card

def inc {l r u : Nat} (F : Finset (Edge l r u)) (v : V l r u) : Nat :=
  (F.filter (fun e => e.2 = v)).card

def Route {l r u : Nat} (F : Finset (Edge l r u)) (S : Finset (Fin l))
    (T : Finset (Fin r)) : Prop :=
  ∀ v : V l r u, inc F v ≤ 1 ∧ out F v ≤ 1 ∧
    out F v + (if v ∈ T.image snk then 1 else 0) =
      inc F v + (if v ∈ S.image src then 1 else 0)

def lift {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) : V l r u → World G
  | Sum.inl i => Sum.inl (Sum.inl i)
  | Sum.inr (Sum.inl i) => Sum.inr (b, Sum.inl i)
  | Sum.inr (Sum.inr j) => Sum.inl (Sum.inr j)

def arc {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G) : World G :=
  Sum.inr (b, Sum.inr e)

def start {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G) : World G :=
  if b then lift b e.val.2 else lift b e.val.1

def finish {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G) : World G :=
  if b then lift b e.val.1 else lift b e.val.2

def Adj {l r u : Nat} {G : Finset (Edge l r u)} (v w : World G) : Prop :=
  (∃ b e, v = start b e ∧ w = arc b e) ∨ (∃ b e, v = arc b e ∧ w = finish b e)

def Use {l r u : Nat} {G : Finset (Edge l r u)} (S : Finset (Fin l)) (T : Finset (Fin r))
    (H : Finset (Hid G)) : World G → Prop :=
  Sum.elim (Sum.elim (fun i => i ∈ S) (fun j => j ∈ T)) (fun h => h ∈ H)

theorem lift_ne_arc {l r u : Nat} {G : Finset (Edge l r u)} (a b : Bool)
    (v : V l r u) (e : ↥G) : (lift (G:=G) a v) ≠ arc b e := by
  rcases v with i | i | j <;> simp [lift,arc]

theorem lift_injective {l r u : Nat} {G : Finset (Edge l r u)} (a : Bool) :
    Function.Injective (lift (G:=G) a) := by
  rintro (i | i | i) (j | j | j) he <;> simp [lift] at he ⊢ <;> assumption

theorem arc_eq {l r u : Nat} {G : Finset (Edge l r u)} {a b : Bool} {e f : ↥G}
    (he : arc a e = arc b f) : a = b ∧ e = f := by
  simpa only [arc, Sum.inr.injEq, Prod.mk.injEq] using he

end PEqualNP.Outside.L_lib_2729.Base
