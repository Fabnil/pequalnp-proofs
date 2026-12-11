import Mathlib

namespace RawPathNormalForm

theorem split_clause (l r p : Bool) :
    (∃ a b : Bool, (l = true ∨ a = true) ∧ (b = false ∨ r = true) ∧ Bool.xor a b = p) ↔
      p = true ∨ l = true ∨ r = true := by
  cases l <;> cases r <;> cases p <;> decide

def Below (u v : Bool) : Prop := u = true → v = true

theorem duplicated_unit (l z₀ z₁ : Bool) (left : Below z₀ l) (right : Below z₁ l)
    (clause : z₀ = true ∨ z₁ = true) : l = true := clause.elim left right

private theorem relay_choice (need p : Bool) :
    Below need (need || p) ∧ Bool.xor (need || p) (need && !p) = p := by
  unfold Below
  cases need <;> cases p <;> decide

private theorem relay_hard (need a b : Bool) :
    Below need a → Bool.xor a b = false → Below need b := by
  unfold Below
  cases need <;> cases a <;> cases b <;> decide

inductive Tree (V : Type*) where
  | leaf (label : V)
  | fork (left right : Tree V)

namespace Tree

universe u

variable {V : Type u}

def Phases : Tree V → Type
  | .leaf _ => Bool
  | .fork l r => Bool × Phases l × Phases r

def allEven : (t : Tree V) → Phases t
  | .leaf _ => false
  | .fork l r => (false, allEven l, allEven r)

inductive Run : Tree V → Type u where
  | leaf {e : V} (a b : Bool) : Run (.leaf e)
  | fork {l r : Tree V} (a b : Bool) (left : Run l) (right : Run r) : Run (.fork l r)

def output : {t : Tree V} → Run t → Bool
  | _, .leaf _ b => b
  | _, .fork _ b _ _ => b

def phase : {t : Tree V} → Run t → Phases t
  | _, .leaf a b => Bool.xor a b
  | _, .fork a b l r => (Bool.xor a b, phase l, phase r)

/-- At a fork `Below` of the Boolean OR is precisely the two child implications. -/
def valid (x : V → Bool) : {t : Tree V} → Run t → Prop
  | _, @Run.leaf _ e a _ => Below (x e) a
  | _, .fork a _ l r => valid x l ∧ valid x r ∧ Below (output l || output r) a

def bounded (x : V → Bool) (ceiling : Bool) : Tree V → Prop
  | .leaf e => Below (x e) ceiling
  | .fork l r => bounded x ceiling l ∧ bounded x ceiling r

private theorem relay_bound {a b c p : Bool} (left : Below a c) (right : Below b c) :
    Below ((a || b) && !p) c := by
  unfold Below at *
  cases a <;> cases b <;> cases c <;> cases p <;> simp_all

private theorem below_left {a b c : Bool} (h : Below (a || b) c) : Below a c := by
  intro yes
  exact h (by simp [yes])

private theorem below_right {a b c : Bool} (h : Below (a || b) c) : Below b c := by
  intro yes
  exact h (by simp [yes])

private theorem bounded_mono {x : V → Bool} {a b : Bool} (h : Below a b) (t : Tree V) :
    bounded x a t → bounded x b t := by
  induction t with
  | leaf e => exact fun q r => h (q r)
  | fork l r ihl ihr => exact fun q => ⟨ihl q.1, ihr q.2⟩

/-- Every phase extends leaf values below a common bound, with root signal also below it. -/
theorem arbitrary_phase_lift (x : V → Bool) (ceiling : Bool) (t : Tree V) :
    bounded x ceiling t → ∀ p : Phases t, ∃ w : Run t,
      valid x w ∧ phase w = p ∧ Below (output w) ceiling := by
  induction t with
  | leaf e =>
    intro h p
    have hc : Below (x e) ceiling := h
    refine ⟨.leaf (x e || p) (x e && !p), (relay_choice (x e) p).1,
      (relay_choice (x e) p).2, ?_⟩
    intro yes
    apply hc
    cases hv : x e <;> simp_all [output]
  | fork l r ihl ihr =>
    intro h p
    rcases p with ⟨p, pl, pr⟩
    obtain ⟨wl, hl, hpl, outl⟩ := ihl h.1 pl
    obtain ⟨wr, hr, hpr, outr⟩ := ihr h.2 pr
    let need := output wl || output wr
    refine ⟨.fork (need || p) (need && !p) wl wr, ⟨hl, hr, (relay_choice need p).1⟩,
      ?_, relay_bound outl outr⟩
    simp only [phase, hpl, hpr, (relay_choice need p).2]
    rfl

/-- In the all-even phase every true leaf forces the output to be true. -/
theorem all_even_sound (x : V → Bool) {t : Tree V} (w : Run t)
    (h : valid x w) (hp : phase w = allEven t) : bounded x (output w) t := by
  induction w with
  | leaf a b => exact relay_hard _ a b h hp
  | @fork l r a b wl wr ihl ihr =>
    change (Bool.xor a b, phase wl, phase wr) = (false, allEven l, allEven r) at hp
    have hard : Bool.xor a b = false := congrArg Prod.fst hp
    have hardLeft : phase wl = allEven l := congrArg (fun p => p.2.1) hp
    have hardRight : phase wr = allEven r := congrArg (fun p => p.2.2) hp
    have out := relay_hard (output wl || output wr) a b h.2.2 hard
    exact ⟨bounded_mono (below_left out) l (ihl h.1 hardLeft),
      bounded_mono (below_right out) r (ihr h.2.1 hardRight)⟩

end Tree

private theorem xor_cancel_left (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> decide

theorem sign_edge (positive left right first : Bool) :
    ∃ second : Bool, Bool.xor (Bool.xor left first) (Bool.xor right second) = positive := by
  refine ⟨Bool.xor right (Bool.xor (Bool.xor left first) positive), ?_⟩
  rw [xor_cancel_left, xor_cancel_left]

theorem translated_literal (x value sign : Bool) :
    x = value ↔ Bool.xor x sign = Bool.xor value sign := by
  cases x <;> cases value <;> cases sign <;> decide

theorem phase_translation (x y sx sy : Bool) :
    Bool.xor (Bool.xor x sx) (Bool.xor y sy) =
      Bool.xor (Bool.xor x y) (Bool.xor sx sy) := by
  cases x <;> cases y <;> cases sx <;> cases sy <;> decide

end RawPathNormalForm

#print axioms RawPathNormalForm.split_clause
#print axioms RawPathNormalForm.duplicated_unit
#print axioms RawPathNormalForm.Tree.arbitrary_phase_lift
#print axioms RawPathNormalForm.Tree.all_even_sound
#print axioms RawPathNormalForm.sign_edge
#print axioms RawPathNormalForm.translated_literal
#print axioms RawPathNormalForm.phase_translation
