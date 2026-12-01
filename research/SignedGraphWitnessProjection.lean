import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.SignedGraphWitnessProjection

variable {E V : Type}

def xorBits {α : Type} (x y : α → Bool) : α → Bool := fun i => x i ^^ y i

/-- The signing induced by a potential labels an edge by the xor of its endpoint bits. -/
def edgeDiff (source target : E → V) (w : V → Bool) : E → Bool :=
  fun e => w (source e) ^^ w (target e)

def Feasible (source target : E → V) (root : V) (X : E → Bool) : Prop :=
  ∃ w : V → Bool, w root = false ∧ edgeDiff source target w = X

private theorem xor_exchange : ∀ a b c d : Bool,
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide

theorem edgeDiff_xor (source target : E → V) (p q : V → Bool) :
    edgeDiff source target (xorBits p q) =
      xorBits (edgeDiff source target p) (edgeDiff source target q) := by
  funext e
  exact xor_exchange _ _ _ _

/-- Normalizing a potential at the root changes no edge label. -/
def normalize (root : V) (w : V → Bool) : V → Bool := fun v => w v ^^ w root

@[simp] theorem normalize_root (root : V) (w : V → Bool) : normalize root w root = false :=
  Bool.xor_self _

@[simp] theorem edgeDiff_normalize (source target : E → V) (root : V) (w : V → Bool) :
    edgeDiff source target (normalize root w) = edgeDiff source target w := by
  funext e
  change ((w (source e) ^^ w root) ^^ (w (target e) ^^ w root)) = (w (source e) ^^ w (target e))
  rw [xor_exchange, Bool.xor_self, Bool.xor_false]

theorem feasible_xor_edgeDiff (source target : E → V) (root : V) (X : E → Bool)
    (q : V → Bool) : Feasible source target root (xorBits X (edgeDiff source target q)) ↔
      Feasible source target root X := by
  let q₀ := normalize root q
  have normalized : edgeDiff source target q₀ = edgeDiff source target q := edgeDiff_normalize ..
  have atRoot : q₀ root = false := normalize_root _ _
  rw [← normalized]
  constructor
  · rintro ⟨w, rooted, induced⟩
    refine ⟨xorBits w q₀, by simp [xorBits, rooted, atRoot], ?_⟩
    rw [edgeDiff_xor, induced]
    funext e
    simp [xorBits]
  · rintro ⟨w, rooted, induced⟩
    refine ⟨xorBits w q₀, by simp [xorBits, rooted, atRoot], ?_⟩
    rw [edgeDiff_xor, induced]

/-- False is even parity, including for the empty word. -/
def parity : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, z => z 0 ^^ parity (Fin.tail z)

/-- Sum the selected family members pointwise over the two-element field. -/
def combine {α : Type} : {n : ℕ} → (Fin n → Bool) → (Fin n → α → Bool) → α → Bool
  | 0, _, _ => fun _ => false
  | _ + 1, z, family =>
    let rest := combine (Fin.tail z) (Fin.tail family)
    if z 0 then xorBits (family 0) rest else rest

private theorem toggle_formula : ∀ base q rest odd : Bool,
    ((base ^^ q) ^^ ((odd && base) ^^ rest)) = ((!odd && base) ^^ (q ^^ rest)) := by
  decide

/-- The only obstruction that remains after summing members of one coset is
the parity of the number selected. The potential is the sum of their shifts. -/
theorem combine_same_coset (source target : E → V) (base : E → Bool) {n : ℕ}
    (z : Fin n → Bool) (signing : Fin n → E → Bool) (potential : Fin n → V → Bool)
    (sameCoset : ∀ j, signing j = xorBits base (edgeDiff source target (potential j))) :
    combine z signing = xorBits (fun e => parity z && base e)
      (edgeDiff source target (combine z potential)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tailEq := ih (Fin.tail z) (Fin.tail signing) (Fin.tail potential)
      (fun j => sameCoset j.succ)
    cases head : z 0
    · simpa only [parity, combine, head, Bool.false_xor, Bool.false_eq_true, ↓reduceIte] using tailEq
    · simp only [parity, combine, head, Bool.true_xor, ↓reduceIte]
      rw [sameCoset 0, tailEq, edgeDiff_xor]
      funext e
      exact toggle_formula _ _ _ _

/-- Projecting signs by summing inputs from the same infeasible coset gives a
rooted signing precisely when the fresh input word has even parity. -/
theorem projected_feasible_iff_even (source target : E → V) (root : V) (base : E → Bool)
    (bad : ¬ Feasible source target root base) {n : ℕ} (z : Fin n → Bool)
    (signing : Fin n → E → Bool) (potential : Fin n → V → Bool)
    (sameCoset : ∀ j, signing j = xorBits base (edgeDiff source target (potential j))) :
    Feasible source target root (combine z signing) ↔ parity z = false := by
  rw [combine_same_coset source target base z signing potential sameCoset, feasible_xor_edgeDiff]
  cases result : parity z
  · exact iff_of_true ⟨fun _ => false, rfl, rfl⟩ rfl
  · exact iff_of_false bad (by decide)

/-- A projection reads one input bit or the constant false at each edge. -/
def coordinateSigning {n : ℕ} (port : E → Option (Fin n)) (z : Fin n → Bool) : E → Bool :=
  fun e => (port e).elim false z

private theorem combine_zero_at {n : ℕ} (z : Fin n → Bool) (family : Fin n → E → Bool)
    (e : E) (off : ∀ j, family j e = false) : combine z family e = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have rest := ih (Fin.tail z) (Fin.tail family) (fun j => off j.succ)
    cases head : z 0 <;> simp [combine, head, xorBits, off 0, rest]

private theorem combine_single_at {n : ℕ} (z : Fin n → Bool) (family : Fin n → E → Bool)
    (e : E) (k : Fin n) (basis : ∀ j, family j e = decide (k = j)) :
    combine z family e = z k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    revert basis
    refine Fin.cases (motive := fun k => (∀ j, family j e = decide (k = j)) →
      combine z family e = z k) ?_ ?_ k
    · intro atZero
      have rest := combine_zero_at (Fin.tail z) (Fin.tail family) e (fun j => by
        simp [Fin.tail, atZero j.succ, Ne.symm (Fin.succ_ne_zero j)])
      cases head : z 0 <;> simp [combine, head, xorBits, rest, atZero 0]
    · intro j atSucc
      have rest := ih (Fin.tail z) (Fin.tail family) j (fun k => by
        simp [Fin.tail, atSucc k.succ])
      cases head : z 0 <;> simp [combine, head, xorBits, rest, atSucc 0, Fin.tail]

theorem combine_port_indicators {n : ℕ} (port : E → Option (Fin n)) (z : Fin n → Bool) :
    combine z (fun j e => decide (port e = some j)) = coordinateSigning port z := by
  funext e
  cases tapped : port e with
  | none =>
    simpa [coordinateSigning, tapped] using
      combine_zero_at z (fun j e => decide (port e = some j)) e (fun j => by simp [tapped])
  | some k =>
    simpa [coordinateSigning, tapped] using
      combine_single_at z (fun j e => decide (port e = some j)) e k (fun j => by simp [tapped])

/-- If every color class has a signing in the infeasible coset, replacing an
edge's sign by its color's input bit computes even parity by feasibility. -/
theorem coordinate_feasible_iff_even (source target : E → V) (root : V) (base : E → Bool)
    (bad : ¬ Feasible source target root base) {n : ℕ} (port : E → Option (Fin n))
    (z : Fin n → Bool) (potential : Fin n → V → Bool)
    (sameCoset : ∀ j, (fun e => decide (port e = some j)) =
      xorBits base (edgeDiff source target (potential j))) :
    Feasible source target root (coordinateSigning port z) ↔ parity z = false := by
  rw [← combine_port_indicators port z]
  exact projected_feasible_iff_even source target root base bad z _ potential sameCoset

end PEqualNP.ResolutionCover.SliceComparator.SignedGraphWitnessProjection
