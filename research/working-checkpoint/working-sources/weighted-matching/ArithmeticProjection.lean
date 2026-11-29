import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Fin.Tuple.Basic

namespace PEqualNP.WeightedMatching.Arithmetic

variable {ι κ R S T : Type*} {k : Nat}

/-- A variable, a constant, or one of the preceding gate outputs. -/
abbrev Wire (ι R : Type*) (k : Nat) := (ι ⊕ R) ⊕ Fin k

inductive Op where
  | add
  | mul
  deriving DecidableEq

structure Gate (ι R : Type*) (k : Nat) where
  op : Op
  left : Wire ι R k
  right : Wire ι R k

/-- A gate at index `j` can only refer to earlier gate outputs, by its operand type. -/
structure SLP (ι R : Type*) where
  size : Nat
  gate : (j : Fin size) → Gate ι R j.val
  output : Wire ι R size

def Wire.rewire (σ : ι → κ ⊕ R) : Wire ι R k → Wire κ R k
  | .inl (.inl i) => .inl (σ i)
  | .inl (.inr r) => .inl (.inr r)
  | .inr j => .inr j

def Gate.rewire (g : Gate ι R k) (σ : ι → κ ⊕ R) : Gate κ R k :=
  ⟨g.op, g.left.rewire σ, g.right.rewire σ⟩

def SLP.rewire (C : SLP ι R) (σ : ι → κ ⊕ R) : SLP κ R :=
  ⟨C.size, fun j => (C.gate j).rewire σ, C.output.rewire σ⟩

@[simp] theorem SLP.rewire_size (C : SLP ι R) (σ : ι → κ ⊕ R) :
    (C.rewire σ).size = C.size := rfl

@[simp] theorem SLP.rewire_op (C : SLP ι R) (σ : ι → κ ⊕ R) (j : Fin C.size) :
    ((C.rewire σ).gate j).op = (C.gate j).op := rfl

def SLP.mulCount (C : SLP ι R) : Nat :=
  (Finset.univ.filter (fun j => (C.gate j).op = .mul)).card

@[simp] theorem SLP.rewire_mulCount (C : SLP ι R) (σ : ι → κ ⊕ R) :
    (C.rewire σ).mulCount = C.mulCount := rfl

private def Wire.value (c : R → S) (X : ι → S) (prior : Fin k → S)
    (w : Wire ι R k) : S :=
  w.elim (fun a => a.elim X c) prior

private def Op.eval [Add S] [Mul S] : Op → S → S → S
  | .add => (· + ·)
  | .mul => (· * ·)

private def Gate.eval [Add S] [Mul S] (g : Gate ι R k) (c : R → S) (X : ι → S)
    (prior : Fin k → S) : S :=
  g.op.eval (g.left.value c X prior) (g.right.value c X prior)

private def SLP.evalPrefix [Add S] [Mul S] (C : SLP ι R) (c : R → S) (X : ι → S) :
    (j : Nat) → j ≤ C.size → Fin j → S
  | 0, _ => fun i => i.elim0
  | j+1, limit =>
    let prior := C.evalPrefix c X j (Nat.le_of_succ_le limit)
    Fin.snoc prior ((C.gate ⟨j,limit⟩).eval c X prior)

/-- Evaluate with variables and constants interpreted in the same arithmetic domain. -/
def SLP.evalWith [Add S] [Mul S] (C : SLP ι R) (c : R → S) (X : ι → S) : S :=
  C.output.value c X (C.evalPrefix c X C.size le_rfl)

def SLP.eval [Add R] [Mul R] (C : SLP ι R) (X : ι → R) : R :=
  C.evalWith id X

private theorem Wire.value_rewire (w : Wire ι R k) (σ : ι → κ ⊕ R) (c : R → S)
    (X : κ → S) (prior : Fin k → S) :
    (w.rewire σ).value c X prior = w.value c (fun i => (σ i).elim X c) prior := by
  rcases w with (i|r)|j <;> rfl

private theorem Gate.eval_rewire [Add S] [Mul S] (g : Gate ι R k) (σ : ι → κ ⊕ R)
    (c : R → S) (X : κ → S) (prior : Fin k → S) :
    (g.rewire σ).eval c X prior = g.eval c (fun i => (σ i).elim X c) prior := by
  simp only [Gate.eval, Gate.rewire, Wire.value_rewire]

private theorem SLP.evalPrefix_rewire [Add S] [Mul S] (C : SLP ι R) (σ : ι → κ ⊕ R)
    (c : R → S) (X : κ → S) (j : Nat) (limit : j ≤ C.size) :
    (C.rewire σ).evalPrefix c X j limit =
      C.evalPrefix c (fun i => (σ i).elim X c) j limit := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [SLP.evalPrefix]
    rw [ih (Nat.le_of_succ_le limit)]
    simp only [SLP.rewire, Gate.eval_rewire]

theorem SLP.evalWith_rewire [Add S] [Mul S] (C : SLP ι R) (σ : ι → κ ⊕ R)
    (c : R → S) (X : κ → S) :
    (C.rewire σ).evalWith c X = C.evalWith c (fun i => (σ i).elim X c) := by
  change (C.output.rewire σ).value c X ((C.rewire σ).evalPrefix c X C.size le_rfl) =
    C.output.value c (fun i => (σ i).elim X c)
      (C.evalPrefix c (fun i => (σ i).elim X c) C.size le_rfl)
  rw [SLP.evalPrefix_rewire C σ c X C.size le_rfl]
  exact Wire.value_rewire C.output σ c X _

theorem SLP.eval_rewire [Add R] [Mul R] (C : SLP ι R) (σ : ι → κ ⊕ R) (X : κ → R) :
    (C.rewire σ).eval X = C.eval (fun i => (σ i).elim X id) :=
  C.evalWith_rewire σ id X

private theorem Wire.value_map [Semiring S] [Semiring T] (f : S →+* T)
    (w : Wire ι R k) (c : R → S) (X : ι → S) (prior : Fin k → S) :
    f (w.value c X prior) = w.value (f ∘ c) (f ∘ X) (f ∘ prior) := by
  rcases w with (i|r)|j <;> rfl

private theorem Gate.eval_map [Semiring S] [Semiring T] (f : S →+* T)
    (g : Gate ι R k) (c : R → S) (X : ι → S) (prior : Fin k → S) :
    f (g.eval c X prior) = g.eval (f ∘ c) (f ∘ X) (f ∘ prior) := by
  cases g with
  | mk op left right =>
    cases op <;> simp only [Gate.eval, Op.eval, map_add, map_mul, Wire.value_map]

private theorem SLP.evalPrefix_map [Semiring S] [Semiring T] (f : S →+* T)
    (C : SLP ι R) (c : R → S) (X : ι → S) (j : Nat) (limit : j ≤ C.size) :
    f ∘ C.evalPrefix c X j limit = C.evalPrefix (f ∘ c) (f ∘ X) j limit := by
  induction j with
  | zero =>
    funext i
    exact i.elim0
  | succ j ih =>
    have prior := ih (Nat.le_of_succ_le limit)
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Function.comp_apply, SLP.evalPrefix, Fin.snoc_last, Gate.eval_map]
      rw [prior]
    · simpa only [Function.comp_apply, SLP.evalPrefix, Fin.snoc_castSucc] using congrFun prior i

theorem SLP.evalWith_map [Semiring S] [Semiring T] (f : S →+* T)
    (C : SLP ι R) (c : R → S) (X : ι → S) :
    f (C.evalWith c X) = C.evalWith (f ∘ c) (f ∘ X) := by
  simp only [SLP.evalWith, Wire.value_map, SLP.evalPrefix_map]

noncomputable def SLP.polynomial [CommSemiring R] (C : SLP ι R) : MvPolynomial ι R :=
  C.evalWith MvPolynomial.C MvPolynomial.X

theorem SLP.polynomial_rewire [CommSemiring R] (C : SLP ι R) (σ : ι → κ ⊕ R) :
    (C.rewire σ).polynomial =
      MvPolynomial.bind₁ (fun i => (σ i).elim MvPolynomial.X MvPolynomial.C) C.polynomial := by
  let sub : ι → MvPolynomial κ R := fun i => (σ i).elim MvPolynomial.X MvPolynomial.C
  change (C.rewire σ).evalWith MvPolynomial.C MvPolynomial.X =
    MvPolynomial.bind₁ sub (C.evalWith MvPolynomial.C MvPolynomial.X)
  rw [SLP.evalWith_rewire]
  have map := C.evalWith_map (MvPolynomial.bind₁ sub).toRingHom MvPolynomial.C MvPolynomial.X
  have constants : (MvPolynomial.bind₁ sub).toRingHom ∘ MvPolynomial.C = MvPolynomial.C :=
    funext (MvPolynomial.bind₁_C_right sub)
  have inputs : (MvPolynomial.bind₁ sub).toRingHom ∘ MvPolynomial.X = sub :=
    funext (MvPolynomial.bind₁_X_right sub)
  rw [constants, inputs] at map
  exact map.symm

end PEqualNP.WeightedMatching.Arithmetic
