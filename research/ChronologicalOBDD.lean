import Mathlib

namespace ChronologicalOBDD

/-- A node with n unread address bits has children with n-1 unread bits. -/
structure Diagram (A : Type*) where
  Node : ℕ → Type
  child : {n : ℕ} → Node (n + 1) → Bool → Node n
  value : Node 0 → A

def Address : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Address n

def addressIndex : {n : ℕ} → Address n → ℕ
  | 0, _ => 0
  | n + 1, (b, rest) => (if b then 2 ^ n else 0) + addressIndex rest

theorem addressIndex_lt {n : ℕ} (a : Address n) : addressIndex a < 2 ^ n := by
  induction n with
  | zero => simp [addressIndex]
  | succ n ih =>
    obtain ⟨b, rest⟩ := a
    have h := ih rest
    cases b <;> simp [addressIndex, pow_succ, Nat.mul_two] <;> omega

variable {A Q : Type}

def Diagram.eval (D : Diagram A) : {n : ℕ} → D.Node n → Address n → A
  | 0, v, _ => D.value v
  | _ + 1, v, (b, rest) => D.eval (D.child v b) rest

/-- The letters in the interval of a node, in numerical address order. -/
def Diagram.word (D : Diagram A) : {n : ℕ} → D.Node n → List A
  | 0, v => [D.value v]
  | _ + 1, v => D.word (D.child v false) ++ D.word (D.child v true)

theorem Diagram.word_length (D : Diagram A) {n : ℕ} (v : D.Node n) :
    (D.word v).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Diagram.word, ih, pow_succ, Nat.mul_two]

/-- The recurrence can be tabulated bottom up, once per node. -/
def Diagram.product (D : Diagram (Q → Q)) : {n : ℕ} → D.Node n → Q → Q
  | 0, v => D.value v
  | _ + 1, v => D.product (D.child v true) ∘ D.product (D.child v false)

theorem Diagram.product_eq_fold (D : Diagram (Q → Q)) {n : ℕ} (v : D.Node n) (q : Q) :
    D.product v q = (D.word v).foldl (fun x f => f x) q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Diagram.product, Diagram.word, List.foldl_append, ih]

/-- Turning right visits the product of the whole left interval. -/
def Diagram.prefixDiagram (D : Diagram (Q → Q)) : Diagram Q where
  Node n := D.Node n × Q
  child v b := (D.child v.1 b, if b then D.product (D.child v.1 false) v.2 else v.2)
  value v := v.2

theorem Diagram.eval_prefixDiagram (D : Diagram (Q → Q)) {n : ℕ} (v : D.Node n)
    (a : Address n) (q : Q) :
    D.prefixDiagram.eval (v, q) a =
      ((D.word v).take (addressIndex a)).foldl (fun x f => f x) q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, tail⟩ := a
    cases b
    · have h : addressIndex tail ≤ (D.word (D.child v false)).length := by
        rw [D.word_length]
        exact (addressIndex_lt tail).le
      simpa [Diagram.eval, Diagram.prefixDiagram, addressIndex, Diagram.word,
        List.take_append_of_le_length h] using ih (D.child v false) tail q
    · have ht :
          ((D.word (D.child v false)) ++ (D.word (D.child v true))).take
              (2 ^ n + addressIndex tail) =
            D.word (D.child v false) ++ (D.word (D.child v true)).take (addressIndex tail) := by
        simpa only [D.word_length] using
          (List.take_length_add_append (l₁ := D.word (D.child v false))
            (l₂ := D.word (D.child v true)) (addressIndex tail))
      simpa [Diagram.eval, Diagram.prefixDiagram, addressIndex, Diagram.word, ht,
        List.foldl_append, D.product_eq_fold] using
        ih (D.child v true) tail (D.product (D.child v false) q)

def trajectory (w : List (Q → Q)) (start : Q) (t : ℕ) : Q :=
  (w.take t).foldl (fun x f => f x) start

theorem trajectory_step (w : List (Q → Q)) (start : Q) {t : ℕ} (ht : t < w.length) :
    w[t] (trajectory w start t) = trajectory w start (t + 1) := by
  unfold trajectory
  rw [List.take_succ_eq_append_getElem ht, List.foldl_append]
  rfl

/-- For a safe start, its trajectory gives a coherent cut contained in every
cut that includes the start and propagates along edges. -/
theorem trajectoryCut_least (w : List (Q → Q)) (start : Q) (forbidden : Q → Prop)
    (safe : ¬ forbidden (trajectory w start w.length)) :
    let C : ℕ → Q → Prop := fun t q => q = trajectory w start t
    C 0 start ∧ (∀ t (ht : t < w.length) q, C t q → C (t + 1) (w[t] q)) ∧
      (∀ q, C w.length q → ¬ forbidden q) ∧
      ∀ D : ℕ → Q → Prop, D 0 start →
        (∀ t (ht : t < w.length) q, D t q → D (t + 1) (w[t] q)) →
        ∀ t ≤ w.length, ∀ q, C t q → D t q := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro t ht _ rfl
    exact trajectory_step w start ht
  · rintro _ rfl
    exact safe
  · intro D initial closed t ht q hq
    subst q
    induction t with
    | zero => simpa [trajectory] using initial
    | succ t ih =>
      have hlt : t < w.length := by omega
      rw [← trajectory_step w start hlt]
      exact closed t hlt _ (ih (by omega))

end ChronologicalOBDD
