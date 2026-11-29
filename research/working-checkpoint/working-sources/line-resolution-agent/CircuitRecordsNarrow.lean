import PEqualNP.Defs
import Mathlib.Data.List.OfFn

namespace PEqualNP.Outside.L_meta_9003
namespace Refute2003.BundleBuild

structure Ops (M : Type → Type) (W : Type) [Monad M] where
  constant : Bool → W
  andGate : W → W → M W
  orGate : W → W → M W

abbrev Ops.const {M : Type → Type} {W : Type} [Monad M] [Inhabited (Ops M W)] : Bool → W :=
  (default : Ops M W).constant

abbrev Ops.land {M : Type → Type} {W : Type} [Monad M] [Inhabited (Ops M W)] : W → W → M W :=
  (default : Ops M W).andGate

abbrev Ops.lor {M : Type → Type} {W : Type} [Monad M] [Inhabited (Ops M W)] : W → W → M W :=
  (default : Ops M W).orGate

abbrev Dual (W : Type) := W × W
abbrev Word (W : Type) (w : Nat) := Fin w → Dual W

def selected {W : Type} (d : Dual W) (v : Bool) : W :=
  if v then d.1 else d.2

structure Cell (W : Type) (w : Nat) where
  present : W
  code : Word W w

abbrev Sketch (W : Type) (r b w : Nat) := Fin r → Fin b → Cell W w

def tabM {M : Type → Type} [Monad M] {A : Type} :
    (n : Nat) → (Fin n → M A) → M (Fin n → A)
  | 0, _ => pure Fin.elim0
  | n+1, f => do
    let hd ← f 0
    let tl ← tabM n (fun i => f i.succ)
    pure (Fin.cases hd tl)

def mapMList {M : Type → Type} [Monad M] {A B : Type}
    (f : A → M B) : List A → M (List B)
  | [] => pure []
  | a :: as => do
    let b ← f a
    let bs ← mapMList f as
    pure (b :: bs)

section Emit
variable {M : Type → Type} {W : Type} [Monad M] [Inhabited (Ops M W)]

def allList (xs : List W) : M W :=
  xs.foldlM Ops.land (Ops.const (M := M) (W := W) true)

def anyList (xs : List W) : M W :=
  xs.foldlM Ops.lor (Ops.const (M := M) (W := W) false)

def reduceF {A : Type} (ops : W → W → M W) (z : W)
    (xs : List A) (f : A → M W) : M W :=
  xs.foldlM (fun s a => do
    let x ← f a
    ops s x) z

def allFin (n : Nat) (f : Fin n → M W) : M W :=
  reduceF Ops.land (Ops.const (M := M) (W := W) true) (List.finRange n) f

def anyFin (n : Nat) (f : Fin n → M W) : M W :=
  reduceF Ops.lor (Ops.const (M := M) (W := W) false) (List.finRange n) f

def dualAnd (a b : Dual W) : M (Dual W) := do
  let p ← Ops.land a.1 b.1
  let n ← Ops.lor a.2 b.2
  pure (p,n)

def dualOr (a b : Dual W) : M (Dual W) := do
  let p ← Ops.lor a.1 b.1
  let n ← Ops.land a.2 b.2
  pure (p,n)

def dualXor (a b : Dual W) : M (Dual W) := do
  let p₁ ← Ops.land a.1 b.2
  let p₂ ← Ops.land a.2 b.1
  let n₁ ← Ops.land a.1 b.1
  let n₂ ← Ops.land a.2 b.2
  let p ← Ops.lor p₁ p₂
  let n ← Ops.lor n₁ n₂
  pure (p,n)

def dualConst (b : Bool) : Dual W :=
  (Ops.const (M := M) (W := W) b, Ops.const (M := M) (W := W) (!b))

def parity (xs : List (Dual W)) : M (Dual W) :=
  xs.foldlM dualXor (dualConst (M := M) (W := W) false)

def sameWord {w : Nat} (a : Word W w) (v : Fin w → Bool) : M W :=
  allFin w (fun j => pure (selected (a j) (v j)))

def addBits {w : Nat} (a b : Word W w) : M (Word W w) :=
  tabM w (fun i => dualXor (a i) (b i))

def mulBits {w : Nat} (constants : Fin w → Fin w → Fin w → Bool)
    (a b : Word W w) : M (Word W w) :=
  tabM w (fun i => do
    let pairs := (List.finRange w).flatMap (fun j => (List.finRange w).map (fun k => (j,k)))
    let chosen := pairs.filter (fun jk => constants i jk.1 jk.2)
    chosen.foldlM (fun acc jk => do
      let prod ← dualAnd (a jk.1) (b jk.2)
      dualXor acc prod) (dualConst (M := M) (W := W) false))

def affineBits {w o : Nat} (matrix : Fin o → Fin w → Bool) (offset : Fin o → Bool)
    (a : Word W w) : M (Word W o) :=
  tabM o (fun j =>
    ((List.finRange w).filter (matrix j)).foldlM
      (fun acc k => dualXor acc (a k)) (dualConst (M := M) (W := W) (offset j)))

def hornerBits {w : Nat} (constants : Fin w → Fin w → Fin w → Bool)
    (coeffs : List (Fin w → Bool)) (a : Word W w) : M (Word W w) :=
  coeffs.foldlM (fun acc c => do
    let p ← mulBits constants acc a
    addBits p (fun j => dualConst (M := M) (W := W) (c j)))
    (fun _ => dualConst (M := M) (W := W) false)

def lift {r b w : Nat} (src : Sketch W r b w) (f : Word W w → M W) : M W :=
  allFin r (fun h =>
    anyFin b (fun c => do
      let cand ← f (src h c).code
      Ops.land (src h c).present cand))

def mkSketch {r b w : Nat}
    (actPred : Fin r → Fin b → M W)
    (bitPred : Fin r → Fin b → Fin w → Bool → M W) : M (Sketch W r b w) :=
  tabM r (fun h => tabM b (fun c => do
    let present ← actPred h c
    let code ← tabM w (fun j => do
      let p ← bitPred h c j true
      let n ← bitPred h c j false
      pure (p,n))
    pure ⟨present, code⟩))

def project {r b w r' b' w' : Nat} (src : Sketch W r b w)
    (map : Word W w → M (Word W w')) (keep : Word W w → M W)
    (matchDest : Fin r' → Fin b' → Word W w' → M W) : M (Sketch W r' b' w') :=
  mkSketch
    (fun h c => lift src (fun x => do
      let k ← keep x
      let y ← map x
      let m ← matchDest h c y
      Ops.land k m))
    (fun h c j v => lift src (fun x => do
      let k ← keep x
      let y ← map x
      let m ← matchDest h c y
      let yes ← Ops.land k m
      Ops.land yes (selected (y j) v)))

structure Layout (M : Type → Type) (W : Type) (q w : Nat) where
  hashes : Nat
  buckets : Nat
  checkCell : Fin hashes → Fin buckets → Word W w → M W
  entries : Fin hashes → Fin buckets → List (Fin q)

def aggregate {q r b w : Nat} (src : Sketch W r b w)
    (layout : Layout M W q w) : M (Sketch W layout.hashes layout.buckets w) :=
  mkSketch
    (fun h c => lift src (layout.checkCell h c))
    (fun h c j v => lift src (fun x => do
      let m ← layout.checkCell h c x
      Ops.land m (selected (x j) v)))

def table {q w : Nat} (layout : Layout M W q w)
    (aggregateWords : Sketch W layout.hashes layout.buckets w)
    (word : Fin q → Fin w → Bool) (X : Fin q → W) :
    M (Fin layout.hashes → Fin layout.buckets → W) :=
  tabM layout.hashes (fun h => tabM layout.buckets (fun c => do
    let yes ← reduceF Ops.lor (Ops.const (M := M) (W := W) false) (layout.entries h c)
      (fun v => do
        let eq ← sameWord (aggregateWords h c).code (word v)
        Ops.land (X v) eq)
    Ops.land (aggregateWords h c).present yes))

def filterWord {q w : Nat} (layout : Layout M W q w)
    (V : Fin layout.hashes → Fin layout.buckets → W) (a : Word W w) : M W :=
  allFin layout.hashes (fun h =>
    anyFin layout.buckets (fun c => do
      let m ← layout.checkCell h c a
      Ops.land m (V h c)))

def step {q r b w : Nat} (src : Sketch W r b w)
    (word : Fin q → Fin w → Bool) (X : Fin q → W) (layout : Layout M W q w)
    (matchOwn : Fin r → Fin b → Word W w → M W) : M (Sketch W r b w) := do
  let agg ← aggregate src layout
  let V ← table layout agg word X
  project src (fun a => pure a) (filterWord layout V) matchOwn

def lookup {q r b w : Nat} (start : Sketch W r b w)
    (word : Fin q → Fin w → Bool) (X : Fin q → W) (layouts : List (Layout M W q w))
    (matchOwn : Fin r → Fin b → Word W w → M W) (h : Fin r) : M W := do
  let result ← layouts.foldlM (fun src layout => step src word X layout matchOwn) start
  anyFin b (fun c => pure (result h c).present)

end Emit
end Refute2003.BundleBuild
namespace Refute2003.BundleBuild

structure Sem (S W : Type) [Inhabited (Ops (StateM S) W)] where
  ext : S → S → Prop
  refl : ∀ s, ext s s
  trans : ∀ {s t u}, ext s t → ext t u → ext s u
  rep : S → W → Prop → Prop
  stabilize : ∀ {s t a p}, ext s t → rep s a p → rep t a p
  congr : ∀ {s a p q}, (p ↔ q) → rep s a p → rep s a q
  konst : ∀ s b, rep s (Ops.const (M := StateM S) (W := W) b) (b = true)
  land : ∀ {s a b p q}, rep s a p → rep s b q →
    let R := ((Ops.land a b : StateM S W).run s)
    ext s R.2 ∧ rep R.2 R.1 (p ∧ q)
  lor : ∀ {s a b p q}, rep s a p → rep s b q →
    let R := ((Ops.lor a b : StateM S W).run s)
    ext s R.2 ∧ rep R.2 R.1 (p ∨ q)

section
variable {S W : Type} [Inhabited (Ops (StateM S) W)] (v : Sem S W)

def Good {A : Type} (s : S) (p : StateM S A) (P : S → A → Prop) : Prop :=
  let R := p.run s
  v.ext s R.2 ∧ P R.2 R.1

theorem Good.ret {A : Type} (s : S) (a : A) (P : S → A → Prop) (h : P s a) :
    Good v s (pure a) P :=
  ⟨v.refl s, h⟩

theorem Good.bind {A B : Type} {s : S} {p : StateM S A} {f : A → StateM S B}
    {P : S → A → Prop} {Q : S → B → Prop} (h : Good v s p P)
    (hf : ∀ t a, v.ext s t → P t a → Good v t (f a) Q) :
    Good v s (p >>= f) Q := by
  have ht := hf (p.run s).2 (p.run s).1 h.1 h.2
  exact ⟨v.trans h.1 ht.1, ht.2⟩

theorem Good.post {A : Type} {s : S} {p : StateM S A} {P Q : S → A → Prop}
    (h : Good v s p P) (imp : ∀ t a, P t a → Q t a) : Good v s p Q :=
  ⟨h.1, imp _ _ h.2⟩

theorem Good.postExt {A : Type} {s : S} {p : StateM S A} {P Q : S → A → Prop}
    (h : Good v s p P) (imp : ∀ t a, v.ext s t → P t a → Q t a) : Good v s p Q :=
  ⟨h.1, imp _ _ h.1 h.2⟩

theorem const_true (s : S) : v.rep s (Ops.const (M := StateM S) (W := W) true) True :=
  v.congr (by simp) (v.konst s true)

theorem const_false (s : S) : v.rep s (Ops.const (M := StateM S) (W := W) false) False :=
  v.congr (by simp) (v.konst s false)

theorem land_good {s : S} {a b : W} {p q : Prop} (ha : v.rep s a p) (hb : v.rep s b q) :
    Good v s ((Ops.land a b) : StateM S W) (fun t c => v.rep t c (p ∧ q)) :=
  v.land ha hb

theorem lor_good {s : S} {a b : W} {p q : Prop} (ha : v.rep s a p) (hb : v.rep s b q) :
    Good v s ((Ops.lor a b) : StateM S W) (fun t c => v.rep t c (p ∨ q)) :=
  v.lor ha hb

end
end Refute2003.BundleBuild
namespace Refute2003.BundleBuild

structure Budget (M : Type → Type) [Monad M] where
  withinCost : {A : Type} → M A → Nat → Prop
  weakenCost {A : Type} {p : M A} {k l : Nat} : withinCost p k → k ≤ l → withinCost p l
  returnCost {A : Type} (a : A) : withinCost (pure a) 0
  bindCost {A B : Type} {p : M A} {f : A → M B} {k l : Nat} :
    withinCost p k → (∀ a, withinCost (f a) l) → withinCost (p >>= f) (k+l)

abbrev Budget.within {M : Type → Type} [Monad M] [Inhabited (Budget M)]
    {A : Type} (p : M A) (k : Nat) : Prop :=
  (default : Budget M).withinCost p k

theorem Budget.weaken {M : Type → Type} [Monad M] [Inhabited (Budget M)]
    {A : Type} {p : M A} {k l : Nat} : Budget.within p k → k ≤ l → Budget.within p l :=
  (default : Budget M).weakenCost

theorem Budget.ret {M : Type → Type} [Monad M] [Inhabited (Budget M)] {A : Type} (a : A) :
    Budget.within (pure a : M A) 0 :=
  (default : Budget M).returnCost a

theorem Budget.seq {M : Type → Type} [Monad M] [Inhabited (Budget M)]
    {A B : Type} {p : M A} {f : A → M B} {k l : Nat} :
    Budget.within p k → (∀ a, Budget.within (f a) l) → Budget.within (p >>= f) (k+l) :=
  (default : Budget M).bindCost

structure UnitGateBudget (M : Type → Type) (W : Type) [Monad M]
    [Inhabited (Ops M W)] [Inhabited (Budget M)] : Prop where
  andCost (a b : W) : Budget.within (Ops.land a b : M W) 1
  orCost (a b : W) : Budget.within (Ops.lor a b : M W) 1

theorem UnitGateBudget.land {M : Type → Type} {W : Type} [Monad M]
    [Inhabited (Ops M W)] [Inhabited (Budget M)] [Fact (UnitGateBudget M W)] (a b : W) :
    Budget.within (Ops.land a b : M W) 1 :=
  (Fact.out : UnitGateBudget M W).andCost a b

theorem UnitGateBudget.lor {M : Type → Type} {W : Type} [Monad M]
    [Inhabited (Ops M W)] [Inhabited (Budget M)] [Fact (UnitGateBudget M W)] (a b : W) :
    Budget.within (Ops.lor a b : M W) 1 :=
  (Fact.out : UnitGateBudget M W).orCost a b

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sumFin n (fun i => f i.succ)

def sumList {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a::as => f a + sumList f as

theorem sumFin_const (n k : Nat) : sumFin n (fun _ => k) = n*k := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp [sumFin, ih, Nat.succ_mul, Nat.add_comm]

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun a => f a + g a) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul (n c : Nat) (f : Fin n → Nat) :
    sumFin n (fun a => f a * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp [sumFin, ih, Nat.add_mul]

theorem sumList_const {A : Type} (xs : List A) (c : Nat) :
    sumList (fun _ => c) xs = xs.length*c := by
  induction xs with
  | nil => simp [sumList]
  | cons a as ih => simp [sumList, ih, Nat.succ_mul, Nat.add_comm]

section BudgetLemmas
variable {M : Type → Type} [Monad M] [Inhabited (Budget M)]

theorem then_ret {A B : Type} {p : M A} {k : Nat} (f : A → B)
    (h : Budget.within p k) : Budget.within (p >>= fun a => pure (f a)) k := by
  simpa using Budget.seq h (fun a => Budget.ret (M := M) (f a))

theorem tab_cost {A : Type} (n : Nat) (f : Fin n → M A) (c : Fin n → Nat)
    (h : ∀ i, Budget.within (f i) (c i)) : Budget.within (tabM n f) (sumFin n c) := by
  induction n with
  | zero => exact Budget.ret Fin.elim0
  | succ n ih =>
    change Budget.within (f 0 >>= fun hd => tabM n (fun i => f i.succ) >>=
      fun (tl : Fin n → A) => (pure (fun i : Fin (n+1) => Fin.cases hd tl i) : M (Fin (n+1) → A))) (c 0 + sumFin n (fun i => c i.succ))
    exact Budget.seq (h 0) (fun hd => then_ret (fun (tl : Fin n → A) => Fin.cases (motive := fun _ => A) hd tl) (ih _ _ (fun i => h i.succ)))

theorem tab_uniform {A : Type} (n : Nat) (f : Fin n → M A) (c : Nat)
    (h : ∀ i, Budget.within (f i) c) : Budget.within (tabM n f) (n*c) := by
  rw [←sumFin_const n c]
  exact tab_cost n f (fun _ => c) h

theorem fold_cost {A S : Type} (xs : List A) (f : S → A → M S)
    (c : A → Nat) (h : ∀ (s : S) (a : A), Budget.within (f s a) (c a)) (s : S) :
    Budget.within (xs.foldlM f s) (sumList c xs) := by
  induction xs generalizing s with
  | nil => exact Budget.ret s
  | cons a as ih =>
    change Budget.within (f s a >>= fun t => as.foldlM f t) (c a + sumList c as)
    exact Budget.seq (h s a) ih

theorem fold_uniform {A S : Type} (xs : List A) (f : S → A → M S)
    (c : Nat) (h : ∀ (s : S) (a : A), Budget.within (f s a) c) (s : S) :
    Budget.within (xs.foldlM f s) (xs.length*c) := by
  rw [←sumList_const xs c]
  exact fold_cost xs f (fun _ => c) h s

end BudgetLemmas

section Gates
variable {M : Type → Type} {W : Type} [Monad M] [Inhabited (Ops M W)] [Inhabited (Budget M)] [Fact (UnitGateBudget M W)]

theorem land_cost (a b : W) : Budget.within (Ops.land a b : M W) 1 :=
  UnitGateBudget.land a b

theorem lor_cost (a b : W) : Budget.within (Ops.lor a b : M W) 1 :=
  UnitGateBudget.lor a b

end Gates
end Refute2003.BundleBuild
namespace Refute2003

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm
open PEqualNP.MetaComplexity.NestedCover

inductive AOOp where
  | and
  | or

def AOOp.compile : AOOp → GateOp
  | .and => .and
  | .or => .or

def AOOp.eval : AOOp → Bool → Bool → Bool
  | .and => (· && ·)
  | .or => (· || ·)

theorem AOOp.eval_compile (op : AOOp) (a b : Bool) :
    op.compile.eval [a, b] = op.eval a b := by
  cases op <;> cases a <;> cases b <;> rfl

def mkGate (op : AOOp) (a b : Fin m) : Gate :=
  ⟨op.compile, [a.val, b.val]⟩

inductive Program (n : Nat) : Nat → Type
  | nil : Program n 0
  | push : Program n s → AOOp → Fin (n+s) → Fin (n+s) → Program n (s+1)

def Program.gates : Program n s → List Gate
  | .nil => []
  | .push P op a b => P.gates ++ [mkGate op a b]

@[simp] theorem Program.gates_length (P : Program n s) : P.gates.length = s := by
  induction P <;> simp_all [gates]

def Program.toCircuit (P : Program n s) (o : Fin (n+s)) : Circuit :=
  ⟨P.gates, o.val⟩

@[simp] theorem Program.size_toCircuit (P : Program n s) (o : Fin (n+s)) :
    (P.toCircuit o).size = s := P.gates_length

theorem Program.valid_output (P : Program n s) (o : Fin (n+s)) :
    (P.toCircuit o).output < n+(P.toCircuit o).size := by
  simpa [toCircuit, Circuit.size] using o.isLt

theorem Program.gate_ops (P : Program n s) :
    ∀ g ∈ P.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 := by
  induction P with
  | nil => simp [gates]
  | @push s P op a b ih =>
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact ih g h
    · have he : g = mkGate op a b := by simpa using h
      subst g
      cases op <;> simp [mkGate, AOOp.compile]

theorem Program.gate_back (P : Program n s) :
    ∀ j < s, ∀ i ∈ (P.gates.getD j ⟨.or, []⟩).inputs, i < n+j := by
  induction P with
  | nil => simp
  | @push s P op a b ih =>
    intro j hj i hi
    by_cases h : j < s
    · rw [gates, List.getD_append _ _ _ _ (by simpa using h)] at hi
      exact ih j h i hi
    · have hej : j = s := by omega
      subst j
      rw [gates, List.getD_append_right _ _ _ _ (by simp), gates_length,
        Nat.sub_self] at hi
      have hh : i = a.val ∨ i = b.val := by simpa [mkGate] using hi
      rcases hh with rfl | rfl
      · exact a.isLt
      · exact b.isLt

theorem Program.toCircuit_IsAO2 (P : Program n s) (o : Fin (n+s)) :
    IsAO2 n (P.toCircuit o) := by
  refine ⟨fun g hg => (P.gate_ops g hg).1, ?_, fun g hg => (P.gate_ops g hg).2⟩
  intro j hj i hi
  exact P.gate_back j (by simpa [toCircuit] using hj) i hi

def Program.wires (P : Program n s) (x : Fin n → Bool) : List Bool :=
  match P with
  | .nil => List.ofFn x
  | .push Q op a b =>
    let r := Q.wires x
    r ++ [op.eval (r.getD a.val false) (r.getD b.val false)]

@[simp] theorem Program.wires_length (P : Program n s) (x : Fin n → Bool) :
    (P.wires x).length = n+s := by
  induction P <;> simp_all [wires, Nat.add_assoc]

def Program.read (P : Program n s) (x : Fin n → Bool) (a : Fin (n+s)) : Bool :=
  (P.wires x).getD a.val false

theorem Program.read_input (P : Program n s) (x : Fin n → Bool) (a : Fin n) :
    P.read x (Fin.castLE (Nat.le_add_right n s) a) = x a := by
  induction P with
  | nil => simp [read, wires, List.getD_eq_getElem?_getD]
  | @push s P op l r ih =>
    unfold read at *
    simp only [wires, Fin.val_castLE]
    rw [List.getD_append _ _ _ _ (by rw [wires_length]; omega)]
    exact ih

theorem Program.read_old (P : Program n s) (x : Fin n → Bool) (op : AOOp)
    (l r a : Fin (n+s)) :
    (P.push op l r).read x (Fin.castSucc a) = P.read x a := by
  simp only [read, wires, Fin.val_castSucc]
  rw [List.getD_append _ _ _ _ (by simpa using a.isLt)]

theorem Program.read_new (P : Program n s) (x : Fin n → Bool) (op : AOOp)
    (l r : Fin (n+s)) :
    (P.push op l r).read x (Fin.last (n+s)) = op.eval (P.read x l) (P.read x r) := by
  simp only [read, wires, Fin.val_last]
  rw [List.getD_append_right _ _ _ _ (by simp), wires_length, Nat.sub_self]
  rfl

theorem Program.toCircuit_wires (P : Program n s) (x : Fin n → Bool)
    (o : Fin (n+s)) : (P.toCircuit o).wires (List.ofFn x) = P.wires x := by
  induction P with
  | nil => rfl
  | @push s P op l r ih =>
    have h : (P.toCircuit l).wires (List.ofFn x) = P.wires x := ih l
    change P.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (List.ofFn x) = P.wires x at h
    simp only [toCircuit, Circuit.wires, gates, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h]
    simp only [mkGate, List.map_cons, List.map_nil, AOOp.eval_compile, wires]

theorem Program.toCircuit_eval (P : Program n s) (x : Fin n → Bool)
    (o : Fin (n+s)) : (P.toCircuit o).eval (List.ofFn x) = P.read x o := by
  simp only [Circuit.eval, toCircuit_wires]
  rfl

inductive Ref (m : Nat) where
  | const : Bool → Ref m
  | wire : Fin m → Ref m

def Ref.castLE (h : m ≤ k) : Ref m → Ref k
  | .const c => .const c
  | .wire w => .wire (Fin.castLE h w)

def Ref.read (P : Program n s) (x : Fin n → Bool) : Ref (n+s) → Bool
  | .const c => c
  | .wire w => P.read x w

inductive Extends : Program n s → Program n t → Prop
  | refl (P : Program n s) : Extends P P
  | more {P : Program n s} {Q : Program n t} (h : Extends P Q)
      (op : AOOp) (a b : Fin (n+t)) : Extends P (Q.push op a b)

theorem Extends.le {P : Program n s} {Q : Program n t} (h : Extends P Q) : s ≤ t := by
  induction h with
  | refl => exact le_rfl
  | more _ _ _ _ ih => exact ih.trans (Nat.le_succ _)

theorem Extends.trans {P : Program n s} {Q : Program n t} {R : Program n u}
    (h : Extends P Q) (h' : Extends Q R) : Extends P R := by
  induction h' with
  | refl => exact h
  | more _ op a b ih => exact ih h |>.more op a b

theorem Extends.read {P : Program n s} {Q : Program n t} (h : Extends P Q)
    (x : Fin n → Bool) (a : Fin (n+s)) :
    Q.read x (Fin.castLE (Nat.add_le_add_left h.le n) a) = P.read x a := by
  induction h with
  | refl => rfl
  | more hm op l r ih =>
    have he : Fin.castLE (Nat.add_le_add_left (hm.more op l r).le n) a =
        (Fin.castLE (Nat.add_le_add_left hm.le n) a).castSucc := Fin.ext rfl
    rw [he, Program.read_old, ih]

/-- Append exactly `t` OR gates, each reading the first input twice. -/
def Program.appendOrInputs (P : Program n s) (nonempty : 0 < n) : (t : ℕ) → Program n (s + t)
  | 0 => P
  | t + 1 =>
    let first : Fin (n + (s + t)) := ⟨0, nonempty.trans_le (Nat.le_add_right n _)⟩
    (P.appendOrInputs nonempty t).push .or first first

theorem Program.appendOrInputs_extends (P : Program n s) (nonempty : 0 < n) (t : ℕ) :
    Extends P (P.appendOrInputs nonempty t) := by
  induction t with
  | zero => exact Extends.refl P
  | succ _ ih => exact ih.more .or _ _

theorem Program.appendOrInputs_read (P : Program n s) (nonempty : 0 < n) (t : ℕ)
    (x : Fin n → Bool) (out : Fin (n + s)) :
    (P.appendOrInputs nonempty t).read x
        (Fin.castLE (Nat.add_le_add_left (Nat.le_add_right s t) n) out) = P.read x out :=
  (P.appendOrInputs_extends nonempty t).read x out

private theorem eval_mkGate_or_true_false (a b : Fin m) :
    (mkGate .or a b).op.eval [true, false] = true := rfl

theorem Program.appendOrInputs_count (P : Program n s) (nonempty : 0 < n) (t : ℕ) :
    ((P.appendOrInputs nonempty t).gates.filter (fun g => g.op.eval [true, false])).length =
      (P.gates.filter (fun g => g.op.eval [true, false])).length + t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [Program.appendOrInputs, Program.gates, List.filter_cons, eval_mkGate_or_true_false,
      ih, Nat.add_assoc]

theorem Program.appendOrInputs_count_ge (P : Program n s) (nonempty : 0 < n) (t : ℕ) :
    t ≤ ((P.appendOrInputs nonempty t).gates.filter (fun g => g.op.eval [true, false])).length := by
  rw [P.appendOrInputs_count nonempty t]
  omega

theorem Extends.readRef {P : Program n s} {Q : Program n t} (h : Extends P Q)
    (x : Fin n → Bool) (a : Ref (n+s)) :
    Ref.read Q x (a.castLE (Nat.add_le_add_left h.le n)) = Ref.read P x a := by
  cases a with
  | const c => rfl
  | wire a => exact h.read x a

structure Build (P : Program n s) (k : Nat) (O : Nat → Type) where
  stop : Nat
  prog : Program n stop
  prefixProof : Extends P prog
  bound : stop ≤ s+k
  out : O (n+stop)

def Build.liftRef {P : Program n s} {O : Nat → Type} {k : Nat}
    (r : Build P k O) (a : Ref (n+s)) : Ref (n+r.stop) :=
  a.castLE (Nat.add_le_add_left r.prefixProof.le n)

theorem Build.liftRef_read {P : Program n s} {O : Nat → Type} {k : Nat}
    (r : Build P k O) (x : Fin n → Bool) (a : Ref (n+s)) :
    Ref.read r.prog x (r.liftRef a) = Ref.read P x a :=
  r.prefixProof.readRef x a

def Build.pure (P : Program n s) (a : O (n+s)) : Build P k O :=
  ⟨s, P, .refl P, Nat.le_add_right s k, a⟩

def Build.bind {P : Program n s} {k j : Nat} {I O : Nat → Type}
    (a : Build P k I) (b : Build a.prog j O) : Build P (k+j) O :=
  ⟨b.stop, b.prog, a.prefixProof.trans b.prefixProof, by
    have h := Nat.add_le_add_right a.bound j
    have h' := b.bound
    omega, b.out⟩

def emit (P : Program n s) (op : AOOp) (a b : Ref (n+s)) : Build P 1 Ref :=
  match a, b with
  | .wire a, .wire b =>
    ⟨s+1, P.push op a b, (Extends.refl P).more op a b, le_rfl,
      .wire (Fin.last (n+s))⟩
  | .const a, .const b => .pure P (.const (op.eval a b))
  | .const false, .wire b => .pure P (match op with | .and => .const false | .or => .wire b)
  | .const true, .wire b => .pure P (match op with | .and => .wire b | .or => .const true)
  | .wire a, .const false => .pure P (match op with | .and => .const false | .or => .wire a)
  | .wire a, .const true => .pure P (match op with | .and => .wire a | .or => .const true)

theorem emit_correct (P : Program n s) (x : Fin n → Bool) (op : AOOp)
    (a b : Ref (n+s)) :
    let r := emit P op a b
    Ref.read r.prog x r.out = op.eval (Ref.read P x a) (Ref.read P x b) := by
  cases a with
  | const a =>
    cases b with
    | const b => simp [emit, Build.pure, Ref.read]
    | wire b => cases a <;> cases op <;> simp [emit, Build.pure, Ref.read, AOOp.eval]
  | wire a =>
    cases b with
    | const b => cases b <;> cases op <;> simp [emit, Build.pure, Ref.read, AOOp.eval]
    | wire b => exact P.read_new x op a b

end Refute2003
namespace Refute2003

abbrev Machine (n : Nat) := (s : Nat) × Program n s
abbrev Code (n : Nat) := StateM (Machine n)

def Machine.Extends (S T : Machine n) : Prop := Refute2003.Extends S.2 T.2

theorem Machine.Extends.refl (S : Machine n) : S.Extends S := Refute2003.Extends.refl _

theorem Machine.Extends.trans {S T U : Machine n}
    (a : S.Extends T) (b : T.Extends U) : S.Extends U :=
  Refute2003.Extends.trans a b

theorem Machine.Extends.le {S T : Machine n} (h : S.Extends T) : S.1 ≤ T.1 :=
  Refute2003.Extends.le h

def Machine.empty (n : Nat) : Machine n := ⟨0, .nil⟩

inductive Signal where
  | const : Bool → Signal
  | index : Nat → Signal

def Signal.valid (S : Machine n) : Signal → Prop
  | .const _ => True
  | .index i => i < n+S.1

def Signal.read (S : Machine n) (x : Fin n → Bool) : Signal → Bool
  | .const c => c
  | .index w => (S.2.wires x).getD w false

def Signal.ofRef {m : Nat} : Ref m → Signal
  | .const b => .const b
  | .wire i => .index i.val

def Signal.asRef (S : Machine n) : Signal → Ref (n+S.1)
  | .const b => .const b
  | .index i => if h : i < n+S.1 then .wire ⟨i,h⟩ else .const false

theorem Signal.ofRef_valid (S : Machine n) (a : Ref (n+S.1)) : (ofRef a).valid S := by
  cases a with
  | const b => trivial
  | wire i => exact i.isLt

theorem Signal.read_ofRef (S : Machine n) (x : Fin n → Bool) (a : Ref (n+S.1)) :
    (Signal.ofRef a).read S x = Ref.read S.2 x a := by cases a <;> rfl

theorem Signal.read_asRef (S : Machine n) (x : Fin n → Bool) (a : Signal) :
    Ref.read S.2 x (a.asRef S) = a.read S x := by
  cases a with
  | const b => rfl
  | index i =>
    by_cases h : i < n+S.1
    · simp [asRef, h, Ref.read, read, Program.read]
    · have hw : (S.2.wires x).length ≤ i := by
        rw [Program.wires_length]
        omega
      simp [asRef, h, Ref.read, read, List.getD_eq_default (S.2.wires x) false hw]

def Signal.input (i : Fin n) : Signal := .index i.val

theorem Signal.input_valid (S : Machine n) (i : Fin n) : (Signal.input i).valid S := by
  change i.val < n+S.1
  omega

theorem Signal.read_input (S : Machine n) (x : Fin n → Bool) (i : Fin n) :
    (Signal.input i).read S x = x i :=
  S.2.read_input x i

theorem Signal.valid_of_extends {S T : Machine n} {a : Signal}
    (h : S.Extends T) (ha : a.valid S) : a.valid T := by
  cases a with
  | const b => trivial
  | index i =>
    change i < n+S.1 at ha
    change i < n+T.1
    have ht := h.le
    omega

theorem Signal.read_of_extends {S T : Machine n} {a : Signal}
    (h : S.Extends T) (ha : a.valid S) (x : Fin n → Bool) :
    a.read T x = a.read S x := by
  cases a with
  | const b => rfl
  | index i =>
    change i < n+S.1 at ha
    exact Refute2003.Extends.read h x ⟨i,ha⟩

def emitCode (op : AOOp) (a b : Signal) : Code n Signal :=
  fun S =>
    let r := emit S.2 op (a.asRef S) (b.asRef S)
    (.ofRef r.out, ⟨r.stop,r.prog⟩)

theorem emitCode_append (op : AOOp) (a b : Signal) (S : Machine n) :
    S.Extends ((emitCode op a b).run S).2 :=
  (emit S.2 op (a.asRef S) (b.asRef S)).prefixProof

theorem emitCode_bound (op : AOOp) (a b : Signal) (S : Machine n) :
    ((emitCode op a b).run S).2.1 ≤ S.1+1 :=
  (emit S.2 op (a.asRef S) (b.asRef S)).bound

theorem emitCode_valid (op : AOOp) (a b : Signal) (S : Machine n) :
    ((emitCode op a b).run S).1.valid ((emitCode op a b).run S).2 :=
  Signal.ofRef_valid _ _

theorem emitCode_eval (op : AOOp) (a b : Signal) (S : Machine n) (x : Fin n → Bool) :
    ((emitCode op a b).run S).1.read ((emitCode op a b).run S).2 x =
      op.eval (a.read S x) (b.read S x) := by
  let r := emit S.2 op (a.asRef S) (b.asRef S)
  change (Signal.ofRef r.out).read ⟨r.stop,r.prog⟩ x = _
  rw [Signal.read_ofRef]
  change Ref.read r.prog x r.out = _
  rw [emit_correct, Signal.read_asRef, Signal.read_asRef]

instance physicalOps (n : Nat) : Inhabited (BundleBuild.Ops (Code n) Signal) where
  default := {
    constant := .const
    andGate := emitCode .and
    orGate := emitCode .or
  }

theorem run_pure (a : A) (S : Machine n) : ((pure a : Code n A).run S) = (a,S) := rfl

theorem run_bind (a : Code n A) (b : A → Code n B) (S : Machine n) :
    ((a >>= b).run S) = (b (a.run S).1).run (a.run S).2 := rfl

def Realizes (S : Machine n) (x : Fin n → Bool) (a : Signal) (v : Bool) : Prop :=
  a.valid S ∧ a.read S x = v

theorem Realizes.mono {S T : Machine n} {x : Fin n → Bool} {a : Signal} {v : Bool}
    (hr : Realizes S x a v) (h : S.Extends T) : Realizes T x a v :=
  ⟨Signal.valid_of_extends h hr.1, (Signal.read_of_extends h hr.1 x).trans hr.2⟩

theorem Realizes.ofConst (S : Machine n) (x : Fin n → Bool) (b : Bool) :
    Realizes S x (.const b) b := ⟨trivial,rfl⟩

theorem Realizes.ofInput (S : Machine n) (x : Fin n → Bool) (i : Fin n) :
    Realizes S x (Signal.input i) (x i) :=
  ⟨Signal.input_valid S i, Signal.read_input S x i⟩

theorem Realizes.emit {S : Machine n} {x : Fin n → Bool} {a b : Signal} {p q : Bool}
    (ha : Realizes S x a p) (hb : Realizes S x b q) (op : AOOp) :
    Realizes ((emitCode op a b).run S).2 x ((emitCode op a b).run S).1 (op.eval p q) := by
  refine ⟨emitCode_valid op a b S, ?_⟩
  rw [emitCode_eval, ha.2, hb.2]

end Refute2003
namespace Refute2003

def physicalWithin (a : Code n A) (k : Nat) : Prop :=
  ∀ S, S.Extends (a.run S).2 ∧ (a.run S).2.1 ≤ S.1+k

instance physicalBudget (n : Nat) : Inhabited (BundleBuild.Budget (Code n)) where
  default := {
    withinCost := physicalWithin
    weakenCost h hk S := ⟨(h S).1, (h S).2.trans (Nat.add_le_add_left hk _)⟩
    returnCost _ S := ⟨Machine.Extends.refl S, Nat.le_refl _⟩
    bindCost := by
      intro A B p f k l h g S
      change S.Extends ((p >>= f).run S).2 ∧ ((p >>= f).run S).2.1 ≤ S.1+(k+l)
      rw [run_bind]
      have h₁ := h S
      have h₂ := g (p.run S).1 (p.run S).2
      refine ⟨h₁.1.trans h₂.1, ?_⟩
      have h₃ := h₁.2
      have h₄ := h₂.2
      omega
  }

instance physicalUnitBudget (n : Nat) : Fact (BundleBuild.UnitGateBudget (Code n) Signal) where
  out := {
    andCost a b S := ⟨emitCode_append .and a b S, emitCode_bound .and a b S⟩
    orCost a b S := ⟨emitCode_append .or a b S, emitCode_bound .or a b S⟩
  }

theorem budget_append (a : Code n A) (k : Nat)
    (h : BundleBuild.Budget.within a k) (S : Machine n) : S.Extends (a.run S).2 :=
  (h S).1

theorem budget_size (a : Code n A) (k : Nat)
    (h : BundleBuild.Budget.within a k) (S : Machine n) : (a.run S).2.1 ≤ S.1+k :=
  (h S).2

end Refute2003
namespace Refute2003
open BundleBuild

def AOOp.prop : AOOp → Prop → Prop → Prop
  | .and => And
  | .or => Or

theorem AOOp.eval_iff (op : AOOp) (a b : Bool) :
    op.eval a b = true ↔ op.prop (a = true) (b = true) := by
  cases op <;> cases a <;> cases b <;> simp [AOOp.eval, AOOp.prop]

def Truth (S : Machine n) (x : Fin n → Bool) (a : Signal) (P : Prop) : Prop :=
  a.valid S ∧ (a.read S x = true ↔ P)

theorem Truth.mono {S T : Machine n} {x : Fin n → Bool} {a : Signal} {P : Prop}
    (ha : Truth S x a P) (h : S.Extends T) : Truth T x a P := by
  refine ⟨Signal.valid_of_extends h ha.1, ?_⟩
  rw [Signal.read_of_extends h ha.1 x]
  exact ha.2

theorem Truth.congr {S : Machine n} {x : Fin n → Bool} {a : Signal} {P Q : Prop}
    (ha : Truth S x a P) (h : P ↔ Q) : Truth S x a Q :=
  ⟨ha.1,ha.2.trans h⟩

theorem Truth.ofConst (S : Machine n) (x : Fin n → Bool) (b : Bool) :
    Truth S x (.const b) (b = true) := ⟨trivial,Iff.rfl⟩

theorem Truth.ofInput (S : Machine n) (x : Fin n → Bool) (i : Fin n) :
    Truth S x (Signal.input i) (x i = true) := by
  exact ⟨Signal.input_valid S i, by rw [Signal.read_input]⟩

theorem Truth.emit {S : Machine n} {x : Fin n → Bool} {a b : Signal} {P Q : Prop}
    (ha : Truth S x a P) (hb : Truth S x b Q) (op : AOOp) :
    Truth ((emitCode op a b).run S).2 x ((emitCode op a b).run S).1 (op.prop P Q) := by
  refine ⟨emitCode_valid op a b S, ?_⟩
  rw [emitCode_eval, AOOp.eval_iff, ha.2, hb.2]

def physicalSem (x : Fin n → Bool) : BundleBuild.Sem (Machine n) Signal where
  ext := Machine.Extends
  refl := Machine.Extends.refl
  trans := Machine.Extends.trans
  rep := fun S a P => Truth S x a P
  stabilize h h' := h'.mono h
  congr h h' := h'.congr h
  konst S b := Truth.ofConst S x b
  land ha hb := ⟨emitCode_append .and _ _ _, ha.emit hb .and⟩
  lor ha hb := ⟨emitCode_append .or _ _ _, ha.emit hb .or⟩

end Refute2003

namespace Refute2003
open BundleBuild
example (n : ℕ) (a b : Signal) : Budget.within (Ops.land a b : Code n Signal) 1 := land_cost a b
end Refute2003
end PEqualNP.Outside.L_meta_9003
