import HornRefutation
import MonotoneHornCut

namespace PEqualNP.ResolutionCover.SliceComparator.MonotoneHornCut

open HornCut (Rule)
open PEqualNP.Outside.L_lib_823 (Cb)

inductive Gate (W : Type)
  | inputConstant (b : Bool)
  | conj (a b : W)
  | disj (a b : W)

namespace Gate

variable {W V : Type}

def eval : Gate W → (W → Bool) → Bool
  | .inputConstant b, _ => b
  | .conj a b, x => x a && x b
  | .disj a b, x => x a || x b

theorem eval_mono (g : Gate W) : Monotone g.eval := by
  intro x y below
  apply Bool.le_iff_imp.mpr
  cases g with
  | inputConstant b => exact id
  | conj a b =>
    simp only [eval,Bool.and_eq_true]
    exact fun h => ⟨Bool.le_iff_imp.mp (below a) h.1,Bool.le_iff_imp.mp (below b) h.2⟩
  | disj a b =>
    simp only [eval,Bool.or_eq_true]
    exact Or.imp (Bool.le_iff_imp.mp (below a)) (Bool.le_iff_imp.mp (below b))

def rules (rename : W → V) (out : V) : Gate W → List (Rule V)
  | .inputConstant false => []
  | .inputConstant true => [⟨[],some out⟩]
  | .conj a b => [⟨[rename a,rename b],some out⟩]
  | .disj a b => [⟨[rename a],some out⟩, ⟨[rename b],some out⟩]

theorem rules_iff (g : Gate W) (rename : W → V) (out : V) (x : V → Bool) :
    (∀ r ∈ g.rules rename out, r.Holds x) ↔ g.eval (x ∘ rename) ≤ x out := by
  cases g with
  | inputConstant b => cases b <;> simp [rules,eval,Rule.Holds,Bool.le_iff_imp]
  | conj a b =>
    simp [rules,eval,Rule.Holds,Bool.le_iff_imp]
  | disj a b =>
    simp [rules,eval,Rule.Holds,Bool.le_iff_imp,or_imp,forall_and]

def width {V : Type} (r : Rule V) : ℕ :=
  r.body.length + if r.head.isSome then 1 else 0

theorem rules_width (g : Gate W) (rename : W → V) (out : V) (r : Rule V)
    (mem : r ∈ g.rules rename out) : width r ≤ 3 := by
  cases g with
  | inputConstant b =>
    cases b <;> simp [rules] at mem
    subst r
    simp [width]
  | conj a b =>
    simp [rules] at mem
    subst r
    simp [width]
  | disj a b =>
    simp [rules] at mem
    rcases mem with rfl | rfl <;> simp [width]

end Gate

/-- Each gate may read a raw bit or one of its predecessors. -/
structure Tape (n k : ℕ) where
  op : (i : Fin k) → Gate (Fin n ⊕ Fin i.val)
  output : Fin n ⊕ Fin k

namespace Tape

variable {n k : ℕ} (T : Tape n k)

def earlier (i : Fin k) (j : Fin i.val) : Fin k :=
  j.castLE (Nat.le_of_lt i.isLt)

def evalGate (x : LayeredWord n) (i : Fin k) : Bool :=
  (T.op i).eval (Sum.elim x (fun j => evalGate x (earlier i j)))
termination_by i.val
decreasing_by exact j.isLt

def eval (x : LayeredWord n) : Bool := Sum.elim x (T.evalGate x) T.output

def Closed (x : LayeredWord n) (z : LayeredWord k) : Prop :=
  ∀ i : Fin k, (T.op i).eval (Sum.elim x (fun j => z (earlier i j))) ≤ z i

def Trace (x : LayeredWord n) (z : LayeredWord k) : Prop :=
  T.Closed x z ∧ Sum.elim x z T.output = false

private instance closedDecidable (x : LayeredWord n) (z : LayeredWord k) :
    Decidable (T.Closed x z) := by unfold Closed; infer_instance

instance traceDecidable (x : LayeredWord n) (z : LayeredWord k) :
    Decidable (T.Trace x z) := by unfold Trace; infer_instance

def verifier : FiniteVerifier n k := fun x z => decide (T.Trace x z)

theorem evalGate_closed (x : LayeredWord n) : T.Closed x (T.evalGate x) := by
  intro i
  conv_rhs => rw [evalGate]

theorem evalGate_le {x y : LayeredWord n} (below : x ≤ y) {z : LayeredWord k}
    (closed : T.Closed y z) (i : Fin k) : T.evalGate x i ≤ z i := by
  rw [evalGate]
  refine ((T.op i).eval_mono ?_).trans (closed i)
  intro p
  rcases p with a | j
  · exact below a
  · exact evalGate_le below closed (earlier i j)
termination_by i.val
decreasing_by exact j.isLt

theorem eval_mono : Monotone T.eval := by
  intro x y below
  unfold eval
  cases g : T.output with
  | inl i => exact below i
  | inr i => exact T.evalGate_le below (T.evalGate_closed y) i

theorem projects_false : ProjectsFalse T.verifier T.eval := by
  intro x
  constructor
  · rintro ⟨z,accept⟩
    obtain ⟨closed,no⟩ := of_decide_eq_true accept
    have below : T.eval x ≤ Sum.elim x z T.output := by
      unfold eval
      cases T.output with
      | inl i => exact le_rfl
      | inr i => exact T.evalGate_le le_rfl closed i
    rw [no] at below
    apply Bool.eq_false_of_not_eq_true
    intro yes
    exact Bool.false_ne_true (Bool.le_iff_imp.mp below yes)
  · intro no
    exact ⟨T.evalGate x,decide_eq_true ⟨T.evalGate_closed x,no⟩⟩

def prefixWires (i : Fin k) : Fin n ⊕ Fin i.val → Fin n ⊕ Fin k :=
  Sum.map id (earlier i)

def gateRules (i : Fin k) : List (Rule (Fin n ⊕ Fin k)) :=
  (T.op i).rules (prefixWires i) (.inr i)

def traceRules : List (Rule (Fin n ⊕ Fin k)) :=
  (List.finRange k).flatMap T.gateRules ++ [⟨[T.output],none⟩]

theorem traceRules_iff (x : LayeredWord n) (z : LayeredWord k) :
    (∀ r ∈ T.traceRules, r.Holds (Sum.elim x z)) ↔ T.Trace x z := by
  have gateOk (i : Fin k) :
      (∀ r ∈ T.gateRules i, r.Holds (Sum.elim x z)) ↔
        (T.op i).eval (Sum.elim x (fun j => z (earlier i j))) ≤ z i := by
    have ports : (Sum.elim x z ∘ prefixWires i) =
        Sum.elim x (fun j => z (earlier i j)) := by
      funext p
      cases p <;> rfl
    rw [gateRules,Gate.rules_iff,Sum.elim_inr,ports]
  constructor
  · intro all
    refine ⟨fun i => (gateOk i).mp (fun r mem => all r (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,mem⟩))),?_⟩
    apply Bool.eq_false_of_not_eq_true
    intro on
    have no : (⟨[T.output],none⟩ : Rule (Fin n ⊕ Fin k)).Holds (Sum.elim x z) :=
      all _ (List.mem_append_right _ (by simp))
    exact (Rule.holds_none_iff rfl _).mp no (by simpa using on)
  · rintro ⟨closed,zero⟩ r hr
    rw [traceRules,List.mem_append] at hr
    rcases hr with gates | final
    · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp gates
      exact (gateOk i).mpr (closed i) r mem
    · obtain rfl := List.mem_singleton.mp final
      refine (Rule.holds_none_iff rfl _).mpr ?_
      intro all
      exact Bool.false_ne_true (zero.symm.trans (all _ (by simp)))

theorem traceRules_width {r : Rule (Fin n ⊕ Fin k)} (mem : r ∈ T.traceRules) :
    Gate.width r ≤ 3 := by
  rw [traceRules,List.mem_append] at mem
  rcases mem with gates | final
  · obtain ⟨i,_,here⟩ := List.mem_flatMap.mp gates
    exact Gate.rules_width (T.op i) (prefixWires i) (.inr i) r here
  · obtain rfl := List.mem_singleton.mp final
    simp [Gate.width]

private def renameRule {V W : Type} (p : V → W) (r : Rule V) : Rule W :=
  ⟨r.body.map p,r.head.map p⟩

private theorem holds_rename {V W : Type} (p : V → W) (r : Rule V) (Z : W → Bool) :
    (renameRule p r).Holds Z ↔ r.Holds (Z ∘ p) := by
  have bodies : (∀ v ∈ r.body.map p, Z v = true) ↔ ∀ v ∈ r.body, Z (p v) = true := by
    constructor
    · intro holds v hv
      exact holds _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
    · intro holds w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      exact holds v hv
  unfold Rule.Holds
  rw [show (renameRule p r).body = r.body.map p by rfl,bodies]
  cases r with
  | mk body head =>
    cases head <;> simp [renameRule,Function.comp_apply]

private abbrev EdgePorts (n k : ℕ) := Fin (n+k) ⊕ Fin (n+k)

private def interface : Fin n ⊕ Fin k → EdgePorts n k :=
  Sum.map (fun j => j.castAdd k) (fun i => i.natAdd n)

def edgeRules (i : Fin 2) : List (Rule (EdgePorts n k)) :=
  if i = 0 then
    (List.finRange n).map (fun j => ⟨[],some (.inr (j.castAdd k))⟩)
  else
    T.traceRules.map (renameRule interface)

theorem edgeRules_iff (i : Fin 2) (X Y : State n k) :
    (∀ r ∈ T.edgeRules i, r.Holds (Sum.elim X Y)) ↔ (graph T.verifier).edge i X Y = true := by
  fin_cases i
  · change (∀ r ∈ T.edgeRules 0, r.Holds (Sum.elim X Y)) ↔ (graph T.verifier).edge 0 X Y = true
    rw [edge_zero_iff]
    change (∀ r ∈ (List.finRange n).map (fun j : Fin n =>
      (⟨[],some (.inr (j.castAdd k))⟩ : Rule (EdgePorts n k))), r.Holds (Sum.elim X Y)) ↔ _
    rw [funext_iff]
    constructor
    · intro all j
      have step : (⟨[],some (.inr (j.castAdd k))⟩ : Rule (EdgePorts n k)).Holds (Sum.elim X Y) :=
        all _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
      simpa [Rule.Holds,datum] using step
    · intro yes r hr
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
      simpa [Rule.Holds,datum] using yes j
  · change (∀ r ∈ T.edgeRules 1, r.Holds (Sum.elim X Y)) ↔ (graph T.verifier).edge 1 X Y = true
    rw [edge_one_iff]
    change (∀ r ∈ T.traceRules.map (renameRule interface), r.Holds (Sum.elim X Y)) ↔
      decide (T.Trace (datum X) (witness Y)) = true
    rw [decide_eq_true_eq,← T.traceRules_iff]
    have ports : (Sum.elim X Y ∘ interface) = Sum.elim (datum X) (witness Y) := by
      funext p
      cases p <;> rfl
    constructor
    · intro all r hr
      rw [← ports,← holds_rename]
      exact all _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    · intro all r hr
      obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hr
      rw [holds_rename,ports]
      exact all row mem

private theorem gateRules_length (i : Fin k) : (T.gateRules i).length ≤ 2 := by
  unfold gateRules
  cases T.op i with
  | inputConstant b => cases b <;> simp [Gate.rules]
  | conj a b => simp [Gate.rules]
  | disj a b => simp [Gate.rules]

theorem traceRules_length : T.traceRules.length ≤ 2*k+1 := by
  have lengths (ls : List (Fin k)) : (ls.flatMap T.gateRules).length ≤ 2*ls.length := by
    induction ls with
    | nil => simp
    | cons i rest ih =>
      have row := T.gateRules_length i
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  simpa [traceRules] using Nat.add_le_add_right (lengths (List.finRange k)) 1

theorem edgeRules_length (i : Fin 2) : (T.edgeRules i).length ≤ max n (2*k+1) := by
  fin_cases i
  · change ((List.finRange n).map (fun j =>
        (⟨[],some (.inr (j.castAdd k))⟩ : Rule (EdgePorts n k)))).length ≤ max n (2*k+1)
    simpa only [List.length_map,List.length_finRange] using le_max_left n (2*k+1)
  · change (T.traceRules.map (renameRule interface)).length ≤ max n (2*k+1)
    simpa only [List.length_map] using T.traceRules_length.trans (le_max_right n (2*k+1))

theorem edgeRules_width (i : Fin 2) {r : Rule (EdgePorts n k)}
    (mem : r ∈ T.edgeRules i) : Gate.width r ≤ 3 := by
  have unchanged (p : Fin n ⊕ Fin k → EdgePorts n k) (r : Rule (Fin n ⊕ Fin k)) :
      Gate.width (renameRule p r) = Gate.width r := by
    cases r with
    | mk body head => cases head <;> simp [renameRule,Gate.width]
  fin_cases i
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp (show r ∈ (List.finRange n).map
      (fun j => (⟨[],some (.inr (j.castAdd k))⟩ : Rule (EdgePorts n k))) from mem)
    simp [Gate.width]
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp (show r ∈ T.traceRules.map (renameRule interface) from mem)
    rw [unchanged]
    exact T.traceRules_width hr

theorem cut_safe (yes : T.eval (ones n) = true) : ¬ (graph T.verifier).HasFullPath :=
  (safe_iff T.verifier T.eval T.projects_false).mpr yes

theorem cut_support_budget (s : ℕ) :
    (∃ c : Fin 3 → State n k → Bool, ∃ S : Fin 3 → Finset (Fin (n+k)),
      LayeredGraphCut (graph T.verifier) c ∧ CutInterfaceAbstraction.Supported S c ∧
      (∀ i, (S i).card ≤ s)) ↔
      ∃ A : Finset (Fin n), A.card ≤ s ∧ T.eval (characteristic A) = true :=
  support_budget_iff T.verifier T.eval T.projects_false T.eval_mono s

theorem cut_gate_budget {s : ℕ} (pos : 1 ≤ s) :
    (∃ c : Fin 3 → State n k → Bool, LayeredGraphCut (graph T.verifier) c ∧
      ∀ i, Cb (Fin (n+k)) s (c i)) ↔
      ∃ A : Finset (Fin n), A.card ≤ s+1 ∧ T.eval (characteristic A) = true :=
  compiled_cut_iff T.verifier T.eval T.projects_false T.eval_mono pos

end Tape

end PEqualNP.ResolutionCover.SliceComparator.MonotoneHornCut
