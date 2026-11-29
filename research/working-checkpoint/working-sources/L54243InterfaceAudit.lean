import PEqualNP.Defs
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Induction
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.Represents
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace PnpResearch

inductive Formula (α : Type) where
  | var (x : α)
  | conj (f g : Formula α)
  | disj (f g : Formula α)

namespace Formula

variable {α : Type} [DecidableEq α]

def vars : Formula α → Finset α
  | var x => {x}
  | conj f g | disj f g => f.vars ∪ g.vars

def eval : Formula α → Finset α → Bool
  | var x, s => decide (x ∈ s)
  | conj f g, s => f.eval s && g.eval s
  | disj f g, s => f.eval s || g.eval s

def ReadOnce : Formula α → Prop
  | var _ => True
  | conj f g | disj f g => Disjoint f.vars g.vars ∧ f.ReadOnce ∧ g.ReadOnce

private theorem empty (f : Formula α) : f.eval ∅ = false := by
  induction f <;> simp_all [eval]

private theorem eval_congr (f : Formula α) {s t : Finset α}
    (h : ∀ x ∈ f.vars, x ∈ s ↔ x ∈ t) : f.eval s = f.eval t := by
  induction f with
  | var x =>
    have hx := h x (by simp [vars])
    change decide (x ∈ s) = decide (x ∈ t)
    by_cases hs : x ∈ s
    · have ht := hx.mp hs
      simp [hs, ht]
    · have ht : x ∉ t := fun h => hs (hx.mpr h)
      simp [hs, ht]
  | conj f g ihf ihg | disj f g ihf ihg =>
    have hf := ihf (fun x hx => h x (Finset.mem_union_left _ hx))
    have hg := ihg (fun x hx => h x (Finset.mem_union_right _ hx))
    simp only [eval, hf, hg]

private theorem drop_right (f : Formula α) {a b : α} (hb : b ∉ f.vars) :
    f.eval {a, b} = f.eval {a} := by
  apply eval_congr
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · rfl
    · exact (hb hx).elim
  · exact Or.inl

private theorem drop_left (f : Formula α) {a b : α} (ha : a ∉ f.vars) :
    f.eval {a, b} = f.eval {b} := by
  have swap : ({a, b} : Finset α) = {b, a} := by
    ext x
    simp [or_comm]
  rw [swap]
  exact drop_right f ha

private theorem mem_of_singleton (f : Formula α) {a : α} (h : f.eval {a} = true) :
    a ∈ f.vars := by
  by_contra ha
  have e : f.eval {a} = f.eval ∅ := eval_congr f (by
    intro x hx
    simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro rfl
    exact ha hx)
  rw [e, empty] at h
  contradiction

private theorem pair_mem (f : Formula α) {a b : α} (ha : f.eval {a} = false)
    (hb : f.eval {b} = false) (hab : f.eval {a, b} = true) : a ∈ f.vars ∧ b ∈ f.vars := by
  constructor
  · by_contra h
    rw [drop_left f h, hb] at hab
    contradiction
  · by_contra h
    rw [drop_right f h, ha] at hab
    contradiction

private theorem cross (f g : Formula α) {a b : α} (hd : Disjoint f.vars g.vars)
    (h : (conj f g).eval {a, b} = true) :
    (a ∈ f.vars ∧ b ∈ g.vars ∧ f.eval {a} = true ∧ g.eval {b} = true)
      ∨ (b ∈ f.vars ∧ a ∈ g.vars ∧ f.eval {b} = true ∧ g.eval {a} = true) := by
  rw [eval, Bool.and_eq_true] at h
  have D := Finset.disjoint_left.mp hd
  by_cases haf : a ∈ f.vars
  · have hvg : g.eval {b} = true := (drop_left g (D haf)).symm.trans h.2
    have hbg := mem_of_singleton g hvg
    have hvf : f.eval {a} = true := (drop_right f (fun hbf => D hbf hbg)).symm.trans h.1
    exact Or.inl ⟨haf, hbg, hvf, hvg⟩
  · have hvf : f.eval {b} = true := (drop_left f haf).symm.trans h.1
    have hbf := mem_of_singleton f hvf
    have hvg : g.eval {a} = true := (drop_right g (D hbf)).symm.trans h.2
    exact Or.inr ⟨hbf, mem_of_singleton g hvg, hvf, hvg⟩

/-- Among pairs whose singletons are false, a read-once monotone formula completes every
three-edge path on four vertices. This applies in particular to one-hot bipartite inputs. -/
theorem complete_three_edges (f : Formula α) (hr : f.ReadOnce) {a b c d : α}
    (ha : f.eval {a} = false) (hb : f.eval {b} = false)
    (hc : f.eval {c} = false) (hd : f.eval {d} = false)
    (hac : f.eval {a, c} = true) (had : f.eval {a, d} = true)
    (hbc : f.eval {b, c} = true) : f.eval {b, d} = true := by
  induction f with
  | var x =>
    simp only [eval, Finset.mem_singleton, decide_eq_false_iff_not] at ha hc
    simp [eval, ha, hc] at hac
  | conj f g =>
    obtain ⟨disj, -, -⟩ := hr
    have D := Finset.disjoint_left.mp disj
    rcases cross f g disj hac with left | right
    · have cd := (cross f g disj had).resolve_right (fun h => D left.1 h.2.1)
      have ab := (cross f g disj hbc).resolve_right (fun h => D h.1 left.2.1)
      have eb : f.eval {b, d} = f.eval {b} := drop_right f (fun h => D h cd.2.1)
      have ed : g.eval {b, d} = g.eval {d} := drop_left g (D ab.1)
      simp [eval, eb, ed, ab.2.2.1, cd.2.2.2]
    · have cd := (cross f g disj had).resolve_left (fun h => D h.1 right.2.1)
      have ab := (cross f g disj hbc).resolve_left (fun h => D right.1 h.2.1)
      have ed : f.eval {b, d} = f.eval {d} := drop_left f (fun h => D h ab.2.1)
      have eb : g.eval {b, d} = g.eval {b} := drop_right g (D cd.1)
      simp [eval, ed, eb, cd.2.2.1, ab.2.2.2]
  | disj f g ihf ihg =>
    obtain ⟨disj, hf, hg⟩ := hr
    simp only [eval, Bool.or_eq_false_iff] at ha hb hc hd
    simp only [eval, Bool.or_eq_true] at hac had hbc ⊢
    have D := Finset.disjoint_left.mp disj
    rcases hac with hac | hac
    · obtain ⟨af, cf⟩ := pair_mem f ha.1 hc.1 hac
      have had := had.resolve_right (fun h => D af (pair_mem g ha.2 hd.2 h).1)
      have hbc := hbc.resolve_right (fun h => D cf (pair_mem g hb.2 hc.2 h).2)
      exact Or.inl (ihf hf ha.1 hb.1 hc.1 hd.1 hac had hbc)
    · obtain ⟨ag, cg⟩ := pair_mem g ha.2 hc.2 hac
      have had := had.resolve_left (fun h => D (pair_mem f ha.1 hd.1 h).1 ag)
      have hbc := hbc.resolve_left (fun h => D (pair_mem f hb.1 hc.1 h).2 cg)
      exact Or.inr (ihg hg ha.2 hb.2 hc.2 hd.2 hac had hbc)

end Formula

namespace Formula

variable {α : Type} [DecidableEq α]

def evalWith : Formula α → (α → Bool) → Bool
  | var x, value => value x
  | conj f g, value => f.evalWith value && g.evalWith value
  | disj f g, value => f.evalWith value || g.evalWith value

theorem eval_eq_evalWith (f : Formula α) (s : Finset α) :
    f.eval s = f.evalWith (fun x => decide (x ∈ s)) := by
  induction f <;> simp_all [eval, evalWith]

private theorem evalWith_mono (f : Formula α) {value other : α → Bool}
    (h : ∀ x ∈ f.vars, value x ≤ other x) : f.evalWith value ≤ f.evalWith other := by
  induction f with
  | var x => exact h x (by simp [vars])
  | conj f g ihf ihg | disj f g ihf ihg =>
    have hf := ihf (fun x hx => h x (Finset.mem_union_left _ hx))
    have hg := ihg (fun x hx => h x (Finset.mem_union_right _ hx))
    dsimp only [evalWith]
    first
    | exact Bool.le_and (le_trans (Bool.and_le_left _ _) hf) (le_trans (Bool.and_le_right _ _) hg)
    | exact Bool.or_le (le_trans hf (Bool.left_le_or _ _)) (le_trans hg (Bool.right_le_or _ _))

def substitute (u : α) (replacement : Formula α) : Formula α → Formula α
  | var x => if x = u then replacement else var x
  | conj f g => conj (substitute u replacement f) (substitute u replacement g)
  | disj f g => disj (substitute u replacement f) (substitute u replacement g)

theorem evalWith_substitute (f replacement : Formula α) (u : α) (value : α → Bool) :
    (substitute u replacement f).evalWith value =
      f.evalWith (fun x => if x = u then replacement.evalWith value else value x) := by
  induction f with
  | var x => by_cases h : x = u <;> simp [substitute, evalWith, h]
  | conj f g ihf ihg | disj f g ihf ihg => simp [substitute, evalWith, ihf, ihg]

private theorem evalWith_congr (f : Formula α) {value other : α → Bool}
    (h : ∀ x ∈ f.vars, value x = other x) : f.evalWith value = f.evalWith other := by
  exact le_antisymm (f.evalWith_mono (fun x hx => (h x hx).le))
    (f.evalWith_mono (fun x hx => (h x hx).symm.le))

private theorem mem_vars_substitute (f replacement : Formula α) (u x : α) :
    x ∈ (substitute u replacement f).vars ↔
      (x ∈ f.vars ∧ x ≠ u) ∨ (u ∈ f.vars ∧ x ∈ replacement.vars) := by
  induction f with
  | var y =>
    by_cases h : y = u
    · subst y
      simp [substitute, vars]
    · simp [substitute, vars, h, Ne.symm h]
      exact fun e => e ▸ h
  | conj f g ihf ihg | disj f g ihf ihg =>
    simp only [substitute, vars, Finset.mem_union, ihf, ihg]
    constructor
    · rintro ((⟨h, hn⟩ | ⟨h, hr⟩) | (⟨h, hn⟩ | ⟨h, hr⟩))
      · exact Or.inl ⟨Or.inl h, hn⟩
      · exact Or.inr ⟨Or.inl h, hr⟩
      · exact Or.inl ⟨Or.inr h, hn⟩
      · exact Or.inr ⟨Or.inr h, hr⟩
    · rintro (⟨h | h, hn⟩ | ⟨h | h, hr⟩)
      · exact Or.inl (Or.inl ⟨h, hn⟩)
      · exact Or.inr (Or.inl ⟨h, hn⟩)
      · exact Or.inl (Or.inr ⟨h, hr⟩)
      · exact Or.inr (Or.inr ⟨h, hr⟩)

private theorem readOnce_substitute (f replacement : Formula α) (u : α)
    (hf : f.ReadOnce) (hg : replacement.ReadOnce)
    (fresh : Disjoint (f.vars.erase u) replacement.vars) :
    (substitute u replacement f).ReadOnce := by
  induction f with
  | var x => by_cases h : x = u <;> simp [substitute, ReadOnce, h, hg]
  | conj f g ihf ihg | disj f g ihf ihg =>
    obtain ⟨separate, hf, hrg⟩ := hf
    have sep := Finset.disjoint_left.mp separate
    have fresh' : ∀ z ∈ f.vars ∪ g.vars, z ≠ u → z ∉ replacement.vars :=
      fun _ hz hne => Finset.disjoint_left.mp fresh (Finset.mem_erase.mpr ⟨hne, hz⟩)
    refine ⟨Finset.disjoint_left.mpr ?_, ihf hf ?_, ihg hrg ?_⟩
    · intro z hz₁ hz₂
      rcases (mem_vars_substitute f replacement u z).mp hz₁ with ⟨h₁, hn₁⟩ | ⟨h₁, hr₁⟩ <;>
        rcases (mem_vars_substitute g replacement u z).mp hz₂ with ⟨h₂, hn₂⟩ | ⟨h₂, hr₂⟩
      · exact sep h₁ h₂
      · exact fresh' z (Finset.mem_union_left _ h₁) hn₁ hr₂
      · exact fresh' z (Finset.mem_union_right _ h₂) hn₂ hr₁
      · exact sep h₁ h₂
    · exact Finset.disjoint_left.mpr fun z hz =>
        fresh' z (Finset.mem_union_left _ (Finset.mem_erase.mp hz).2) (Finset.mem_erase.mp hz).1
    · exact Finset.disjoint_left.mpr fun z hz =>
        fresh' z (Finset.mem_union_right _ (Finset.mem_erase.mp hz).2) (Finset.mem_erase.mp hz).1

end Formula

namespace CircuitFrontier

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The right summand supplies constants while the gates are being expanded.
abbrev Wire := Nat ⊕ Bool
abbrev Expr := Formula Wire

def values (ws : List Bool) : Wire → Bool
  | .inl i => ws.getD i false
  | .inr b => b

def active (f : Expr) : Finset Wire :=
  f.vars.filter (fun x => x.isLeft)

private def Scoped (bound : Nat) (f : Expr) : Prop :=
  ∀ i, Sum.inl i ∈ f.vars → i < bound

private def operand (bound i : Nat) : Expr :=
  .var (if i < bound then .inl i else .inr false)

private def gateExpr (bound : Nat) (opAnd : Bool) (inputs : List Nat) : Expr :=
  match inputs with
  | [] => .var (.inr opAnd)
  | [i] => operand bound i
  | i :: j :: _ =>
    if opAnd then .conj (operand bound i) (operand bound j)
    else .disj (operand bound i) (operand bound j)

private theorem scoped_operand (bound i : Nat) : Scoped bound (operand bound i) := by
  by_cases h : i < bound <;> simp [Scoped, operand, h, Formula.vars]

private theorem scoped_gateExpr (bound : Nat) (opAnd : Bool) (inputs : List Nat) :
    Scoped bound (gateExpr bound opAnd inputs) := by
  cases inputs with
  | nil => simp [Scoped, gateExpr, Formula.vars]
  | cons i rest =>
    cases rest with
    | nil => exact scoped_operand bound i
    | cons j more =>
      have hi := scoped_operand bound i
      have hj := scoped_operand bound j
      cases opAnd <;> intro k hk <;>
        rcases Finset.mem_union.mp hk with h | h
      all_goals first | exact hi k h | exact hj k h

private theorem gateExpr_active (bound : Nat) (opAnd : Bool) (inputs : List Nat) :
    (active (gateExpr bound opAnd inputs)).card ≤ 2 ∧
    ((active (gateExpr bound opAnd inputs)).card = 2 →
      (gateExpr bound opAnd inputs).ReadOnce ∧
      active (gateExpr bound opAnd inputs) = (gateExpr bound opAnd inputs).vars) := by
  cases inputs with
  | nil => simp [gateExpr, active, Formula.vars, Finset.filter_singleton]
  | cons i rest =>
    cases rest with
    | nil =>
      by_cases hi : i < bound <;>
        simp [gateExpr, operand, active, Formula.vars, Finset.filter_singleton, hi]
    | cons j more =>
      cases opAnd <;> by_cases hi : i < bound <;> by_cases hj : j < bound <;>
        by_cases hij : i = j <;>
        simp [gateExpr, operand, active, Formula.vars, Formula.ReadOnce, hi, hj, hij,
          Finset.filter_singleton, Finset.filter_insert]

private theorem evalWith_operand (ws : List Bool) (i : Nat) :
    (operand ws.length i).evalWith (values ws) = ws.getD i false := by
  by_cases hi : i < ws.length
  · simp [operand, hi, Formula.evalWith, values]
  · simp [operand, hi, Formula.evalWith, values, List.getD_eq_getElem?_getD]

private def IsBinaryMonotone (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

private def isAnd (op : GateOp) : Bool :=
  match op with
  | .and => true
  | _ => false

private theorem evalWith_gateExpr (ws : List Bool) (g : Gate) (h : IsBinaryMonotone g) :
    (gateExpr ws.length (isAnd g.op) g.inputs).evalWith (values ws)
      = g.op.eval (g.inputs.map fun i => ws.getD i false) := by
  rcases g with ⟨op, ins⟩
  obtain ⟨hop, hin⟩ := h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl <;> cases ins with
  | nil => rfl
  | cons i rest =>
    cases rest with
    | nil => simpa [gateExpr, GateOp.eval] using evalWith_operand ws i
    | cons j more =>
      cases more with
      | nil => simp [gateExpr, isAnd, Formula.evalWith, evalWith_operand, GateOp.eval]
      | cons j more => simp at hin

private theorem substitute_gate_scoped (f : Expr) (j : Nat) (g : Gate)
    (h : Scoped (j + 1) f) :
    Scoped j (Formula.substitute (.inl j) (gateExpr j (isAnd g.op) g.inputs) f) := by
  intro i hi
  rcases (Formula.mem_vars_substitute _ _ _ _).mp hi with ⟨hm, hn⟩ | ⟨_, hm⟩
  · have ine : i ≠ j := fun e => hn (congrArg Sum.inl e)
    have ib := h i hm
    omega
  · exact scoped_gateExpr j (isAnd g.op) g.inputs i hm

private theorem substitute_gate_size (f : Expr) (j : Nat) (g : Gate) :
    let G := gateExpr j (isAnd g.op) g.inputs
    let next := Formula.substitute (.inl j) G f
    (active next).card ≤ (active f).card + 1 ∧
      ((active next).card = (active f).card + 1 → f.ReadOnce → active f = f.vars →
        next.ReadOnce ∧ active next = next.vars) := by
  dsimp only
  let w : Wire := .inl j
  let G := gateExpr j (isAnd g.op) g.inputs
  let next := Formula.substitute w G f
  change (active next).card ≤ (active f).card + 1 ∧
    ((active next).card = (active f).card + 1 → f.ReadOnce → active f = f.vars →
      next.ReadOnce ∧ active next = next.vars)
  by_cases h : w ∈ f.vars
  · have hReal : w ∈ active f := Finset.mem_filter.mpr ⟨h, rfl⟩
    have hVars : next.vars = f.vars.erase w ∪ G.vars := by
      ext z
      simp [next, Formula.mem_vars_substitute, h, and_comm]
    have hActive : active next = (active f).erase w ∪ active G := by
      ext z
      simp only [active, hVars, Finset.mem_filter, Finset.mem_union, Finset.mem_erase, or_and_right,
        and_assoc]
    have hErase := Finset.card_erase_of_mem hReal
    have hPositive := Finset.card_pos.mpr ⟨w, hReal⟩
    have hCard := Finset.card_union_add_card_inter ((active f).erase w) (active G)
    have hGate := gateExpr_active j (isAnd g.op) g.inputs
    change (active G).card ≤ 2 ∧
      ((active G).card = 2 → G.ReadOnce ∧ active G = G.vars) at hGate
    constructor
    · rw [hActive]
      omega
    · intro eq hRead hPure
      rw [hActive] at eq
      have hTwo : (active G).card = 2 := by omega
      have disjoint : Disjoint ((active f).erase w) (active G) := by
        apply Finset.disjoint_iff_inter_eq_empty.mpr
        apply Finset.card_eq_zero.mp
        omega
      obtain ⟨hReadG, hPureG⟩ := hGate.2 hTwo
      rw [hPure, hPureG] at disjoint
      refine ⟨Formula.readOnce_substitute f G w hRead hReadG disjoint, ?_⟩
      rw [hActive, hPure, hPureG, hVars]
  · have hActive : active next = active f := by
      ext z
      simp only [active, Finset.mem_filter, next, Formula.mem_vars_substitute, h,
        false_and, or_false]
      exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz =>
        ⟨⟨hz.1, fun he => h (he ▸ hz.1)⟩, hz.2⟩⟩
    rw [hActive]
    omega

private def gateValue (ws : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => ws.getD i false)

private def run (gs : List Gate) (ws : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [gateValue w g]) ws

private theorem run_length (gs : List Gate) (ws : List Bool) :
    (run gs ws).length = ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (ws ++ [gateValue ws g])).length = _
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem substitute_gate_eval (f : Expr) (ws : List Bool) (g : Gate)
    (h : IsBinaryMonotone g) (valid : Scoped (ws.length + 1) f) :
    (Formula.substitute (.inl ws.length) (gateExpr ws.length (isAnd g.op) g.inputs) f).evalWith
        (values ws) =
      f.evalWith (values (ws ++ [gateValue ws g])) := by
  rw [Formula.evalWith_substitute]
  apply Formula.evalWith_congr
  intro wire hw
  cases wire with
  | inr b => simp [values]
  | inl i =>
    have bound := valid i hw
    by_cases e : i = ws.length
    · subst i
      simp only [ite_true, values]
      rw [evalWith_gateExpr ws g h]
      simp [gateValue, List.getD_eq_getElem?_getD]
    · have ilt : i < ws.length := by omega
      simp [e, values, List.getD_eq_getElem?_getD, List.getElem?_append_left ilt]

private theorem expand (gs : List Gate) (n : Nat)
    (hmono : ∀ g ∈ gs, IsBinaryMonotone g) (seed : Expr) (valid : Scoped (n + gs.length) seed) :
    ∃ f : Expr, Scoped n f ∧
      (∀ xs : List Bool, xs.length = n → f.evalWith (values xs) = seed.evalWith (values (run gs xs))) ∧
      (active f).card ≤ (active seed).card + gs.length ∧
      ((active f).card = (active seed).card + gs.length → seed.ReadOnce → active seed = seed.vars →
        f.ReadOnce ∧ active f = f.vars) := by
  induction gs using List.reverseRecOn generalizing seed with
  | nil => exact ⟨seed, by simpa using valid, by simp [run], by simp, fun _ hR hV => ⟨hR, hV⟩⟩
  | append_singleton prior g ih =>
    let j := n + prior.length
    let next := Formula.substitute (.inl j) (gateExpr j (isAnd g.op) g.inputs) seed
    have validSeed : Scoped (j + 1) seed := by
      simpa [j, Nat.add_assoc] using valid
    have validNext : Scoped (n + prior.length) next := substitute_gate_scoped seed j g validSeed
    have hg : IsBinaryMonotone g := hmono g (by simp)
    have hprior : ∀ g' ∈ prior, IsBinaryMonotone g' := fun g' hm =>
      hmono g' (List.mem_append_left _ hm)
    obtain ⟨f, hscope, heval, hsmall, htight⟩ := ih hprior next validNext
    obtain ⟨spent, tight⟩ := substitute_gate_size seed j g
    change (active next).card ≤ (active seed).card + 1 at spent
    refine ⟨f, hscope, ?_, ?_, ?_⟩
    · intro xs hlen
      rw [heval xs hlen]
      have hlen' : (run prior xs).length = j := by rw [run_length, hlen]
      have h := substitute_gate_eval seed (run prior xs) g hg (by rwa [hlen'])
      rw [hlen'] at h
      exact h.trans (by simp [run, List.foldl_append])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro eq hOnce hPure
      simp only [List.length_append, List.length_cons, List.length_nil] at eq
      have atStep : (active next).card = (active seed).card + 1 := by omega
      have atTail : (active f).card = (active next).card + prior.length := by omega
      obtain ⟨hOnce', hPure'⟩ := tight atStep hOnce hPure
      exact htight atTail hOnce' hPure'

/-- A binary monotone circuit's output agrees with a formula on at most one more distinct
input wire than its gate count. At equality that formula is read-once and constant-free. -/
theorem exists_formula (C : Circuit) (n : Nat) (hmono : Monotone2 C) :
    ∃ f : Expr, (∀ i, Sum.inl i ∈ f.vars → i < n) ∧
      (∀ xs : List Bool, xs.length = n → f.evalWith (values xs) = C.eval xs) ∧
      (active f).card ≤ C.size + 1 ∧
      ((active f).card = C.size + 1 → f.ReadOnce ∧ active f = f.vars) := by
  let bound := n + C.gates.length
  let seed := operand bound C.output
  obtain ⟨f, scope, heval, hsize, htight⟩ :=
    expand C.gates n hmono seed (scoped_operand bound C.output)
  have seedSmall : (active seed).card ≤ 1 := by
    by_cases h : C.output < bound <;>
      simp [seed, operand, active, Formula.vars, Finset.filter_singleton, h]
  refine ⟨f, scope, ?_, ?_, ?_⟩
  · intro xs hlen
    rw [heval xs hlen]
    change seed.evalWith (values (run C.gates xs)) = (run C.gates xs).getD C.output false
    simpa [seed, bound, run_length, hlen] using evalWith_operand (run C.gates xs) C.output
  · unfold Circuit.size
    omega
  · intro eq
    unfold Circuit.size at eq
    have seedOne : (active seed).card = 1 := by omega
    have seedOnce : seed.ReadOnce := by simp [seed, operand, Formula.ReadOnce]
    have pureSeed : active seed = seed.vars := by
      by_cases h : C.output < bound
      · simp [seed, operand, active, Formula.vars, Finset.filter_singleton, h]
      · simp [seed, operand, active, Formula.vars, Finset.filter_singleton, h] at seedOne
    exact htight (by omega) seedOnce pureSeed

/-- An accepted input is componentwise below a rejected input outside wire `i`. A monotone
representation must inspect that wire. The two entries can lie in any promised domain. -/
def ForcesInput (C : Circuit) (n i : Nat) : Prop :=
  ∃ xs ys : List Bool, xs.length = n ∧ ys.length = n ∧ C.eval xs = true ∧ C.eval ys = false ∧
    ∀ j, j ≠ i → xs.getD j false ≤ ys.getD j false

private theorem forced_mem_active (C : Circuit) (n : Nat) (f : Expr)
    (heval : ∀ xs : List Bool, xs.length = n → f.evalWith (values xs) = C.eval xs)
    {i : Nat} (hforce : ForcesInput C n i) : Sum.inl i ∈ active f := by
  obtain ⟨xs, ys, hx, hy, htrue, hfalse, hle⟩ := hforce
  have hm : Sum.inl i ∈ f.vars := by
    by_contra notMem
    have hmono := Formula.evalWith_mono f (value := values xs) (other := values ys) (by
      intro j hj
      cases j with
      | inr b => exact le_rfl
      | inl j =>
        exact hle j (fun eq => notMem (eq ▸ hj)))
    rw [heval xs hx, heval ys hy, htrue, hfalse] at hmono
    simp [Bool.le_iff_imp] at hmono
  exact Finset.mem_filter.mpr ⟨hm, rfl⟩

/-- The support-aware gate lower bound, with extraction of a read-once formula when tight. -/
theorem forced_inputs (C : Circuit) (n : Nat) (hmono : Monotone2 C) (X : Finset Nat)
    (hforce : ∀ i ∈ X, ForcesInput C n i) :
    X.card ≤ C.size + 1 ∧
      (C.size + 1 ≤ X.card →
        ∃ f : Expr, f.ReadOnce ∧ active f = f.vars ∧
          (∀ xs : List Bool, xs.length = n → f.evalWith (values xs) = C.eval xs)) := by
  obtain ⟨f, _, heval, hsize, htight⟩ := exists_formula C n hmono
  let embed : Nat ↪ Wire := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  have sub : X.map embed ⊆ active f := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hw
    exact forced_mem_active C n f heval (hforce i hi)
  have leSize : X.card ≤ (active f).card := by
    simpa using Finset.card_le_card sub
  refine ⟨leSize.trans hsize, fun h => ?_⟩
  obtain ⟨readOnce, onlyInputs⟩ := htight (le_antisymm hsize (h.trans leSize))
  exact ⟨f, readOnce, onlyInputs, heval⟩

/-- A constant-free extracted formula can be evaluated just on the set of live input wires. -/
theorem eval_on_support (f : Expr) (onlyInputs : active f = f.vars)
    (xs : List Bool) (s : Finset Wire)
    (h : ∀ i, xs.getD i false = decide (Sum.inl i ∈ s)) :
    f.eval s = f.evalWith (values xs) := by
  rw [Formula.eval_eq_evalWith]
  apply Formula.evalWith_congr
  intro w hw
  cases w with
  | inl i => exact (h i).symm
  | inr b =>
    rw [← onlyInputs] at hw
    simp [active] at hw

end CircuitFrontier

namespace Bipartite

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open CircuitFrontier

variable {n m : Nat}

private def support (u : Fin n) (v : Fin m) : Finset Wire :=
  {Sum.inl u.val, Sum.inl (n + v.val)}

private theorem supported_getD (u : Fin n) (v : Fin m) (i : Nat) :
    (oneEach u v).getD i false = decide (Sum.inl i ∈ support u v) := by
  rw [List.getD_eq_getElem?_getD, oneEach]
  by_cases hi : i < n
  · have hcol : i ≠ n + v.val := by omega
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi, support, hcol, Fin.ext_iff]
  · have hrow : i ≠ u.val := by have := u.isLt; omega
    have hle : n ≤ i := Nat.le_of_not_gt hi
    rw [List.getElem?_append_right (by simpa using hle), List.length_ofFn, List.getElem?_ofFn]
    by_cases hj : i - n < m
    · have hshift : i - n = v.val ↔ i = n + v.val := by omega
      simp [hj, support, hrow, Fin.ext_iff, hshift]
    · have hcol : i ≠ n + v.val := by have := v.isLt; omega
      simp [hj, support, hrow, hcol]

/-- A row or column wire is required if changing away from its vertex can
turn an edge into a nonedge while the vertex on the other side stays fixed. -/
def Needed (A : Fin n → Fin m → Bool) (i : Nat) : Prop :=
  (∃ r s c, i = r.val ∧ A r c = true ∧ A s c = false) ∨
  (∃ r c d, i = n + c.val ∧ A r c = true ∧ A r d = false)

private theorem forced {A : Fin n → Fin m → Bool} {C : Circuit} (hC : Represents A C)
    {i : Nat} (hi : Needed A i) : ForcesInput C (n + m) i := by
  rcases hi with ⟨r, s, c, rfl, hp, hn⟩ | ⟨r, c, d, rfl, hp, hn⟩
  · refine ⟨oneEach r c, oneEach s c, by simp [oneEach], by simp [oneEach],
      (hC _ _).trans hp, (hC _ _).trans hn, ?_⟩
    intro j hj
    rw [supported_getD, supported_getD, Bool.le_iff_imp]
    simp only [decide_eq_true_eq, support, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
    exact fun h => Or.inr (h.resolve_left hj)
  · refine ⟨oneEach r c, oneEach r d, by simp [oneEach], by simp [oneEach],
      (hC _ _).trans hp, (hC _ _).trans hn, ?_⟩
    intro j hj
    rw [supported_getD, supported_getD, Bool.le_iff_imp]
    simp only [decide_eq_true_eq, support, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
    exact fun h => Or.inl (h.resolve_right hj)

private theorem rejected_singleton (f : Expr) {u : Fin n} {v : Fin m} {w : Wire}
    (hw : w ∈ support u v) (h : f.eval (support u v) = false) : f.eval {w} = false := by
  have le : f.eval {w} ≤ f.eval (support u v) := by
    simp only [Formula.eval_eq_evalWith]
    apply Formula.evalWith_mono
    intro x _
    by_cases hx : x = w
    · subst x
      simp [hw]
    · simp [hx]
  rw [h] at le
  exact Bool.eq_false_of_le_false le

/-- A three-edge path with its fourth edge absent obstructs the gate budget at
which all required wires would have to occur in a read-once formula. -/
theorem not_rep_size_of_path {A : Fin n → Fin m → Bool} {s : Nat} (X : Finset Nat)
    (hX : ∀ i ∈ X, Needed A i) (budget : s + 1 ≤ X.card)
    {a b : Fin n} {c d : Fin m} (hac : A a c = true) (had : A a d = true)
    (hbc : A b c = true) (hbd : A b d = false)
    (rowRejects : ∃ v, A a v = false) (colRejects : ∃ u, A u c = false) :
    ¬ RepSizeAtMost A s := by
  rintro ⟨C, mono, size, rep⟩
  obtain ⟨_, tight⟩ := forced_inputs C (n + m) mono X (fun i hi => forced rep (hX i hi))
  obtain ⟨f, readOnce, pure, evalCircuit⟩ := tight ((Nat.succ_le_succ size).trans budget)
  have evalAt (u : Fin n) (v : Fin m) : f.eval (support u v) = A u v :=
    (eval_on_support f pure _ _ (supported_getD u v)).trans
      ((evalCircuit (oneEach u v) (by simp [oneEach])).trans (rep u v))
  obtain ⟨v, hv⟩ := rowRejects
  obtain ⟨u, hu⟩ := colRejects
  have fa : f.eval {Sum.inl a.val} = false :=
    rejected_singleton f (u := a) (v := v) (by simp [support]) ((evalAt a v).trans hv)
  have fb : f.eval {Sum.inl b.val} = false :=
    rejected_singleton f (u := b) (v := d) (by simp [support]) ((evalAt b d).trans hbd)
  have fc : f.eval {Sum.inl (n + c.val)} = false :=
    rejected_singleton f (u := u) (v := c) (by simp [support]) ((evalAt u c).trans hu)
  have fd : f.eval {Sum.inl (n + d.val)} = false :=
    rejected_singleton f (u := b) (v := d) (by simp [support]) ((evalAt b d).trans hbd)
  have good := Formula.complete_three_edges f readOnce fa fb fc fd
    ((evalAt a c).trans hac) ((evalAt a d).trans had) ((evalAt b c).trans hbc)
  have bad : f.eval {Sum.inl b.val, Sum.inl (n + d.val)} = false := (evalAt b d).trans hbd
  rw [bad] at good
  contradiction

end Bipartite

namespace Mask29683

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open CircuitFrontier

private def adj (u : Fin 3) (v : Fin 6) : Bool :=
  (29683 : ℕ).testBit (6 * u.val + v.val)

private theorem required : ∀ i ∈ Finset.range 9, Bipartite.Needed adj i := by
  have check : ∀ i : Fin 9, Bipartite.Needed adj i.val := by
    simp only [Bipartite.Needed]
    decide +kernel
  intro i hi
  exact check ⟨i, Finset.mem_range.mp hi⟩

/-- The eight-gate upper bound asked for by L-meta-23092 is false. -/
theorem not_rep_size_at_most_eight : ¬ RepSizeAtMost adj 8 :=
  Bipartite.not_rep_size_of_path (Finset.range 9) required (by simp)
    (a := 1) (b := 2) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide)
    ⟨4, by decide⟩ ⟨0, by decide⟩

private def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [12, 5]⟩, ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [15, 16]⟩], 17⟩

/-- Nine gates suffice for the same relation in the project's circuit model. -/
theorem rep_size_at_most_nine : RepSizeAtMost adj 9 := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end Mask29683

namespace Mask3178496

open PEqualNP.Represents

private def adj (u v : Fin 5) : Bool :=
  (3178496 : ℕ).testBit (5 * u.val + v.val)

private theorem required : ∀ i ∈ ({3, 4, 5, 6} : Finset Nat), Bipartite.Needed adj i := by
  have h : ∀ i : Fin 10, i.val ∈ ({3, 4, 5, 6} : Finset Nat) → Bipartite.Needed adj i.val := by
    simp only [Bipartite.Needed]
    decide +kernel
  intro i hi
  have lt : i < 10 := by simp at hi; omega
  exact h ⟨i, lt⟩ hi

/-- The bound in L-meta-20710 contradicts the path obstruction. -/
theorem not_rep_size_at_most_three : ¬ RepSizeAtMost adj 3 :=
  Bipartite.not_rep_size_of_path {3, 4, 5, 6} required (by decide)
    (a := 4) (b := 3) (c := 0) (d := 1)
    (by decide) (by decide) (by decide) (by decide)
    ⟨2, by decide⟩ ⟨0, by decide⟩

end Mask3178496

namespace Mask391151

open PEqualNP.Represents

private def adj (u : Fin 4) (v : Fin 6) : Bool :=
  (391151 : ℕ).testBit (6 * u.val + v.val)

private def inputs : Finset Nat := (Finset.range 10).erase 3

private theorem required : ∀ i ∈ inputs, Bipartite.Needed adj i := by
  have h : ∀ i : Fin 10, i.val ∈ inputs → Bipartite.Needed adj i.val := by
    simp only [Bipartite.Needed]
    decide +kernel
  intro i hi
  exact h ⟨i, Finset.mem_range.mp (Finset.mem_erase.mp hi).2⟩ hi

/-- Even with one optional row wire, the bound in L-meta-23282 is too small. -/
theorem not_rep_size_at_most_eight : ¬ RepSizeAtMost adj 8 :=
  Bipartite.not_rep_size_of_path inputs required (by decide)
    (a := 0) (b := 1) (c := 1) (d := 5)
    (by decide) (by decide) (by decide) (by decide)
    ⟨4, by decide⟩ ⟨3, by decide⟩

end Mask391151

end PnpResearch

namespace PnpResearch.Formula

variable {α : Type} [DecidableEq α]

def trackedVars (keep : α → Bool) (f : Formula α) : Finset α := f.vars.filter (fun x => keep x = true)

def LinearOn (keep : α → Bool) : Formula α → Prop
  | var _ => True
  | conj f g | disj f g =>
    Disjoint (trackedVars keep f) (trackedVars keep g) ∧ LinearOn keep f ∧ LinearOn keep g

private theorem trackedVars_mono {keep wide : α → Bool}
    (h : ∀ x, keep x = true → wide x = true) (f : Formula α) :
    trackedVars keep f ⊆ trackedVars wide f := by
  intro z hz
  obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hm, h z hk⟩

theorem linearOn_mono {keep wide : α → Bool} (f : Formula α) (hf : f.LinearOn wide)
    (h : ∀ x, keep x = true → wide x = true) : f.LinearOn keep := by
  induction f with
  | var _ => trivial
  | conj f g ihf ihg | disj f g ihf ihg =>
    obtain ⟨d,hf,hg⟩ := hf
    exact ⟨d.mono (trackedVars_mono h f) (trackedVars_mono h g), ihf hf, ihg hg⟩

theorem linearOn_of_readOnce (f : Formula α) (keep : α → Bool) (hf : f.ReadOnce) :
    f.LinearOn keep := by
  induction f with
  | var _ => trivial
  | conj f g ihf ihg | disj f g ihf ihg =>
    obtain ⟨d,hf,hg⟩ := hf
    exact ⟨d.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _), ihf hf, ihg hg⟩

private theorem emptyTracked (f : Formula α) (keep : α → Bool)
    (h : trackedVars keep f = ∅) : f.LinearOn keep := by
  induction f with
  | var _ => trivial
  | conj f g ihf ihg | disj f g ihf ihg =>
    have no (z : α) (hz : z ∈ f.vars ∪ g.vars) (hk : keep z = true) : False := by
      have hm : z ∈ trackedVars keep (.conj f g) := Finset.mem_filter.mpr ⟨hz,hk⟩
      have empty : trackedVars keep (.conj f g) = ∅ := h
      rw [empty] at hm
      exact Finset.notMem_empty _ hm
    have hf : trackedVars keep f = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨hv,hk⟩ := Finset.mem_filter.mp hz
      exact no z (Finset.mem_union_left _ hv) hk
    have hg : trackedVars keep g = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨hv,hk⟩ := Finset.mem_filter.mp hz
      exact no z (Finset.mem_union_right _ hv) hk
    exact ⟨by simp only [hf, hg, Finset.disjoint_empty_left], ihf hf, ihg hg⟩

private theorem tracked_mem_substitute (keep : α → Bool) (f G : Formula α) (u z : α) :
    z ∈ trackedVars keep (substitute u G f) ↔
      (z ∈ trackedVars keep f ∧ z ≠ u) ∨ (u ∈ f.vars ∧ z ∈ trackedVars keep G) := by
  simp only [trackedVars, Finset.mem_filter, mem_vars_substitute, or_and_right, and_assoc]
  tauto

private theorem linearOn_substitute (keep : α → Bool) (f G : Formula α) (u : α)
    (hf : f.LinearOn keep) (hG : G.LinearOn keep) (tracked : keep u = true)
    (fresh : Disjoint ((trackedVars keep f).erase u) (trackedVars keep G)) :
    (substitute u G f).LinearOn keep := by
  induction f with
  | var x => by_cases h : x = u <;> simp [substitute, LinearOn, h, hG]
  | conj f g ihf ihg | disj f g ihf ihg =>
    obtain ⟨separate, hf, hg⟩ := hf
    have sep := Finset.disjoint_left.mp separate
    have fresh' (z : α) (hz : z ∈ (f.vars ∪ g.vars)) (hk : keep z = true)
        (hne : z ≠ u) : z ∉ trackedVars keep G :=
      Finset.disjoint_left.mp fresh (Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨hz,hk⟩⟩)
    refine ⟨Finset.disjoint_left.mpr ?_, ihf hf ?_, ihg hg ?_⟩
    · intro z hz₁ hz₂
      rcases (tracked_mem_substitute keep f G u z).mp hz₁ with ⟨hfz,hnz⟩ | ⟨hfu,hGz⟩ <;>
        rcases (tracked_mem_substitute keep g G u z).mp hz₂ with ⟨hgz,hnz'⟩ | ⟨hgu,hGz'⟩
      · exact sep hfz hgz
      · obtain ⟨hfv,hk⟩ := Finset.mem_filter.mp hfz
        exact fresh' z (Finset.mem_union_left _ hfv) hk hnz hGz'
      · obtain ⟨hgv,hk⟩ := Finset.mem_filter.mp hgz
        exact fresh' z (Finset.mem_union_right _ hgv) hk hnz' hGz
      · exact sep (Finset.mem_filter.mpr ⟨hfu,tracked⟩) (Finset.mem_filter.mpr ⟨hgu,tracked⟩)
    · apply Finset.disjoint_left.mpr
      intro z hz
      obtain ⟨hnz, hzf⟩ := Finset.mem_erase.mp hz
      obtain ⟨hv,hk⟩ := Finset.mem_filter.mp hzf
      exact fresh' z (Finset.mem_union_left _ hv) hk hnz
    · apply Finset.disjoint_left.mpr
      intro z hz
      obtain ⟨hnz, hzg⟩ := Finset.mem_erase.mp hz
      obtain ⟨hv,hk⟩ := Finset.mem_filter.mp hzg
      exact fresh' z (Finset.mem_union_right _ hv) hk hnz

private theorem substitute_absent (f G : Formula α) (u : α) (h : u ∉ f.vars) :
    substitute u G f = f := by
  induction f with
  | var x =>
    have no : x ≠ u := by simpa [vars, ne_comm] using h
    simp [substitute, no]
  | conj f g ihf ihg | disj f g ihf ihg =>
    have hf : u ∉ f.vars := fun hf => h (Finset.mem_union_left _ hf)
    have hg : u ∉ g.vars := fun hg => h (Finset.mem_union_right _ hg)
    simp [substitute,ihf hf,ihg hg]

private theorem substitute_through (f shared G : Formula α) {m w : α}
    (different : w ≠ m) (fresh : m ∉ G.vars) :
    substitute w G (substitute m shared f) =
      substitute m (substitute w G shared) (substitute w G f) := by
  have absent := substitute_absent G (substitute w G shared) m fresh
  induction f with
  | var x =>
    by_cases hm : x = m
    · subst x
      simp [substitute, Ne.symm different]
    · by_cases hw : x = w
      · subst x
        simpa only [substitute, different, ite_false, ite_true] using absent.symm
      · simp [substitute,hm,hw]
  | conj f g ihf ihg | disj f g ihf ihg => simp [substitute,ihf,ihg]

private def except (keep : α → Bool) (marker : α) (x : α) : Bool :=
  keep x && decide (x ≠ marker)

private theorem tracked_except (keep : α → Bool) (marker : α) (f : Formula α) :
    trackedVars (except keep marker) f = (trackedVars keep f).erase marker := by
  ext z
  simp only [trackedVars, except, Finset.mem_filter, Finset.mem_erase, Bool.and_eq_true,
    decide_eq_true_eq]
  tauto

private theorem hide_variable (keep : α → Bool) (f : Formula α) (source marker : α)
    (hf : f.LinearOn (except keep source)) :
    (substitute source (.var marker) f).LinearOn (except keep marker) := by
  have sub (t : Formula α) : trackedVars (except keep marker) (substitute source (.var marker) t) ⊆
      trackedVars (except keep source) t := by
    intro z hz
    rw [tracked_except, Finset.mem_erase] at hz
    rcases (tracked_mem_substitute keep t (.var marker) source z).mp hz.2 with h | h
    · rw [tracked_except]
      exact Finset.mem_erase.mpr ⟨h.2,h.1⟩
    · exact False.elim (hz.1 (Finset.mem_singleton.mp (Finset.mem_filter.mp h.2).1))
  induction f with
  | var x => by_cases hx : x = source <;> simp [substitute,LinearOn,hx]
  | conj f g ihf ihg | disj f g ihf ihg =>
    obtain ⟨d,hf,hg⟩ := hf
    exact ⟨d.mono (sub f) (sub g),ihf hf,ihg hg⟩

private theorem unhide_variable (f : Formula α) {source marker : α}
    (fresh : marker ∉ f.vars) :
    substitute marker (.var source) (substitute source (.var marker) f) = f := by
  induction f with
  | var x =>
    have hm : x ≠ marker := by simpa [vars,ne_comm] using fresh
    by_cases h : x = source <;> simp [substitute,h,hm]
  | conj f g ihf ihg | disj f g ihf ihg =>
    have hf : marker ∉ f.vars := fun h => fresh (Finset.mem_union_left _ h)
    have hg : marker ∉ g.vars := fun h => fresh (Finset.mem_union_right _ h)
    simp [substitute,ihf hf,ihg hg]

end PnpResearch.Formula

namespace PnpResearch.CircuitFrontier

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Formula

def realExcept (marker : Nat) : Wire → Bool := Formula.except Sum.isLeft (.inl marker)

/-- At one unit below the maximal support, one reusable linear subformula suffices.
The marker is an abstract real-wire label outside the scope of the expanded formula. -/
def NearFormula (bound : Nat) (f : Expr) : Prop :=
  f.LinearOn Sum.isLeft ∨
    ∃ (marker : Nat) (outer shared : Expr), bound ≤ marker ∧ Sum.inl marker ∈ outer.vars ∧
      outer.LinearOn (realExcept marker) ∧ shared.LinearOn Sum.isLeft ∧
      Disjoint ((active outer).erase (.inl marker)) (active shared) ∧
      f = Formula.substitute (.inl marker) shared outer

private theorem active_substitute_mem (f G : Expr) (w z : Wire) :
    z ∈ active (Formula.substitute w G f) ↔
      (z ∈ active f ∧ z ≠ w) ∨ (w ∈ f.vars ∧ z ∈ active G) :=
  Formula.tracked_mem_substitute Sum.isLeft f G w z

private theorem active_substitute_of_mem (f G : Expr) {w : Wire} (hw : w ∈ f.vars) :
    active (Formula.substitute w G f) = (active f).erase w ∪ active G := by
  ext z
  simp [active_substitute_mem, hw, and_comm]

private theorem tracked_realExcept (f : Expr) (marker : Nat) :
    trackedVars (realExcept marker) f = (active f).erase (.inl marker) :=
  Formula.tracked_except Sum.isLeft (.inl marker) f

private theorem near_hide (j : Nat) (f : Expr) (scope : Scoped j f) {culprit : Wire}
    (occurs : culprit ∈ active f)
    (linearity : f.LinearOn (Formula.except Sum.isLeft culprit)) : NearFormula j f := by
  let marker : Wire := .inl j
  let outer := Formula.substitute culprit (.var marker) f
  let inner : Expr := .var culprit
  have notMarker : marker ∉ f.vars := fun hn => (Nat.lt_irrefl j) (scope j hn)
  have atf : culprit ∈ f.vars := (Finset.mem_filter.mp occurs).1
  refine Or.inr ⟨j,outer,inner,le_rfl,?_,?_,trivial,?_,(Formula.unhide_variable f notMarker).symm⟩
  · exact (Formula.mem_vars_substitute f (.var marker) culprit marker).mpr (Or.inr ⟨atf,by simp [vars]⟩)
  · exact Formula.hide_variable Sum.isLeft f culprit marker linearity
  · apply Finset.disjoint_left.mpr
    intro z hz hi
    have equal : z = culprit := Finset.mem_singleton.mp (Finset.mem_filter.mp hi).1
    subst z
    obtain ⟨hne, houter⟩ := Finset.mem_erase.mp hz
    rcases (Formula.mem_vars_substitute f (.var marker) culprit culprit).mp
        (Finset.mem_filter.mp houter).1 with impossible | replacement
    · exact impossible.2 rfl
    · exact hne (Finset.mem_singleton.mp replacement.2)

private theorem tight_near (f G : Expr) (j : Nat) (near : NearFormula (j+1) f)
    (scopeG : Scoped j G) (hG : G.LinearOn Sum.isLeft)
    (fresh : Disjoint ((active f).erase (.inl j)) (active G)) :
    NearFormula j (Formula.substitute (.inl j) G f) := by
  let w : Wire := .inl j
  change NearFormula j (Formula.substitute w G f)
  rcases near with hlin | ⟨marker,outer,shared,high,markerOn,outerLin,sharedLin,sep,shape⟩
  · exact Or.inl (Formula.linearOn_substitute Sum.isLeft f G w hlin hG rfl fresh)
  let m : Wire := .inl marker
  have diff : w ≠ m := by
    intro equal
    have same : j = marker := Sum.inl.inj equal
    omega
  have absentG : m ∉ G.vars := fun hm => by have := scopeG marker hm; omega
  have allActive : active f = (active outer).erase m ∪ active shared := by
    rw [shape, active_substitute_of_mem outer shared markerOn]
  have outerActive : (active outer).erase m ⊆ active f := by
    rw [allActive]
    exact Finset.subset_union_left
  have sharedActive : active shared ⊆ active f := by
    rw [allActive]
    exact Finset.subset_union_right
  have through := Formula.substitute_through outer shared G diff absentG
  by_cases inOuter : w ∈ outer.vars
  · let newOuter := Formula.substitute w G outer
    have wOuter : w ∈ (active outer).erase m :=
      Finset.mem_erase.mpr ⟨diff,Finset.mem_filter.mpr ⟨inOuter,rfl⟩⟩
    have absentShared : w ∉ shared.vars := fun h =>
      Finset.disjoint_left.mp sep wOuter (Finset.mem_filter.mpr ⟨h,rfl⟩)
    have linG : G.LinearOn (realExcept marker) :=
      Formula.linearOn_mono G hG fun x hx => by
        simp only [realExcept, Formula.except, Bool.and_eq_true] at hx
        exact hx.1
    have trackW : realExcept marker w = true := by
      change w.isLeft && decide (w ≠ m) = true
      simp [w, diff]
    have freshOuter : Disjoint ((trackedVars (realExcept marker) outer).erase w)
        (trackedVars (realExcept marker) G) := by
      rw [tracked_realExcept, tracked_realExcept]
      apply fresh.mono _ (Finset.erase_subset _ _)
      intro z hz
      obtain ⟨different,before⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨different,outerActive before⟩
    refine Or.inr ⟨marker,newOuter,shared,by omega,?_,?_,sharedLin,?_,?_⟩
    · exact (Formula.mem_vars_substitute outer G w m).mpr (Or.inl ⟨markerOn,Ne.symm diff⟩)
    · exact Formula.linearOn_substitute (realExcept marker) outer G w outerLin linG trackW freshOuter
    · apply Finset.disjoint_left.mpr
      intro z hz hs
      obtain ⟨notM, outNew⟩ := Finset.mem_erase.mp hz
      rcases (active_substitute_mem outer G w z).mp outNew with before | added
      · exact Finset.disjoint_left.mp sep (Finset.mem_erase.mpr ⟨notM,before.1⟩) hs
      · have notW : z ≠ w := fun e => absentShared (e ▸ (Finset.mem_filter.mp hs).1)
        exact Finset.disjoint_left.mp fresh (Finset.mem_erase.mpr ⟨notW,sharedActive hs⟩) added.2
    · rw [shape]
      rw [Formula.substitute_absent shared G w absentShared] at through
      exact through
  · let newShared := Formula.substitute w G shared
    have freshShared : Disjoint ((active shared).erase w) (active G) := by
      apply fresh.mono_left
      intro z hz
      obtain ⟨different,before⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨different,sharedActive before⟩
    refine Or.inr ⟨marker,outer,newShared,by omega,markerOn,outerLin,?_,?_,?_⟩
    · exact Formula.linearOn_substitute Sum.isLeft shared G w sharedLin hG rfl freshShared
    · apply Finset.disjoint_left.mpr
      intro z hz hs
      rcases (active_substitute_mem shared G w z).mp hs with before | added
      · exact Finset.disjoint_left.mp sep hz before.1
      · have notW : z ≠ w := fun e => inOuter (e ▸ (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).1)
        exact Finset.disjoint_left.mp fresh (Finset.mem_erase.mpr ⟨notW,outerActive hz⟩) added.2
    · rw [shape]
      rw [Formula.substitute_absent outer G w inOuter] at through
      exact through

end PnpResearch.CircuitFrontier

namespace PnpResearch.CircuitFrontier

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Formula

private theorem tight_gate_data (f : Expr) (j : Nat) (g : Gate)
    (growth : (active (Formula.substitute (.inl j) (gateExpr j (isAnd g.op) g.inputs) f)).card =
      (active f).card + 1) :
    let G := gateExpr j (isAnd g.op) g.inputs
    G.LinearOn Sum.isLeft ∧ Disjoint ((active f).erase (.inl j)) (active G) := by
  let w : Wire := .inl j
  let G := gateExpr j (isAnd g.op) g.inputs
  change (active (Formula.substitute w G f)).card = (active f).card + 1 at growth
  change G.LinearOn Sum.isLeft ∧ Disjoint ((active f).erase w) (active G)
  by_cases seen : w ∈ f.vars
  · have live : w ∈ active f := Finset.mem_filter.mpr ⟨seen,rfl⟩
    rw [active_substitute_of_mem f G seen] at growth
    have drop := Finset.card_erase_of_mem live
    have enough := Finset.card_pos.mpr ⟨w,live⟩
    have count := Finset.card_union_add_card_inter ((active f).erase w) (active G)
    have hG := gateExpr_active j (isAnd g.op) g.inputs
    change (active G).card ≤ 2 ∧ ((active G).card = 2 → G.ReadOnce ∧ active G = G.vars) at hG
    have two : (active G).card = 2 := by omega
    refine ⟨Formula.linearOn_of_readOnce G Sum.isLeft (hG.2 two).1,?_⟩
    apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply Finset.card_eq_zero.mp
    omega
  · rw [Formula.substitute_absent f G w seen] at growth
    omega

private theorem slack_gate_near (f : Expr) (j : Nat) (g : Gate) (scope : Scoped (j+1) f)
    (lin : f.LinearOn Sum.isLeft)
    (growth : (active (Formula.substitute (.inl j) (gateExpr j (isAnd g.op) g.inputs) f)).card =
      (active f).card) :
    NearFormula j (Formula.substitute (.inl j) (gateExpr j (isAnd g.op) g.inputs) f) := by
  let w : Wire := .inl j
  let G := gateExpr j (isAnd g.op) g.inputs
  let next := Formula.substitute w G f
  change (active next).card = (active f).card at growth
  change NearFormula j next
  by_cases seen : w ∈ f.vars
  · let old := (active f).erase w
    have live : w ∈ active f := Finset.mem_filter.mpr ⟨seen,rfl⟩
    have hNext : active next = old ∪ active G := active_substitute_of_mem f G seen
    rw [hNext] at growth
    have drop : old.card = (active f).card - 1 := Finset.card_erase_of_mem live
    have enough := Finset.card_pos.mpr ⟨w,live⟩
    have count := Finset.card_union_add_card_inter old (active G)
    have hG := gateExpr_active j (isAnd g.op) g.inputs
    change (active G).card ≤ 2 ∧ ((active G).card = 2 → G.ReadOnce ∧ active G = G.vars) at hG
    have positive : 0 < (active G).card := by omega
    have notW : w ∉ G.vars := fun h => (Nat.lt_irrefl j) (scoped_gateExpr j (isAnd g.op) g.inputs j h)
    have finish (v : Wire) (fresh : v ∈ active G)
        (atMost : ∀ z ∈ old ∩ active G, z = v)
        (linG : G.LinearOn (Formula.except Sum.isLeft v)) : NearFormula j next := by
      let tracker := Formula.except Sum.isLeft v
      have keepW : tracker w = true := by
        have different : w ≠ v := fun e => notW (e.symm ▸ (Finset.mem_filter.mp fresh).1)
        simp [tracker, Formula.except, w, different]
      have linF : f.LinearOn tracker := Formula.linearOn_mono f lin fun z hz => by
        simp only [tracker, Formula.except, Bool.and_eq_true] at hz
        exact hz.1
      have sep : Disjoint ((trackedVars tracker f).erase w) (trackedVars tracker G) := by
        apply Finset.disjoint_left.mpr
        intro z hzf hzG
        dsimp [tracker] at hzf hzG
        rw [Formula.tracked_except] at hzf hzG
        obtain ⟨zw, before⟩ := Finset.mem_erase.mp hzf
        obtain ⟨_, ha⟩ := Finset.mem_erase.mp before
        obtain ⟨zv, hg⟩ := Finset.mem_erase.mp hzG
        apply zv
        exact atMost z (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨zw,ha⟩,hg⟩)
      apply near_hide j next (substitute_gate_scoped f j g scope) (culprit := v)
      · rw [hNext]
        exact Finset.mem_union_right _ fresh
      · exact Formula.linearOn_substitute tracker f G w linF linG keepW sep
    by_cases one : (active G).card = 1
    · obtain ⟨v,hv⟩ := Finset.card_pos.mp positive
      have untracked : trackedVars (Formula.except Sum.isLeft v) G = ∅ := by
        rw [Formula.tracked_except]
        exact Finset.card_eq_zero.mp ((Finset.card_erase_of_mem hv).trans (by omega))
      refine finish v hv (fun z hz => ?_) (Formula.emptyTracked _ _ untracked)
      exact Finset.card_le_one.mp (by omega : (active G).card ≤ 1) z (Finset.mem_inter.mp hz).2 v hv
    · have two : (active G).card = 2 := by omega
      have oneInter : (old ∩ active G).card = 1 := by omega
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (old ∩ active G).card)
      refine finish v (Finset.mem_inter.mp hv).2 (fun z hz => ?_)
        (Formula.linearOn_of_readOnce G _ (hG.2 two).1)
      exact Finset.card_le_one.mp (by omega : (old ∩ active G).card ≤ 1) z hz v hv
  · exact Or.inl (by simpa [next, Formula.substitute_absent f G w seen] using lin)

private theorem expand_near (gs : List Gate) (n : Nat)
    (hmono : ∀ g ∈ gs, IsBinaryMonotone g) (seed : Expr) (valid : Scoped (n + gs.length) seed) :
    ∃ f : Expr, Scoped n f ∧
      (∀ xs : List Bool, xs.length = n → f.evalWith (values xs) = seed.evalWith (values (run gs xs))) ∧
      (active f).card ≤ (active seed).card + gs.length ∧
      ((active f).card = (active seed).card + gs.length → NearFormula (n + gs.length) seed → NearFormula n f) ∧
      ((active seed).card + gs.length ≤ (active f).card + 1 →
        seed.LinearOn Sum.isLeft → NearFormula n f) := by
  induction gs using List.reverseRecOn generalizing seed with
  | nil => exact ⟨seed, by simpa using valid, by simp [run], by simp,
      fun _ h => by simpa using h, fun _ h => Or.inl h⟩
  | append_singleton prior g ih =>
    let j := n + prior.length
    let G := gateExpr j (isAnd g.op) g.inputs
    let next := Formula.substitute (.inl j) G seed
    have validSeed : Scoped (j + 1) seed := by simpa [j, Nat.add_assoc] using valid
    have validNext : Scoped (n + prior.length) next := substitute_gate_scoped seed j g validSeed
    have scopeG : Scoped j G := scoped_gateExpr j (isAnd g.op) g.inputs
    have hg : IsBinaryMonotone g := hmono g (by simp)
    have hprior : ∀ g' ∈ prior, IsBinaryMonotone g' := fun g' hm =>
      hmono g' (List.mem_append_left _ hm)
    obtain ⟨f, scope, eval, size, tightTail, slackTail⟩ := ih hprior next validNext
    have spent : (active next).card ≤ (active seed).card + 1 := (substitute_gate_size seed j g).1
    refine ⟨f,scope,?_,?_,?_,?_⟩
    · intro xs hlen
      rw [eval xs hlen]
      have hlen' : (run prior xs).length = j := by rw [run_length, hlen]
      have h := substitute_gate_eval seed (run prior xs) g hg (by rwa [hlen'])
      rw [hlen'] at h
      exact h.trans (by simp [run, List.foldl_append])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro exactSize nearSeed
      simp only [List.length_append, List.length_cons, List.length_nil] at exactSize
      have step : (active next).card = (active seed).card + 1 := by omega
      have tail : (active f).card = (active next).card + prior.length := by omega
      obtain ⟨linG,fresh⟩ := tight_gate_data seed j g step
      have before : NearFormula (j+1) seed := by simpa [j, Nat.add_assoc] using nearSeed
      exact tightTail tail (tight_near seed G j before scopeG linG fresh)
    · intro close linSeed
      simp only [List.length_append, List.length_cons, List.length_nil] at close
      by_cases step : (active next).card = (active seed).card + 1
      · obtain ⟨linG,fresh⟩ := tight_gate_data seed j g step
        have nextLin : next.LinearOn Sum.isLeft := by
          exact Formula.linearOn_substitute Sum.isLeft seed G (.inl j) linSeed linG rfl fresh
        exact slackTail (by omega) nextLin
      · have slack : (active next).card = (active seed).card := by omega
        have surely := slack_gate_near seed j g validSeed linSeed slack
        exact tightTail (by omega) surely

/-- Extract the support and evaluation formula, preserving one unit of read-once slack. -/
theorem exists_near_formula (C : Circuit) (n : Nat) (hmono : Monotone2 C) :
    ∃ f : Expr, (∀ i, Sum.inl i ∈ f.vars → i < n) ∧
      (∀ xs : List Bool, xs.length = n → f.evalWith (values xs) = C.eval xs) ∧
      (active f).card ≤ C.size + 1 ∧ (C.size ≤ (active f).card → NearFormula n f) := by
  let bound := n + C.gates.length
  let seed := operand bound C.output
  obtain ⟨f, scope, eval, size, _, slack⟩ :=
    expand_near C.gates n hmono seed (scoped_operand bound C.output)
  have atMost : (active seed).card ≤ 1 := by
    by_cases h : C.output < bound <;>
      simp [seed,operand,active,Formula.vars,Finset.filter_singleton,h]
  refine ⟨f,scope,?_,?_,?_⟩
  · intro xs hlen
    rw [eval xs hlen]
    change seed.evalWith (values (run C.gates xs)) = (run C.gates xs).getD C.output false
    simpa [seed,bound,run_length,hlen] using evalWith_operand (run C.gates xs) C.output
  · unfold Circuit.size
    omega
  · intro close
    unfold Circuit.size at close
    exact slack (by omega) (by simp [seed,operand,Formula.LinearOn])

/-- If at least as many inputs are forced as there are gates, extract a near-read-once formula. -/
theorem near_forced_inputs (C : Circuit) (n : Nat) (hmono : Monotone2 C) (X : Finset Nat)
    (hforce : ∀ i ∈ X, ForcesInput C n i) (budget : C.size ≤ X.card) :
    ∃ f : Expr, (∀ i, Sum.inl i ∈ f.vars → i < n) ∧
      (∀ xs : List Bool, xs.length = n → f.evalWith (values xs) = C.eval xs) ∧ NearFormula n f := by
  obtain ⟨f,scope,eval,_,near⟩ := exists_near_formula C n hmono
  let embed : Nat ↪ Wire := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
  have included : X.map embed ⊆ active f := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hw
    exact forced_mem_active C n f eval (hforce i hi)
  have card : X.card ≤ (active f).card := by
    simpa using Finset.card_le_card included
  exact ⟨f,scope,eval,near (budget.trans card)⟩

end PnpResearch.CircuitFrontier

namespace PnpResearch.L54243SmallDP

abbrev Word := BitVec 9
abbrev Support := Finset (Fin 6)

def rawWord (i : Fin 6) : Word :=
  ([7, 56, 448, 73, 146, 292] : List Word).getD i.val 0

private def full : Word := BitVec.allOnes 9

private def initial (S : Support) (t : Word) : Finset Word := {0, full, t} ∪ S.image rawWord

private def close (t : Word) (V : Finset Word) : Finset Word :=
  V ∪ (V.image (fun a => a &&& t) ∪ V.image (fun a => a ||| t))

private theorem close_intro {t : Word} {V : Finset Word} {a : Word} (ha : a ∈ V) :
    a ∈ close t V := Finset.mem_union_left _ ha

private theorem and_intro {t : Word} {V : Finset Word} {a : Word} (ha : a ∈ V) :
    a &&& t ∈ close t V :=
  Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))

private theorem or_intro {t : Word} {V : Finset Word} {a : Word} (ha : a ∈ V) :
    a ||| t ∈ close t V :=
  Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))

private theorem close_mono {t : Word} {U V : Finset Word} (h : U ⊆ V) :
    close t U ⊆ close t V :=
  Finset.union_subset_union h (Finset.union_subset_union
    (Finset.image_mono (fun a => a &&& t) h) (Finset.image_mono (fun a => a ||| t) h))

private theorem or_and_absorb (a t : Word) : (a ||| t) &&& t = t := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  cases h : a.getLsbD i <;> cases k : t.getLsbD i <;> simp [h, k]

private theorem and_or_absorb (a t : Word) : (a &&& t) ||| t = t := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  cases h : a.getLsbD i <;> cases k : t.getLsbD i <;> simp [h, k]

private theorem close_with_and {t a : Word} {V : Finset Word} (ht : t ∈ V)
    (ha : a ∈ close t V) : a &&& t ∈ close t V := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact and_intro ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    simpa only [BitVec.and_assoc, BitVec.and_self] using and_intro (t := t) hb
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact (or_and_absorb b t).symm ▸ close_intro ht

private theorem close_with_or {t a : Word} {V : Finset Word} (ht : t ∈ V)
    (ha : a ∈ close t V) : a ||| t ∈ close t V := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact or_intro ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact (and_or_absorb b t).symm ▸ close_intro ht
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    simpa only [BitVec.or_assoc, BitVec.or_self] using or_intro (t := t) hb

private def halves (S : Support) : Finset Support :=
  S.powerset.filter (fun A => A.Nonempty ∧ (S \ A).Nonempty)

private def products (V W : Finset Word) : Finset Word :=
  V.biUnion (fun a => W.biUnion (fun b => {a &&& b, a ||| b}))

private def joins (S : Support) (f : Support → Finset Word) : Finset Word :=
  (halves S).biUnion (fun A => products (f A) (f (S \ A)))

private def body (t : Word) : Nat → Support → Finset Word
  | 0, S => initial S t
  | n + 1, S => initial S t ∪ joins S (fun A => close t (body t n A))

def table (S : Support) (t : Word) : Finset Word := close t (body t S.card S)

private theorem initial_body {S : Support} {t : Word} (n : Nat) : initial S t ⊆ body t n S := by
  cases n with
  | zero => exact Finset.Subset.refl _
  | succ n => exact Finset.subset_union_left

private theorem initial_mono {A B : Support} {t : Word} (h : A ⊆ B) :
    initial A t ⊆ initial B t :=
  Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_mono rawWord h)

private theorem joins_mono {A B : Support} {f g : Support → Finset Word} (h : A ⊆ B)
    (hfg : ∀ {X Y}, X ⊆ Y → f X ⊆ g Y) : joins A f ⊆ joins B g := by
  intro w hw
  obtain ⟨P, hP, hw⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨hsub, hp, hq⟩ := Finset.mem_filter.mp hP
  obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨b, hb, hw⟩ := Finset.mem_biUnion.mp hw
  have href : P ⊆ P := Finset.Subset.refl _
  have hdiff : A \ P ⊆ B \ P := fun v hv =>
    Finset.mem_sdiff.mpr ⟨h (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
  refine Finset.mem_biUnion.mpr ⟨P, ?_, Finset.mem_biUnion.mpr
    ⟨a, hfg href ha, Finset.mem_biUnion.mpr ⟨b, hfg hdiff hb, hw⟩⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hsub).trans h),
    hp, hq.mono hdiff⟩

private theorem body_support_mono {t : Word} {A B : Support} (n : Nat) (h : A ⊆ B) :
    body t n A ⊆ body t n B := by
  induction n generalizing A B with
  | zero => exact initial_mono h
  | succ n ih => exact Finset.union_subset_union (initial_mono h) (joins_mono h (fun h' => close_mono (ih h')))

private theorem body_succ_mono (t : Word) (n : Nat) (S : Support) :
    body t n S ⊆ body t (n + 1) S := by
  induction n generalizing S with
  | zero => exact initial_body 1
  | succ n ih =>
    exact Finset.union_subset_union (Finset.Subset.refl _)
      (joins_mono (Finset.Subset.refl _) (fun h => close_mono ((ih _).trans (body_support_mono _ h))))

private theorem body_fuel_mono {t : Word} {S : Support} {a b : Nat} (h : a ≤ b) :
    body t a S ⊆ body t b S := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step h ih => exact ih.trans (body_succ_mono _ _ _)

theorem table_mono {t : Word} {A B : Support} (h : A ⊆ B) : table A t ⊆ table B t :=
  close_mono ((body_support_mono A.card h).trans (body_fuel_mono (Finset.card_le_card h)))

private theorem initial_mem {S : Support} {t a : Word} (h : a ∈ initial S t) : a ∈ table S t :=
  close_intro (initial_body S.card h)

theorem zero_mem (S : Support) (t : Word) : (0 : Word) ∈ table S t :=
  initial_mem (Finset.mem_union_left _ (by simp))

theorem one_mem (S : Support) (t : Word) : (511 : Word) ∈ table S t :=
  initial_mem (Finset.mem_union_left _ (by
    have h : (511 : Word) = full := by decide +kernel
    simp [h]))

theorem shared_mem (S : Support) (t : Word) : t ∈ table S t :=
  initial_mem (Finset.mem_union_left _ (by simp))

theorem raw_mem {S : Support} {t : Word} {i : Fin 6} (hi : i ∈ S) : rawWord i ∈ table S t :=
  initial_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))

private theorem empty_cases {t a : Word} (ha : a ∈ table ∅ t) : a = 0 ∨ a = full ∨ a = t := by
  have hs : (∅ : Support).card = 0 := rfl
  rw [table, hs] at ha
  simp only [body, initial, Finset.image_empty, Finset.union_empty, close,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at ha
  rcases ha with ha | ⟨b, h, rfl⟩ | ⟨b, h, rfl⟩
  · exact ha
  · rcases h with hz | hf | ht
    · exact Or.inl (by simp [hz])
    · exact Or.inr (Or.inr (by rw [hf]; exact BitVec.allOnes_and))
    · exact Or.inr (Or.inr (by simp [ht]))
  · rcases h with hz | hf | ht
    · exact Or.inr (Or.inr (by simp [hz]))
    · exact Or.inr (Or.inl (by rw [hf]; exact BitVec.allOnes_or))
    · exact Or.inr (Or.inr (by simp [ht]))

private theorem and_empty_left {S : Support} {t a b : Word} (ha : a ∈ table ∅ t)
    (hb : b ∈ table S t) : a &&& b ∈ table S t := by
  rcases empty_cases ha with hz | hf | ht
  · simpa [hz] using zero_mem S t
  · rw [hf, show full &&& b = b from BitVec.allOnes_and]
    exact hb
  · rw [ht, BitVec.and_comm t b]
    exact close_with_and (initial_body S.card (Finset.mem_union_left _ (by simp [initial]))) hb

private theorem or_empty_left {S : Support} {t a b : Word} (ha : a ∈ table ∅ t)
    (hb : b ∈ table S t) : a ||| b ∈ table S t := by
  rcases empty_cases ha with hz | hf | ht
  · simpa [hz] using hb
  · rw [hf, show full ||| b = full from BitVec.allOnes_or]
    exact initial_mem (Finset.mem_union_left _ (by simp))
  · rw [ht, BitVec.or_comm t b]
    exact close_with_or (initial_body S.card (Finset.mem_union_left _ (by simp [initial]))) hb

private theorem combine_nonempty {A B : Support} {t a b w : Word} (h : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (ha : a ∈ table A t) (hb : b ∈ table B t)
    (hw : w ∈ ({a &&& b, a ||| b} : Finset Word)) : w ∈ table (A ∪ B) t := by
  have hdiff : (A ∪ B) \ A = B := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨ha, hn⟩ => ha.resolve_left hn,
      fun hb => ⟨Or.inr hb, fun ha => Finset.disjoint_left.mp h ha hb⟩⟩
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint h
  have ca := Finset.card_pos.mpr hA
  have cb := Finset.card_pos.mpr hB
  set n := (A ∪ B).card - 1 with hn
  have hns : (A ∪ B).card = n + 1 := by omega
  have ha' : a ∈ close t (body t n A) := close_mono (body_fuel_mono (by omega)) ha
  have hb' : b ∈ close t (body t n B) := close_mono (body_fuel_mono (by omega)) hb
  unfold table
  rw [hns]
  apply close_intro
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨A, ?_, Finset.mem_biUnion.mpr ⟨a, ha', ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.subset_union_left, hA,
      by simpa only [hdiff] using hB⟩
  · exact Finset.mem_biUnion.mpr ⟨b, by simpa only [hdiff] using hb', hw⟩

theorem and_mem {A B : Support} {t a b : Word} (h : Disjoint A B)
    (ha : a ∈ table A t) (hb : b ∈ table B t) : a &&& b ∈ table (A ∪ B) t := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · exact combine_nonempty h hA hB ha hb (by simp)
    · have h0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      subst B
      simpa [BitVec.and_comm] using and_empty_left hb ha
  · have h0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simpa using and_empty_left ha hb

theorem or_mem {A B : Support} {t a b : Word} (h : Disjoint A B)
    (ha : a ∈ table A t) (hb : b ∈ table B t) : a ||| b ∈ table (A ∪ B) t := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · exact combine_nonempty h hA hB ha hb (by simp)
    · have h0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      subst B
      simpa [BitVec.or_comm] using or_empty_left hb ha
  · have h0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simpa using or_empty_left ha hb

end PnpResearch.L54243SmallDP

namespace PnpResearch.L54243

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open CircuitFrontier L54243SmallDP

def adjacency (r : Fin 4) (c : Fin 6) : Bool :=
  (294523 : Nat).testBit (6 * r.val + c.val)

def witness : Circuit :=
  { gates := [⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [10, 12]⟩,
              ⟨.or, [0, 2]⟩, ⟨.and, [14, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 13]⟩,
              ⟨.or, [17, 15]⟩, ⟨.or, [18, 16]⟩]
    output := 19 }

theorem upper : RepSizeAtMost adjacency 10 := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [witness, Monotone2]

def essential : Finset Nat := {0, 1, 2, 4, 5, 6, 7, 8, 9}

private theorem essential_needed : ∀ i ∈ essential, Bipartite.Needed adjacency i := by
  have test : ∀ i : Fin 10, i.val ∈ essential → Bipartite.Needed adjacency i.val := by
    decide +kernel
  intro i hi
  have small : i < 10 := by
    simp [essential] at hi
    omega
  exact test ⟨i, small⟩ hi

private def originalWire (i : Fin 6) : Wire :=
  Sum.inl (![0, 1, 2, 5, 6, 7] i)

private def wireWord : Wire → Word
  | .inl i => ([7, 56, 448, 0, 0, 73, 146, 292, 0, 0] : List Word).getD i 0
  | .inr b => if b then 511 else 0

private def project (track : Wire → Bool) (f : Expr) : Finset (Fin 6) :=
  Finset.univ.filter fun i => originalWire i ∈ f.vars ∧ track (originalWire i) = true

private theorem project_split {track : Wire → Bool} {g h : Expr}
    (separate : Disjoint (g.vars.filter track) (h.vars.filter track)) :
    Disjoint (project track g) (project track h) := by
  apply Finset.disjoint_left.mpr
  intro i memG memH
  have left := (Finset.mem_filter.mp memG).2
  have right := (Finset.mem_filter.mp memH).2
  exact Finset.disjoint_left.mp separate
    (Finset.mem_filter.mpr left) (Finset.mem_filter.mpr right)

private theorem project_conj (track : Wire → Bool) (g h : Expr) :
    project track (.conj g h) = project track g ∪ project track h := by
  ext i
  simp [project, Formula.vars, or_and_right]

private theorem project_disj (track : Wire → Bool) (g h : Expr) :
    project track (.disj g h) = project track g ∪ project track h := by
  ext i
  simp [project, Formula.vars, or_and_right]

private def evalWord (value : Wire → Word) : Expr → Word
  | .var w => value w
  | .conj g h => evalWord value g &&& evalWord value h
  | .disj g h => evalWord value g ||| evalWord value h

private theorem evalWord_bit (value : Wire → Word) (f : Expr) (i : Nat) :
    (evalWord value f).getLsbD i = f.evalWith (fun w => (value w).getLsbD i) := by
  induction f <;> simp_all [evalWord, Formula.evalWith]

private theorem evalWord_substitute (outer shared : Expr) (marker : Wire) (value : Wire → Word) :
    evalWord value (Formula.substitute marker shared outer) =
      evalWord (fun w => if w = marker then evalWord value shared else value w) outer := by
  induction outer with
  | var w => by_cases h : w = marker <;> simp [Formula.substitute, evalWord, h]
  | conj g h hg hh | disj g h hg hh => simp [Formula.substitute, evalWord, hg, hh]

private theorem evalWord_mem (track : Wire → Bool) (value : Wire → Word) (t : Word)
    (leaf : ∀ w, value w ∈ table (project track (.var w)) t) (f : Expr) (linear : f.LinearOn track) :
    evalWord value f ∈ table (project track f) t := by
  induction f with
  | var w => exact leaf w
  | conj g h hg hh =>
    obtain ⟨separate, linearG, linearH⟩ := linear
    rw [evalWord, project_conj]
    exact and_mem (project_split separate) (hg linearG) (hh linearH)
  | disj g h hg hh =>
    obtain ⟨separate, linearG, linearH⟩ := linear
    rw [evalWord, project_disj]
    exact or_mem (project_split separate) (hg linearG) (hh linearH)

private theorem wireWord_case (w : Wire) :
    wireWord w = 0 ∨ wireWord w = 511 ∨
      ∃ i : Fin 6, w = originalWire i ∧ wireWord w = rawWord i := by
  cases w with
  | inr b => cases b <;> simp [wireWord]
  | inl n =>
    by_cases hn : n < 10
    · have test : ∀ n : Fin 10, wireWord (Sum.inl n.val) = 0 ∨
          wireWord (Sum.inl n.val) = 511 ∨
          ∃ i : Fin 6, Sum.inl n.val = originalWire i ∧
            wireWord (Sum.inl n.val) = rawWord i := by
        decide +kernel
      exact test ⟨n, hn⟩
    · left
      simp [wireWord, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show 10 ≤ n by omega)]

private theorem fixed_leaf (track : Wire → Bool) (allRaw : ∀ i, track (originalWire i) = true)
    (t : Word) (w : Wire) :
    wireWord w ∈ table (project track (.var w)) t := by
  rcases wireWord_case w with zero | one | ⟨i, eq, value⟩
  · rw [zero]
    exact zero_mem _ _
  · rw [one]
    exact one_mem _ _
  · rw [value]
    apply raw_mem
    simp [project, Formula.vars, eq, allRaw]

private def testRow (i : Fin 9) : Fin 4 := ⟨i.val / 3, by omega⟩
private def testCol (i : Fin 9) : Fin 6 := ⟨i.val % 3 + 1, by omega⟩

private theorem wireWord_test (w : Wire) (i : Fin 9) :
    (wireWord w).getLsbD i.val = values (oneEach (testRow i) (testCol i)) w := by
  cases w with
  | inr b =>
    have test : ∀ (b : Bool) (i : Fin 9),
        (wireWord (Sum.inr b)).getLsbD i.val = values (oneEach (testRow i) (testCol i)) (Sum.inr b) := by
      decide +kernel
    exact test b i
  | inl n =>
    by_cases small : n < 10
    · have test : ∀ (n : Fin 10) (i : Fin 9),
          (wireWord (Sum.inl n.val)).getLsbD i.val =
            values (oneEach (testRow i) (testCol i)) (Sum.inl n.val) := by
        decide +kernel
      exact test ⟨n, small⟩ i
    · have unwritten : 10 ≤ n := by omega
      have rowLength : (oneEach (testRow i) (testCol i)).length = 10 := by simp [oneEach]
      simp [wireWord, values, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none unwritten, List.getElem?_eq_none (rowLength ▸ unwritten)]

private theorem signature (f : Expr) (heval : ∀ r c,
    f.evalWith (values (oneEach r c)) = adjacency r c) :
    evalWord wireWord f = 229 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  let j : Fin 9 := ⟨i, h⟩
  have target : ∀ j : Fin 9, adjacency (testRow j) (testCol j) = (229 : Word).getLsbD j.val := by
    decide +kernel
  rw [evalWord_bit]
  change f.evalWith (fun w => (wireWord w).getLsbD j.val) = (229 : Word).getLsbD j.val
  simp only [wireWord_test]
  exact (heval _ _).trans (target j)

private theorem excluded_shape
    (noWord : ∀ (S : Finset (Fin 6)) (t : Word), t ∈ table S 0 →
      (229 : Word) ∉ table (Finset.univ \ S) t) (f : Expr) (shape : NearFormula 10 f)
    (value : evalWord wireWord f = 229) : False := by
  rcases shape with linear | ⟨marker, outer, shared, large, _, linOuter, linShared, disj, eq⟩
  · have nativeRaw : ∀ i, (originalWire i).isLeft = true := by intro i; rfl
    have mem := evalWord_mem Sum.isLeft wireWord 0 (fixed_leaf _ nativeRaw 0) f linear
    rw [value] at mem
    have toAll : project Sum.isLeft f ⊆ Finset.univ := Finset.subset_univ _
    have forbidden := noWord ∅ 0 (zero_mem _ _)
    apply forbidden
    simpa using table_mono toAll mem
  · let T := project Sum.isLeft shared
    let U := project (realExcept marker) outer
    let t := evalWord wireWord shared
    have nativeRaw : ∀ i, (originalWire i).isLeft = true := by intro i; rfl
    have noMarker (i : Fin 6) : originalWire i ≠ Sum.inl marker := by
      have small : ∀ i : Fin 6, (![0, 1, 2, 5, 6, 7] i : Nat) < 10 := by decide +kernel
      intro eq
      have equal := Sum.inl.inj eq
      have := small i
      omega
    have rawOutside : ∀ i, realExcept marker (originalWire i) = true := by
      intro i
      simp [realExcept, nativeRaw, noMarker i]
    have sharedMem : t ∈ table T 0 :=
      evalWord_mem _ _ _ (fixed_leaf _ nativeRaw 0) shared linShared
    have outerLeaf (w : Wire) :
        (if w = Sum.inl marker then t else wireWord w) ∈
          table (project (realExcept marker) (.var w)) t := by
      by_cases matchMarker : w = Sum.inl marker
      · simpa only [if_pos matchMarker] using shared_mem (project (realExcept marker) (.var w)) t
      · simpa only [if_neg matchMarker] using fixed_leaf _ rawOutside t w
    have outerMem : evalWord (fun w => if w = Sum.inl marker then t else wireWord w) outer ∈
        table U t := evalWord_mem _ _ _ outerLeaf outer linOuter
    have subset : U ⊆ Finset.univ \ T := by
      intro i iU
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro iT
      have inOuter := (Finset.mem_filter.mp iU).2.1
      have inShared := (Finset.mem_filter.mp iT).2
      exact Finset.disjoint_left.mp disj
        (Finset.mem_erase.mpr ⟨noMarker i, Finset.mem_filter.mpr ⟨inOuter, nativeRaw i⟩⟩)
        (Finset.mem_filter.mpr inShared)
    rw [eq, evalWord_substitute] at value
    change evalWord (fun w => if w = Sum.inl marker then t else wireWord w) outer = 229 at value
    exact noWord T t sharedMem (value ▸ table_mono subset outerMem)

theorem lower
    (noWord : ∀ (S : Finset (Fin 6)) (t : Word), t ∈ table S 0 →
      (229 : Word) ∉ table (Finset.univ \ S) t) : ¬ RepSizeAtMost adjacency 9 := by
  rintro ⟨C, mono, cap, rep⟩
  have forces (i : Nat) (hi : i ∈ essential) : ForcesInput C 10 i :=
    Bipartite.forced rep (essential_needed i hi)
  have budget : C.size ≤ essential.card := by convert cap using 1 <;> decide +kernel
  obtain ⟨f, _, eval, shape⟩ := near_forced_inputs C 10 mono essential forces budget
  apply excluded_shape noWord f shape
  refine signature f ?_
  intro r c
  exact (eval (oneEach r c) (by simp [oneEach])).trans (rep r c)

end PnpResearch.L54243
