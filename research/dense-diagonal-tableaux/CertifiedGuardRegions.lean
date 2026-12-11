import PEqualNP.MetaComplexity.Helpers.Hardwire
import PEqualNP.MetaComplexity.Helpers.PermInputs
import PEqualNP.MetaComplexity.Helpers.Shannon

/-! A locally certified guard transfers its circuit lower bound to the fallback bank. -/

namespace CertifiedGuardRegions

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo HasCircuitSize)
open PEqualNP.MetaComplexity.Helpers (hardwire_max hasCircuitSize_mono)
open PEqualNP.MetaComplexity.Helpers.PermInputs (relabel_size)

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Table (n : ℕ) := Cube n → Bool

structure Layout (m k w : ℕ) (OldCell TraceCell : Type) where
  mode : Cube (m + k)
  witness : Cube w → Cube (m + k)
  previous : OldCell → Cube (m + k)
  guardSuffix : Cube k
  trace : Cube m → TraceCell → Cube (m + k)

structure OldRule (Cell Challenge : Type) where
  reads : Challenge → List Cell
  check : Challenge → List Bool → Prop

structure GuardRule (m : ℕ) (Cell Challenge : Type) where
  reads : Cube m → Challenge → List Cell
  check : Cube m → Bool → Challenge → List Bool → Prop

def OldRule.Passes {O U : Type} (rule : OldRule O U) (bits : O → Bool) : Prop :=
  ∀ u, rule.check u ((rule.reads u).map bits)

def GuardRule.Passes {m : ℕ} {H T : Type} (rule : GuardRule m H T)
    (y : Cube m) (claimed : Bool) (bits : H → Bool) : Prop :=
  ∀ t, rule.check y claimed t ((rule.reads y t).map bits)

def GuardRule.Sound {m : ℕ} {H T : Type} (rule : GuardRule m H T) (f : Table m) : Prop :=
  ∀ y claimed bits, rule.Passes y claimed bits → claimed = f y

/-- The same trace slice for `y` supplies every local challenge for that `y`. -/
def Valid {m k w : ℕ} {O H U T Z : Type} (layout : Layout m k w O H)
    (old : OldRule O U) (guard : GuardRule m H T) (cheapCheck : Table w → Z → Prop)
    (table : Table (m + k)) : Prop :=
  if table layout.mode then
    old.Passes (fun v => table (layout.previous v)) ∧
      ∀ y, guard.Passes y (table (Fin.append y layout.guardSuffix))
        (fun v => table (layout.trace y v))
  else ∀ z, cheapCheck (fun j => table (layout.witness j)) z

/-- A bounded deterministic computation imposes the correct claimed guard bit. -/
theorem sound_of_deterministic_run {m : ℕ} {H T σ : Type} (guard : GuardRule m H T)
    (steps : Cube m → ℕ) (initial : Cube m → σ) (next : Cube m → σ → σ)
    (observe : Cube m → σ → Bool) (run : Cube m → ℕ → σ) (f : Table m)
    (hInit : ∀ y, run y 0 = initial y)
    (hStep : ∀ y t, t < steps y → run y (t + 1) = next y (run y t))
    (hFinal : ∀ y, observe y (run y (steps y)) = f y)
    (decode : ∀ y claimed bits, guard.Passes y claimed bits →
      ∃ a : ℕ → σ, a 0 = initial y ∧
        (∀ t, t < steps y → a (t + 1) = next y (a t)) ∧
        observe y (a (steps y)) = claimed) :
    guard.Sound f := by
  intro y claimed bits pass
  obtain ⟨a, ha0, haStep, haFinal⟩ := decode y claimed bits pass
  have agrees : ∀ t, t ≤ steps y → a t = run y t := by
    intro t
    induction t with
    | zero => intro _; exact ha0.trans (hInit y).symm
    | succ t ih =>
      intro ht
      rw [haStep t (by omega), hStep y t (by omega), ih (by omega)]
  calc
    claimed = observe y (a (steps y)) := haFinal.symm
    _ = observe y (run y (steps y)) := congrArg (observe y) (agrees _ le_rfl)
    _ = f y := hFinal y

section GuardTransfer

variable {m k w : ℕ} {O H U T Z : Type}
variable (layout : Layout m k w O H) (old : OldRule O U) (guard : GuardRule m H T)
variable (cheapCheck : Table w → Z → Prop)

/-- Local soundness fixes the raw guard bank on all free input words. -/
theorem forced_guard {f : Table m} (sound : guard.Sound f)
    {table : Table (m + k)} (hTable : Valid layout old guard cheapCheck table)
    (hMode : table layout.mode = true) :
    ∀ y, table (Fin.append y layout.guardSuffix) = f y := by
  have checks : old.Passes (fun v => table (layout.previous v)) ∧
      ∀ y, guard.Passes y (table (Fin.append y layout.guardSuffix))
        (fun v => table (layout.trace y v)) := by
    simpa only [Valid, hMode, ite_true] using hTable
  intro y
  exact sound y _ _ (checks.2 y)

/-- Restricting the certified guard bank costs no extra gates at a positive budget. -/
theorem fallback_transfers_budget {f : Table m} (sound : guard.Sound f)
    {table : Table (m + k)} {s : ℕ} (hTable : Valid layout old guard cheapCheck table)
    (hMode : table layout.mode = true) (small : HasCircuitSize (m + k) table s) :
    HasCircuitSize m f (max s 1) := by
  have restricted := hardwire_max m k table layout.guardSuffix s small
  rwa [funext (forced_guard layout old guard cheapCheck sound hTable hMode)] at restricted

theorem no_small_fallback {f : Table m} (sound : guard.Sound f) {s : ℕ}
    (hard : ¬ HasCircuitSize m f (max s 1))
    {table : Table (m + k)} (hTable : Valid layout old guard cheapCheck table)
    (small : HasCircuitSize (m + k) table s) :
    table layout.mode = false := by
  apply Bool.eq_false_iff.mpr
  intro hMode
  exact hard (fallback_transfers_budget layout old guard cheapCheck sound hTable hMode small)

/-- A cheap constructor need only be correct at the actual witness and mode addresses. -/
theorem small_region_iff {f : Table m} (sound : guard.Sound f) {s : ℕ}
    (hard : ¬ HasCircuitSize m f (max s 1))
    (cheap : ∀ y : Table w, (∀ z, cheapCheck y z) →
      ∃ table : Table (m + k), table layout.mode = false ∧
        (∀ j, table (layout.witness j) = y j) ∧ HasCircuitSize (m + k) table s) :
    (∃ table, HasCircuitSize (m + k) table s ∧ Valid layout old guard cheapCheck table) ↔
      ∃ y, ∀ z, cheapCheck y z := by
  constructor
  · rintro ⟨table, small, valid⟩
    have hm := no_small_fallback layout old guard cheapCheck sound hard valid small
    exact ⟨fun j => table (layout.witness j), by simpa only [Valid, hm, Bool.false_eq_true, ite_false] using valid⟩
  · rintro ⟨y, hy⟩
    obtain ⟨table, hm, hw, small⟩ := cheap y hy
    refine ⟨table, small, ?_⟩
    have hy' : (fun j => table (layout.witness j)) = y := funext hw
    simpa only [Valid, hm, Bool.false_eq_true, ite_false, hy'] using hy

end GuardTransfer

private theorem mask_size {n s : ℕ} (tag : Fin n) {f : Table n} (h : HasCircuitSize n f s) :
    HasCircuitSize n (fun a => a tag && f a) (s + 1) := by
  obtain ⟨C, good, size, eval⟩ := h
  let D : Circuit := ⟨C.gates ++ [⟨GateOp.and, [tag.val, C.output]⟩], n + C.gates.length⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact good g hg
    · have hg' := List.mem_singleton.mp hg
      subst g
      simp
  · simpa [D, Circuit.size] using Nat.succ_le_succ size
  · intro x
    let input := List.ofFn x
    let wires := C.wires input
    have hlen : wires.length = n + C.gates.length := by
      simp [wires, input, PEqualNP.MetaComplexity.Helpers.wires_eq,
        PEqualNP.MetaComplexity.Helpers.length_wiresFrom]
    have hTag : wires.getD tag.val false = x tag := by
      change (C.wires input).getD tag.val false = x tag
      have hinput : tag.val < input.length := by simp [input]
      rw [PEqualNP.MetaComplexity.Helpers.wires_eq,
        PEqualNP.MetaComplexity.Helpers.getD_wiresFrom C.gates input tag.val hinput,
        List.getD_eq_getElem _ _ hinput]
      simp [input]
    have hOutput : wires.getD C.output false = f x := eval x
    have hw : D.wires input =
        wires ++ [GateOp.and.eval ([tag.val, C.output].map fun i => wires.getD i false)] := by
      simp [D, wires, Circuit.wires, List.foldl_append]
    change (D.wires input).getD (n + C.gates.length) false = (x tag && f x)
    rw [hw, ← hlen, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
    simp only [List.getD_cons_zero, GateOp.eval, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, id, Bool.and_true, hTag, hOutput]

/-- A table on the witness coordinates with one additional address mask. -/
def tagged {w n : ℕ} (π : Fin w → Fin n) (tag : Fin n) (f : Table w) : Table n :=
  fun a => a tag && f (a ∘ π)

theorem tagged_size {w n s : ℕ} (π : Fin w → Fin n) (tag : Fin n) {f : Table w}
    (h : HasCircuitSize w f s) : HasCircuitSize n (tagged π tag f) (s + 1) :=
  mask_size tag (relabel_size π f s h)

theorem tagged_shannon_size {w n : ℕ} (π : Fin w → Fin n) (tag : Fin n) (f : Table w) :
    HasCircuitSize n (tagged π tag f) (5 * 2 ^ w - 3) := by
  obtain ⟨gs, out, good, len, _, eval⟩ := PEqualNP.MetaComplexity.Helpers.shannon w f w le_rfl
  have small : HasCircuitSize w f (5 * 2 ^ w - 4) := by
    refine ⟨⟨gs, out⟩, good, ?_, ?_⟩
    · simp only [Circuit.size]
      omega
    · intro x
      have hx : (fun i : Fin w => (List.ofFn x).getD i false) = x := by
        funext i
        rw [List.getD_eq_getElem _ _ (by simp)]
        simp
      simpa only [Circuit.eval, PEqualNP.MetaComplexity.Helpers.wires_eq, hx] using
        eval (List.ofFn x) (by simp)
  exact hasCircuitSize_mono (by omega) (tagged_size π tag small)

/-- The cheap branch can store an arbitrary `w`-address-bit truth table. -/
theorem exponential_region_iff {m k w : ℕ} {O H U T Z : Type}
    (layout : Layout m k w O H) (old : OldRule O U) (guard : GuardRule m H T)
    (cheapCheck : Table w → Z → Prop) (π : Fin w → Fin (m + k)) (tag : Fin (m + k))
    (modeOff : layout.mode tag = false)
    (witnessTag : ∀ y, layout.witness y tag = true)
    (witnessProjection : ∀ y, layout.witness y ∘ π = y)
    {f : Table m} (sound : guard.Sound f) {e : ℕ}
    (cheapBudget : 5 * 2 ^ w - 3 ≤ 2 ^ e) (hard : ¬ HasCircuitSize m f (2 ^ e)) :
    (∃ table, HasCircuitSize (m + k) table (2 ^ e) ∧ Valid layout old guard cheapCheck table) ↔
      ∃ y, ∀ z, cheapCheck y z := by
  have pos : 0 < (2 : ℕ) ^ e := by positivity
  apply small_region_iff layout old guard cheapCheck sound (by rwa [max_eq_left pos])
  intro y _
  refine ⟨tagged π tag y, ?_, ?_, ?_⟩
  · simp [tagged, modeOff]
  · intro j
    simp [tagged, witnessTag j, witnessProjection j]
  · exact hasCircuitSize_mono cheapBudget (tagged_shannon_size π tag y)

/-- The fallback evaluator selects its source by the address. -/
inductive FallbackField (m : ℕ) (O H : Type) where
  | mode
  | old (v : O)
  | rawGuard (y : Cube m)
  | trace (y : Cube m) (v : H)
  | unused

structure FallbackCodec {m k w : ℕ} {O H : Type} (layout : Layout m k w O H) where
  route : Cube (m + k) → FallbackField m O H
  modeCode : route layout.mode = .mode
  oldCode : ∀ v, route (layout.previous v) = .old v
  guardCode : ∀ y, route (Fin.append y layout.guardSuffix) = .rawGuard y
  traceCode : ∀ y v, route (layout.trace y v) = .trace y v

def fallback {m k w : ℕ} {O H : Type} {layout : Layout m k w O H}
    (codec : FallbackCodec layout) (old : O → Bool) (f : Table m) (trace : Cube m → H → Bool) :
    Table (m + k) := fun a =>
  match codec.route a with
  | .mode => true
  | .old v => old v
  | .rawGuard y => f y
  | .trace y v => trace y v
  | .unused => false

theorem fallback_valid {m k w : ℕ} {O H U T Z : Type} {layout : Layout m k w O H}
    (codec : FallbackCodec layout) (old : OldRule O U) (guard : GuardRule m H T)
    (cheapCheck : Table w → Z → Prop) (oldBits : O → Bool) (f : Table m)
    (trace : Cube m → H → Bool) (oldPass : old.Passes oldBits)
    (guardPass : ∀ y, guard.Passes y (f y) (trace y)) :
    Valid layout old guard cheapCheck (fallback codec oldBits f trace) := by
  have mode : fallback codec oldBits f trace layout.mode = true := by
    simp only [fallback, codec.modeCode]
  simp only [Valid, mode, ite_true]
  refine ⟨?_, ?_⟩
  · intro u
    simpa only [fallback, codec.oldCode] using oldPass u
  · intro y t
    simpa only [fallback, codec.guardCode, codec.traceCode] using guardPass y t

/-- One evaluator works on every yes input with a valid old evaluator. -/
theorem uniform_fallback_complete {m k w : ℕ} {X O H U T Z : Type}
    {layout : Layout m k w O H} (codec : FallbackCodec layout)
    (language : X → Prop) (old : X → OldRule O U) (guard : GuardRule m H T)
    (cheapCheck : X → Table w → Z → Prop) (oldBits : X → O → Bool) (f : Table m)
    (trace : Cube m → H → Bool) (oldComplete : ∀ x, language x → (old x).Passes (oldBits x))
    (guardPass : ∀ y, guard.Passes y (f y) (trace y)) :
    ∀ x, language x → Valid layout (old x) guard (cheapCheck x) (fallback codec (oldBits x) f trace) := by
  intro x hx
  exact fallback_valid codec (old x) guard (cheapCheck x) (oldBits x) f trace (oldComplete x hx) guardPass

/-- Soundness of the combined language checks each mode's own verification condition. -/
theorem valid_implies_language {m k w : ℕ} {X O H U T Z : Type}
    (layout : Layout m k w O H) (language : X → Prop) (old : X → OldRule O U)
    (guard : GuardRule m H T) (cheapCheck : X → Table w → Z → Prop)
    (oldSound : ∀ x bits, (old x).Passes bits → language x)
    (cheapSound : ∀ x y, (∀ z, cheapCheck x y z) → language x)
    {x : X} {table : Table (m + k)} (valid : Valid layout (old x) guard (cheapCheck x) table) :
    language x := by
  cases hMode : table layout.mode with
  | false =>
    exact cheapSound x (fun j => table (layout.witness j)) (by
      simpa only [Valid, hMode, Bool.false_eq_true, ite_false] using valid)
  | true =>
    simp only [Valid, hMode, ite_true] at valid
    exact oldSound x _ valid.1

end CertifiedGuardRegions
