import PEqualNP.Defs
import PEqualNP.Outside.L_meta_10788
import PEqualNP.Outside.V_meta_9965__k11

namespace PEqualNP.Outside.L_meta_59651

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def packed : List ℕ := [0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7]

def posted (x : Fin 8 → Bool) : Bool := decide (∃ i < packed.length / 2,
  (List.ofFn x).getD (packed.getD (2*i) 0) false = true ∧
    (List.ofFn x).getD (packed.getD (2*i+1) 0) false = true)

def target (x : Fin 8 → Bool) : Bool :=
  (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 2 && x 4) ||
  (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) ||
  (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6) ||
  (x 0 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) ||
  (x 5 && x 7) || (x 6 && x 7)

set_option maxRecDepth 23000 in
set_option maxHeartbeats 600000 in
theorem posted_eq : ∀ x : Fin 8 → Bool, posted x = target x := by
  decide +kernel

def witness : Circuit := ⟨[
  ⟨.or, [2, 0]⟩,
  ⟨.or, [4, 3]⟩,
  ⟨.or, [6, 3]⟩,
  ⟨.or, [7, 1]⟩,
  ⟨.or, [11, 0]⟩,
  ⟨.or, [7, 4]⟩,
  ⟨.or, [7, 6]⟩,
  ⟨.or, [11, 10]⟩,
  ⟨.or, [15, 2]⟩,
  ⟨.and, [8, 13]⟩,
  ⟨.and, [5, 16]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.and, [9, 14]⟩,
  ⟨.or, [17, 18]⟩,
  ⟨.or, [21, 19]⟩,
  ⟨.or, [22, 20]⟩], 23⟩

theorem witness_size : witness.size = 16 := rfl

theorem witness_basis : Monotone2 witness := by
  intro g hg
  simp only [witness,List.mem_cons,List.mem_nil_iff,or_false] at hg
  rcases hg with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 23000 in
theorem witness_eval : ∀ x : Fin 8 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witness_posted : ∀ x : Fin 8 → Bool, witness.eval (List.ofFn x) = posted x := by
  intro x
  exact (witness_eval x).trans (posted_eq x).symm

private def neighbor : Fin 8 → Fin 8 := ![3, 3, 4, 0, 0, 1, 0, 0]

set_option maxRecDepth 12000 in
theorem target_essential : ∀ p : Fin 8, ∃ x : Fin 8 → Bool,
    target (Function.update x p (!x p)) ≠ target x := by
  intro p
  refine ⟨fun i => decide (i = neighbor p), ?_⟩
  revert p
  decide +kernel

end PEqualNP.Outside.L_meta_59651
namespace PEqualNP.Outside.L_meta_59651

abbrev Input := Fin 8 → Bool

def increasing (H : Input → Bool → Bool) : Prop :=
  ∀ (x y : Input) (a b : Bool), (∀ i, x i ≤ y i) → a ≤ b → H x a ≤ H y b

def mask (k : ℕ) : Input := fun i => k.testBit i.val

def edges : List ℕ :=
  [9, 10, 17, 20, 34, 36, 40, 65, 66, 72, 80, 96, 129, 132, 136, 144, 160, 192]

def maximalIndependent : List ℕ := [7, 33, 18, 130, 12, 68, 24, 48]

private theorem rows_edges : ∀ k ∈ edges, target (mask k) = true := by decide +kernel

private theorem rows_independent : ∀ k ∈ maximalIndependent, target (mask k) = false := by
  decide +kernel

set_option maxRecDepth 23000 in
set_option maxHeartbeats 1000000 in
private theorem positive_seed : ∀ x : Input, target x = true →
    ∃ k ∈ edges, ∀ i, mask k i ≤ x i := by decide +kernel

set_option maxRecDepth 23000 in
set_option maxHeartbeats 1000000 in
private theorem negative_seed : ∀ x : Input, target x = false →
    ∃ k ∈ maximalIndependent, ∀ i, x i ≤ mask k i := by decide +kernel

theorem replacement_correct (h r : Input → Bool) (H : Input → Bool → Bool)
    (monoH : increasing H) (monor : ∀ x y, (∀ i, x i ≤ y i) → r x ≤ r y)
    (correct : ∀ x, H x (!h x) = target x)
    (pos : ∀ k ∈ edges, (!h (mask k)) ≤ r (mask k))
    (neg : ∀ k ∈ maximalIndependent, r (mask k) ≤ (!h (mask k))) :
    ∀ x, H x (r x) = target x := by
  intro x
  cases val : target x
  · obtain ⟨k, hk, below⟩ := negative_seed x val
    have le := monoH x (mask k) (r x) (!h (mask k)) below
      (le_trans (monor x (mask k) below) (neg k hk))
    rw [correct, rows_independent k hk] at le
    cases eq : H x (r x)
    · rfl
    · rw [eq] at le
      exact ((by decide : ¬ (true : Bool) ≤ false) le).elim
  · obtain ⟨k, hk, below⟩ := positive_seed x val
    have le := monoH (mask k) x (!h (mask k)) (r x) below
      (le_trans (pos k hk) (monor (mask k) x below))
    rw [correct, rows_edges k hk] at le
    cases eq : H x (r x)
    · rw [eq] at le
      exact ((by decide : ¬ (true : Bool) ≤ false) le).elim
    · rfl

def upperPair (x : Input) : Bool := x 6 || x 7

def middleTriple (x : Input) : Bool := x 3 || x 4 || x 5

private theorem or_le {a b c d : Bool} (h : a ≤ c) (h' : b ≤ d) :
    (a || b) ≤ (c || d) := by
  revert a b c d
  decide +kernel

private theorem upper_mono (x y : Input) (le : ∀ i, x i ≤ y i) :
    upperPair x ≤ upperPair y := by
  exact or_le (le 6) (le 7)

private theorem middle_mono (x y : Input) (le : ∀ i, x i ≤ y i) :
    middleTriple x ≤ middleTriple y := by
  exact or_le (or_le (le 3) (le 4)) (le 5)

theorem replace_not_upper_pair (H : Input → Bool → Bool) (monoH : increasing H)
    (correct : ∀ x, H x (!upperPair x) = target x) :
    ∀ x, H x (middleTriple x) = target x :=
  replacement_correct upperPair middleTriple H monoH middle_mono correct
    (by decide +kernel) (by decide +kernel)

theorem replace_not_middle_triple (H : Input → Bool → Bool) (monoH : increasing H)
    (correct : ∀ x, H x (!middleTriple x) = target x) :
    ∀ x, H x (upperPair x) = target x :=
  replacement_correct middleTriple upperPair H monoH upper_mono correct
    (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_59651
namespace PEqualNP.Outside.L_meta_59651

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def gateValue (gate : Gate) (bits : List Bool) : Bool :=
  gate.op.eval (gate.inputs.map (fun i => bits.getD i false))

private def run (gates : List Gate) (bits : List Bool) : List Bool :=
  gates.foldl (fun w g => w ++ [gateValue g w]) bits

private theorem run_len (gs : List Gate) (bits : List Bool) :
    (run gs bits).length = bits.length + gs.length := by
  induction gs generalizing bits with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (bits ++ [gateValue g bits])).length = _
    rw [ih]
    simp
    omega

private theorem run_initial (gs : List Gate) (bits : List Bool) {i : ℕ}
    (inRange : i < bits.length) : (run gs bits).getD i false = bits.getD i false := by
  induction gs generalizing bits with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (bits ++ [gateValue g bits])).getD i false = _
    rw [ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ inRange

private theorem and_le {a b c d : Bool} (ac : a ≤ c) (bd : b ≤ d) :
    (a && b) ≤ (c && d) := by
  revert a b c d
  decide +kernel

private theorem both_values_le (ports : List ℕ) (xs ys : List Bool)
    (same : ∀ k, xs.getD k false ≤ ys.getD k false) :
    ((ports.map fun i => xs.getD i false).all id ≤
      (ports.map fun i => ys.getD i false).all id) ∧
    ((ports.map fun i => xs.getD i false).any id ≤
      (ports.map fun i => ys.getD i false).any id) := by
  induction ports with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons p ports ih =>
    exact ⟨and_le (same p) ih.1, or_le (same p) ih.2⟩

private theorem value_le (g : Gate) (xs ys : List Bool)
    (op : g.op = .and ∨ g.op = .or)
    (same : ∀ k, xs.getD k false ≤ ys.getD k false) :
    gateValue g xs ≤ gateValue g ys := by
  rcases op with h | h
  · simpa [gateValue, h, GateOp.eval] using (both_values_le g.inputs xs ys same).1
  · simpa [gateValue, h, GateOp.eval] using (both_values_le g.inputs xs ys same).2

private theorem append_le (xs ys : List Bool) (lengths : xs.length = ys.length)
    (same : ∀ k, xs.getD k false ≤ ys.getD k false) {a b : Bool} (ab : a ≤ b) :
    ∀ k, (xs ++ [a]).getD k false ≤ (ys ++ [b]).getD k false := by
  intro k
  by_cases inside : k < xs.length
  · rw [List.getD_append _ _ _ _ inside, List.getD_append _ _ _ _ (by simpa [lengths] using inside)]
    exact same k
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), lengths]
    cases k - ys.length with
    | zero => exact ab
    | succ j => exact le_rfl

private theorem run_le (gs : List Gate) (xs ys : List Bool)
    (ao : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (lengths : xs.length = ys.length) (same : ∀ k, xs.getD k false ≤ ys.getD k false) :
    ∀ k, (run gs xs).getD k false ≤ (run gs ys).getD k false := by
  induction gs generalizing xs ys with
  | nil => exact same
  | cons g gs ih =>
    have aog := ao g (by simp)
    have tail : ∀ g ∈ gs, g.op = .and ∨ g.op = .or := fun g hg => ao g (by simp [hg])
    exact ih _ _ tail (by simp [lengths]) (append_le xs ys lengths same (value_le g xs ys aog same))

private theorem append_eq_off (xs ys : List Bool) (lengths : xs.length = ys.length)
    (w : ℕ) (same : ∀ k ≠ w, xs.getD k false = ys.getD k false) (a : Bool) :
    ∀ k ≠ w, (xs ++ [a]).getD k false = (ys ++ [a]).getD k false := by
  intro k ne
  by_cases inside : k < xs.length
  · rw [List.getD_append _ _ _ _ inside, List.getD_append _ _ _ _ (by simpa [lengths] using inside)]
    exact same k ne
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), lengths]

private theorem private_slot (xs : List Bool) (a b : Bool) :
    ∀ k ≠ xs.length, (xs ++ [a]).getD k false = (xs ++ [b]).getD k false := by
  intro k ne
  by_cases inside : k < xs.length
  · rw [List.getD_append _ _ _ _ inside, List.getD_append _ _ _ _ inside]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    have h : 0 < k - xs.length := by omega
    cases diff : k - xs.length with
    | zero => omega
    | succ j => rfl

private theorem run_eq_off (gs : List Gate) (xs ys : List Bool) (w : ℕ)
    (noRead : ∀ g ∈ gs, w ∉ g.inputs)
    (lengths : xs.length = ys.length)
    (same : ∀ k ≠ w, xs.getD k false = ys.getD k false) :
    ∀ k ≠ w, (run gs xs).getD k false = (run gs ys).getD k false := by
  induction gs generalizing xs ys with
  | nil => exact same
  | cons g gs ih =>
    have eq : gateValue g xs = gateValue g ys := by
      unfold gateValue
      congr 1
      exact List.map_congr_left (fun p hp => same p (fun e => noRead g (by simp) (e ▸ hp)))
    change ∀ k ≠ w, (run gs (xs ++ [gateValue g xs])).getD k false =
      (run gs (ys ++ [gateValue g ys])).getD k false
    rw [eq]
    exact ih _ _ (fun g hg => noRead g (by simp [hg])) (by simp [lengths])
      (append_eq_off xs ys lengths w same _)

private def patch (pre mid post : List Gate) (g₀ g₁ : Gate) (out : ℕ) : Circuit :=
  ⟨pre ++ [g₀] ++ mid ++ [g₁] ++ post, out⟩

private def cutValue (pre mid post : List Gate) (out : ℕ) (x : Input) (a b : Bool) : Bool :=
  (run post (run mid (run pre (List.ofFn x) ++ [a]) ++ [b])).getD out false

private theorem raw_value (x : Input) (i : Fin 8) :
    (List.ofFn x).getD i.val false = x i := by
  have bounds : i.val < (List.ofFn x).length := by simp
  rw [List.getD_eq_getElem _ _ bounds, List.getElem_ofFn]

private theorem raw_preserved (gs : List Gate) (x : Input) (i : Fin 8) :
    (run gs (List.ofFn x)).getD i.val false = x i := by
  rw [run_initial gs _ (by simp)]
  exact raw_value x i

private theorem raw_after (gs : List Gate) (x : Input) (i : Fin 8) (v : Bool) :
    ((run gs (List.ofFn x)) ++ [v]).getD i.val false = x i := by
  rw [List.getD_append _ _ _ _ (by rw [run_len]; simp; omega), raw_preserved]

private theorem cut_increasing (pre mid post : List Gate) (out : ℕ)
    (hpre : ∀ g ∈ pre, g.op = .and ∨ g.op = .or)
    (hmid : ∀ g ∈ mid, g.op = .and ∨ g.op = .or)
    (hpost : ∀ g ∈ post, g.op = .and ∨ g.op = .or) :
    increasing (fun x b => cutValue pre mid post out x false b) := by
  intro x y a b xy ab
  have raw : ∀ k, (List.ofFn x).getD k false ≤ (List.ofFn y).getD k false := by
    intro k
    by_cases range : k < 8
    · exact (raw_value x ⟨k,range⟩).symm ▸ (raw_value y ⟨k,range⟩).symm ▸ xy ⟨k,range⟩
    · simp [List.getD_eq_getElem?_getD, range]
  have before := run_le pre (List.ofFn x) (List.ofFn y) hpre (by simp) raw
  let wx := run pre (List.ofFn x)
  let wy := run pre (List.ofFn y)
  have lens : wx.length = wy.length := by simp [wx, wy, run_len]
  have between := run_le mid (wx ++ [false]) (wy ++ [false]) hmid (by simp [lens])
    (append_le wx wy lens before le_rfl)
  have after := run_le post _ _ hpost (by simp [run_len,lens])
    (append_le _ _ (by simp [run_len,lens]) between ab)
  exact after out

private theorem cut_ignores_private (pre mid post : List Gate) (out : ℕ)
    (notOut : out ≠ 8 + pre.length)
    (noMid : ∀ g ∈ mid, 8 + pre.length ∉ g.inputs)
    (noPost : ∀ g ∈ post, 8 + pre.length ∉ g.inputs)
    (x : Input) (a b : Bool) :
    cutValue pre mid post out x a b = cutValue pre mid post out x false b := by
  let ws := run pre (List.ofFn x)
  let w := 8 + pre.length
  have slot : ws.length = w := by simp [ws, w, run_len]
  have eqMid := run_eq_off mid (ws ++ [a]) (ws ++ [false]) w noMid (by simp)
    (by rw [← slot]; exact private_slot ws a false)
  exact run_eq_off post _ _ w noPost (by simp [run_len])
    (append_eq_off _ _ (by simp [run_len]) w eqMid b) out notOut

private theorem eval_patch (pre mid post : List Gate) (g₀ g₁ : Gate) (out : ℕ) (x : Input) :
    let a := gateValue g₀ (run pre (List.ofFn x))
    let b := gateValue g₁ (run mid (run pre (List.ofFn x) ++ [a]))
    (patch pre mid post g₀ g₁ out).eval (List.ofFn x) = cutValue pre mid post out x a b := by
  simp [patch, cutValue, Circuit.eval, Circuit.wires, run, gateValue, List.foldl_append]

theorem private_or_pair_replacement (pre mid post : List Gate) (out : ℕ)
    (basis : ∀ g ∈ pre ++ mid ++ post,
      (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (notOut : out ≠ 8 + pre.length)
    (noMid : ∀ g ∈ mid, 8 + pre.length ∉ g.inputs)
    (noPost : ∀ g ∈ post, 8 + pre.length ∉ g.inputs)
    (correct : ∀ x : Input,
      (patch pre mid post ⟨.or,[6,7]⟩ ⟨.not,[8+pre.length]⟩ out).eval (List.ofFn x) = target x) :
    ∃ D : Circuit, Monotone2 D ∧ D.size = pre.length + mid.length + post.length + 2 ∧
      ∀ x : Input, D.eval (List.ofFn x) = target x := by
  let w := 8 + pre.length
  let H := fun x b => cutValue pre mid post out x false b
  have monoH : increasing H := cut_increasing _ _ _ _
    (fun g h => (basis g (by simp [h])).1)
    (fun g h => (basis g (by simp [h])).1)
    (fun g h => (basis g (by simp [h])).1)
  have own_slot (x : Input) (a : Bool) :
      (run mid (run pre (List.ofFn x) ++ [a])).getD w false = a := by
    have len : (run pre (List.ofFn x)).length = w := by simp [w, run_len]
    have bound : w < (run pre (List.ofFn x) ++ [a]).length := by
      rw [List.length_append, len]
      simp
    rw [run_initial mid _ bound]
    calc
      _ = [a].getD (w - (run pre (List.ofFn x)).length) false := List.getD_append_right _ _ _ _ len.le
      _ = a := by rw [len, Nat.sub_self]; rfl
  have middle_raw (x : Input) (a : Bool) :
      (run mid (run pre (List.ofFn x) ++ [a])).getD 5 false = x 5 := by
    rw [run_initial mid _ (by simp [run_len]; omega)]
    exact raw_after pre x 5 a
  have high (x : Input) :
      gateValue ⟨.or,[6,7]⟩ (run pre (List.ofFn x)) = upperPair x := by
    let bits := run pre (List.ofFn x)
    have six : bits.getD 6 false = x 6 := raw_preserved pre x (6 : Fin 8)
    have seven : bits.getD 7 false = x 7 := raw_preserved pre x (7 : Fin 8)
    change (bits.getD 6 false || (bits.getD 7 false || false)) = (x 6 || x 7)
    rw [six, seven, Bool.or_false]
  have low (x : Input) :
      gateValue ⟨.or,[3,4]⟩ (run pre (List.ofFn x)) = (x 3 || x 4) := by
    let bits := run pre (List.ofFn x)
    have three : bits.getD 3 false = x 3 := raw_preserved pre x (3 : Fin 8)
    have four : bits.getD 4 false = x 4 := raw_preserved pre x (4 : Fin 8)
    change (bits.getD 3 false || (bits.getD 4 false || false)) = (x 3 || x 4)
    rw [three, four, Bool.or_false]
  have old (x : Input) : H x (!upperPair x) = target x := by
    have eval := eval_patch pre mid post ⟨.or,[6,7]⟩ ⟨.not,[w]⟩ out x
    dsimp only at eval
    rw [high] at eval
    have value : gateValue ⟨.not,[w]⟩ (run mid (run pre (List.ofFn x) ++ [upperPair x])) =
        !upperPair x := by
      change (!(run mid (run pre (List.ofFn x) ++ [upperPair x])).getD w false) = _
      rw [own_slot]
    rw [value, cut_ignores_private pre mid post out notOut noMid noPost] at eval
    exact eval.symm.trans (correct x)
  let D := patch pre mid post ⟨.or,[3,4]⟩ ⟨.or,[w,5]⟩ out
  refine ⟨D, ?_, by simp [D, patch, Circuit.size]; omega, ?_⟩
  · intro g hg
    have member : g ∈ pre ++ mid ++ post ∨ g = ⟨.or,[3,4]⟩ ∨ g = ⟨.or,[w,5]⟩ := by
      simpa [D, patch, List.mem_append, or_assoc, or_left_comm, or_comm] using hg
    rcases member with oldGate | rfl | rfl
    · simpa using basis g oldGate
    · simp
    · simp
  · intro x
    have eval := eval_patch pre mid post ⟨.or,[3,4]⟩ ⟨.or,[w,5]⟩ out x
    dsimp only at eval
    rw [low] at eval
    have value : gateValue ⟨.or,[w,5]⟩ (run mid (run pre (List.ofFn x) ++ [x 3 || x 4])) =
        middleTriple x := by
      let bits := run mid (run pre (List.ofFn x) ++ [x 3 || x 4])
      change (bits.getD w false || (bits.getD 5 false || false)) = middleTriple x
      rw [own_slot, middle_raw, Bool.or_false]
      rfl
    rw [value, cut_ignores_private pre mid post out notOut noMid noPost] at eval
    exact eval.trans (replace_not_upper_pair H monoH old x)

end PEqualNP.Outside.L_meta_59651
namespace PEqualNP.Outside.L_meta_59651

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_10788.L11022RestrictSupport
open CircuitHelpers CircuitHelpers.Readers CircuitHelpers.PermInputs

private def pinOne (x : Fin 8 → Bool) : Bool := target (Function.update x 1 false)

private def pinBoth (x : Fin 8 → Bool) : Bool := pinOne (Function.update x 6 false)

private def order : Fin 8 → Fin 6 := ![1, 0, 2, 4, 5, 3, 0, 0]

private def table (x : Fin 6 → Bool) : Bool :=
  (18446461494925130408 : ℕ).testBit (tableIndex x)

set_option maxRecDepth 24000 in
private theorem minor_relabels : (fun x : Fin 6 → Bool => pinBoth (x ∘ order)) = table := by
  funext x
  revert x
  decide +kernel

private theorem pin_one_free (b : Bool) :
    ∃ x y : Fin 8 → Bool, target (Function.update x 1 b) ≠ target (Function.update y 1 b) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  revert b
  decide +kernel

private theorem pin_both_free (b : Bool) :
    ∃ x y : Fin 8 → Bool, pinOne (Function.update x 6 b) ≠ pinOne (Function.update y 6 b) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  revert b
  decide +kernel

private theorem pin_one_dep : Dep pinOne 6 := by
  refine ⟨fun i => decide (i = 0), ?_⟩
  decide +kernel

private theorem cut_one (f : (Fin 8 → Bool) → Bool) (v : Fin 8) (d : Dep f v)
    (nc : ∀ b : Bool, ∃ x y, f (Function.update x v b) ≠ f (Function.update y v b))
    {s : ℕ} (fit : HasCircuitSize 8 f s) :
    ∃ t, t + 1 ≤ s ∧ HasCircuitSize 8 (fun x => f (Function.update x v false)) t := by
  obtain ⟨gs,out,least,bound⟩ := exists_least 8 f s (dep_nc d) fit
  obtain ⟨j, reader⟩ := least.dep_read v d nc
  have drop := least.save v false (nc false) {j} (by
    intro k hk
    obtain rfl : k = j := Finset.mem_singleton.mp hk
    exact rc_input false reader)
  obtain ⟨t, cost, reduced⟩ := drop
  simp at cost
  exact ⟨t, by omega, reduced⟩

theorem lower_thirteen {s : ℕ} (fit : HasCircuitSize 8 target s) : 13 ≤ s := by
  obtain ⟨k, cost1, sub1⟩ := cut_one target 1 (target_essential 1) pin_one_free fit
  obtain ⟨j, cost2, sub2⟩ := cut_one pinOne 6 pin_one_dep pin_both_free sub1
  have minor := relabel_size order pinBoth j sub2
  rw [minor_relabels] at minor
  have bound := PEqualNP.Outside.V_meta_9965__k11.2 j minor
  omega

end PEqualNP.Outside.L_meta_59651

#print axioms PEqualNP.Outside.L_meta_59651.witness_posted
#print axioms PEqualNP.Outside.L_meta_59651.replace_not_upper_pair
#print axioms PEqualNP.Outside.L_meta_59651.replace_not_middle_triple
#print axioms PEqualNP.Outside.L_meta_59651.private_or_pair_replacement
#print axioms PEqualNP.Outside.L_meta_59651.lower_thirteen
