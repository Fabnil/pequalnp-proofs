import Mathlib.Tactic.FinCases
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_18546

-- Restriction and input renaming reused from the checked L-meta-9337.
namespace FanoPrivateLeaves.Restriction.Elim

-- Gate restriction adapted from the project proof of L-meta-726.
open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def Ok (g : Gate) : Prop := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

abbrev Stat := Sum Bool ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  all_goals simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or) (hlen : ins.length ≤ 2)
    (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_count (n k : ℕ) (b : Bool) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → k < acc.1.length → acc.1.getD k (Sum.inl false) = Sum.inl b →
    (elim n gs acc).2.length + gs.countP (fun g => decide (k ∈ g.inputs))
      ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _; simp [elim]
  | cons g gs ih =>
    intro acc hok hk hc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [elimStep]; omega)
      (by simp only [elimStep]; rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
    rw [h3, List.length_cons, List.countP_cons]
    by_cases hkg : k ∈ g.inputs
    · have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1
        · simpa using hnok.2
        · exact ⟨b, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      simp only [hkg, decide_true, if_true]
      omega
    · have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      simp only [hkg, decide_false]
      simp
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (v : Fin n) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => if i = v then Sum.inl b else Sum.inr i)

theorem inv_init (n : ℕ) (v : Fin n) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (Function.update y v b)) (initStats n v b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · by_cases hv : (⟨i, hlt⟩ : Fin n) = v
    · subst hv
      simp [initStats, hlt, Stat.Valid, Stat.val]
    · simp [initStats, hlt, hv, Stat.Valid, Stat.val, wiresFrom, Function.update_of_ne hv]
  · rw [List.getD_eq_default _ _ (by simp [initStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem sum_eq_countP (l : List Gate) (k : ℕ) :
    (∑ i : Fin l.length, if k ∈ (l.get i).inputs then 1 else 0)
      = l.countP (fun g => decide (k ∈ g.inputs)) := by
  induction l with
  | nil => simp
  | cons g l ih =>
    show (∑ i : Fin (l.length + 1), if k ∈ ((g :: l).get i).inputs then 1 else 0) = _
    rw [Fin.sum_univ_succ, List.countP_cons]
    simp at ih
    by_cases h : k ∈ g.inputs <;> simp [h] <;> omega

theorem countP_eq_card (l : List Gate) (k : ℕ) :
    (Finset.univ.filter (fun j : Fin l.length => k ∈ (l.get j).inputs)).card
      = l.countP (fun g => decide (k ∈ g.inputs)) := by
  rw [Finset.card_filter]
  exact sum_eq_countP l k

theorem eliminate : ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (v : Fin n) (b : Bool), PEqualNP.MetaComplexity.Monotone2 C → (∃ y : Fin n → Bool, C.eval (List.ofFn (Function.update y v b)) = false) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size + (Finset.univ.filter (fun j : Fin C.gates.length => v.val ∈ (C.gates.get j).inputs)).card ≤ C.size ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x v b)) := by
  intro n C v b hmono hy
  have hok : ∀ g ∈ C.gates, Ok g := by
    intro g hg
    obtain ⟨h1, h2⟩ := hmono g hg
    refine ⟨?_, h2⟩
    simpa using h1
  set acc := elim n C.gates (initStats n v b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn (Function.update y v b))) acc := by
    intro y
    exact inv_elim n _ (by simp) C.gates _ _ hok (inv_init n v b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Sum.inl false)).val (wiresFrom acc.2 (List.ofFn y))
        = C.eval (List.ofFn (Function.update y v b)) := by
    intro y
    exact ((hinv y).2 C.output).2
  have hcnt := elim_count n v.val b C.gates (initStats n v b, []) hok (by simp [initStats])
    (by simp [initStats])
  rw [← hacc] at hcnt
  simp only [List.length_nil, zero_add] at hcnt
  have hmD : ∀ out : ℕ, PEqualNP.MetaComplexity.Monotone2 ⟨acc.2, out⟩ := by
    intro out g hg
    obtain ⟨h1, h2⟩ := elim_ok n C.gates _ (by simp) g hg
    refine ⟨?_, h2⟩
    rcases h1 with h | h <;> simp [h]
  have hsz : ∀ out : ℕ, (⟨acc.2, out⟩ : PEqualNP.CircuitLowerBounds.Circuit).size
      + (Finset.univ.filter (fun j : Fin C.gates.length => v.val ∈ (C.gates.get j).inputs)).card
      ≤ C.size := by
    intro out
    rw [countP_eq_card]
    exact hcnt
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    cases c with
    | true =>
      exfalso
      obtain ⟨y, hy⟩ := hy
      have := hval y
      rw [hst] at this
      rw [← this] at hy
      exact absurd hy (by simp [Stat.val])
    | false =>
      refine ⟨⟨acc.2, n + acc.2.length⟩, hmD _, hsz _, ?_⟩
      intro x
      rw [← hval x, hst]
      show (wiresFrom acc.2 (List.ofFn x)).getD (n + acc.2.length) false = false
      rw [List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp)]
  | inr j =>
    refine ⟨⟨acc.2, j⟩, hmD _, hsz _, ?_⟩
    intro x
    have := hval x
    rw [hst] at this
    exact this

end FanoPrivateLeaves.Restriction.Elim

namespace FanoPrivateLeaves.Restriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity FanoPrivateLeaves.Restriction.Elim

def off (k : ℕ) (x y : List Bool) : Prop :=
  ∀ i, i ≠ k → x.getD i false = true → y.getD i false = true

theorem step_order (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool)
    (le : ∀ i ∈ g.inputs, x.getD i false = true → y.getD i false = true) :
    g.op.eval (g.inputs.map fun i => x.getD i false) = true →
    g.op.eval (g.inputs.map fun i => y.getD i false) = true := by
  rcases hop with h | h
  · simp only [h, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_def, id_eq]
    intro hx i hi
    exact le i hi (hx i hi)
  · simp only [h, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_def, id_eq]
    rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, le i hi hx⟩

theorem propagate (k : ℕ) (gs : List Gate)
    (ops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (avoid : ∀ g ∈ gs, k ∉ g.inputs)
    (x y : List Bool) (len : x.length = y.length) (rel : off k x y) :
    off k (wiresFrom gs x) (wiresFrom gs y) := by
  induction gs generalizing x y with
  | nil => exact rel
  | cons g gs ih =>
    apply ih (fun g' hg' => ops g' (List.mem_cons_of_mem _ hg'))
      (fun g' hg' => avoid g' (List.mem_cons_of_mem _ hg'))
      (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
      (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]) (by simp [len])
    intro i hne
    by_cases last : i = x.length
    · rw [last, getD_snoc_eq, len, getD_snoc_eq]
      exact step_order _ (ops g List.mem_cons_self) _ _
        (fun j hj => rel j (fun eq => avoid g List.mem_cons_self (eq ▸ hj)))
    · rw [getD_snoc_ne _ _ _ _ last, getD_snoc_ne _ _ _ _ (by omega)]
      exact rel i hne

theorem drop_input {n : ℕ} (C : Circuit) (hm : Monotone2 C) (v : Fin n)
    (x y z : Fin n → Bool) (xy : ∀ i, i ≠ v → x i = true → y i = true)
    (vy : Function.update y v false = y) (vz : z v = false)
    (hx : C.eval (List.ofFn x) = true) (hy : C.eval (List.ofFn y) = false)
    (hz : C.eval (List.ofFn z) = true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size < C.size ∧
      ∀ a : Fin n → Bool, D.eval (List.ofFn a) = C.eval (List.ofFn (Function.update a v false)) := by
  obtain ⟨D, dm, ds, de⟩ := Elim.eliminate n C v false hm ⟨y, by rw [vy]; exact hy⟩
  refine ⟨D, dm, ?_, de⟩
  suffices 0 < (Finset.univ.filter (fun j : Fin C.gates.length => v.val ∈ (C.gates.get j).inputs)).card by omega
  by_contra! no
  have avoid : ∀ g ∈ C.gates, v.val ∉ g.inputs := by
    intro g hg hv
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
    have pos := Finset.card_pos.mpr (show (Finset.univ.filter
      (fun j : Fin C.gates.length => v.val ∈ (C.gates.get j).inputs)).Nonempty from
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
    omega
  have ne : C.output ≠ v.val := by
    intro eq
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix C.gates (List.ofFn z)
    change (wiresFrom C.gates (List.ofFn z)).getD C.output false = true at hz
    rw [eq, ht, List.getD_append _ _ _ _ (by simp)] at hz
    simp [List.getD_eq_getElem?_getD, vz] at hz
  have rel : off v.val (List.ofFn x) (List.ofFn y) := by
    intro i hi
    by_cases hn : i < n
    · simpa [List.getD_eq_getElem?_getD,hn] using xy ⟨i,hn⟩ (fun eq => hi (congrArg Fin.val eq))
    · simp [List.getD_eq_getElem?_getD,hn]
  have h := propagate v.val C.gates (fun g hg => by simpa using (hm g hg).1)
    avoid _ _ (by simp) rel C.output ne hx
  change C.eval (List.ofFn y) = true at h
  simp [hy] at h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def renameGate (ρ : ℕ → ℕ) (g : Gate) : Gate :=
  { op := g.op, inputs := g.inputs.map ρ }

def renameCircuit (ρ : ℕ → ℕ) (C : Circuit) : Circuit :=
  { gates := C.gates.map (renameGate ρ), output := ρ C.output }

def wireRel (ρ : ℕ → ℕ) (w v : List Bool) : Prop :=
  ∀ i, v.getD (ρ i) false = w.getD i false

theorem size_rename (ρ : ℕ → ℕ) (C : Circuit) :
    (renameCircuit ρ C).size = C.size := by
  change (C.gates.map (renameGate ρ)).length = C.gates.length
  simp only [List.length_map]


theorem input_get {n : Nat} (v : Fin n → Bool) (i : Fin n) :
    (List.ofFn v).getD i.val false=v i := by simp [List.getD_eq_getElem?_getD]

def resize {n m : Nat} (σ : Fin n → Fin m) (i : Nat) :=
  if h : i<n then (σ ⟨i,h⟩).val else m+(i-n)

theorem resize_rel_append {n m : Nat} (σ : Fin n → Fin m)
    (v w : List Bool) (k : Nat) (hl : v.length=n+k) (hr : w.length=m+k)
    (rel : wireRel (resize σ) v w) (b : Bool) : wireRel (resize σ) (v++[b]) (w++[b]) := by
  intro i
  by_cases hi : i<v.length
  · have small : resize σ i<w.length := by
      by_cases raw : i<n
      · simp [resize,raw,hr]; have h := (σ ⟨i,raw⟩).isLt; omega
      · simp [resize,raw,hr]; omega
    simpa only [List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ small] using rel i
  · have nonraw : ¬i<n := by omega
    have off : resize σ i-w.length=i-v.length := by simp [resize,nonraw,hr,hl]; omega
    have big : w.length≤resize σ i := by simp [resize,nonraw,hr]; omega
    rw [List.getD_append_right _ _ _ _ big,List.getD_append_right _ _ _ _ (by omega),off]

theorem resize_gates {n m : Nat} (σ : Fin n → Fin m) (gs : List Gate) (v w : List Bool)
    (k : Nat) (hl : v.length=n+k) (hr : w.length=m+k) (rel : wireRel (resize σ) v w) :
    wireRel (resize σ)
      (gs.foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) v)
      ((gs.map (renameGate (resize σ))).foldl
        (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w) := by
  induction gs generalizing k v w with
  | nil => exact rel
  | cons g gs ih =>
    simp only [List.foldl_cons,List.map_cons]
    have eq : (renameGate (resize σ) g).op.eval
        ((renameGate (resize σ) g).inputs.map fun i => w.getD i false)=
        g.op.eval (g.inputs.map fun i => v.getD i false) := by
      simp only [renameGate,List.map_map]
      congr 2
      exact funext rel
    rw [eq]
    exact ih _ _ (k+1) (by simp [hl,Nat.add_assoc]) (by simp [hr,Nat.add_assoc])
      (resize_rel_append σ v w k hl hr rel _)

theorem resize_eval {n m : Nat} (σ : Fin n → Fin m) (C : Circuit) (z : Fin m → Bool) :
    (renameCircuit (resize σ) C).eval (List.ofFn z) = C.eval (List.ofFn fun i => z (σ i)) := by
  apply resize_gates σ C.gates _ _ 0 (by simp) (by simp) _ C.output
  intro i
  by_cases h : i<n
  · rw [show resize σ i = (σ ⟨i,h⟩).val by simp [resize,h],input_get]
    exact (input_get (fun j => z (σ j)) ⟨i,h⟩).symm
  · have large : m≤resize σ i := by simp [resize,h]
    simp [List.getD_eq_getElem?_getD,h,Nat.not_lt.mpr large]


theorem rename_mono (ρ : ℕ → ℕ) (C : Circuit) (h : Monotone2 C) :
    Monotone2 (renameCircuit ρ C) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact ⟨(h g' hg').1, by simpa [renameGate] using (h g' hg').2⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

end FanoPrivateLeaves.Restriction

namespace FanoPrivateLeaves

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_18546.B27
open Restriction

private def point (i : Fin 7) : Fin 21 := Fin.castAdd 14 i

private def leaf (i : Fin 7) : Fin 21 := Fin.natAdd 14 i

private def postedEdges : List (Fin 21 × Fin 21) :=
  (List.range 7).flatMap fun i =>
    ([14 + i, 7 + i, 7 + (i + 1) % 7, 7 + (i + 5) % 7] : List ℕ).map fun j =>
      (Fin.ofNat 21 i, Fin.ofNat 21 j)

private def base : List (Fin 21 × Fin 21) :=
  postedEdges.filter fun e => decide (e.2.val < 14)

private def edges (k : ℕ) : List (Fin 21 × Fin 21) :=
  base ++ ((List.finRange 7).filter fun i => decide (i.val < k)).map fun i => (point i, leaf i)

def target (k : ℕ) (x : Fin 21 → Bool) : Bool :=
  (edges k).any fun e => x e.1 && x e.2

private theorem edges_full (e : Fin 21 × Fin 21) : e ∈ edges 7 ↔ e ∈ postedEdges := by
  have h : (edges 7).Perm postedEdges := by decide +kernel
  exact h.mem_iff

private theorem edges_zero : edges 0 = base := by decide +kernel

private theorem base_low : ∀ e ∈ base, e.1.val < 14 ∧ e.2.val < 14 := by
  intro e h
  have hp := List.mem_filter.mp h
  refine ⟨?_, of_decide_eq_true hp.2⟩
  obtain ⟨i, hi, hi'⟩ := List.mem_flatMap.mp hp.1
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi'
  have hil := List.mem_range.mp hi
  change i % 21 < 14
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem leaves_distinct : Function.Injective leaf := by
  intro i j h
  have h' := congrArg Fin.val h
  simp [leaf] at h'
  exact Fin.ext h'

private theorem point_ne_leaf (i j : Fin 7) : point i ≠ leaf j := by
  intro h
  have h' := congrArg Fin.val h
  have hi := i.isLt
  simp [point, leaf] at h'
  omega

private theorem test_pins (k : Fin 7) (x : Fin 21 → Bool) :
    target (k.val + 1) (Function.update x (leaf k) false) = target k.val x := by
  let y := Function.update x (leaf k) false
  have hbase : ∀ e ∈ base, (y e.1 && y e.2) = (x e.1 && x e.2) := by
    intro e he
    obtain ⟨h₁, h₂⟩ := base_low e he
    have hne : ∀ i : Fin 21, i.val < 14 → i ≠ leaf k := by
      intro i hi h
      rw [h] at hi
      simp [leaf] at hi
    simp only [y, Function.update_of_ne (hne _ h₁), Function.update_of_ne (hne _ h₂)]
  have hleaf : ∀ i : Fin 7, i ≠ k → (y (point i) && y (leaf i)) = (x (point i) && x (leaf i)) := by
    intro i hi
    simp [y, Function.update_of_ne (point_ne_leaf i k), Function.update_of_ne (fun h => hi (leaves_distinct h))]
  change target (k.val + 1) y = target k.val x
  apply Bool.eq_iff_iff.mpr
  simp only [target, edges, List.any_append, List.any_map, List.any_eq_true, Bool.or_eq_true,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Function.comp_def]
  constructor
  · rintro (⟨e, hm, h⟩ | ⟨i, hi, h⟩)
    · exact Or.inl ⟨e, hm, (by rwa [← hbase e hm])⟩
    · by_cases e : i = k
      · subst i
        simp [y] at h
      · exact Or.inr ⟨i, by have hn : i.val ≠ k.val := fun h' => e (Fin.ext h'); omega,
          (by rwa [← hleaf i e])⟩
  · rintro (⟨e, hm, h⟩ | ⟨i, hi, h⟩)
    · exact Or.inl ⟨e, hm, (by rwa [hbase e hm])⟩
    · have hh : i ≠ k := fun e => by rw [e] at hi; exact (Nat.lt_irrefl _) hi
      exact Or.inr ⟨i, by omega, (by rwa [hleaf i hh])⟩

private def on (i j : Fin 21) (v : Fin 21) : Bool := decide (v = i ∨ v = j)

private theorem examples : ∀ k : Fin 7,
    (∀ i, i ≠ leaf k → on (point k) (leaf k) i = true → on (point k) (point k) i = true) ∧
    (∀ i, Function.update (on (point k) (point k)) (leaf k) false i = on (point k) (point k) i) ∧
    on 0 7 (leaf k) = false ∧
    target (k.val + 1) (on (point k) (leaf k)) = true ∧
    target (k.val + 1) (on (point k) (point k)) = false ∧
    target (k.val + 1) (on 0 7) = true := by
  intro k
  fin_cases k <;> decide +kernel

theorem remove_leaves (k : ℕ) (hk : k ≤ 7) (C : Circuit) (hm : Monotone2 C)
    (hC : ∀ x : Fin 21 → Bool, C.eval (List.ofFn x) = target k x) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + k ≤ C.size ∧
      ∀ x : Fin 21 → Bool, D.eval (List.ofFn x) = target 0 x := by
  induction k generalizing C with
  | zero => exact ⟨C, hm, by simp, hC⟩
  | succ k ih =>
    let p : Fin 7 := ⟨k, by omega⟩
    obtain ⟨hxy, hy, hz, ht₁, ht₂, ht₃⟩ := examples p
    obtain ⟨D, dm, ds, dval⟩ := drop_input C hm (leaf p)
      (on (point p) (leaf p)) (on (point p) (point p)) (on 0 7)
      hxy (funext hy) hz ((hC _).trans ht₁) ((hC _).trans ht₂) ((hC _).trans ht₃)
    have dC : ∀ x : Fin 21 → Bool, D.eval (List.ofFn x) = target k x := by
      intro x
      rw [dval, hC]
      exact test_pins p x
    obtain ⟨E, em, es, eC⟩ := ih (by omega) D dm dC
    exact ⟨E, em, by omega, eC⟩

private def dest (i : Fin 21) : Fin 14 :=
  if i.val < 7 then Fin.ofNat 14 ((i.val + 1) % 7) else Fin.ofNat 14 i.val

private def standard : List (Fin 14 × Fin 14) :=
  (List.finRange 7).flatMap fun b =>
    [b, b + 1, b + 3].map fun a => (Fin.castAdd 7 a, Fin.natAdd 7 b)

private theorem base_relabel (u v : Fin 14) :
    (u, v) ∈ base.map (fun e => (dest e.1, dest e.2)) ↔
      ∃ a b : Fin 7, (a = b ∨ a = b + 1 ∨ a = b + 3) ∧
        u = Fin.castAdd 7 a ∧ v = Fin.natAdd 7 b := by
  have hp : (base.map (fun e => (dest e.1, dest e.2))).Perm standard := by decide +kernel
  rw [hp.mem_iff, standard, List.mem_flatMap]
  constructor
  · rintro ⟨b, -, hb⟩
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hb
    exact ⟨a, b, by simpa using ha, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  · rintro ⟨a, b, hab, rfl, rfl⟩
    exact ⟨b, by simp, List.mem_map.mpr ⟨a, by simpa using hab, rfl⟩⟩

private theorem fano_target (x : Fin 14 → Bool) :
    target 0 (x ∘ dest) = true ↔ FanoE x := by
  rw [target, edges_zero, List.any_eq_true]
  simp only [Bool.and_eq_true, Function.comp_apply, FanoE]
  constructor
  · rintro ⟨⟨a,b⟩, he, ha, hb⟩
    have h := (base_relabel (dest a) (dest b)).mp (List.mem_map.mpr ⟨(a,b), he, rfl⟩)
    obtain ⟨p,q,hpq,hp,hq⟩ := h
    exact ⟨p,q,hpq,hp ▸ ha,hq ▸ hb⟩
  · rintro ⟨a,b,hab,ha,hb⟩
    have h := (base_relabel (Fin.castAdd 7 a) (Fin.natAdd 7 b)).mpr ⟨a,b,hab,rfl,rfl⟩
    obtain ⟨⟨p,q⟩,he,he'⟩ := List.mem_map.mp h
    have e₁ : dest p = Fin.castAdd 7 a := congrArg Prod.fst he'
    have e₂ : dest q = Fin.natAdd 7 b := congrArg Prod.snd he'
    exact ⟨(p, q), he, by rwa [e₁], by rwa [e₂]⟩

theorem lower (C : Circuit) (hm : Monotone2 C)
    (hC : ∀ x : Fin 21 → Bool, C.eval (List.ofFn x) = postedEdges.any (fun e => x e.1 && x e.2)) :
    34 ≤ C.size := by
  have ht : ∀ x : Fin 21 → Bool, C.eval (List.ofFn x) = target 7 x := by
    intro x
    rw [hC, target, Bool.eq_iff_iff]
    simp only [List.any_eq_true, edges_full]
  obtain ⟨D, dm, ds, de⟩ := remove_leaves 7 (by decide) C hm ht
  have h : 27 ≤ (renameCircuit (resize dest) D).size := by
    refine fano27 _ (rename_mono _ _ dm) (fun x => ?_)
    rw [resize_eval, de]
    exact fano_target x
  rw [size_rename] at h
  omega

theorem refutes_L_meta_8407 :
    ¬ ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 21 C ∧ C.output < 21 + C.size ∧
      C.size ≤ 33 ∧ ∀ x : Fin 21 → Bool, C.eval (List.ofFn x) =
        ((List.range 7).flatMap fun i =>
          ([14 + i, 7 + i, 7 + (i + 1) % 7, 7 + (i + 5) % 7] : List ℕ).map fun j =>
            (Fin.ofNat 21 i, Fin.ofNat 21 j)).any fun e => x e.1 && x e.2 := by
  rintro ⟨C, hm, -, -, hs, hc⟩
  have := lower C hm hc
  omega

end FanoPrivateLeaves

#print axioms FanoPrivateLeaves.refutes_L_meta_8407

example : ¬ (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x1 ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (21 : ℕ) x1 ∧ x1.output < (21 : ℕ) + x1.size ∧ x1.size ≤ (33 : ℕ) ∧ ∀ (x2 : Fin (21 : ℕ) → Bool), x1.eval (List.ofFn x2) = (List.flatMap (fun (x3 : ℕ) => List.map (fun (x4 : ℕ) => (Fin.ofNat (21 : ℕ) x3, Fin.ofNat (21 : ℕ) x4)) [(14 : ℕ) + x3, (7 : ℕ) + x3, (7 : ℕ) + (x3 + (1 : ℕ)) % (7 : ℕ), (7 : ℕ) + (x3 + (5 : ℕ)) % (7 : ℕ)]) (List.range (7 : ℕ))).any fun (x3 : Fin (21 : ℕ) × Fin (21 : ℕ)) => x2 x3.1 && x2 x3.2) := FanoPrivateLeaves.refutes_L_meta_8407
