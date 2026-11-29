import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_50037_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Word := BitVec 5

def initial : List Word := [30, 28, 24, 16, 0, 31]

def input (t : Fin 5) : List Bool :=
  (List.ofFn (fun i : Fin 4 => decide (i.val < t.val))) ++ [false, true]

def bit (t : Fin 5) (v : Word) : Bool := v.getLsbD t.val

def Allowed (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def applyWord (op : GateOp) (args : List Word) : Word :=
  match op with
  | .and => args.getD 0 31 &&& args.getD 1 31
  | .or => args.getD 0 0 ||| args.getD 1 0
  | .not => ~~~(args.getD 0 0)
  | _ => 0

def wordValue (w : List Word) (g : Gate) : Word :=
  applyWord g.op (g.inputs.map fun i => w.getD i 0)

def wordStep (w : List Word) (g : Gate) : List Word :=
  w ++ [wordValue w g]

def boolStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma readMap (t : Fin 5) (w : List Word) (j : ℕ) (d : Word) :
    (w.map (bit t)).getD j (bit t d) = bit t (w.getD j d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? <;> rfl

lemma topBit : ∀ t : Fin 5, (31 : Word)[t.val] = true := by decide

lemma zeroBit : ∀ t : Fin 5, bit t 0 = false := by decide

lemma initialBits : ∀ t : Fin 5, initial.map (bit t) = input t := by decide

lemma evalWord (t : Fin 5) (w : List Word) (g : Gate) (hg : Allowed g) :
    bit t (wordValue w g) = g.op.eval (g.inputs.map fun i => (w.map (bit t)).getD i false) := by
  let args := g.inputs.map fun i => w.getD i (0 : Word)
  have hargs : args.length ≤ 2 := by simpa only [args, List.length_map] using hg.2
  have hmap :
      g.inputs.map (fun i => (w.map (bit t)).getD i false) = args.map (bit t) := by
    rw [show args = g.inputs.map (fun i => w.getD i 0) from rfl, List.map_map]
    congr 1
    funext i
    simpa only [Function.comp_apply, zeroBit] using readMap t w i 0
  rw [hmap]
  change bit t (applyWord g.op args) = g.op.eval (args.map (bit t))
  have h31 := topBit t
  rcases hg.1 with h | h | h <;> rw [h]
  all_goals
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [applyWord, GateOp.eval, bit, t.isLt] <;> first | exact h31 | intro _; exact h31
    · simp [applyWord, GateOp.eval, bit, t.isLt] <;> first | exact h31 | intro _; exact h31
    · simp [applyWord, GateOp.eval, bit, t.isLt] <;> first | exact h31 | intro _; exact h31
    · simp at hargs

lemma foldBits (t : Fin 5) (gs : List Gate) (w : List Word)
    (hg : ∀ g ∈ gs, Allowed g) :
    (gs.foldl wordStep w).map (bit t) = gs.foldl boolStep (w.map (bit t)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have ht g' (hm : g' ∈ gs) : Allowed g' := hg g' (List.mem_cons_of_mem _ hm)
    simp only [List.foldl_cons]
    rw [ih (wordStep w g) ht]
    simp only [wordStep, boolStep, List.map_append, List.map_cons, List.map_nil,
      evalWord t w g (hg g (by simp))]

lemma getD_mem {w : List Word} {d : Word} (hd : d ∈ w) (j : ℕ) :
    w.getD j d ∈ w := by
  by_cases h : j < w.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_mem h
  · have hh := Nat.le_of_not_gt h
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hh, Option.getD_none] using hd

def bins (xs : List Word) : List Word :=
  (xs.flatMap fun a => xs.flatMap fun b => [a &&& b, a ||| b]).eraseDups

def options (n : ℕ) (xs : List Word) : List (Bool × Word) :=
  (bins xs).map (fun w => (false, w)) ++
    (if n = 0 then [] else xs.map fun w => (true, ~~~w))

def useNeg (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

def negCount (gs : List Gate) : ℕ := (gs.filter useNeg).length

lemma negCount_eq (C : Circuit) : negCount C.gates = PEqualNP.NotBracket.notCount C := by
  unfold negCount PEqualNP.NotBracket.notCount
  congr 2
  funext g
  cases h : g.op <;> simp [useNeg, h]

def negCost (b : Bool) : ℕ := if b then 1 else 0

lemma negCount_cons (g : Gate) (gs : List Gate) :
    negCount (g :: gs) = negCount gs + negCost (useNeg g) := by
  cases h : useNeg g <;> simp [negCount, negCost, h]

lemma available {w xs : List Word} {g : Gate} {n : ℕ}
    (hw : w ⊆ xs) (h0 : (0 : Word) ∈ xs) (h31 : (31 : Word) ∈ xs)
    (hg : Allowed g) (hn : negCost (useNeg g) ≤ n) :
    (useNeg g, wordValue w g) ∈ options n xs := by
  let args := g.inputs.map fun i => w.getD i (0 : Word)
  have harg : args ⊆ xs := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    by_cases hi : i < w.length
    · apply hw
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    · have hi' := Nat.le_of_not_gt hi
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi', Option.getD_none] using h0
  have hd (j : ℕ) (d : Word) (h : d ∈ xs) : args.getD j d ∈ xs := by
    by_cases hi : j < args.length
    · apply harg
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    · have hi' := Nat.le_of_not_gt hi
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi', Option.getD_none] using h
  have hb (a b : Word) (ha : a ∈ xs) (hh : b ∈ xs) :
      (a &&& b) ∈ bins xs ∧ (a ||| b) ∈ bins xs := by
    simp only [bins, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨⟨a, ha, b, hh, by simp⟩, ⟨a, ha, b, hh, by simp⟩⟩
  rcases hg.1 with hop | hop | hop
  · have hv := (hb (args.getD 0 31) (args.getD 1 31) (hd 0 31 h31) (hd 1 31 h31)).1
    apply List.mem_append_left
    apply List.mem_map.mpr
    exact ⟨_, hv, by simp [useNeg, wordValue, hop, applyWord, args]⟩
  · have hv := (hb (args.getD 0 0) (args.getD 1 0) (hd 0 0 h0) (hd 1 0 h0)).2
    apply List.mem_append_left
    apply List.mem_map.mpr
    exact ⟨_, hv, by simp [useNeg, wordValue, hop, applyWord, args]⟩
  · have hn' : n ≠ 0 := by
      simp [useNeg, hop, negCost] at hn
      omega
    rw [options, ite_eq_right hn', List.mem_append]
    right
    apply List.mem_map.mpr
    exact ⟨_, hd 0 0 h0, by simp [useNeg, wordValue, hop, applyWord, args]⟩

def missing (goals xs : List Word) : ℕ :=
  (goals.filter fun g => decide (g ∉ xs)).length

def reached (goals xs : List Word) : Bool := goals.all fun g => decide (g ∈ xs)

def search (goals : List Word) : ℕ → ℕ → List Word → Bool
  | 0, _, xs => reached goals xs
  | s+1, n, xs =>
    if s+1 < missing goals xs then false else
      reached goals xs ||
        (options n xs).any (fun p =>
          if p.2 ∈ xs then false else search goals s (n - negCost p.1) (p.2 :: xs))

lemma runPrefix (gs : List Gate) (w : List Word) :
    ∃ tail, gs.foldl wordStep w = w ++ tail ∧ tail.length = gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    obtain ⟨tail, he, hl⟩ := ih (wordStep w g)
    refine ⟨wordValue w g :: tail, ?_, by simp [hl]⟩
    simpa only [List.foldl_cons, wordStep, List.append_assoc, List.singleton_append] using he

lemma missing_bound {goals w xs : List Word} {gs : List Gate}
    (hnd : goals.Nodup) (hw : w ⊆ xs)
    (hit : goals ⊆ gs.foldl wordStep w) : missing goals xs ≤ gs.length := by
  obtain ⟨tail, he, hl⟩ := runPrefix gs w
  rw [← hl]
  unfold missing
  apply (hnd.filter _).length_le_of_subset
  intro v hv
  have hh := List.mem_filter.mp hv
  have hnot : v ∉ xs := of_decide_eq_true hh.2
  have hm := hit hh.1
  rw [he, List.mem_append] at hm
  exact hm.resolve_left (fun hwv => hnot (hw hwv))

lemma search_complete (goals : List Word) (gs : List Gate) (w xs : List Word)
    (s n : ℕ) (hnd : goals.Nodup) (hw : w ⊆ xs)
    (h0 : (0 : Word) ∈ xs) (h31 : (31 : Word) ∈ xs)
    (hg : ∀ g ∈ gs, Allowed g) (hs : gs.length ≤ s) (hn : negCount gs ≤ n)
    (hit : goals ⊆ gs.foldl wordStep w) : search goals s n xs = true := by
  induction gs generalizing w xs s n with
  | nil =>
    have hreach : reached goals xs = true := by
      exact List.all_eq_true.mpr (fun v hv => decide_eq_true (hw (hit hv)))
    have hmiss := missing_bound hnd hw hit
    cases s with
    | zero => exact hreach
    | succ s => simp only [search, ite_eq_right (show ¬ s + 1 < missing goals xs by
          simp only [List.length_nil] at hmiss; omega), hreach, Bool.true_or]
  | cons g gs ih =>
    let v := wordValue w g
    have hg0 : Allowed g := hg g (by simp)
    have hgs g' (hm : g' ∈ gs) : Allowed g' := hg g' (List.mem_cons_of_mem _ hm)
    have hn' : negCount gs + negCost (useNeg g) ≤ n := by
      simpa only [negCount_cons] using hn
    have hh : goals ⊆ gs.foldl wordStep (w ++ [v]) := hit
    by_cases hv : v ∈ xs
    · have hsub : w ++ [v] ⊆ xs := by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hw hu
        · simpa only [List.mem_singleton.mp hu] using hv
      exact ih (w ++ [v]) xs s n hsub h0 h31 hgs (by simp only [List.length_cons] at hs; omega)
        (by omega) hh
    · cases s with
      | zero => simp at hs
      | succ s =>
        have hb := missing_bound hnd hw hit
        have hlen : gs.length ≤ s := by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hs
        have hsub : w ++ [v] ⊆ v :: xs := by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · exact List.mem_cons_of_mem _ (hw hu)
          · simpa only [List.mem_singleton.mp hu] using (List.mem_cons_self : v ∈ v :: xs)
        have htail := ih (w ++ [v]) (v :: xs) s (n - negCost (useNeg g)) hsub
          (List.mem_cons_of_mem _ h0) (List.mem_cons_of_mem _ h31) hgs hlen (by omega) hh
        have hp : (useNeg g, v) ∈ options n xs := available hw h0 h31 hg0 (by omega)
        have hany : (options n xs).any (fun p =>
            if p.2 ∈ xs then false else search goals s (n - negCost p.1) (p.2 :: xs)) = true :=
          List.any_eq_true.mpr ⟨(useNeg g, v), hp, by simpa only [ite_eq_right hv] using htail⟩
        have hmiss : ¬ s + 1 < missing goals xs := by
          exact Nat.not_lt.mpr (hb.trans hs)
        simp only [search, ite_eq_right hmiss, hany, Bool.or_true]

lemma hitWord (C : Circuit) (hg : ∀ g ∈ C.gates, Allowed g) (j : ℕ) (u : ℕ)
    (h : ∀ t : Fin 5, (C.wires (input t)).getD j false = u.testBit t.val) :
    (C.gates.foldl wordStep initial).getD j 0 = BitVec.ofNat 5 u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let t : Fin 5 := ⟨i, hi⟩
  have hread := readMap t (C.gates.foldl wordStep initial) j 0
  rw [foldBits t C.gates initial hg, initialBits, zeroBit] at hread
  change (C.wires (input t)).getD j false =
    ((C.gates.foldl wordStep initial).getD j 0).getLsbD i at hread
  rw [← hread, h t, BitVec.getLsbD_ofNat]
  simp [hi, t]

lemma impossible (a b c s : ℕ)
    (hnd : ([BitVec.ofNat 5 a, BitVec.ofNat 5 b, BitVec.ofNat 5 c] : List Word).Nodup)
    (hno : search [BitVec.ofNat 5 a, BitVec.ofNat 5 b, BitVec.ofNat 5 c] s 2 initial = false)
    (D : Circuit) (p q r : Fin (6 + D.size)) (hf : FanInTwo D)
    (hn : PEqualNP.NotBracket.notCount D ≤ 2) (hs : D.size ≤ s)
    (hout : ∀ t : Fin 5,
      (D.wires (input t)).getD p.val false = a.testBit t.val ∧
      (D.wires (input t)).getD q.val false = b.testBit t.val ∧
      (D.wires (input t)).getD r.val false = c.testBit t.val) : False := by
  let words := D.gates.foldl wordStep initial
  have h0 : (0 : Word) ∈ words := by
    obtain ⟨tail, he, _⟩ := runPrefix D.gates initial
    change 0 ∈ D.gates.foldl wordStep initial
    rw [he, List.mem_append]
    exact Or.inl (by decide)
  have hg (g : Gate) (hm : g ∈ D.gates) : Allowed g := by
    obtain ⟨ho, harg⟩ := hf g hm
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ho, harg⟩
  have ha := hitWord D hg p.val a (fun t => (hout t).1)
  have hb := hitWord D hg q.val b (fun t => (hout t).2.1)
  have hc := hitWord D hg r.val c (fun t => (hout t).2.2)
  have hp : BitVec.ofNat 5 a ∈ words := ha ▸ getD_mem h0 p.val
  have hq : BitVec.ofNat 5 b ∈ words := hb ▸ getD_mem h0 q.val
  have hr : BitVec.ofNat 5 c ∈ words := hc ▸ getD_mem h0 r.val
  have hhit : [BitVec.ofNat 5 a, BitVec.ofNat 5 b, BitVec.ofNat 5 c] ⊆ words := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hyes := search_complete [BitVec.ofNat 5 a, BitVec.ofNat 5 b, BitVec.ofNat 5 c]
    D.gates initial initial s 2 hnd (fun _ h => h) (by decide) (by decide) hg hs (by rwa [negCount_eq]) hhit
  rw [hno] at hyes
  contradiction

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
lemma checked : search [5, 17, 25] 5 2 initial = false := by decide +kernel

end PEqualNP.Outside.L_meta_50037_aux

theorem PEqualNP.Outside.L_meta_50037 :
    ¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (6+D.size)),
      PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 D ∧
      PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 5 ∧
      ∀ t : Fin 5,
        let xs := (List.ofFn (fun i : Fin 4 => decide (i.val < t.val))) ++ [false,true]
        let w := D.wires xs
        w.getD p.val false = (5 : Nat).testBit t.val ∧
        w.getD q.val false = (17 : Nat).testBit t.val ∧
        w.getD r.val false = (25 : Nat).testBit t.val) := by
  rintro ⟨D, p, q, r, hF, _, hN, hS, hOut⟩
  exact PEqualNP.Outside.L_meta_50037_aux.impossible 5 17 25 5 (by decide)
    PEqualNP.Outside.L_meta_50037_aux.checked D p q r hF hN hS hOut

#print axioms PEqualNP.Outside.L_meta_50037
