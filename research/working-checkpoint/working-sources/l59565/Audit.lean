import PEqualNP.Defs
import PEqualNP.Outside.L_meta_10788
import PEqualNP.Outside.L_meta_30016
import PEqualNP.Outside.L_meta_32139

namespace PEqualNP.Outside.L_meta_59565

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 8 → Bool) : Bool :=
  (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) ||
  (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 1 && x 6) ||
  (x 2 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 2 && x 7) ||
  (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)

def tight : Finset (Fin 8) := {0,1,3,4}

def freeEdges (x : Fin 8 → Bool) : Bool :=
  (x 2 && x 5) || (x 2 && x 6) || (x 2 && x 7) || (x 5 && x 7) || (x 6 && x 7)

def pinned (v : Fin 8) (x : Fin 7 → Bool) : Bool := target (Fin.insertNth v false x)

def Basis (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 15000 in
theorem target_essential : ∀ v : Fin 8, ∃ x, target (Function.update x v (! x v)) ≠ target x := by
  intro v
  refine ⟨fun i => decide (i = (![3,3,5,0,0,0,1,0] : Fin 8 → Fin 8) v), ?_⟩
  revert v
  decide +kernel

set_option maxRecDepth 15000 in
theorem zero_cofactor_nonconstant : ∀ v : Fin 8, ∃ x y : Fin 7 → Bool, pinned v x ≠ pinned v y := by
  intro v
  fin_cases v
  all_goals
    refine ⟨fun i => true, fun i => false, ?_⟩
    decide +kernel

theorem freeEdges_imply_target (x : Fin 8 → Bool) :
    freeEdges x = true → target x = true := by
  simp only [freeEdges,target,Bool.or_eq_true,Bool.and_eq_true]
  tauto

def agreeFree (x y : Fin 8 → Bool) : Prop := ∀ v ∉ tight, x v = y v

set_option maxRecDepth 14000 in
theorem free_pivotal :
    ∀ v ∈ tight, ∀ x : Fin 8 → Bool, freeEdges x = false →
      ∃ y : Fin 8 → Bool, agreeFree x y ∧ target (Function.update y v false) = false ∧
        target (Function.update y v true) = true := by
  intro v hv x hx
  fin_cases v
  · refine ⟨fun i => if i ∈ tight then (i == 3) && !(x 5 || x 7) else x i, ?_⟩
    unfold agreeFree
    revert x hx
    decide +kernel
  · refine ⟨fun i => if i ∈ tight then (i == (if x 5 then 4 else 3)) && !(x 6) else x i, ?_⟩
    unfold agreeFree
    revert x hx
    decide +kernel
  · simp [tight] at hv
  · refine ⟨fun i => if i ∈ tight then (i == (if x 6 then 0 else 1)) && !(x 5) else x i, ?_⟩
    unfold agreeFree
    revert x hx
    decide +kernel
  · refine ⟨fun i => if i ∈ tight then (i == 1) && !(x 6 || x 7) else x i, ?_⟩
    unfold agreeFree
    revert x hx
    decide +kernel
  · simp [tight] at hv
  · simp [tight] at hv
  · simp [tight] at hv

end PEqualNP.Outside.L_meta_59565
namespace PEqualNP.Outside.L_meta_59565

open PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_10788.L11022RestrictSupport.CircuitHelpers

def minor30016 (x : Fin 7 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 6) || (x 1 && x 3) || (x 1 && x 5) || (x 1 && x 6) || (x 2 && x 4) || (x 2 && x 5) || (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 6)

def minor32139 (x : Fin 7 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 6) || (x 1 && x 3) || (x 1 && x 5) || (x 2 && x 4) || (x 2 && x 5) || (x 2 && x 6) || (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6)

private def order0 : Fin 7 → Fin 7 := ![4, 1, 2, 0, 5, 6, 3]

set_option maxRecDepth 15000 in
theorem compare0 : (fun x : Fin 7 → Bool => pinned 0 (x ∘ order0)) = minor30016 := by
  funext x
  revert x
  decide +kernel

private def order1 : Fin 7 → Fin 7 := ![5, 0, 1, 2, 3, 4, 6]

set_option maxRecDepth 15000 in
theorem compare1 : (fun x : Fin 7 → Bool => pinned 1 (x ∘ order1)) = minor32139 := by
  funext x
  revert x
  decide +kernel

private def order3 : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]

set_option maxRecDepth 15000 in
theorem compare3 : (fun x : Fin 7 → Bool => pinned 3 (x ∘ order3)) = minor32139 := by
  funext x
  revert x
  decide +kernel

private def order4 : Fin 7 → Fin 7 := ![0, 2, 1, 4, 6, 5, 3]

set_option maxRecDepth 15000 in
theorem compare4 : (fun x : Fin 7 → Bool => pinned 4 (x ∘ order4)) = minor30016 := by
  funext x
  revert x
  decide +kernel

theorem pin_lower (v : Fin 8) (hv : v ∈ tight) {s : ℕ}
    (h : HasCircuitSize 7 (pinned v) s) : 13 ≤ s := by
  fin_cases v
  · have relabeled := PermInputs.relabel_size order0 (pinned 0) s h
    rw [compare0] at relabeled
    exact PEqualNP.Outside.L_meta_30016.Base.baseLower s relabeled
  · have relabeled := PermInputs.relabel_size order1 (pinned 1) s h
    rw [compare1] at relabeled
    exact PEqualNP.Outside.L_meta_32139.Base.baseLower s relabeled
  · simp [tight] at hv
  · have relabeled := PermInputs.relabel_size order3 (pinned 3) s h
    rw [compare3] at relabeled
    exact PEqualNP.Outside.L_meta_32139.Base.baseLower s relabeled
  · have relabeled := PermInputs.relabel_size order4 (pinned 4) s h
    rw [compare4] at relabeled
    exact PEqualNP.Outside.L_meta_30016.Base.baseLower s relabeled
  · simp [tight] at hv
  · simp [tight] at hv
  · simp [tight] at hv


end PEqualNP.Outside.L_meta_59565
namespace PEqualNP.Outside.L_meta_59565

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def monoWitness : Circuit := ⟨[
  ⟨.or,[2,4]⟩,
  ⟨.or,[0,1]⟩,
  ⟨.or,[3,4]⟩,
  ⟨.or,[0,2]⟩,
  ⟨.or,[11,3]⟩,
  ⟨.or,[8,1]⟩,
  ⟨.or,[0,5]⟩,
  ⟨.or,[8,6]⟩,
  ⟨.or,[14,15]⟩,
  ⟨.and,[9,10]⟩,
  ⟨.and,[5,12]⟩,
  ⟨.and,[6,13]⟩,
  ⟨.and,[7,16]⟩,
  ⟨.or,[17,18]⟩,
  ⟨.or,[19,20]⟩,
  ⟨.or,[21,22]⟩], 23⟩

theorem monoWitness_size : monoWitness.size = 16 := rfl

theorem monoWitness_basis : Monotone2 monoWitness := by
  intro g hg
  simp only [monoWitness,List.mem_cons,List.mem_nil_iff,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 15000 in
theorem monoWitness_eval : ∀ x : Fin 8 → Bool, monoWitness.eval (List.ofFn x) = target x := by
  decide +kernel

end PEqualNP.Outside.L_meta_59565
namespace PEqualNP.Outside.L_meta_59565.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_10788.L11022RestrictSupport
open CircuitHelpers CircuitHelpers.Readers CircuitHelpers.PermInputs PetersenCutTrace Relation

-- The tight-reader argument is reused from research/SingleOrRestriction.lean
-- with the circuit-restriction lemmas of the accepted L-meta-10788.
/-- If setting an essential input to false can save at most one gate, its sole
reader in a least circuit is a binary OR with another wire as its operand. -/
theorem tightSoleOr {n s : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {out : ℕ}
    (least : Least (n + 1) f gs out) (p : Fin (n + 1)) (essential : Dep f p)
    (nonconstant : ∀ b : Bool, ∃ x y, f (Function.update x p b) ≠ f (Function.update y p b))
    (lower : ∀ k, HasCircuitSize (n + 1) (fun x => f (Function.update x p false)) k → s ≤ k)
    (budget : gs.length ≤ s + 1) : ∃ r g w,
      gs[r]? = some g ∧ g.op = .or ∧ w ≠ p.val ∧
      (g.inputs = [p.val, w] ∨ g.inputs = [w, p.val]) ∧ ∀ q, Reads gs q p → q = r := by
  have noTwo : ¬ Drop f p false 2 gs.length := by
    rintro ⟨k, saved, fit⟩
    have := lower k fit
    omega
  obtain ⟨r, reader⟩ := least.dep_read p essential nonconstant
  have sole : ∀ q, Reads gs q p → q = r := by
    intro q hq
    by_contra different
    exact noTwo (least.save2 p false (nonconstant false) r q (Ne.symm different)
      (rc_input false reader) (rc_input false hq))
  obtain ⟨g, hit, used⟩ := reader
  have op : g.op = .or := by
    by_contra notOr
    have annihilator : g.op = .not ∨ false = fixBit g := by
      rcases least.hcl r g hit with ⟨neg, _⟩ | ⟨ops, _⟩
      · exact Or.inl neg
      · rcases ops with andGate | orGate
        · exact Or.inr (by simp [fixBit, andGate])
        · exact (notOr orGate).elim
    have constant := isC_reader least.hcl p r g hit used false annihilator
    obtain ⟨q, later, _, charged⟩ := least.next p false (nonconstant false) r
      (reads_len (show Reads gs r p from ⟨g, hit, used⟩)) constant
    exact noTwo (least.save2 p false (nonconstant false) r q (ne_of_lt later)
      (rc_input false ⟨g, hit, used⟩) charged)
  rcases gate_cases gs least.hcl r g hit p.val used with neg | ⟨w, ports, formula⟩
  · rw [op] at neg
    cases neg.1
  · have computes (x : Fin (n + 1) → Bool) :
        vl gs x (n + 1 + r) = (vl gs x p.val || vl gs x w) := by
      rcases formula with andGate | orGate
      · rw [op] at andGate
        cases andGate.1
      · exact orGate.2 x
    refine ⟨r, g, w, hit, op, ?_, ports, sole⟩
    intro equal
    apply least.no_alias (dep_nc essential) r (reads_len (show Reads gs r p from ⟨g, hit, used⟩))
      p.val (by have := p.isLt; omega)
    intro x
    simpa [equal] using computes x

abbrev S : Finset (Fin 8) := tight

def one (p : Fin 8) (i : Fin 8) : Bool := decide (i = p)

def pair (p q : Fin 8) (i : Fin 8) : Bool := decide (i = p ∨ i = q)

private theorem singleton_false : ∀ p : Fin 8, target (one p) = false := by decide

theorem dependent (p : Fin 8) : Dep target p := target_essential p

private theorem restriction_samples : ∀ (p : Fin 8) (b : Bool),
    target (Function.update (fun _ => false) p b) = false ∧
      target (Function.update (fun _ => true) p b) = true := by
  decide +kernel

theorem restrict_nonconstant (p : Fin 8) (b : Bool) :
    ∃ x y, target (Function.update x p b) ≠ target (Function.update y p b) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  rw [(restriction_samples p b).1, (restriction_samples p b).2]
  decide

private theorem separate : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    ∃ z : Fin 8, z ≠ p ∧ z ≠ q ∧ target (pair p z) ≠ target (pair q z) := by
  decide +kernel

def CofactorLower : Prop :=
  ∀ p ∈ tight, ∀ {k}, HasCircuitSize 7 (pinned p) k → 13 ≤ k

theorem pinned_size_of_update {p : Fin 8} {k : Nat}
    (h : HasCircuitSize 8 (fun x => target (Function.update x p false)) k) :
    HasCircuitSize 7 (pinned p) k := by
  let π : Fin 8 → Fin 7 := Fin.insertNth p 0 id
  have identifies (x : Fin 7 → Bool) :
      Function.update (x ∘ π) p false = Fin.insertNth p false x := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩
    · simp
    · simp [π]
  have hf : (fun x => target (Function.update (x ∘ π) p false)) = pinned p := by
    funext x
    rw [identifies]
    rfl
  have hr := relabel_size π _ k h
  rw [hf] at hr
  exact hr

theorem classify {gs : List Gate} {o : Nat} (least : Least 8 target gs o)
    (lower : CofactorLower) (cap : gs.length ≤ 14) (p : Fin 8) (hp : p ∈ S) :
    ∃ r g w, gs[r]? = some g ∧ g.op = .or ∧ w ≠ p.val ∧
      (g.inputs = [p.val,w] ∨ g.inputs = [w,p.val]) ∧ ∀ q, Reads gs q p.val → q = r :=
  tightSoleOr (n := 7) (s := 13) least p (dependent p) (restrict_nonconstant p)
    (fun _ h => lower p hp (pinned_size_of_update h)) cap

theorem unique_reader {gs : List Gate} {o : Nat} (least : Least 8 target gs o)
    (lower : CofactorLower) (cap : gs.length ≤ 14) (p : Fin 8) (hp : p ∈ S) :
    ∃! r : Nat, Reads gs r p.val := by
  obtain ⟨r,g,w,hit,_,_,args,only⟩ := classify least lower cap p hp
  refine ⟨r, ⟨g,hit,?_⟩, only⟩
  rcases args with args | args <;> simp [args]

theorem output_valid {gs : List Gate} {o : Nat} (least : Least 8 target gs o) :
    o < 8 + gs.length := by
  by_contra! bad
  obtain ⟨x,y,diff⟩ := dep_nc (dependent 0)
  exact diff ((least.hev x).symm.trans ((vl_beyond gs x o bad).trans
    ((vl_beyond gs y o bad).symm.trans (least.hev y))))

theorem no_shared_reader {gs : List Gate} {o : Nat} (least : Least 8 target gs o)
    (lower : CofactorLower) (cap : gs.length ≤ 14) (p q : Fin 8) (hp : p ∈ S) (hq : q ∈ S)
    (apart : p ≠ q) {r : Nat} (readP : Reads gs r p.val) (readQ : Reads gs r q.val) : False := by
  obtain ⟨s,g,w,atS,tag,_,ports,onlyP⟩ := classify least lower cap p hp
  have same := onlyP r readP
  subst r
  obtain ⟨d,atD,qIn⟩ := readQ
  have equal : d = g := Option.some.inj (atD.symm.trans atS)
  subst d
  have qp : q.val ≠ p.val := fun h => apart (Fin.ext h.symm)
  have qw : q.val = w := by
    rcases ports with ports | ports <;> simp [ports, qp] at qIn ⊢ <;> exact qIn
  subst w
  have onlyQ (i : Nat) (hi : Reads gs i q.val) : i = s := by
    obtain ⟨j,_,_,_,_,_,_,only⟩ := classify least lower cap q hq
    exact (only i hi).trans (only s ⟨g,atS,qIn⟩).symm
  obtain ⟨z,zp,zq,diff⟩ := separate p hp q hq apart
  let x := pair p z
  let y := pair q z
  let cut : Fin (8+gs.length) := ⟨8+s, by have := (List.getElem?_eq_some_iff.mp atS).1; omega⟩
  let out : Fin (8+gs.length) := ⟨o, output_valid least⟩
  have notRaw (i : Fin 8) : out ≠ inputWire gs i := by
    intro eq
    have eo : o = i.val := congrArg Fin.val eq
    have h := least.hev (one i)
    rw [eo, vl_input gs (one i) i.val i.isLt, singleton_false] at h
    simp [one] at h
  have sameCut : vl gs x cut.val = vl gs y cut.val := by
    change vl gs x (8+s) = vl gs y (8+s)
    rw [vl_gate gs least.hcl x s g atS, vl_gate gs least.hcl y s g atS, tag]
    rcases ports with ports | ports <;>
      simp [ports, GateOp.eval, vl_input gs _ p.val p.isLt, vl_input gs _ q.val q.isLt,
        x, y, pair, apart, apart.symm, zp.symm, zq.symm]
  have blocked (i : Fin 8) (hi : x i ≠ y i) :
      ¬ ReflTransGen (avoid (readEdge gs) cut) (inputWire gs i) out := by
    have mem : i = p ∨ i = q := by
      by_contra! none
      exact hi (by simp [x,y,pair,none.1,none.2])
    intro chain
    rcases chain.cases_head with eq | ⟨dest, first, _⟩
    · exact notRaw i eq.symm
    · obtain ⟨j,h,atJ,val,used⟩ := first.1
      have js : j = s := by
        rcases mem with rfl | rfl
        · exact onlyP j ⟨h,atJ,used⟩
        · exact onlyQ j ⟨h,atJ,used⟩
      exact first.2.2 (Fin.ext (by simpa [cut, js] using val))
  apply diff
  have eq := circuit_cut_agreement least.hcl cut out x y sameCut blocked
  exact (least.hev x).symm.trans (eq.trans (least.hev y))

end PEqualNP.Outside.L_meta_59565.Readers
namespace PEqualNP.Outside.L_meta_59565.Push

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

private def evaluate {α : Type*} (fallback : α) (f : GateOp → List α → α)
    (wires : List α) (g : Gate) : α := f g.op (g.inputs.map fun i => wires.getD i fallback)

private def replay {α : Type*} (fallback : α) (f : GateOp → List α → α)
    (gs : List Gate) (wires : List α) : List α :=
  gs.foldl (fun w g => w ++ [evaluate fallback f w g]) wires

private theorem replay_append {α : Type*} (d : α) (f : GateOp → List α → α)
    (l r : List Gate) (w : List α) : replay d f (l ++ r) w = replay d f r (replay d f l w) := by
  simp only [replay, List.foldl_append]

private theorem replay_prefix {α : Type*} (d : α) (f : GateOp → List α → α)
    (gs : List Gate) (w : List α) : ∃ z, replay d f gs w = w ++ z ∧ z.length = gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp [replay], rfl⟩
  | cons g gs ih =>
    let a := evaluate d f w g
    obtain ⟨z, hz, hlen⟩ := ih (w ++ [a])
    refine ⟨a :: z, ?_, by simp [hlen]⟩
    change replay d f gs (w ++ [a]) = _
    simpa only [List.append_assoc, List.singleton_append] using hz

private theorem replay_length {α : Type*} (d : α) (f : GateOp → List α → α)
    (gs : List Gate) (w : List α) : (replay d f gs w).length = w.length + gs.length := by
  obtain ⟨z, hz, hlen⟩ := replay_prefix d f gs w
  simp [hz, hlen]

private theorem replay_read {α : Type*} (d : α) (f : GateOp → List α → α)
    (gs : List Gate) (w : List α) {i : Nat} (hi : i < w.length) :
    (replay d f gs w).getD i d = w.getD i d := by
  obtain ⟨z, hz, _⟩ := replay_prefix d f gs w
  rw [hz, List.getD_append _ _ _ _ hi]

private theorem read_snoc {α : Type*} (w : List α) (a d : α) :
    (w ++ [a]).getD w.length d = a := by simp [List.getD]

private def rewire (k v i : Nat) : Nat := if i < k then i else if i = k then v else i - 1

private def mapGate (k v : Nat) (g : Gate) : Gate := ⟨g.op, g.inputs.map (rewire k v)⟩

private def bypass (n : Nat) (C : Circuit) (j v : Nat) : Circuit :=
  ⟨C.gates.take j ++ (C.gates.drop (j+1)).map (mapGate (n+j) v), rewire (n+j) v C.output⟩

private theorem circuit_split (C : Circuit) (j : Nat) (hj : j < C.gates.length) :
    C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j+1) := by
  have both := List.take_append_drop j C.gates
  rw [List.drop_eq_getElem_cons hj] at both
  simpa only [List.append_assoc, List.singleton_append] using both.symm

private theorem bypass_length (n : Nat) (C : Circuit) (j v : Nat) (hj : j < C.gates.length) :
    (bypass n C j v).gates.length + 1 = C.gates.length := by
  simp only [bypass, List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

private theorem rewire_lt {k v i m : Nat} (hvk : v < k) (hkm : k ≤ m) (hi : i < m+1) :
    rewire k v i < m := by
  unfold rewire
  split_ifs <;> omega

private theorem rewire_ge {k v i m : Nat} (hkm : k ≤ m) (hi : m+1 ≤ i) :
    m ≤ rewire k v i := by
  unfold rewire
  split_ifs <;> omega

private theorem rewire_next {k v m : Nat} (hkm : k ≤ m) : rewire k v (m+1) = m := by
  unfold rewire
  split_ifs <;> omega

private theorem rewire_replay {α : Type*} (d : α) (f : GateOp → List α → α)
    (k v : Nat) (hvk : v < k) (gs : List Gate) {long short : List α}
    (lengths : long.length = short.length+1) (hkm : k ≤ short.length)
    (agree : ∀ i < long.length, short.getD (rewire k v i) d = long.getD i d) :
    ∃ suffix, replay d f gs long = long ++ suffix ∧
      replay d f (gs.map (mapGate k v)) short = short ++ suffix ∧
      ∀ i < (replay d f gs long).length,
        (replay d f (gs.map (mapGate k v)) short).getD (rewire k v i) d =
          (replay d f gs long).getD i d := by
  induction gs generalizing long short with
  | nil => exact ⟨[], by simp [replay], by simp [replay], agree⟩
  | cons g gs ih =>
    let a := evaluate d f long g
    have reads : evaluate d f short (mapGate k v g) = a := by
      unfold a evaluate mapGate
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      change short.getD (rewire k v i) d = long.getD i d
      by_cases hi : i < long.length
      · exact agree i hi
      · rw [List.getD_eq_default _ _ (rewire_ge hkm (by omega)),
          List.getD_eq_default _ _ (by omega)]
    have more (i : Nat) (hi : i < (long ++ [a]).length) :
        (short ++ [a]).getD (rewire k v i) d = (long ++ [a]).getD i d := by
      by_cases before : i < long.length
      · rw [List.getD_append _ _ _ _ (rewire_lt hvk hkm (by omega)),
          List.getD_append _ _ _ _ before]
        exact agree i before
      · have eq : i = long.length := by simp at hi; omega
        have newIndex : rewire k v i = short.length := by rw [eq, lengths, rewire_next hkm]
        rw [eq, show rewire k v long.length = short.length from eq ▸ newIndex]
        rw [read_snoc, read_snoc]
    obtain ⟨t, oldValue, newValue, all⟩ := ih (long := long ++ [a]) (short := short ++ [a])
      (by simp; omega) (by simp; omega) more
    refine ⟨a :: t, ?_, ?_, ?_⟩
    · change replay d f gs (long ++ [a]) = long ++ a :: t
      simpa only [List.append_assoc, List.singleton_append] using oldValue
    · change replay d f (gs.map (mapGate k v)) (short ++ [evaluate d f short (mapGate k v g)]) = _
      rw [reads, newValue, List.append_assoc, List.singleton_append]
    · change ∀ i < (replay d f gs (long ++ [a])).length,
        (replay d f (gs.map (mapGate k v)) (short ++ [evaluate d f short (mapGate k v g)])).getD
          (rewire k v i) d = (replay d f gs (long ++ [a])).getD i d
      rw [reads]
      exact all

private theorem pivot_read {α : Type*} (d : α) (f : GateOp → List α → α)
    (C : Circuit) (j : Nat) (hj : j < C.gates.length) (w : List α) :
    let pre := replay d f (C.gates.take j) w
    (replay d f C.gates w).getD pre.length d = evaluate d f pre C.gates[j] := by
  dsimp only
  let pre := replay d f (C.gates.take j) w
  let z := evaluate d f pre C.gates[j]
  have split : replay d f C.gates w = replay d f (C.gates.drop (j+1)) (pre ++ [z]) := by
    conv_lhs => rw [circuit_split C j hj, replay_append, replay_append]
    rfl
  change (replay d f C.gates w).getD pre.length d = z
  rw [split, replay_read _ _ _ _ (by simp), read_snoc]

private theorem bypass_replay {α : Type*} (d : α) (f : GateOp → List α → α)
    (n : Nat) (C : Circuit) (j v : Nat) (hj : j < C.gates.length) (hv : v < n+j)
    (w : List α) (hw : w.length = n)
    (matchValue : (replay d f C.gates w).getD (n+j) d = (replay d f C.gates w).getD v d) :
    let pre := replay d f (C.gates.take j) w
    ∃ t, replay d f C.gates w = pre ++ [(replay d f C.gates w).getD (n+j) d] ++ t ∧
      replay d f (bypass n C j v).gates w = pre ++ t ∧
      ∀ i < n + C.gates.length, (replay d f (bypass n C j v).gates w).getD (rewire (n+j) v i) d =
        (replay d f C.gates w).getD i d := by
  dsimp only
  let pre := replay d f (C.gates.take j) w
  let z := evaluate d f pre C.gates[j]
  have lengthPre : pre.length = n+j := by
    rw [replay_length, hw, List.length_take, Nat.min_eq_left hj.le]
  have split : replay d f C.gates w = replay d f (C.gates.drop (j+1)) (pre ++ [z]) := by
    conv_lhs => rw [circuit_split C j hj, replay_append, replay_append]
    rfl
  have vp : (replay d f C.gates w).getD (n+j) d = z := by
    rw [← lengthPre]
    exact pivot_read d f C j hj w
  have preV : (replay d f C.gates w).getD v d = pre.getD v d := by
    rw [split, replay_read _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by omega)]
  have eqValue : z = pre.getD v d := vp.symm.trans (matchValue.trans preV)
  have agree (i : Nat) (hi : i < (pre ++ [z]).length) :
      pre.getD (rewire (n+j) v i) d = (pre ++ [z]).getD i d := by
    by_cases before : i < n+j
    · simp only [rewire, before, ite_true]
      rw [List.getD_append _ _ _ _ (by omega)]
    · have eq : i = n+j := by simp at hi; omega
      subst i
      simp only [rewire, lt_irrefl, ite_false, ite_true]
      rw [← lengthPre, read_snoc, eqValue]
  obtain ⟨t, old, reduced, read⟩ := rewire_replay d f (n+j) v hv (C.gates.drop (j+1))
    (long := pre ++ [z]) (short := pre) (by simp) (by omega) agree
  have newSplit : replay d f (bypass n C j v).gates w =
      replay d f ((C.gates.drop (j+1)).map (mapGate (n+j) v)) pre :=
    replay_append d f _ _ _
  refine ⟨t, split.trans (by simpa only [vp] using old), newSplit.trans reduced, ?_⟩
  intro i hi
  rw [newSplit, split]
  apply read
  rw [replay_length, List.length_append, List.length_singleton, List.length_drop, lengthPre]
  omega

private theorem early_read {α : Type*} (d : α) (f : GateOp → List α → α)
    (C : Circuit) (j : Nat) (w : List α) {i : Nat}
    (before : i < (replay d f (C.gates.take j) w).length) :
    (replay d f C.gates w).getD i d = (replay d f (C.gates.take j) w).getD i d := by
  conv_lhs => rw [← List.take_append_drop j C.gates, replay_append]
  exact replay_read _ _ _ _ before

private theorem read_snoc_other {α : Type*} (w : List α) (a d : α) (j : Nat) (h : j ≠ w.length) :
    (w ++ [a]).getD j d = w.getD j d := by
  by_cases before : j < w.length
  · exact List.getD_append _ _ _ _ before
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private def inputSupport {n : Nat} (S : Finset (Fin n)) : List (Finset (Fin n)) :=
  List.ofFn fun i => if i ∈ S then {i} else ∅

private def combineSupport {n : Nat} (_ : GateOp) (p : List (Finset (Fin n))) : Finset (Fin n) :=
  p.foldr (· ∪ ·) ∅

private def supports {n : Nat} (S : Finset (Fin n)) (C : Circuit) : List (Finset (Fin n)) :=
  replay ∅ combineSupport C.gates (inputSupport S)

def wireSupport {n : Nat} (S : Finset (Fin n)) (C : Circuit) (i : Nat) : Finset (Fin n) :=
  (supports S C).getD i ∅

def score {n : Nat} (S : Finset (Fin n)) (C : Circuit) : Nat :=
  (((supports S C).drop n).map Finset.card).sum

theorem score_le_size {n : Nat} (S : Finset (Fin n)) (C : Circuit) : score S C ≤ n*C.size := by
  have bound (l : List (Finset (Fin n))) : (l.map Finset.card).sum ≤ n*l.length := by
    induction l with
    | nil => simp
    | cons r rs ih =>
      have cap : r.card ≤ n := by simpa using Finset.card_le_univ r
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  calc
    score S C ≤ n*((supports S C).drop n).length := bound _
    _ = n*C.size := by simp [supports,replay_length,inputSupport,Circuit.size]

private theorem readInputSupport {n : Nat} (S : Finset (Fin n)) (i : Nat) (hi : i < n) :
    (inputSupport S).getD i ∅ = if (⟨i,hi⟩ : Fin n) ∈ S then {⟨i,hi⟩} else ∅ := by
  rw [List.getD_eq_getElem _ _ (by simpa [inputSupport] using hi)]
  simp [inputSupport]

theorem wireSupport_input {n : Nat} (S : Finset (Fin n)) (C : Circuit) (i : Fin n) :
    wireSupport S C i.val = if i ∈ S then {i} else ∅ := by
  unfold wireSupport supports
  rw [replay_read _ _ _ _ (by simp [inputSupport]), readInputSupport S i.val i.isLt]

private theorem mem_gate_support {n : Nat} (L : List (Finset (Fin n))) (g : Gate) (k : Fin n) :
    k ∈ evaluate ∅ combineSupport L g ↔ ∃ i ∈ g.inputs, k ∈ L.getD i ∅ := by
  rcases g with ⟨op, ins⟩
  induction ins with
  | nil => simp [evaluate, combineSupport]
  | cons i rest ih =>
    simp only [evaluate, combineSupport, List.map_cons, List.foldr_cons, Finset.mem_union,
      List.mem_cons, exists_eq_or_imp] at ih ⊢
    rw [ih]

private theorem replay_agreement {n : Nat} (x y : Fin n → Bool) (gs : List Gate)
    {L : List (Finset (Fin n))} {w w' : List Bool} (hL : L.length = w.length) (hw : w.length = w'.length)
    (agree : ∀ j, (∀ k ∈ L.getD j ∅, x k = y k) → w.getD j false = w'.getD j false) (j : Nat)
    (sel : ∀ k ∈ (replay ∅ combineSupport gs L).getD j ∅, x k = y k) :
    (replay false GateOp.eval gs w).getD j false = (replay false GateOp.eval gs w').getD j false := by
  induction gs generalizing L w w' with
  | nil => exact agree j sel
  | cons g gs ih =>
    let p := evaluate ∅ combineSupport L g
    let b := evaluate false GateOp.eval w g
    let b' := evaluate false GateOp.eval w' g
    apply ih (L := L ++ [p]) (w := w ++ [b]) (w' := w' ++ [b']) (by simp [hL]) (by simp [hw])
    · intro i h
      by_cases eq : i = L.length
      · subst i
        rw [read_snoc] at h
        rw [hL, read_snoc, hw, read_snoc]
        unfold b b' evaluate
        congr 1
        apply List.map_congr_left
        intro a ha
        exact agree a (fun k hk => h k ((mem_gate_support L g k).mpr ⟨a, ha, hk⟩))
      · rw [read_snoc_other _ _ _ _ eq] at h
        rw [read_snoc_other _ _ _ _ (by omega), read_snoc_other _ _ _ _ (by omega)]
        exact agree i h
    · exact sel

theorem wire_eq_of_agree {n : Nat} (S : Finset (Fin n)) (C : Circuit)
    (x y : Fin n → Bool) (j : Nat) (outside : ∀ k ∉ S, x k = y k)
    (inside : ∀ k ∈ wireSupport S C j, x k = y k) :
    (C.wires (List.ofFn x)).getD j false = (C.wires (List.ofFn y)).getD j false := by
  apply replay_agreement x y C.gates (L := inputSupport S) (by simp [inputSupport]) (by simp) _ j inside
  intro i agree
  by_cases hi : i < n
  · let k : Fin n := ⟨i,hi⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn]
    change x k = y k
    by_cases active : k ∈ S
    · apply agree k
      rw [readInputSupport S i hi]
      simp [k, active]
    · exact outside k active
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]

private theorem idle_reads {n : Nat} (S : Finset (Fin n)) (gs : List Gate) {L : List (Finset (Fin n))}
    (long : n ≤ L.length) (h : ∀ g ∈ gs, ∀ a ∈ g.inputs, ∀ k ∈ S, a ≠ k.val)
    (empty : ∀ a, (∀ k ∈ S, a ≠ k.val) → L.getD a ∅ = ∅) (a : Nat)
    (free : ∀ k ∈ S, a ≠ k.val) : (replay ∅ combineSupport gs L).getD a ∅ = ∅ := by
  induction gs generalizing L with
  | nil => exact empty a free
  | cons g gs ih =>
    let Z := evaluate ∅ combineSupport L g
    apply ih (L := L ++ [Z]) (by simp; omega)
      (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    · intro i hi
      by_cases eq : i = L.length
      · subst i
        rw [read_snoc]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨p, hp, kp⟩ := (mem_gate_support L g k).mp hk
        rw [empty p (h g List.mem_cons_self p hp)] at kp
        exact Finset.notMem_empty k kp
      · rw [read_snoc_other _ _ _ _ eq]
        exact empty i hi

theorem empty_before {n : Nat} (S : Finset (Fin n)) (C : Circuit) {j a : Nat}
    (hj : j ≤ C.gates.length) (ha : a < n+j) (free : ∀ k ∈ S, a ≠ k.val)
    (before : ∀ g ∈ C.gates.take j, ∀ i ∈ g.inputs, ∀ k ∈ S, i ≠ k.val) :
    wireSupport S C a = ∅ := by
  unfold wireSupport supports
  rw [early_read _ _ _ j _ (by simpa [replay_length, inputSupport, List.length_take, hj] using ha)]
  apply idle_reads S _ (by simp [inputSupport]) before _ a free
  intro i none
  by_cases hi : i < n
  · rw [readInputSupport S i hi, ite_eq_right (fun hit => none ⟨i,hi⟩ hit rfl)]
  · exact List.getD_eq_default _ _ (by simpa [inputSupport] using Nat.le_of_not_gt hi)

private theorem back_get {n : Nat} {C : Circuit} (h : ReadsBack n C) {j : Nat}
    (hj : j < C.gates.length) {a : Nat} (ha : a ∈ C.gates[j].inputs) : a < n+j :=
  h j hj a (by simpa only [gateAt, List.getD_eq_getElem _ _ hj] using ha)

private theorem bypass_back {n : Nat} {C : Circuit} (back : ReadsBack n C) (j v : Nat)
    (hj : j < C.gates.length) (hv : v < n+j) : ReadsBack n (bypass n C j v) := by
  intro t ht a ha
  let O := bypass n C j v
  have len : O.gates.length+1 = C.gates.length := bypass_length n C j v hj
  let first := C.gates.take j
  let rest := (C.gates.drop (j+1)).map (mapGate (n+j) v)
  let deflt : Gate := ⟨.or,[]⟩
  have leftLen : first.length = j := by simp [first,Nat.min_eq_left hj.le]
  have htOriginal : t < O.gates.length := ht
  change t < (first ++ rest).length at ht
  change a ∈ ((first ++ rest).getD t deflt).inputs at ha
  by_cases before : t < j
  · have bound : t < first.length := by rwa [leftLen]
    rw [List.getD_append _ _ _ _ bound, List.getD_eq_getElem _ _ bound] at ha
    dsimp only [first] at ha
    rw [List.getElem_take] at ha
    exact back_get back (by omega) ha
  · have bound : t-first.length < rest.length := by
      rw [List.length_append] at ht
      omega
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem _ _ bound] at ha
    dsimp only [rest] at ha
    rw [List.getElem_map, List.getElem_drop] at ha
    have eq : j+1+(t-first.length)=t+1 := by rw [leftLen]; omega
    have old : C.gates[j+1+(t-first.length)]'(by omega) = C.gates[t+1]'(by omega) :=
      congrArg (fun i : Fin C.gates.length => C.gates[i.val]'i.isLt)
        (Fin.ext (a := ⟨j+1+(t-first.length),by omega⟩) (b := ⟨t+1,by omega⟩) eq)
    rw [old] at ha
    change a ∈ (C.gates[t+1]'(by omega)).inputs.map (rewire (n+j) v) at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have bBefore : b < n+(t+1) := back_get back (by omega) hb
    exact rewire_lt hv (by omega) (by omega)

private theorem append_back {n : Nat} {C : Circuit} (back : ReadsBack n C) (a b : Nat)
    (ha : a < n+C.gates.length) (hb : b < n+C.gates.length) :
    ReadsBack n ⟨C.gates ++ [⟨GateOp.or,[a,b]⟩],n+C.gates.length⟩ := by
  intro j hj i hi
  change j < (C.gates ++ [(⟨GateOp.or,[a,b]⟩ : Gate)]).length at hj
  simp only [List.length_append, List.length_singleton] at hj
  by_cases before : j < C.gates.length
  · have same : (C.gates ++ [(⟨GateOp.or,[a,b]⟩ : Gate)]).getD j ⟨.or,[]⟩ = gateAt C j :=
      List.getD_append _ _ _ _ before
    apply back j before i
    rw [← same]
    exact hi
  · have eq : j = C.gates.length := by omega
    subst j
    change i ∈ ((C.gates ++ [(⟨GateOp.or,[a,b]⟩ : Gate)]).getD C.gates.length ⟨.or,[]⟩).inputs at hi
    rw [read_snoc] at hi
    have one : i=a ∨ i=b := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hi
    exact one.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)

private theorem pivot_value {α : Type*} (d : α) (f : GateOp → List α → α)
    {n : Nat} {C : Circuit} (back : ReadsBack n C) (j : Nat) (hj : j < C.gates.length)
    (w : List α) (hw : w.length = n) :
    (replay d f C.gates w).getD (n+j) d = evaluate d f (replay d f C.gates w) C.gates[j] := by
  let pre := replay d f (C.gates.take j) w
  have len : pre.length = n+j := by rw [replay_length, hw, List.length_take, Nat.min_eq_left hj.le]
  rw [← len]
  change (replay d f C.gates w).getD pre.length d = _
  rw [pivot_read d f C j hj w]
  unfold evaluate
  congr 1
  apply List.map_congr_left
  intro i hi
  have earlier := back_get back hj hi
  rw [← len] at earlier
  exact (early_read d f C j w earlier).symm

private theorem bypass_before {α : Type*} (d : α) (f : GateOp → List α → α)
    (n : Nat) (C : Circuit) (j v a : Nat) (hj : j < C.gates.length) (ha : a < n+j)
    (w : List α) (hw : w.length = n) :
    (replay d f (bypass n C j v).gates w).getD a d = (replay d f C.gates w).getD a d := by
  have h : a < (replay d f (C.gates.take j) w).length := by
    rwa [replay_length, hw, List.length_take, Nat.min_eq_left hj.le]
  have op := early_read d f C j w h
  change (replay d f (C.gates.take j ++ (C.gates.drop (j+1)).map (mapGate (n+j) v)) w).getD a d = _
  rw [replay_append, replay_read _ _ _ _ h, op]

private def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

def notCount (C : Circuit) : Nat := C.gates.countP isNot

theorem move {n : Nat} (S : Finset (Fin n)) (C : Circuit) (back : ReadsBack n C)
    (outputOK : C.output < n+C.size) (v : Fin n) (hv : v ∈ S) (j a : Nat)
    (hj : j < C.gates.length) (ha : a < n+j)
    (hGate : C.gates[j] = ⟨.or,[v.val,a]⟩ ∨ C.gates[j] = ⟨.or,[a,v.val]⟩)
    (hEmpty : wireSupport S C a = ∅)
    (hImp : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD a false = true → C.eval (List.ofFn x) = true)
    (hSome : 2 ≤ (wireSupport S C C.output).card) :
    ∃ D : Circuit, ReadsBack n D ∧ D.output < n+D.size ∧ D.size = C.size ∧
      (∀ g ∈ D.gates, (g.op = .or ∧ g.inputs.length = 2) ∨
        ∃ g0 ∈ C.gates, g.op = g0.op ∧ g.inputs.length = g0.inputs.length) ∧
      notCount D = notCount C ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧ score S C < score S D := by
  let O := bypass n C j v.val
  let D : Circuit := ⟨O.gates ++ [⟨.or,[a,O.output]⟩],n+O.gates.length⟩
  have hvk : v.val < n+j := by have := v.isLt; omega
  have sizes : O.gates.length+1=C.gates.length := bypass_length n C j v.val hj
  have validA : a < n+O.gates.length := by omega
  have validOut : O.output < n+O.gates.length :=
    rewire_lt hvk (by omega) (by simpa only [Circuit.size, ← sizes, Nat.add_assoc] using outputOK)
  have outBack : ReadsBack n D := append_back (bypass_back back j v.val hj hvk) a O.output validA validOut
  have forms (g : Gate) (hg : g ∈ D.gates) : (g.op = .or ∧ g.inputs.length=2) ∨
      ∃ g0 ∈ C.gates, g.op = g0.op ∧ g.inputs.length=g0.inputs.length := by
    change g ∈ (C.gates.take j ++ (C.gates.drop (j+1)).map (mapGate (n+j) v.val)) ++
      [⟨.or,[a,O.output]⟩] at hg
    rcases List.mem_append.mp hg with old | last
    · right
      rcases List.mem_append.mp old with early | later
      · exact ⟨g,List.mem_of_mem_take early,rfl,rfl⟩
      · obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp later
        exact ⟨g0,List.mem_of_mem_drop hg0,rfl,by simp [mapGate]⟩
    · obtain rfl := List.mem_singleton.mp last
      exact Or.inl ⟨rfl,rfl⟩
  have number : notCount D = notCount C := by
    have oldNot : [C.gates[j]].countP isNot = 0 := by rcases hGate with h|h <;> rw [h] <;> rfl
    have added : [(⟨.or,[a,O.output]⟩ : Gate)].countP isNot = 0 := rfl
    have mapped : isNot ∘ mapGate (n+j) v.val = isNot := rfl
    calc
      notCount D = (C.gates.take j).countP isNot + (C.gates.drop (j+1)).countP isNot := by
        change ((C.gates.take j ++ (C.gates.drop (j+1)).map (mapGate (n+j) v.val)) ++
          [(⟨.or,[a,O.output]⟩ : Gate)]).countP isNot = _
        simp only [List.countP_append, List.countP_map, mapped, added, Nat.add_zero]
      _ = (((C.gates.take j) ++ [C.gates[j]]) ++ (C.gates.drop (j+1))).countP isNot := by
        simp only [List.countP_append, oldNot, Nat.add_zero]
      _ = notCount C := congrArg (List.countP isNot) (circuit_split C j hj).symm
  refine ⟨D,outBack,by simp [D,Circuit.size], by simp [D,Circuit.size,sizes],forms,number,?_,?_⟩
  · intro x
    let w := List.ofFn x
    have hw : w.length = n := by simp [w]
    have aval : (O.wires w).getD a false = (C.wires w).getD a false :=
      bypass_before false GateOp.eval n C j v.val a hj ha w hw
    have result : D.eval w = ((O.wires w).getD a false || (O.wires w).getD O.output false) := by
      change (replay false GateOp.eval (O.gates ++ [⟨.or,[a,O.output]⟩]) w).getD (n+O.gates.length) false = _
      rw [replay_append]
      have len : (replay false GateOp.eval O.gates w).length = n+O.gates.length := by rw [replay_length,hw]
      rw [← len]
      change ((replay false GateOp.eval O.gates w) ++ [evaluate false GateOp.eval
        (replay false GateOp.eval O.gates w) ⟨.or,[a,O.output]⟩]).getD _ false = _
      rw [read_snoc]
      simp [Circuit.wires, replay, evaluate, GateOp.eval]
    by_cases trueA : (C.wires w).getD a false = true
    · rw [result,aval,trueA,hImp x trueA]
      rfl
    · have falseA : (replay false GateOp.eval C.gates w).getD a false = false := by
        change (C.wires w).getD a false = false
        cases eq : (C.wires w).getD a false
        · rfl
        · exact (trueA eq).elim
      have same : (replay false GateOp.eval C.gates w).getD (n+j) false =
          (replay false GateOp.eval C.gates w).getD v.val false := by
        rw [pivot_value false GateOp.eval back j hj w hw]
        rcases hGate with g|g <;> rw [g] <;>
          simp only [evaluate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
            List.any_nil, id_eq, falseA, Bool.or_false, Bool.false_or]
      obtain ⟨_,_,_,reads⟩ := bypass_replay false GateOp.eval n C j v.val hj hvk w hw same
      have outValue : (O.wires w).getD O.output false = C.eval w := reads C.output outputOK
      rw [result,aval,outValue]
      change ((replay false GateOp.eval C.gates w).getD a false || _) = _
      rw [falseA]
      rfl
  · let w := inputSupport S
    have hw : w.length=n := by simp [w,inputSupport]
    have same : (replay ∅ combineSupport C.gates w).getD (n+j) ∅ =
        (replay ∅ combineSupport C.gates w).getD v.val ∅ := by
      rw [pivot_value ∅ combineSupport back j hj w hw]
      have empty : (replay ∅ combineSupport C.gates w).getD a ∅ = ∅ := hEmpty
      rcases hGate with g|g <;> rw [g] <;>
        simp only [evaluate, combineSupport, List.map_cons, List.map_nil, List.foldr_cons,
          List.foldr_nil, empty, Finset.union_empty, Finset.empty_union]
    have singleton : (replay ∅ combineSupport C.gates w).getD (n+j) ∅ = {v} := by
      rw [same]
      exact (wireSupport_input S C v).trans (ite_eq_left hv)
    obtain ⟨t,oldSum,newSum,reads⟩ := bypass_replay ∅ combineSupport n C j v.val hj hvk w hw same
    let pre := replay ∅ combineSupport (C.gates.take j) w
    have lengthPre : n ≤ pre.length := by rw [replay_length, hw]; omega
    have inputA : (supports S O).getD a ∅ = ∅ :=
      (bypass_before ∅ combineSupport n C j v.val a hj ha w hw).trans hEmpty
    have oldOut : (supports S O).getD O.output ∅ = wireSupport S C C.output := reads C.output outputOK
    have finalSupport : supports S D = pre ++ t ++ [wireSupport S C C.output] := by
      change replay ∅ combineSupport (O.gates ++ [⟨.or,[a,O.output]⟩]) w = _
      rw [replay_append]
      change supports S O ++ [evaluate ∅ combineSupport (supports S O) ⟨.or,[a,O.output]⟩] = _
      have eq : evaluate ∅ combineSupport (supports S O) ⟨.or,[a,O.output]⟩ =
          wireSupport S C C.output := by
        simp only [evaluate, combineSupport, List.map_cons, List.map_nil, List.foldr_cons,
          List.foldr_nil, inputA, oldOut, Finset.union_empty, Finset.empty_union]
      rw [eq, show supports S O = pre ++ t from newSum]
    have fullSupport : supports S C = pre ++ [{v}] ++ t := by
      change replay ∅ combineSupport C.gates w = _
      rw [oldSum,singleton]
    rw [score,score,fullSupport,finalSupport]
    simp only [List.append_assoc, List.drop_append_of_le_length lengthPre, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton]
    omega

end PEqualNP.Outside.L_meta_59565.Push
namespace PEqualNP.Outside.L_meta_59565

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_10788.L11022RestrictSupport
open CircuitHelpers CircuitHelpers.Readers PetersenCutTrace Relation

private theorem singleton_off : ∀ v : Fin 8,
    target (fun i => decide (i = v)) = false := by decide +kernel

theorem peer_implies {gs : List Gate} {o : ℕ} (L : Least 8 target gs o)
    {v : Fin 8} (hv : v ∈ tight) {j a : ℕ} {g : Gate}
    (atJ : gs[j]? = some g) (tag : g.op = .or)
    (ports : g.inputs = [v.val,a] ∨ g.inputs = [a,v.val])
    (only : ∀ q, Reads gs q v.val → q = j)
    (empty : Push.wireSupport tight ⟨gs,o⟩ a = ∅)
    (x : Fin 8 → Bool) (value : vl gs x a = true) :
    target x = true := by
  cases hs : freeEdges x
  · obtain ⟨y,agree,low,high⟩ := free_pivotal v hv x hs
    let x0 := Function.update y v false
    let x1 := Function.update y v true
    let cut : Fin (8+gs.length) := ⟨8+j, by
      have hj := (List.getElem?_eq_some_iff.mp atJ).1
      omega⟩
    let out : Fin (8+gs.length) := ⟨o, Readers.output_valid L⟩
    have val (b : Bool) : vl gs (Function.update y v b) a = true := by
      have eq := Push.wire_eq_of_agree tight (⟨gs,o⟩ : Circuit) x (Function.update y v b) a
        (fun k hk => by
          have ne : k ≠ v := fun he => hk (he.symm ▸ hv)
          rw [Function.update_of_ne ne]
          exact agree k hk)
        (fun k hk => by rw [empty] at hk; simp at hk)
      exact eq.symm.trans value
    have same : vl gs x0 cut.val = vl gs x1 cut.val := by
      change vl gs x0 (8+j) = vl gs x1 (8+j)
      rw [vl_gate gs L.hcl x0 j g atJ, vl_gate gs L.hcl x1 j g atJ,tag]
      rcases ports with p | p <;> rw [p] <;> simp [GateOp.eval,x0,x1,val false,val true]
    have notRaw : out ≠ inputWire gs v := by
      intro eq
      have eo : o = v.val := congrArg Fin.val eq
      let z : Fin 8 → Bool := fun i => decide (i = v)
      have test := L.hev z
      rw [eo,vl_input gs z v.val v.isLt,show target z = false from singleton_off v] at test
      simp [z] at test
    have blocked (i : Fin 8) (hi : x0 i ≠ x1 i) :
        ¬ ReflTransGen (avoid (readEdge gs) cut) (inputWire gs i) out := by
      have iv : i = v := by
        by_contra ne
        exact hi (by simp [x0,x1,Function.update_of_ne ne])
      subst i
      intro chain
      rcases chain.cases_head with he | ⟨dst,first,_⟩
      · exact notRaw he.symm
      · obtain ⟨q,z,atQ,dstVal,used⟩ := first.1
        have qj : q = j := only q ⟨z,atQ,used⟩
        exact first.2.2 (Fin.ext (by simpa [cut,qj] using dstVal))
    have absurd := circuit_cut_agreement L.hcl cut out x0 x1 same blocked
    change vl gs x0 o = vl gs x1 o at absurd
    rw [L.hev,L.hev,show target x0 = false from low,show target x1 = true from high] at absurd
    cases absurd
  · exact freeEdges_imply_target x hs

private theorem target_nonconstant : ∃ x y : Fin 8 → Bool, target x ≠ target y :=
  dep_nc (Readers.dependent 0)

theorem output_has_tight {gs : List Gate} {o : ℕ} (L : Least 8 target gs o) :
    tight ⊆ Push.wireSupport tight ⟨gs,o⟩ o := by
  intro v hv
  by_contra missing
  obtain ⟨x,dep⟩ := target_essential v
  let y := Function.update x v (!x v)
  have eq := Push.wire_eq_of_agree tight (⟨gs,o⟩ : Circuit) x y o
    (fun k hk => by
      have ne : k ≠ v := fun e => hk (e.symm ▸ hv)
      simp [y,Function.update_of_ne ne])
    (fun k hk => by
      have ne : k ≠ v := fun e => missing (e ▸ hk)
      simp [y,Function.update_of_ne ne])
  change vl gs x o = vl gs y o at eq
  rw [L.hev,L.hev] at eq
  exact dep eq.symm

private theorem reads_back (C : Circuit) (clean : CleanL 8 C.gates) : NestedCover.ReadsBack 8 C := by
  intro j hj a ha
  have hit : C.gates[j]? = some (NestedCover.gateAt C j) := by
    rw [NestedCover.gateAt,List.getD_eq_getElem _ _ hj,List.getElem?_eq_getElem hj]
  exact (clean j _ hit).lt a ha

private theorem clean_from_forms (C D : Circuit) (clean : CleanL 8 C.gates)
    (back : NestedCover.ReadsBack 8 D)
    (forms : ∀ g ∈ D.gates, (g.op = .or ∧ g.inputs.length = 2) ∨
      ∃ g0 ∈ C.gates, g.op = g0.op ∧ g.inputs.length = g0.inputs.length) :
    CleanL 8 D.gates := by
  intro j g hit
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have eqGate : NestedCover.gateAt D j = g := by
    rw [NestedCover.gateAt,List.getD_eq_getElem _ _ hj,eq]
  have earlier (a : ℕ) (ha : a ∈ g.inputs) : a < 8+j :=
    back j hj a (eqGate.symm ▸ ha)
  have gmem : g ∈ D.gates := by
    rw [← eq]
    exact List.getElem_mem hj
  have arities : (g.op = .not ∧ g.inputs.length=1) ∨
      ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length=2) := by
    rcases forms g gmem with direct | ⟨old,mem,op,len⟩
    · exact Or.inr ⟨Or.inr direct.1,direct.2⟩
    · obtain ⟨k,hk,oldEq⟩ := List.mem_iff_getElem.mp mem
      have hitOld : C.gates[k]? = some old := by rw [List.getElem?_eq_getElem hk,oldEq]
      rcases clean k old hitOld with ⟨notOp,a,_,inputs⟩ | ⟨bin,a,b,_,_,inputs⟩
      · exact Or.inl ⟨op.trans notOp,by simp [len,inputs]⟩
      · exact Or.inr ⟨op ▸ bin,by simp [len,inputs]⟩
  rcases arities with ⟨notOp,h⟩ | ⟨bin,h⟩
  · cases eq : g.inputs with
    | nil => simp [eq] at h
    | cons a tail =>
      have ht : tail = [] := List.length_eq_zero_iff.mp (by simpa [eq] using h)
      have ports : g.inputs = [a] := by simp [eq, ht]
      exact Or.inl ⟨notOp,a,earlier a (by simp [ports]),ports⟩
  · obtain ⟨a,b,eq⟩ := List.length_eq_two.mp h
    exact Or.inr ⟨bin,a,b,earlier a (by simp [eq]),earlier b (by simp [eq]),eq⟩

theorem raise_score (C : Circuit) (L : Least 8 target C.gates C.output) (cap : C.size ≤ 14)
    (lower : Readers.CofactorLower) :
    ∃ D : Circuit, Least 8 target D.gates D.output ∧ D.size = C.size ∧ Push.score tight C < Push.score tight D := by
  classical
  let hits (j : ℕ) := ∃ v ∈ tight, Reads C.gates j v.val
  have hex : ∃ j, hits j := by
    obtain ⟨j,read,_⟩ := Readers.unique_reader L lower cap 0 (by decide)
    exact ⟨j,0,by decide,read⟩
  let j := Nat.find hex
  obtain ⟨v,hv,read⟩ := Nat.find_spec hex
  change Reads C.gates j v.val at read
  obtain ⟨r,g,a,atR,tag,ane,ports,onlyR⟩ := Readers.classify L lower cap v hv
  have jr : j = r := onlyR j read
  have atJ : C.gates[j]? = some g := by simpa [jr] using atR
  have only (k : ℕ) (hk : Reads C.gates k v.val) : k = j := (onlyR k hk).trans jr.symm
  obtain ⟨hj,asGate⟩ := List.getElem?_eq_some_iff.mp atJ
  have aIn : a ∈ g.inputs := by rcases ports with p | p <;> simp [p]
  have aEarly : a < 8+j := (L.hcl _ _ atJ).lt _ aIn
  have free (w : Fin 8) (hw : w ∈ tight) : a ≠ w.val := by
    intro eq
    have distinct : v ≠ w := fun e => ane (eq.trans (congrArg Fin.val e).symm)
    exact Readers.no_shared_reader L lower cap v w hv hw distinct read ⟨g,atJ,eq ▸ aIn⟩
  have before : ∀ h ∈ C.gates.take j, ∀ i ∈ h.inputs, ∀ w ∈ tight, i ≠ w.val := by
    intro z hz i hi w hw eq
    obtain ⟨k,hk,atK⟩ := List.mem_iff_getElem.mp hz
    have early : k < j := by
      have le : (C.gates.take j).length ≤ j := by simp
      omega
    have hit : (C.gates.take j)[k]? = some z := by rw [List.getElem?_eq_getElem hk,atK]
    have was : C.gates[k]? = some z := by simpa [List.getElem?_take,early] using hit
    have witness : hits k := ⟨w,hw,z,was,eq ▸ hi⟩
    exact (Nat.not_le_of_gt early) (Nat.find_min' hex witness)
  have empty := Push.empty_before tight C hj.le aEarly free before
  have shape : C.gates[j] = ⟨.or,[v.val,a]⟩ ∨ C.gates[j] = ⟨.or,[a,v.val]⟩ := by
    rw [asGate]
    cases g
    rcases ports with p | p
    · left
      congr
    · right
      congr
  have implies (x : Fin 8 → Bool) :
      (C.wires (List.ofFn x)).getD a false = true → C.eval (List.ofFn x) = true := by
    intro val
    change vl C.gates x C.output = true
    rw [L.hev]
    exact peer_implies L hv atJ tag ports only empty x val
  have sup := Finset.card_le_card (output_has_tight L)
  change tight.card ≤ (Push.wireSupport tight C C.output).card at sup
  have outputLarge : 2 ≤ (Push.wireSupport tight C C.output).card := by
    have h : tight.card = 4 := by decide
    omega
  obtain ⟨D,back,_,size,forms,_,equiv,score⟩ :=
    Push.move tight C (reads_back C L.hcl) (Readers.output_valid L) v hv j a hj aEarly shape empty implies outputLarge
  have clean := clean_from_forms C D L.hcl back forms
  have computes (x : Fin 8 → Bool) : vl D.gates x D.output = target x := (equiv x).trans (L.hev x)
  have min (gs : List Gate) (o : ℕ) (hgs : CleanL 8 gs)
      (hf : ∀ x : Fin 8 → Bool, vl gs x o = target x) : D.gates.length ≤ gs.length := by
    change D.gates.length = C.gates.length at size
    rw [size]
    exact L.hmin gs o hgs hf
  exact ⟨D,⟨clean,computes,min⟩,size,score⟩

theorem target_lower_fifteen {s : ℕ} (fit : HasCircuitSize 8 target s) : 15 ≤ s := by
  classical
  by_contra! small
  let feasible (d : ℕ) : Prop :=
    ∃ C : Circuit, Least 8 target C.gates C.output ∧ C.size ≤ 14 ∧ d = 112 - Push.score tight C
  have hex : ∃ d, feasible d := by
    obtain ⟨gs,o,least,budget⟩ := exists_least 8 target s target_nonconstant fit
    let C : Circuit := ⟨gs,o⟩
    have cap : C.size ≤ 14 := by change gs.length ≤ 14; omega
    exact ⟨_,C,least,cap,rfl⟩
  obtain ⟨C,least,cap,score⟩ := Nat.find_spec hex
  obtain ⟨D,next,sz,gain⟩ := raise_score C least cap pin_lower
  have capD : D.size ≤ 14 := sz.trans_le cap
  have bound : Push.score tight D ≤ 112 := by
    exact (Push.score_le_size tight D).trans (Nat.mul_le_mul_left 8 capD)
  have minimal : Nat.find hex ≤ 112 - Push.score tight D :=
    Nat.find_min' hex ⟨D,next,capD,rfl⟩
  omega

end PEqualNP.Outside.L_meta_59565

#print axioms PEqualNP.Outside.L_meta_59565.target_lower_fifteen
#print axioms PEqualNP.Outside.L_meta_59565.monoWitness_eval
