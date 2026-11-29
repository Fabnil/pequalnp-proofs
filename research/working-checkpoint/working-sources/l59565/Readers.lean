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
