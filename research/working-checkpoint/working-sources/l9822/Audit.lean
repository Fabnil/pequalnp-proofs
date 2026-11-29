import PEqualNP.Defs
import PEqualNP.Outside.L_meta_10788
import PEqualNP.Outside.L_meta_10832

namespace PEqualNP.Outside.L_meta_9822

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_10788.L11022RestrictSupport
open CircuitHelpers CircuitHelpers.Readers CircuitHelpers.PermInputs

def target (x : Fin 10 → Bool) : Bool :=
  (x 1 && x 2) || (x 3 && x 4) || (x 0 && x 4) || (x 0 && x 5) ||
  (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 8) || (x 4 && x 9) ||
  (x 5 && x 7) || (x 7 && x 9) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 8)

def pinned (v : Fin 10) (b : Bool) (x : Fin 10 → Bool) : Bool :=
  target (Function.update x v b)

def pairInputs : Finset (Fin 10) := {1, 2}

def donor (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 4) || (x 1 && x 5) || (x 0 && x 6) || (x 1 && x 6) ||
  (x 2 && x 6) || (x 0 && x 7) || (x 3 && x 7) || (x 5 && x 7) ||
  (x 1 && x 8) || (x 3 && x 8) || (x 4 && x 8)

private def order1 : Fin 10 → Fin 9 := ![4, 0, 2, 3, 8, 0, 5, 6, 7, 1]
private def order2 : Fin 10 → Fin 9 := ![3, 2, 0, 4, 8, 7, 6, 5, 0, 1]

set_option maxRecDepth 26000 in
private theorem pin1_eq : (fun x : Fin 9 → Bool => pinned 1 false (x ∘ order1)) = donor := by
  funext x
  revert x
  decide +kernel

set_option maxRecDepth 26000 in
private theorem pin2_eq : (fun x : Fin 9 → Bool => pinned 2 false (x ∘ order2)) = donor := by
  funext x
  revert x
  decide +kernel

theorem zero_lower (p : Fin 10) (hp : p ∈ pairInputs) {s : ℕ}
    (fit : HasCircuitSize 10 (pinned p false) s) : 15 ≤ s := by
  rcases (show p = 1 ∨ p = 2 by simpa [pairInputs] using hp) with rfl | rfl
  · have h := relabel_size order1 _ s fit
    rw [pin1_eq] at h
    exact PEqualNP.Outside.L_meta_10832 s h
  · have h := relabel_size order2 _ s fit
    rw [pin2_eq] at h
    exact PEqualNP.Outside.L_meta_10832 s h

private def neighbors : Fin 10 → Fin 10 := ![4, 2, 1, 4, 3, 0, 1, 2, 3, 4]

set_option maxRecDepth 13000 in
theorem essential (p : Fin 10) : Dep target p := by
  refine ⟨fun j => decide (j = neighbors p), ?_⟩
  revert p
  decide +kernel

theorem nonconstant_cofactor (p : Fin 10) (b : Bool) :
    ∃ x y : Fin 10 → Bool, pinned p b x ≠ pinned p b y := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  revert p b
  decide +kernel

theorem no_three {gs : List Gate}
    (size : gs.length ≤ 17) (p : Fin 10) (hp : p ∈ pairInputs) :
    ¬ Drop target p false 3 gs.length := by
  rintro ⟨k, saved, fit⟩
  have bound := zero_lower p hp fit
  omega

theorem lower_sixteen {s : ℕ} (fit : HasCircuitSize 10 target s) : 16 ≤ s := by
  obtain ⟨gs, out, least, size⟩ := exists_least 10 target s (dep_nc (essential 1)) fit
  obtain ⟨p, read⟩ := least.dep_read 1 (essential 1) (nonconstant_cofactor 1)
  have saves := least.save 1 false (nonconstant_cofactor 1 false) {p} (by
    intro q hq
    obtain rfl : q = p := Finset.mem_singleton.mp hq
    exact rc_input false read)
  obtain ⟨k, saved, smaller⟩ := saves
  have bound := zero_lower 1 (by decide) smaller
  simp at saved
  omega

theorem sole_or_at_sixteen {gs : List Gate} {out : ℕ} (least : Least 10 target gs out)
    (size : gs.length ≤ 16) (p : Fin 10) (hp : p ∈ pairInputs) :
    ∃ j g a, gs[j]? = some g ∧ g.op = .or ∧ a ≠ p.val ∧
      (g.inputs = [p.val, a] ∨ g.inputs = [a, p.val]) ∧
      ∀ r, Reads gs r p → r = j := by
  have cannot : ¬ Drop target p false 2 gs.length := by
    rintro ⟨k, saved, cut⟩
    have bound := zero_lower p hp cut
    omega
  have nc := nonconstant_cofactor p false
  obtain ⟨j, g, atJ, raw⟩ := least.dep_read p (essential p) (nonconstant_cofactor p)
  have read : Reads gs j p := ⟨g, atJ, raw⟩
  have unique (r : ℕ) (hr : Reads gs r p) : r = j := by
    by_contra ne
    exact cannot (least.save2 p false nc r j ne (rc_input false hr) (rc_input false read))
  have gateOr : g.op = .or := by
    by_contra notOr
    have annihilate : g.op = .not ∨ false = fixBit g := by
      rcases least.hcl j g atJ with ⟨op, _⟩ | ⟨op, _⟩
      · exact Or.inl op
      · rcases op with op | op
        · exact Or.inr (by simp [op, fixBit])
        · exact (notOr op).elim
    have con := isC_reader least.hcl p j g atJ raw false annihilate
    obtain ⟨k, later, _, pays⟩ := least.next p false nc j (reads_len read) con
    exact cannot (least.save2 p false nc j k (ne_of_lt later) (rc_input false read) pays)
  rcases gate_cases gs least.hcl j g atJ p.val raw with neg | ⟨a, ports, formula⟩
  · rw [gateOr] at neg
    cases neg.1
  · refine ⟨j, g, a, atJ, gateOr, ?_, ports, unique⟩
    intro eq
    apply least.no_alias (dep_nc (essential p)) j (reads_len read) p.val (by have := p.isLt; omega)
    intro x
    rcases formula with andGate | orGate
    · rw [gateOr] at andGate
      cases andGate.1
    · simpa [eq] using orGate.2 x

end PEqualNP.Outside.L_meta_9822

namespace PEqualNP.Outside.L_meta_9822.NonOr

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_10788.L11022RestrictSupport
open CircuitHelpers CircuitHelpers.Readers

variable {n : Nat} {f : (Fin (n+1) → Bool) → Bool} {gs : List Gate} {o : Nat}

theorem constant_reader_shape (L : Least (n+1) f gs o) (i : Fin (n+1))
    (nc : ∃ x y, f (Function.update x i false) ≠ f (Function.update y i false))
    (noDrop : ¬ Drop f i false 3 gs.length) (p : Nat) (first : Reads gs p i)
    {c : Bool} (hc : stF n gs i false (n+1+p) = Stat.const c) :
    (∀ r, Reads gs r i → r = p) ∧
    ∃ (q : Nat) (h : Gate), p < q ∧ gs[q]? = some h ∧ n+1+p ∈ h.inputs ∧
      h.op = (if c then GateOp.and else GateOp.or) ∧
      ∀ r, Reads gs r (n+1+p) → r = q := by
  have constant : IsC n gs i false (n+1+p) := ⟨c,hc⟩
  obtain ⟨q, hpq, hreadQ, chargeQ⟩ := L.next i false nc p (reads_len first) constant
  have soleRaw (r : Nat) (h : Reads gs r i) : r = p := by
    by_contra hne
    exact noDrop (L.third i false nc p r (Ne.symm hne) first h constant)
  have chargeP := rc_input false first
  have soleGate (r : Nat) (read : Reads gs r (n+1+p)) : r = q := by
    by_contra hne
    have hpr := reads_lt L.hcl read
    exact noDrop (L.save3 i false nc p q r hpq.ne (by omega) (Ne.symm hne)
      chargeP chargeQ (rc_of_reads read constant))
  obtain ⟨h,atQ,usedQ⟩ := hreadQ
  have notConstQ (bad : IsC n gs i false (n+1+q)) : False := by
    obtain ⟨r,hqr,_,chargeR⟩ := L.next i false nc q (reads_len ⟨h,atQ,usedQ⟩) bad
    exact noDrop (L.save3 i false nc p q r hpq.ne (hpq.trans hqr).ne hqr.ne
      chargeP chargeQ chargeR)
  refine ⟨soleRaw,q,h,hpq,atQ,usedQ,?_,soleGate⟩
  rcases gate_cases gs L.hcl q h atQ (n+1+p) usedQ with ⟨_,args,_⟩ | ⟨_,_,hop⟩
  · exact (notConstQ (st_allconst n gs L.hcl i false q h atQ (fun a ha => by
      have eq : a = n+1+p := by simpa only [args,List.mem_singleton] using ha
      exact eq.symm ▸ constant))).elim
  · rcases hop with ⟨andTag,_⟩ | ⟨orTag,_⟩
    · cases c
      · exact (notConstQ (const_read n gs L.hcl i false q h atQ (n+1+p) usedQ
          (by simpa [fixBit,andTag] using hc))).elim
      · exact andTag
    · cases c
      · exact orTag
      · exact (notConstQ (const_read n gs L.hcl i false q h atQ (n+1+p) usedQ
          (by simpa [fixBit,orTag] using hc))).elim

theorem pin_reader_stat (L : Least (n+1) f gs o) (i : Fin (n+1)) (p : Nat)
    (g : Gate) (atP : gs[p]? = some g) (readP : (i : Nat) ∈ g.inputs)
    (tag : g.op = GateOp.and ∨ g.op = GateOp.not) :
    stF n gs i false (n+1+p) =
      Stat.const (match g.op with | .not => true | _ => false) := by
  have pin : g.op = GateOp.not ∨ false = fixBit g := by
    rcases tag with hand | hnot
    · exact Or.inr (by simp [fixBit,hand])
    · exact Or.inl hnot
  obtain ⟨c,hc⟩ := isC_reader L.hcl i p g atP readP false pin
  let x : Fin n → Bool := fun _ => false
  have value := st_val_const n gs L.hcl i false (n+1+p) c hc x
  have atInput : vl gs (ins i false x) i = false :=
    st_val_const n gs L.hcl i false i false (stF_self n gs i false) x
  have correct : c = (match g.op with | .not => true | _ => false) := by
    rcases gate_cases gs L.hcl p g atP i readP with ⟨hnot,_,eval⟩ | ⟨a,_,⟨hand,eval⟩ | ⟨hor,_⟩⟩
    · rw [eval,atInput] at value
      simpa [hnot] using value.symm
    · rw [eval,atInput] at value
      simpa [hand] using value.symm
    · rcases tag with hand | hnot
      · cases hor.symm.trans hand
      · cases hor.symm.trans hnot
  rw [hc,correct]

theorem reader_shape (L : Least (n+1) f gs o) (i : Fin (n+1))
    (nc : ∃ x y, f (Function.update x i false) ≠ f (Function.update y i false))
    (noDrop : ¬ Drop f i false 3 gs.length) (p : Nat) (g : Gate)
    (atP : gs[p]? = some g) (readP : (i : Nat) ∈ g.inputs)
    (tag : g.op = GateOp.and ∨ g.op = GateOp.not) :
    (∀ r, Reads gs r i → r = p) ∧
    ∃ (q : Nat) (h : Gate), p < q ∧ gs[q]? = some h ∧ n+1+p ∈ h.inputs ∧
      h.op = (match g.op with | .and => GateOp.or | _ => GateOp.and) ∧
      ∀ r, Reads gs r (n+1+p) → r = q := by
  have result := constant_reader_shape L i nc noDrop p ⟨g,atP,readP⟩
    (pin_reader_stat L i p g atP readP tag)
  rcases tag with hand | hnot
  · simpa [hand] using result
  · simpa [hnot] using result

end PEqualNP.Outside.L_meta_9822.NonOr
namespace PEqualNP.Outside.L_meta_9822

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [4, 5]⟩,
  ⟨.and, [0, 10]⟩,
  ⟨.or, [2, 6]⟩,
  ⟨.and, [1, 12]⟩,
  ⟨.or, [4, 8]⟩,
  ⟨.and, [3, 14]⟩,
  ⟨.or, [2, 5]⟩,
  ⟨.or, [16, 9]⟩,
  ⟨.and, [7, 17]⟩,
  ⟨.or, [6, 5]⟩,
  ⟨.and, [8, 19]⟩,
  ⟨.or, [4, 6]⟩,
  ⟨.and, [9, 21]⟩,
  ⟨.or, [11, 13]⟩,
  ⟨.or, [23, 15]⟩,
  ⟨.or, [24, 18]⟩,
  ⟨.or, [25, 20]⟩,
  ⟨.or, [26, 22]⟩], 27⟩

theorem witness_size : witness.size = 18 := rfl

theorem witness_basis : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxHeartbeats 500000 in
theorem witness_eval : ∀ x : Fin 10 → Bool, witness.eval (List.ofFn x) = target x := by
  intro x
  have bits : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9] := rfl
  rw [bits]
  simp [witness, Circuit.eval, Circuit.wires, List.getD, GateOp.eval, target,
    Bool.and_or_distrib_left]
  ac_rfl

end PEqualNP.Outside.L_meta_9822
namespace PEqualNP.Outside.L_meta_9822

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_10788.L11022RestrictSupport
open CircuitHelpers CircuitHelpers.Readers PetersenCutTrace Relation

private def pivot1 (a : Fin 10) (b : Bool) (i : Fin 10) : Bool :=
  let z : Fin 10 := if (b = true ∧ a = 7) ∨ (b = false ∧ a = 2) then 6 else 2
  decide (i = z ∨ (b = true ∧ i = a))

private def pivot2 (a : Fin 10) (b : Bool) (i : Fin 10) : Bool :=
  let z : Fin 10 := if (b = true ∧ a = 6) ∨ (b = false ∧ a = 1) then 7 else 1
  decide (i = z ∨ (b = true ∧ i = a))

private theorem checkPivot1 : ∀ (a : Fin 10) (b : Bool), a ≠ 1 →
    pivot1 a b a = b ∧ pinned 1 false (pivot1 a b) = false ∧
      pinned 1 true (pivot1 a b) = true := by decide +kernel

private theorem checkPivot2 : ∀ (a : Fin 10) (b : Bool), a ≠ 2 →
    pivot2 a b a = b ∧ pinned 2 false (pivot2 a b) = false ∧
      pinned 2 true (pivot2 a b) = true := by decide +kernel

theorem pivot_with_peer (p : Fin 10) (hp : p ∈ pairInputs)
    (a : Fin 10) (ne : a ≠ p) (b : Bool) :
    ∃ x, x a = b ∧ pinned p false x = false ∧ pinned p true x = true := by
  rcases (show p = 1 ∨ p = 2 by simpa [pairInputs] using hp) with rfl | rfl
  · exact ⟨pivot1 a b, checkPivot1 a b ne⟩
  · exact ⟨pivot2 a b, checkPivot2 a b ne⟩

private theorem output_valid {gs : List Gate} {out : ℕ} (least : Least 10 target gs out) :
    out < 10 + gs.length := by
  by_contra! outside
  obtain ⟨x, y, diff⟩ := dep_nc (essential 1)
  exact diff ((least.hev x).symm.trans ((vl_beyond gs x out outside).trans
    ((vl_beyond gs y out outside).symm.trans (least.hev y))))

private theorem sole_cut {gs : List Gate} {out j : ℕ} {p : Fin 10} {g : Gate}
    (least : Least 10 target gs out) (atJ : gs[j]? = some g)
    (only : ∀ r, Reads gs r p → r = j)
    (x : Fin 10 → Bool)
    (eq : vl gs (Function.update x p false) (10+j) = vl gs (Function.update x p true) (10+j)) :
    pinned p false x = pinned p true x := by
  let lo := Function.update x p false
  let hi := Function.update x p true
  let cut : Fin (10+gs.length) := ⟨10+j, by
    have := (List.getElem?_eq_some_iff.mp atJ).1
    omega⟩
  let output : Fin (10+gs.length) := ⟨out, output_valid least⟩
  have notRaw : output ≠ inputWire gs p := by
    intro hit
    have e : out = p.val := congrArg Fin.val hit
    obtain ⟨a,b,diff⟩ := nonconstant_cofactor p false
    apply diff
    change target (Function.update a p false) = target (Function.update b p false)
    rw [← least.hev, ← least.hev, e, vl_input gs _ _ p.isLt, vl_input gs _ _ p.isLt]
    simp
  have blocked (v : Fin 10) (different : lo v ≠ hi v) :
      ¬ ReflTransGen (avoid (readEdge gs) cut) (inputWire gs v) output := by
    have vp : v = p := by
      by_contra ne
      exact different (by simp [lo, hi, Function.update_of_ne ne])
    subst v
    intro path
    rcases path.cases_head with e | ⟨dst, first, _⟩
    · exact notRaw e.symm
    · obtain ⟨r, h, atR, dstVal, read⟩ := first.1
      have rj := only r ⟨h, atR, read⟩
      exact first.2.2 (Fin.ext (by simpa [cut, rj] using dstVal))
  have same := circuit_cut_agreement least.hcl cut output lo hi eq blocked
  change vl gs lo out = vl gs hi out at same
  rw [least.hev, least.hev] at same
  exact same

theorem sole_binary_peer_not_raw {gs : List Gate} {out j a : ℕ} {p : Fin 10} {g : Gate}
    (least : Least 10 target gs out) (hp : p ∈ pairInputs)
    (atJ : gs[j]? = some g) (op : g.op = .or ∨ g.op = .and) (ne : a ≠ p.val)
    (ports : g.inputs = [p.val,a] ∨ g.inputs = [a,p.val])
    (only : ∀ r, Reads gs r p → r = j) : 10 ≤ a := by
  by_contra! raw
  let w : Fin 10 := ⟨a, raw⟩
  have apart : w ≠ p := fun e => ne (congrArg Fin.val e)
  have signal (x : Fin 10 → Bool) (b : Bool) (b' : Bool) (h : x w = b) :
      vl gs (Function.update x p b') a = b := by
    rw [vl_input gs _ _ raw]
    change Function.update x p b' w = b
    rw [Function.update_of_ne apart, h]
  rcases op with orOp | andOp
  · obtain ⟨x, bit, lo, hi⟩ := pivot_with_peer p hp w apart true
    have same : vl gs (Function.update x p false) (10+j) =
        vl gs (Function.update x p true) (10+j) := by
      rw [vl_gate gs least.hcl _ j g atJ, vl_gate gs least.hcl _ j g atJ, orOp]
      rcases ports with eq | eq <;>
        simp [eq, GateOp.eval, signal x true false bit, signal x true true bit]
    have bad := sole_cut least atJ only x same
    rw [lo,hi] at bad
    cases bad
  · obtain ⟨x, bit, lo, hi⟩ := pivot_with_peer p hp w apart false
    have same : vl gs (Function.update x p false) (10+j) =
        vl gs (Function.update x p true) (10+j) := by
      rw [vl_gate gs least.hcl _ j g atJ, vl_gate gs least.hcl _ j g atJ, andOp]
      rcases ports with eq | eq <;>
        simp [eq, GateOp.eval, signal x false false bit, signal x false true bit]
    have bad := sole_cut least atJ only x same
    rw [lo,hi] at bad
    cases bad

theorem computed_peers_at_sixteen {gs : List Gate} {out : ℕ} (least : Least 10 target gs out)
    (size : gs.length ≤ 16) (p : Fin 10) (hp : p ∈ pairInputs) :
    ∃ j g a, gs[j]? = some g ∧ g.op = .or ∧ 10 ≤ a ∧
      (g.inputs = [p.val, a] ∨ g.inputs = [a, p.val]) ∧
      ∀ r, Reads gs r p → r = j := by
  obtain ⟨j,g,a,atJ,tag,ne,args,only⟩ := sole_or_at_sixteen least size p hp
  exact ⟨j,g,a,atJ,tag,sole_binary_peer_not_raw least hp atJ (Or.inl tag) ne args only,args,only⟩

theorem non_or_at_seventeen {gs : List Gate} {out j : ℕ} {p : Fin 10} {g : Gate}
    (least : Least 10 target gs out) (size : gs.length ≤ 17) (hp : p ∈ pairInputs)
    (atJ : gs[j]? = some g) (read : p.val ∈ g.inputs) (tag : g.op = .and ∨ g.op = .not) :
    (∀ r, Reads gs r p → r = j) ∧
      ∃ q h, j < q ∧ gs[q]? = some h ∧ 10+j ∈ h.inputs ∧
        h.op = (match g.op with | .and => GateOp.or | _ => GateOp.and) ∧
        ∀ r, Reads gs r (10+j) → r = q :=
  NonOr.reader_shape least p (nonconstant_cofactor p false) (no_three size p hp) j g atJ read tag

end PEqualNP.Outside.L_meta_9822

#print axioms PEqualNP.Outside.L_meta_9822.lower_sixteen
#print axioms PEqualNP.Outside.L_meta_9822.computed_peers_at_sixteen
#print axioms PEqualNP.Outside.L_meta_9822.non_or_at_seventeen
#print axioms PEqualNP.Outside.L_meta_9822.witness_eval
