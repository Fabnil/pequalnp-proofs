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
