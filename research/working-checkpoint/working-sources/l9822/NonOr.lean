import PEqualNP.Outside.L_meta_10788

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
