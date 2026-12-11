import Mathlib
import PEqualNP.Defs.ProofComplexity

namespace XorPebbleResolution

open PEqualNP.ProofComplexity

def raw (v : V) (coordinate sign : Bool) : Literal (V × Bool) := ((v, coordinate), sign)

def positivePair [DecidableEq V] (v : V) (sign : Bool) : Clause (V × Bool) :=
  {raw v true sign, raw v false sign}

def negativePair [DecidableEq V] (v : V) (sign : Bool) : Clause (V × Bool) :=
  {raw v true (!sign), raw v false sign}

abbrev ResolventEither [DecidableEq W] (C D R : Clause W) : Prop :=
  IsResolvent C D R ∨ IsResolvent D C R

private theorem resolve_insert [DecidableEq W] (v : W) (sign : Bool) (C D : Clause W)
    (hc : (v, !sign) ∉ C) (hd : (v, sign) ∉ D) :
    ResolventEither (insert (v, !sign) C) (insert (v, sign) D) (C ∪ D) := by
  cases sign <;> simp only [Bool.not_false, Bool.not_true] at hc ⊢
  · exact Or.inl ⟨v, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, by
      rw [Finset.erase_insert hc, Finset.erase_insert hd]⟩
  · exact Or.inr ⟨v, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, by
      rw [Finset.erase_insert hd, Finset.erase_insert hc, Finset.union_comm]⟩

theorem strip_partner [DecidableEq V] (C D : Clause (V × Bool)) (v : V) (sign : Bool)
    (hc : raw v true (!sign) ∉ C) (hd : raw v true sign ∉ D) :
    ResolventEither (C ∪ negativePair v sign) (D ∪ positivePair v sign)
      ((C ∪ D) ∪ {raw v false sign}) := by
  have hc' : raw v true (!sign) ∉ C ∪ {raw v false sign} := by
    simp only [Finset.mem_union, not_or]
    exact ⟨hc, by simp [raw]⟩
  have hd' : raw v true sign ∉ D ∪ {raw v false sign} := by
    simp only [Finset.mem_union, not_or]
    exact ⟨hd, by simp [raw]⟩
  have h := resolve_insert (v, true) sign (C ∪ {raw v false sign})
    (D ∪ {raw v false sign}) hc' hd'
  simpa [positivePair, negativePair, raw, Finset.union_insert, Finset.union_assoc,
    Finset.union_left_comm, Finset.union_comm] using h

theorem strip_two_parents [DecidableEq V] (head guardU guardW : Clause (V × Bool))
    (u w : V) (s t : Bool) (huw : u ≠ w)
    (hHeadU : raw u true (!s) ∉ head) (hHeadW : raw w true (!t) ∉ head)
    (hGuardU : raw u true s ∉ guardU) (hCross : raw w true (!t) ∉ guardU)
    (hGuardW : raw w true t ∉ guardW) :
    let M := ((head ∪ negativePair w t) ∪ guardU) ∪ {raw u false s}
    let R := (((head ∪ guardU) ∪ {raw u false s}) ∪ guardW) ∪ {raw w false t}
    ResolventEither ((head ∪ negativePair w t) ∪ negativePair u s)
      (guardU ∪ positivePair u s) M ∧
    ResolventEither M (guardW ∪ positivePair w t) R := by
  constructor
  · apply strip_partner
    · simp only [Finset.mem_union, not_or]
      exact ⟨hHeadU, by simp [negativePair, raw, huw]⟩
    · exact hGuardU
  · have hm : raw w true (!t) ∉ (head ∪ guardU) ∪ {raw u false s} := by
      simp only [Finset.mem_union, not_or]
      exact ⟨⟨hHeadW, hCross⟩, by simp [raw]⟩
    have h := strip_partner ((head ∪ guardU) ∪ {raw u false s}) guardW w t hm hGuardW
    simpa [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using h

theorem append_resolvent [DecidableEq W] {F : Set (Clause W)} {π : List (Clause W)}
    {C D R : Clause W} (hπ : IsDerivation F π) (hc : C ∈ π) (hd : D ∈ π)
    (h : ResolventEither C D R) : IsDerivation F (R :: π) := by
  rcases h with h | h
  · exact .res hπ hc hd h
  · exact .res hπ hd hc h

theorem cancel_literal [DecidableEq W] (C : Clause W) (v : W)
    (hp : (v, true) ∉ C) (hn : (v, false) ∉ C) :
    IsResolvent (C ∪ {(v, true)}) (C ∪ {(v, false)}) C := by
  rw [Finset.union_singleton, Finset.union_singleton]
  refine ⟨v, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, ?_⟩
  rw [Finset.erase_insert hp, Finset.erase_insert hn, Finset.union_idempotent]

theorem derive_head_from_four [DecidableEq V] {F : Set (Clause (V × Bool))}
    {π : List (Clause (V × Bool))} (hπ : IsDerivation F π)
    (C : Clause (V × Bool)) (u w : V) (huw : u ≠ w)
    (hu : ∀ s, raw u false s ∉ C) (hw : ∀ s, raw w false s ∉ C)
    (hfour : ∀ s t : Bool, (C ∪ {raw u false s}) ∪ {raw w false t} ∈ π) :
    IsDerivation F (C :: (C ∪ {raw w false false}) :: (C ∪ {raw w false true}) :: π) := by
  let B (t : Bool) := C ∪ {raw w false t}
  have reduced (t : Bool) : IsResolvent ((C ∪ {raw u false true}) ∪ {raw w false t})
      ((C ∪ {raw u false false}) ∪ {raw w false t}) (B t) := by
    have hp : ((u, false), true) ∉ B t := by
      simp only [B, Finset.mem_union, not_or]
      exact ⟨hu true, by simp [raw, huw]⟩
    have hn : ((u, false), false) ∉ B t := by
      simp only [B, Finset.mem_union, not_or]
      exact ⟨hu false, by simp [raw, huw]⟩
    simpa only [B, raw, Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using
      cancel_literal (B t) (u, false) hp hn
  have h₁ : IsDerivation F (B true :: π) := .res hπ (hfour true true) (hfour false true) (reduced true)
  have h₂ : IsDerivation F (B false :: B true :: π) :=
    .res h₁ (List.mem_cons_of_mem _ (hfour true false))
      (List.mem_cons_of_mem _ (hfour false false)) (reduced false)
  have hbt : B true ∈ B false :: B true :: π := List.mem_cons_of_mem _ List.mem_cons_self
  have hbf : B false ∈ B false :: B true :: π := List.mem_cons_self
  exact .res h₂ hbt hbf (cancel_literal C (w, false) (hw true) (hw false))

#print axioms strip_partner
#print axioms strip_two_parents
#print axioms append_resolvent
#print axioms cancel_literal
#print axioms derive_head_from_four

end XorPebbleResolution
