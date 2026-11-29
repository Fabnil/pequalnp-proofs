import InternalNotMatchingLowerBound

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

private theorem induction_on_layer {I : Type} {d : ℕ} (layer : I → Fin d) (P : I → Prop)
    (step : ∀ g, (∀ u, layer u < layer g → P u) → P g) : ∀ g, P g := by
  intro g
  refine (measure (fun u : I => (layer u).val)).wf.induction (C := P) g ?_
  exact fun u ih => step u (fun v lower => ih v lower)

/-- Record one true-bit count per layer. Equal counts determine all bits
along the chain, since every layer decreases while earlier layers agree. -/
theorem exists_equal_adjacent_layer_states {I : Type} [Fintype I] {d r : ℕ}
    (layer : I → Fin d) (states : Fin (r+1) → I → Bool) (cap : Fin d → ℕ)
    (bounded : ∀ i, (Finset.univ.filter (fun g => layer g = i)).card ≤ cap i)
    (descending : ∀ a b, a ≤ b → ∀ i, (∀ g, layer g < i → states a g = states b g) →
      ∀ g, layer g = i → states b g ≤ states a g)
    (enough : (∏ i, (cap i+1)) ≤ r) :
    ∃ j : Fin r, states j.castSucc = states j.succ := by
  classical
  let selected (a : Fin (r+1)) (i : Fin d) :=
    (Finset.univ : Finset I).filter (fun g => layer g = i ∧ states a g = true)
  have limited (a : Fin (r+1)) (i : Fin d) : (selected a i).card ≤ cap i := by
    refine (Finset.card_le_card ?_).trans (bounded i)
    intro g member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2.1⟩
  let code (a : Fin (r+1)) (i : Fin d) : Fin (cap i+1) :=
    ⟨(selected a i).card, Nat.lt_succ_of_le (limited a i)⟩
  have equalOfCode (a b : Fin (r+1)) (order : a ≤ b) (same : code a = code b) :
      states a = states b := by
    apply funext
    refine induction_on_layer layer (fun g => states a g = states b g) ?_
    intro g earlier
    let i := layer g
    have monotoneHere := descending a b order i earlier
    have included : selected b i ⊆ selected a i := by
      intro u member
      obtain ⟨inLayer, isTrue⟩ := (Finset.mem_filter.mp member).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, inLayer, Bool.le_iff_imp.mp (monotoneHere u inLayer) isTrue⟩
    have count : (selected a i).card = (selected b i).card :=
      congrArg (fun z : Fin (cap i+1) => z.val) (congrFun same i)
    have sameSelection : selected b i = selected a i :=
      Finset.eq_of_subset_of_card_le included count.le
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro isTrue
      have member : g ∈ selected a i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, isTrue⟩
      have member' : g ∈ selected b i := sameSelection.symm ▸ member
      exact (Finset.mem_filter.mp member').2.2
    · exact Bool.le_iff_imp.mp (monotoneHere g rfl)
  have convex (a b c : Fin (r+1)) (ab : a ≤ b) (bc : b ≤ c) (same : states a = states c) :
      states a = states b := by
    apply funext
    refine induction_on_layer layer (fun g => states a g = states b g) ?_
    intro g earlier
    have decreasesAB := descending a b ab (layer g) earlier g rfl
    have earlierBC (u : I) (before : layer u < layer g) : states b u = states c u :=
      (earlier u before).symm.trans (congrFun same u)
    have decreasesBC := descending b c bc (layer g) earlierBC g rfl
    refine le_antisymm ?_ decreasesAB
    rw [congrFun same g]
    exact decreasesBC
  by_contra noAdjacent
  have equalIndex (a b : Fin (r+1)) (order : a ≤ b) (same : code a = code b) : a = b := by
    by_contra different
    have earlierFin : a < b := lt_of_le_of_ne order different
    have earlier : a.val < b.val := earlierFin
    have bFits := b.isLt
    let j : Fin r := ⟨a.val, by omega⟩
    have first : j.castSucc = a := Fin.ext rfl
    have after : a ≤ j.succ := by
      change a.val ≤ a.val+1
      exact Nat.le_succ _
    have before : j.succ ≤ b := by
      change a.val+1 ≤ b.val
      omega
    have sameNext := convex a j.succ b after before (equalOfCode a b order same)
    exact noAdjacent ⟨j, by simpa only [first] using sameNext⟩
  have injective : Function.Injective code := by
    intro a b same
    rcases le_total a b with ordered | ordered
    · exact equalIndex a b ordered same
    · exact (equalIndex b a ordered same.symm).symm
  have count := Fintype.card_le_of_injective code injective
  simp only [Fintype.card_pi, Fintype.card_fin] at count
  omega

end PEqualNP.ResolutionCover.InternalNot
