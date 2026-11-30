import SeparatedBoardUnion
import ComponentPorts
import CoverMinimumDecomposition
import FixedCoverExtension
import PerfectCoverTropicalOptimization

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple boardEmbedding perfectCNF)

/-- Every base cover has a lift leaving an entire half of the enlarged board unused. -/
structure UnusedPadding (B D : Finset Triple) where
  included : B ⊆ D
  spare : Finset Triple
  outside : spare ⊆ D \ B
  half : spare.card = D.card / 2
  room : B.card ≤ spare.card
  restrictCover : ∀ flags, Satisfies flags (perfectCNF D) →
    Satisfies (flags ∘ boardEmbedding included) (perfectCNF B)
  extendCover : ∀ flags, Satisfies flags (perfectCNF B) →
    ∃ lift : ↥D → Bool, Satisfies lift (perfectCNF D) ∧
      lift ∘ boardEmbedding included = flags ∧ ∀ t : ↥D, t.val ∈ spare → lift t = false

/-- The spare padding rows and the unused connectors occupy half the connected
board. A designated set of universally unused padding rows stays unused. -/
theorem connect_with_unused_padding_preserving_spares (B P : Finset Triple) {s h : ℕ}
    (sizeP : P.card = 2*s + B.card + 1) (shoreP : (P.image (fun t => t 0)).card = s)
    {padding : ↥P → Bool} (coverP : Satisfies padding (perfectCNF P))
    (spareB : HasSpareComponents B) (spareP : HasSpareComponents P)
    (longB : NoShort h B) (longP : NoShort h P)
    (degreeB : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (degreeP : ∀ i j, (degreeFiber P i j).card ≤ 3)
    (U : Finset ↥P) (avoids : ∀ flags, Satisfies flags (perfectCNF P) →
      ∀ t ∈ U, flags t = false) :
    ∃ D : Finset Triple,
      (∃ (pad : UnusedPadding B D) (_ext : FixedCoverExtension (B ∪ offsetBoard (fresh B) P) D)
        (V : Finset ↥D), V.card = U.card ∧ (∀ t ∈ V, t.val ∈ pad.spare) ∧
          ∀ flags, Satisfies flags (perfectCNF D) → ∀ t ∈ V, flags t = false) ∧
      0 < D.card ∧ D.card ≤ 3*(B.card+P.card)+1 ∧ Even D.card ∧
      BoardConnected D ∧ NoShort h D ∧ (∀ i j, (degreeFiber D i j).card ≤ 3) := by
  classical
  let P' := offsetBoard (fresh B) P
  let A := B ∪ P'
  let old : B ⊆ A := Finset.subset_union_left
  let pad : P' ⊆ A := Finset.subset_union_right
  let shifted := offsetRows (fresh B) P
  have sep : SeparatedLabels B P' := separated_offsetBoard B P
  have good : Satisfies (padding ∘ shifted.symm) (perfectCNF P') := cover_offsetBoard (fresh B) coverP
  have spareA : HasSpareComponents A := spare_union_of_separated sep spareB (spare_offsetBoard _ spareP)
  have girthA : NoShort h A := noShort_union_of_separated sep longB (noShort_offsetBoard _ longP)
  have degreeA : ∀ i j, (degreeFiber A i j).card ≤ 3 :=
    degree_union_of_separated sep degreeB (degree_offsetBoard _ degreeP)
  obtain ⟨c, port, number, occurs, distinct, slack, separated, all⟩ := component_ports_exists A spareA
  let D := extendBoard A port
  let E := FixedCoverExtension.bridge A port occurs
  let included := old.trans E.included
  let padIn : ↥P ↪ ↥D := shifted.toEmbedding.trans ((boardEmbedding pad).trans (boardEmbedding E.included))
  let padRaw : ↥P ↪ Triple := padIn.trans ⟨Subtype.val, Subtype.val_injective⟩
  let unused := (Finset.univ.filter (fun t : ↥P => padding t = false)).map padRaw
  let links := connectorRows A port
  let S := unused ∪ links
  have unchanged (t : ↥P) : (padIn t).val = (shifted t).val := rfl
  have avoidBase (t : ↥P) : (padIn t).val ∉ B := by
    intro mem
    rw [unchanged] at mem
    exact sep _ mem _ (shifted t).property 0 rfl
  have unusedA : unused ⊆ A := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
    exact pad (shifted u).property
  have connectorOutside {t : Triple} (ht : t ∈ links) : t ∉ A := by
    obtain ⟨k, rfl⟩ := (mem_connectorRows A port).mp ht
    exact connectorRow_not_mem A port k
  have disjoint : Disjoint unused links :=
    Finset.disjoint_left.mpr (fun _ ha hl => connectorOutside hl (unusedA ha))
  have outside : S ⊆ D \ B := by
    intro t ht
    rcases Finset.mem_union.mp ht with hu | hl
    · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_sdiff.mpr ⟨(padIn u).property, avoidBase u⟩
    · obtain ⟨k, same⟩ := (mem_connectorRows A port).mp hl
      exact Finset.mem_sdiff.mpr ⟨same ▸ connectorRow_mem_extend A port k, fun h => connectorOutside hl (old h)⟩
  have halfP : unused.card + s = P.card := by
    have selected := card_selected_eq_of_perfect P padding coverP
    rw [shoreP] at selected
    have sum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ↥P)) (fun t => padding t = true)
    have same : (Finset.univ.filter (fun t : ↥P => ¬padding t = true)) =
        Finset.univ.filter (fun t : ↥P => padding t = false) := by
      ext t
      cases h : padding t <;> simp [h]
    rw [same, selected, Finset.card_univ, Fintype.card_coe] at sum
    dsimp only [unused]
    rw [Finset.card_map]
    omega
  have Asize : A.card = B.card + P.card := by
    change (B ∪ P').card = B.card + P.card
    rw [Finset.card_union_of_disjoint sep.disjoint]
    simp [P']
  have Dsize : D.card = A.card + 2*c + 1 := extendBoard_card A port occurs
  have spareSize : S.card = B.card + s + c + 1 := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint disjoint, connectorRows_card A port occurs]
    omega
  have twice : D.card = 2*(B.card+s+c+1) := by omega
  have extension (flags : ↥B → Bool) (valid : Satisfies flags (perfectCNF B)) :
      ∃ lift : ↥D → Bool, Satisfies lift (perfectCNF D) ∧
        lift ∘ boardEmbedding included = flags ∧ ∀ t : ↥D, t.val ∈ S → lift t = false := by
    obtain ⟨mid, fit, readsB, readsP⟩ := extend_union_cover sep valid good
    let lift := E.extend mid
    have coverD := E.extend_satisfies fit
    refine ⟨lift, coverD, ?_, ?_⟩
    · funext t
      change E.restrict lift (boardEmbedding old t) = flags t
      rw [E.restrict_extend]
      exact congrFun readsB t
    · intro t hS
      rcases Finset.mem_union.mp hS with hU | hC
      · obtain ⟨u, hu, hu'⟩ := Finset.mem_map.mp hU
        have same : padIn u = t := Subtype.ext hu'
        rw [← same]
        change E.restrict lift (boardEmbedding pad (shifted u)) = false
        rw [E.restrict_extend]
        have read := congrFun readsP (shifted u)
        change mid (boardEmbedding pad (shifted u)) = padding (shifted.symm (shifted u)) at read
        rw [read, Equiv.symm_apply_apply]
        exact (Finset.mem_filter.mp hu).2
      · obtain ⟨k, eq⟩ := (mem_connectorRows A port).mp hC
        have same : t = connectorVar A port k := Subtype.ext eq
        rw [same]
        exact connector_out_of_cover A port occurs coverD k
  have restrictB (flags : ↥D → Bool) (valid : Satisfies flags (perfectCNF D)) :
      Satisfies (flags ∘ boardEmbedding included) (perfectCNF B) :=
    restrict_union_cover sep (E.restrict_satisfies valid)
  have restrictP (flags : ↥D → Bool) (valid : Satisfies flags (perfectCNF D)) :
      Satisfies (flags ∘ padIn) (perfectCNF P) :=
    cover_from_offsetBoard (fresh B) (restrict_union_right_cover sep (E.restrict_satisfies valid))
  let V := U.map padIn
  have inSpare (t : ↥D) (member : t ∈ V) : t.val ∈ S := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp member
    have off := avoids padding coverP u hu
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, off⟩, rfl⟩))
  have off (flags : ↥D → Bool) (valid : Satisfies flags (perfectCNF D)) :
      ∀ t ∈ V, flags t = false := by
    intro t member
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp member
    exact avoids _ (restrictP flags valid) u hu
  exact ⟨D, ⟨⟨included, S, outside, by omega, by omega, restrictB, extension⟩, E,
    V, by simp [V], inSpare, off⟩,
    by omega, by omega, ⟨B.card+s+c+1, by omega⟩,
    extendBoard_connected A port all, extendBoard_noShort A port occurs separated girthA,
    extendBoard_degree A port occurs distinct slack degreeA⟩

/-- The connected padding board retains the exact cover relation of the separated union. -/
theorem connect_with_unused_padding_and_fixed_covers (B P : Finset Triple) {s h : ℕ}
    (sizeP : P.card = 2*s + B.card + 1) (shoreP : (P.image (fun t => t 0)).card = s)
    {padding : ↥P → Bool} (coverP : Satisfies padding (perfectCNF P))
    (spareB : HasSpareComponents B) (spareP : HasSpareComponents P)
    (longB : NoShort h B) (longP : NoShort h P)
    (degreeB : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (degreeP : ∀ i j, (degreeFiber P i j).card ≤ 3) :
    ∃ D : Finset Triple,
      Nonempty (UnusedPadding B D × FixedCoverExtension (B ∪ offsetBoard (fresh B) P) D) ∧
      0 < D.card ∧ D.card ≤ 3*(B.card+P.card)+1 ∧ Even D.card ∧
      BoardConnected D ∧ NoShort h D ∧ (∀ i j, (degreeFiber D i j).card ≤ 3) := by
  obtain ⟨D, ⟨pad, ext, _, _, _, _⟩, positive, rows, even, connected, long, degree⟩ :=
    connect_with_unused_padding_preserving_spares B P sizeP shoreP coverP spareB spareP longB longP
      degreeB degreeP ∅ (by simp)
  exact ⟨D, ⟨⟨pad, ext⟩⟩, positive, rows, even, connected, long, degree⟩

/-- The same connection and unused half, with the original cover guarantees. -/
theorem connect_with_unused_padding (B P : Finset Triple) {s h : ℕ}
    (sizeP : P.card = 2*s + B.card + 1) (shoreP : (P.image (fun t => t 0)).card = s)
    {padding : ↥P → Bool} (coverP : Satisfies padding (perfectCNF P))
    (spareB : HasSpareComponents B) (spareP : HasSpareComponents P)
    (longB : NoShort h B) (longP : NoShort h P)
    (degreeB : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (degreeP : ∀ i j, (degreeFiber P i j).card ≤ 3) :
    ∃ D : Finset Triple, Nonempty (UnusedPadding B D) ∧
      0 < D.card ∧ D.card ≤ 3*(B.card+P.card)+1 ∧ Even D.card ∧
      BoardConnected D ∧ NoShort h D ∧ (∀ i j, (degreeFiber D i j).card ≤ 3) := by
  obtain ⟨D, ⟨pad, _⟩, positive, rows, even, connected, long, degree⟩ :=
    connect_with_unused_padding_and_fixed_covers B P sizeP shoreP coverP spareB spareP longB longP degreeB degreeP
  exact ⟨D, ⟨pad⟩, positive, rows, even, connected, long, degree⟩

end PEqualNP.ResolutionCover.ConnectedGap
