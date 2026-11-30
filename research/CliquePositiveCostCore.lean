import CliqueZeroCostProbe
import MatchingMinPlusSeparation
import FixedRowsScore
import PaddedConnectedBoard

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open BinaryWeights (cliqueDecision copyWires copies_satisfiable)
open PerfectCover (Triple perfectCNF boardEmbedding matchingCopies copyRows card_matchingCopies
  noShort_matchingCopies degree_matchingCopies satisfies_matchingCopies_iff)
open ConnectedGap
open Polytope (weightedScore point)
open MinPlus (zeroCosts)
open scoped BigOperators

private def copyAt {m : ℕ} (j : Fin m) (t : Triple) : Triple :=
  fun i => Nat.pair j.val (t i)

private theorem copyAt_mem {m : ℕ} {A : Finset Triple} (j : Fin m) {t : Triple}
    (mem : t ∈ A) : copyAt j t ∈ matchingCopies m A :=
  (copyRows m A (j, ⟨t,mem⟩)).property

private theorem copied_rowReach {m : ℕ} {A : Finset Triple} (j : Fin m)
    {t u : Triple} (reach : RowReach A t u) :
    RowReach (matchingCopies m A) (copyAt j t) (copyAt j u) := by
  induction reach with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨first, second, i, shared⟩ := step
    exact ih.tail ⟨copyAt_mem j first, copyAt_mem j second, i,
      congrArg (Nat.pair j.val) shared⟩

private theorem copied_degree_card_le {m : ℕ} (A : Finset Triple) (j : Fin m)
    (i : Fin 3) (label : ℕ) :
    (degreeFiber (matchingCopies m A) i (Nat.pair j.val label)).card ≤
      (degreeFiber A i label).card := by
  let C := matchingCopies m A
  let F := degreeFiber C i (Nat.pair j.val label)
  let lift (t : ↥F) : ↥C := ⟨t.val, (mem_degreeFiber.mp t.property).1⟩
  let src (t : ↥F) := (copyRows m A).symm (lift t)
  have relative (t : ↥F) : (src t).1 = j ∧ (src t).2.val i = label := by
    have encoded : Nat.pair (src t).1.val ((src t).2.val i) = t.val i := by
      rw [← PerfectCover.copyRows_apply m A (src t), show copyRows m A (src t) = lift t from
        (copyRows m A).apply_symm_apply (lift t)]
    have same := Nat.pair_eq_pair.mp (encoded.trans (mem_degreeFiber.mp t.property).2)
    exact ⟨Fin.ext same.1, same.2⟩
  let decode (t : ↥F) : ↥(degreeFiber A i label) :=
    ⟨(src t).2.val, mem_degreeFiber.mpr ⟨(src t).2.property, (relative t).2⟩⟩
  have injective : Function.Injective decode := by
    intro t u same
    have raws : (src t).2.val = (src u).2.val :=
      congrArg (fun z : ↥(degreeFiber A i label) => z.val) same
    have sources : src t = src u :=
      Prod.ext ((relative t).1.trans (relative u).1.symm) (Subtype.ext raws)
    have lifts : lift t = lift u := (copyRows m A).symm.injective sources
    exact Subtype.ext (congrArg (fun z : ↥C => z.val) lifts)
  simpa only [Fintype.card_coe, F] using Fintype.card_le_of_injective decode injective

private theorem spare_matchingCopies {A : Finset Triple} (m : ℕ) (spare : HasSpareComponents A) :
    HasSpareComponents (matchingCopies m A) := by
  intro t mem
  obtain ⟨⟨j,x⟩, equal⟩ := (copyRows m A).surjective ⟨t,mem⟩
  have row : copyAt j x.val = t :=
    congrArg (fun z : ↥(matchingCopies m A) => z.val) equal
  obtain ⟨y, atBoard, reach, i, small⟩ := spare x.val x.property
  refine ⟨copyAt j y, copyAt_mem j atBoard, ?_, i, ?_⟩
  · rw [← row]
    exact copied_rowReach j reach
  · exact (copied_degree_card_le A j i (y i)).trans small

/-- Isolated rows supply their own spare labels, and preserve the original ones. -/
theorem spare_padBoard {A : Finset Triple} (m : ℕ) (spare : HasSpareComponents A) :
    HasSpareComponents (padBoard A m) := by
  intro t mem
  rcases (mem_padBoard A m).mp mem with previous | ⟨j,rfl⟩
  · obtain ⟨u, inside, reach, i, small⟩ := spare t previous
    refine ⟨u, old_subset_padBoard A m inside, rowReach_mono (old_subset_padBoard A m) reach, i, ?_⟩
    rwa [degreeFiber_padBoard_old A m _ _ (old_lt_fresh inside i)]
  · refine ⟨_, mem, .refl, 0, ?_⟩
    rw [forcedRow_apply, degreeFiber_padBoard_dummy A m j 0, Finset.card_singleton]
    decide

private theorem zeroCost_score_nonneg {V : Type} [Fintype V] (allowed flags : V → Bool) :
    0 ≤ weightedScore (zeroCosts allowed) (point flags) := by
  apply Finset.sum_nonneg
  intro t _
  cases a : allowed t <;> cases b : flags t <;> norm_num [zeroCosts, point, a, b]

private theorem zeroCost_score_ge_one_at {V : Type} [Fintype V] (allowed flags : V → Bool)
    (t : V) (denied : allowed t = false) (chosen : flags t = true) :
    1 ≤ weightedScore (zeroCosts allowed) (point flags) := by
  have part : zeroCosts allowed t * point flags t = 1 := by simp [zeroCosts, point, denied, chosen]
  unfold weightedScore
  rw [← part]
  apply Finset.single_le_sum _ (Finset.mem_univ t)
  intro u _
  cases a : allowed u <;> cases b : flags u <;> norm_num [zeroCosts, point, a, b]

private theorem copied_cost_sum {V : Type} (m : ℕ) (A : Finset Triple)
    (σ : ↥A → Bool ⊕ V) (X : V → Bool) (b : ↥(matchingCopies m A) → Bool) :
    weightedScore (zeroCosts (fun t => (copyWires m A σ t).elim id X)) (point b) =
      ∑ j : Fin m, weightedScore (zeroCosts (fun t => (σ t).elim id X))
        (point (fun t => b (copyRows m A (j,t)))) := by
  unfold weightedScore
  rw [← Equiv.sum_comp (copyRows m A), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [zeroCosts, point, copyWires, Equiv.symm_apply_apply]

/-- Repetition amplifies the zero versus positive cost gap. One mandatory
unit-cost row makes the optimum strictly positive on every probe. -/
theorem exists_clique_positive_cost_core (n : ℕ) (k : Fin (n+1)) (h : ℕ) (hTwo : 2 ≤ h)
    (m : ℕ) (_mPos : 0 < m) :
    ∃ (B : Finset Triple) (prepare : (Edge n → Bool) → ↥B → Bool),
      m ≤ B.card ∧ B.card ≤ m*(2^h*cliqueZeroRows.eval n)+1 ∧ NoShort h B ∧
      HasSpareComponents B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧ Cmp (Edge n) ↥B B.card prepare ∧
      (∀ X flags, Satisfies flags (perfectCNF B) →
        1 ≤ weightedScore (zeroCosts (prepare X)) (point flags)) ∧
      (∀ X, cliqueDecision k X = true → ∃ flags, Satisfies flags (perfectCNF B) ∧
        weightedScore (zeroCosts (prepare X)) (point flags) = 1) ∧
      (∀ X, cliqueDecision k X = false → ∀ flags, Satisfies flags (perfectCNF B) →
        (m:ℝ)+1 ≤ weightedScore (zeroCosts (prepare X)) (point flags)) := by
  classical
  obtain ⟨A,σ,positive,cap,long,spare,degree,possible,decision⟩ :=
    exists_clique_zero_cost_probe n k h hTwo
  let C := matchingCopies m A
  let B := padBoard C 1
  let E : FixedCoverExtension C B :=
    FixedCoverExtension.isolated (old_subset_padBoard C 1) (padBoard_added_isolated C 1)
  let row : ↥B := ⟨forcedRow C 0, paddingRow_mem C 1 0⟩
  have outside : row.val ∉ C := forcedRow_not_mem C 0
  let wires (t : ↥B) : Bool ⊕ Edge n :=
    if old : t.val ∈ C then copyWires m A σ ⟨t.val,old⟩ else .inl false
  let prepare (X : Edge n → Bool) (t : ↥B) : Bool := (wires t).elim id X
  have card : B.card = m*A.card+1 := by
    change (padBoard (matchingCopies m A) 1).card = _
    rw [padBoard_card, card_matchingCopies]
  have lower : m ≤ B.card := by
    have many := Nat.mul_le_mul_left m (show 1 ≤ A.card from positive)
    rw [mul_one] at many
    omega
  have upper : B.card ≤ m*(2^h*cliqueZeroRows.eval n)+1 := by
    rw [card]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _
  have gates : Cmp (Edge n) ↥B B.card prepare := by
    have bits (t : ↥B) : Cb (Edge n) 1 (fun X => prepare X t) := by
      cases signal : wires t with
      | inl b => simpa only [prepare,signal,Sum.elim_inl,id_eq] using Cb.const (ι := Edge n) b
      | inr e => simpa only [prepare,signal,Sum.elim_inr] using (Cb.var e).mono (by decide : 0 ≤ 1)
    simpa only [Fintype.card_coe,mul_one] using Cmp.ofBits bits
  have selectedAdded : E.selectedAddedRows = {row} := by
    ext t
    constructor
    · intro added
      have away : t.val ∉ C := (Finset.mem_filter.mp added).2.1
      rcases (mem_padBoard C 1).mp t.property with previous | ⟨j,same⟩
      · exact (away previous).elim
      · have zero : j.val = 0 := by have := j.isLt; omega
        exact Finset.mem_singleton.mpr (Subtype.ext (by simpa only [zero] using same))
    · intro hit
      obtain rfl := Finset.mem_singleton.mp hit
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside,rfl⟩
  have score (X : Edge n → Bool) (flags : ↥B → Bool) (fit : Satisfies flags (perfectCNF B)) :
      weightedScore (zeroCosts (prepare X)) (point flags) =
        (∑ j : Fin m, weightedScore (zeroCosts (fun t => (σ t).elim id X))
          (point (fun t => (E.restrict flags) (copyRows m A (j,t))))) + 1 := by
    have old :
        zeroCosts (prepare X) ∘ boardEmbedding E.included =
          zeroCosts (fun t => (copyWires m A σ t).elim id X) := by
      funext t
      have permitted : prepare X (boardEmbedding E.included t) = (copyWires m A σ t).elim id X := by
        change ((if previous : t.val ∈ C then copyWires m A σ ⟨t.val,previous⟩ else .inl false).elim id X) = _
        rw [dite_eq_left t.property]
      simp only [Function.comp_apply, zeroCosts, permitted]
    have new : zeroCosts (prepare X) row = 1 := by
      simp [zeroCosts,prepare,wires,outside]
    rw [E.score_eq_old_add_selectedAddedRows _ flags fit, selectedAdded, Finset.sum_singleton,
      old, new, copied_cost_sum]
  refine ⟨B,prepare,lower,upper,padBoard_noShort C 1 (noShort_matchingCopies m long),
    spare_padBoard 1 (spare_matchingCopies m spare),
    padBoard_degree C 1 (degree_matchingCopies m A degree),E.satisfiable (copies_satisfiable m A possible),
    gates, ?_, ?_, ?_⟩
  · intro X flags valid
    rw [score X flags valid]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => zeroCost_score_nonneg _ _)
  · intro X yes
    obtain ⟨flags,valid,permitted⟩ := (decision X).mp yes
    let choices (t : ↥C) := flags ((copyRows m A).symm t).2
    have atCopy (j : Fin m) : (fun t => choices (copyRows m A (j,t))) = flags := by
      funext t
      simp only [choices,Equiv.symm_apply_apply]
    have copyValid : Satisfies choices (perfectCNF C) :=
      (satisfies_matchingCopies_iff m A choices).mpr (fun j => by simpa only [atCopy j] using valid)
    let final := E.extend choices
    have fit := E.extend_satisfies copyValid
    refine ⟨final,fit,?_⟩
    rw [score X final fit, E.restrict_extend]
    have sumZero : (∑ j : Fin m, weightedScore (zeroCosts (fun t => (σ t).elim id X))
        (point (fun t => choices (copyRows m A (j,t))))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [atCopy j]
      exact (MatchingStarCNF.weightedScore_zeroCosts_eq_zero_iff _ _).mpr permitted
    rw [sumZero, zero_add]
  · intro X no flags fit
    rw [score X flags fit]
    have valid := (satisfies_matchingCopies_iff m A (E.restrict flags)).mp (E.restrict_satisfies fit)
    have bad (j : Fin m) : 1 ≤
        weightedScore (zeroCosts (fun t => (σ t).elim id X))
          (point (fun t => E.restrict flags (copyRows m A (j,t)))) := by
      by_contra tooSmall
      have witness : cliqueDecision k X = true := (decision X).mpr
        ⟨_,valid j,fun t chosen => by
          by_contra denied
          exact tooSmall (zeroCost_score_ge_one_at _ _ t (Bool.eq_false_of_not_eq_true denied) chosen)⟩
      rw [no] at witness
      contradiction
    have cost := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun j _ => bad j)
    simpa using add_le_add cost (show (1:ℝ) ≤ 1 from le_rfl)

/-- Take independent copies of a binary cost encoding and add one mandatory
unit-cost row. The negative cost lower bound scales by the number of copies. -/
theorem exists_replicated_unit_cost_core {V : Type} {A : Finset Triple} {h m g : ℕ}
    (_mPos : 0 < m) (spare : HasSpareComponents A) (girth : NoShort h A)
    (degree : ∀ i j, (degreeFiber A i j).card ≤ 3)
    (possible : Satisfiable (perfectCNF A))
    (allow : (V → Bool) → ↥A → Bool) (compiled : Cmp V ↥A g allow)
    {delta : ℝ} (test : (V → Bool) → Bool)
    (yes : ∀ X, test X = true → ∃ flags, Satisfies flags (perfectCNF A) ∧
      weightedScore (zeroCosts (allow X)) (point flags) = 0)
    (no : ∀ X, test X = false → ∀ flags, Satisfies flags (perfectCNF A) →
      delta ≤ weightedScore (zeroCosts (allow X)) (point flags)) :
    ∃ (B : Finset Triple) (prepare : (V → Bool) → ↥B → Bool),
      B.card = m*A.card+1 ∧ NoShort h B ∧ HasSpareComponents B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Cmp V ↥B (g+B.card) prepare ∧
      (∀ X flags, Satisfies flags (perfectCNF B) →
        1 ≤ weightedScore (zeroCosts (prepare X)) (point flags)) ∧
      (∀ X, test X = true → ∃ flags, Satisfies flags (perfectCNF B) ∧
        weightedScore (zeroCosts (prepare X)) (point flags) = 1) ∧
      (∀ X, test X = false → ∀ flags, Satisfies flags (perfectCNF B) →
        (m:ℝ)*delta+1 ≤ weightedScore (zeroCosts (prepare X)) (point flags)) := by
  classical
  let C := matchingCopies m A
  let B := padBoard C 1
  let E : FixedCoverExtension C B :=
    FixedCoverExtension.isolated (old_subset_padBoard C 1) (padBoard_added_isolated C 1)
  let row : ↥B := ⟨forcedRow C 0, paddingRow_mem C 1 0⟩
  have outside : row.val ∉ C := forcedRow_not_mem C 0
  let wires (t : ↥B) : Bool ⊕ ↥A :=
    if old : t.val ∈ C then copyWires m A Sum.inr ⟨t.val,old⟩ else .inl false
  let read (Y : ↥A → Bool) (t : ↥B) : Bool := (wires t).elim id Y
  let prepare (X : V → Bool) : ↥B → Bool := read (allow X)
  have card : B.card = m*A.card+1 := by
    change (padBoard (matchingCopies m A) 1).card = _
    rw [padBoard_card, card_matchingCopies]
  have readCompiled : Cmp ↥A ↥B B.card read := by
    have bits (t : ↥B) : Cb ↥A 1 (fun Y => read Y t) := by
      cases signal : wires t with
      | inl b => simpa only [read,signal,Sum.elim_inl,id_eq] using Cb.const (ι := ↥A) b
      | inr a => simpa only [read,signal,Sum.elim_inr] using (Cb.var a).mono (by decide : 0 ≤ 1)
    simpa only [Fintype.card_coe,mul_one] using Cmp.ofBits bits
  have gates : Cmp V ↥B (g+B.card) prepare := Cmp.comp compiled readCompiled
  have selectedAdded : E.selectedAddedRows = {row} := by
    ext t
    constructor
    · intro added
      have away : t.val ∉ C := (Finset.mem_filter.mp added).2.1
      rcases (mem_padBoard C 1).mp t.property with previous | ⟨j,same⟩
      · exact (away previous).elim
      · have zero : j.val = 0 := by have := j.isLt; omega
        exact Finset.mem_singleton.mpr (Subtype.ext (by simpa only [zero] using same))
    · intro hit
      obtain rfl := Finset.mem_singleton.mp hit
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside,rfl⟩
  have score (X : V → Bool) (flags : ↥B → Bool) (fit : Satisfies flags (perfectCNF B)) :
      weightedScore (zeroCosts (prepare X)) (point flags) =
        (∑ j : Fin m, weightedScore (zeroCosts (allow X))
          (point (fun t => E.restrict flags (copyRows m A (j,t))))) + 1 := by
    have old : zeroCosts (prepare X) ∘ boardEmbedding E.included =
        zeroCosts (fun t => (copyWires m A (Sum.inr : ↥A → Bool ⊕ ↥A) t).elim id (allow X)) := by
      funext t
      have permitted : prepare X (boardEmbedding E.included t) =
          (copyWires m A (Sum.inr : ↥A → Bool ⊕ ↥A) t).elim id (allow X) := by
        change ((if previous : t.val ∈ C then copyWires m A (Sum.inr : ↥A → Bool ⊕ ↥A)
          ⟨t.val,previous⟩ else .inl false).elim id (allow X)) = _
        rw [dite_eq_left t.property]
      simp only [Function.comp_apply, zeroCosts, permitted]
    have new : zeroCosts (prepare X) row = 1 := by
      simp [zeroCosts,prepare,read,wires,outside]
    rw [E.score_eq_old_add_selectedAddedRows _ flags fit, selectedAdded, Finset.sum_singleton,
      old, new, copied_cost_sum]
    simp only [Sum.elim_inr]
  refine ⟨B,prepare,card,padBoard_noShort C 1 (noShort_matchingCopies m girth),
    spare_padBoard 1 (spare_matchingCopies m spare),
    padBoard_degree C 1 (degree_matchingCopies m A degree),E.satisfiable (copies_satisfiable m A possible),
    gates, ?_, ?_, ?_⟩
  · intro X flags valid
    rw [score X flags valid]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => zeroCost_score_nonneg _ _)
  · intro X accepted
    obtain ⟨flags,valid,value⟩ := yes X accepted
    let choices (t : ↥C) := flags ((copyRows m A).symm t).2
    have atCopy (j : Fin m) : (fun t => choices (copyRows m A (j,t))) = flags := by
      funext t
      simp only [choices,Equiv.symm_apply_apply]
    have copyValid : Satisfies choices (perfectCNF C) :=
      (satisfies_matchingCopies_iff m A choices).mpr (fun j => by simpa only [atCopy j] using valid)
    let final := E.extend choices
    have fit := E.extend_satisfies copyValid
    refine ⟨final,fit,?_⟩
    rw [score X final fit, E.restrict_extend]
    have sumZero : (∑ j : Fin m, weightedScore (zeroCosts (allow X))
        (point (fun t => choices (copyRows m A (j,t))))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [atCopy j]
      exact value
    rw [sumZero, zero_add]
  · intro X rejected flags fit
    rw [score X flags fit]
    have valid := (satisfies_matchingCopies_iff m A (E.restrict flags)).mp (E.restrict_satisfies fit)
    have cost := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
      (fun j _ => no X rejected _ (valid j))
    simpa [nsmul_eq_mul] using add_le_add cost (show (1:ℝ) ≤ 1 from le_rfl)

end PEqualNP.ResolutionCover.RationalSimulation
