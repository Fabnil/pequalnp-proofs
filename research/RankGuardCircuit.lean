import MonotoneThresholdComposition
import HammingBandMonotoneCompiler
import NegationBudget

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_1196
open PEqualNP.Outside.L_lib_1196.DervishBuild1196 (Build)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196.Build (Read Ext)
open MinPlus (MonotoneDecides build_monotone_bits shared_read_constant)
open scoped BigOperators

variable {n : ℕ}

/-- The threshold immediately above rank i. -/
def rankThreshold (R : (Fin n → Bool) → ℕ) (i : ℕ) (X : Fin n → Bool) : Bool :=
  decide (i+1 ≤ R X)

/-- False below rank i, equal to f at i, and true above i. -/
def rankGuard (R : (Fin n → Bool) → ℕ) (f : (Fin n → Bool) → Bool)
    (i : ℕ) (X : Fin n → Bool) : Bool :=
  rankThreshold R i X || (decide (i ≤ R X) && f X)

private def rankTerm (R : (Fin n → Bool) → ℕ) (f : (Fin n → Bool) → Bool)
    (i : ℕ) (X : Fin n → Bool) : Bool := rankGuard R f i X && !rankThreshold R i X

private theorem rankTerm_true (R : (Fin n → Bool) → ℕ) (f : (Fin n → Bool) → Bool)
    (i : ℕ) (X : Fin n → Bool) : rankTerm R f i X = true ↔ R X = i ∧ f X = true := by
  rcases lt_trichotomy (R X) i with below | atRank | above
  · simp [rankTerm,rankGuard,rankThreshold,show ¬i+1 ≤ R X by omega,
      not_le_of_gt below,ne_of_lt below]
  · simp [rankTerm,rankGuard,rankThreshold,atRank]
  · simp [rankTerm,rankGuard,rankThreshold,show i+1 ≤ R X by omega,(ne_of_gt above)]

private theorem raw_input_length (X : Fin n → Bool) : (input X).length = n+2 := by simp [input]

private theorem append_guard_terms {M : ℕ} (R : (Fin n → Bool) → ℕ) (f : (Fin n → Bool) → Bool)
    (s : Build (n+2)) (guard complement : Fin M → ℕ)
    (guards : ∀ i, Read input s (guard i) (rankGuard R f i.val))
    (inverted : ∀ i, Read input s (complement i) (fun X => !rankThreshold R i.val X))
    (indices : List (Fin M)) :
    ∃ (t : Build (n+2)) (out : ℕ), Ext s t ∧ t.cost ≤ s.cost+2*indices.length ∧
      t.nots = s.nots ∧ Read input t out (fun X => indices.any (fun i => rankTerm R f i.val X)) := by
  induction indices with
  | nil => exact ⟨s,n,List.prefix_rfl,by simp,rfl,shared_read_constant s false⟩
  | cons i rest ih =>
    obtain ⟨t,tail,first,cost,none,readTail⟩ := ih
    obtain ⟨u,head,second,readHead,costAnd,noneAnd⟩ :=
      Build.emitAnd raw_input_length (Build.read_persist raw_input_length first (guards i))
        (Build.read_persist raw_input_length first (inverted i))
    obtain ⟨v,out,third,readOut,costOr,noneOr⟩ := Build.emitOr raw_input_length readHead
      (Build.read_persist raw_input_length second readTail)
    exact ⟨v,out,(first.trans second).trans third,by simp only [List.length_cons]; omega,
      noneOr.trans (noneAnd.trans none),by simpa only [List.any_cons, rankTerm] using readOut⟩

private theorem guarded_disjunction {M : ℕ} (R : (Fin n → Bool) → ℕ)
    (f : (Fin n → Bool) → Bool) (range : ∀ X, R X < M) (X : Fin n → Bool) :
    (List.finRange M).any (fun i => rankTerm R f i.val X) = f X := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,_,valid⟩
    exact ((rankTerm_true R f i.val X).mp valid).2
  · intro yes
    let i : Fin M := ⟨R X,range X⟩
    exact ⟨i,by simp,(rankTerm_true R f i.val X).mpr ⟨rfl,yes⟩⟩

/-- Reuse an existing stock of threshold and guard wires. Only the nested
threshold inversion consumes NOT gates. -/
theorem negation_compiles_rank_guards_of_stock {M r : ℕ} (R : (Fin n → Bool) → ℕ)
    (f : (Fin n → Bool) → Bool) (positive : 0 < M) (range : ∀ X, R X < M)
    (limit : M ≤ 2^r) (s : Build (n+2)) (threshold : Fin (M-1) → ℕ) (guard : Fin M → ℕ)
    (thresholds : ∀ j, Read input s (threshold j) (rankThreshold R j.val))
    (guards : ∀ i, Read input s (guard i) (rankGuard R f i.val)) :
    NegationComputes (s.cost+4*(M-1)+2*M) (s.nots+r) f := by
  let source (j : ℕ) := if here : j < M-1 then threshold ⟨j,here⟩ else n
  have ready (j : ℕ) (here : j < M-1) :
      Read input s (source j) (fun X => Unary1196Fold.thresh (R X) j) := by
    change Read input s (source j) (rankThreshold R j)
    unfold source
    rw [dite_eq_left here]
    exact thresholds ⟨j,here⟩
  obtain ⟨t,inv,extension,size,nots,negatives⟩ :=
    Unary1196Fold.invert (input := input) raw_input_length r (M-1) (by omega)
      R (fun X => by have := range X; omega) s n (shared_read_constant s false) source ready
  let complement (i : Fin M) := if i.val < M-1 then inv i.val else n+1
  have inverted (i : Fin M) :
      Read input t (complement i) (fun X => !rankThreshold R i.val X) := by
    by_cases earlier : i.val < M-1
    · simpa only [complement,ite_eq_left earlier,rankThreshold,Unary1196Fold.thresh] using negatives i.val earlier
    · have last : ∀ X, i.val+1 > R X := by
        intro X
        have := range X
        have := i.isLt
        omega
      have value : (fun X => !rankThreshold R i.val X) = (fun _ => true) := by
        funext X
        simp [rankThreshold,not_le_of_gt (last X)]
      rw [value]
      unfold complement
      rw [ite_eq_right earlier]
      exact shared_read_constant t true
  obtain ⟨v,out,_,assembly,none,read⟩ := append_guard_terms R f t guard complement
    (fun i => Build.read_persist raw_input_length extension (guards i)) inverted (List.finRange M)
  let C : Circuit := ⟨v.gates,out⟩
  refine ⟨C,⟨v.fan,v.back,read.1,?_⟩,?_ ,?_⟩
  · change v.cost ≤ _
    simp only [List.length_finRange] at assembly
    omega
  · change v.nots ≤ s.nots+r
    rw [none]
    exact nots
  · intro X
    exact (read.2 X).trans (guarded_disjunction R f range X)

/-- Combine separate monotone threshold and guard circuits, one unary
inverter, and AND/OR selection of the current rank. -/
theorem negation_compiles_rank_guards {M r a b : ℕ} (R : (Fin n → Bool) → ℕ)
    (f : (Fin n → Bool) → Bool) (positive : 0 < M) (range : ∀ X, R X < M)
    (limit : M ≤ 2^r)
    (thresholds : ∀ j : Fin (M-1), MonotoneDecides a (fun X => rankThreshold R j.val X = true))
    (guards : ∀ i : Fin M, MonotoneDecides b (fun X => rankGuard R f i.val X = true)) :
    NegationComputes ((M-1)*a+M*b+4*(M-1)+2*M) r f := by
  let signal : Fin ((M-1)+M) → (Fin n → Bool) → Bool :=
    Fin.addCases (fun j => rankThreshold R j.val) (fun i => rankGuard R f i.val)
  let budget : Fin ((M-1)+M) → ℕ := Fin.addCases (fun _ => a) (fun _ => b)
  have fits (j : Fin ((M-1)+M)) : MonotoneDecides (budget j) (fun X => signal j X = true) := by
    refine Fin.addCases (motive := fun j => MonotoneDecides (budget j) (fun X => signal j X = true)) ?_ ?_ j
    · intro i
      simpa only [signal,budget,Fin.addCases_left] using thresholds i
    · intro i
      simpa only [signal,budget,Fin.addCases_right] using guards i
  obtain ⟨s,tap,cap,zero,values⟩ := build_monotone_bits signal budget fits
  have small : s.cost ≤ (M-1)*a+M*b := by
    simpa [Fin.sum_univ_add,budget] using cap
  have built := negation_compiles_rank_guards_of_stock R f positive range limit s
    (fun j => tap (j.castAdd M)) (fun i => tap (Fin.natAdd (M-1) i))
    (fun j => by simpa only [signal,Fin.addCases_left] using values (j.castAdd M))
    (fun i => by simpa only [signal,Fin.addCases_right] using values (Fin.natAdd (M-1) i))
  obtain ⟨C,fit,nots,value⟩ := built
  exact ⟨C,⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans (by omega)⟩,
    by simpa only [zero,Nat.zero_add] using nots,value⟩

end PEqualNP.ResolutionCover.SliceComparator
