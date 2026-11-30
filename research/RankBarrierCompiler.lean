import RankBarrierFamily
import CompressedHeightCompiler
import MonotoneFiniteConjunction
import MonotoneFiniteDisjunction

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

open PEqualNP.CircuitLowerBounds (Circuit GateOp)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Outside.L_meta_9022_aux.DualB (dualRail)
open MinPlus (MonotoneDecides monotone_decides_count_ge monotone_decides_exists
  monotone_decides_forall monotone_decides_substitute monotone_decides_substitute_budget)
open scoped BigOperators

variable {n q g a b : ℕ}

private theorem same {p r : (Fin n → Bool) → Prop} (h : MonotoneDecides a p)
    (equal : ∀ X, p X ↔ r X) : MonotoneDecides a r := by
  obtain ⟨C,fit,mono,value⟩ := h
  exact ⟨C,fit,mono,fun X => (value X).trans (equal X)⟩

private theorem larger {p : (Fin n → Bool) → Prop} (h : MonotoneDecides a p)
    (cap : a ≤ b) : MonotoneDecides b p := by
  obtain ⟨C,fit,mono,value⟩ := h
  exact ⟨C,⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans cap⟩,mono,value⟩

-- Raw wires and one-gate compositions use the same layout as the sparse-band compiler.
private theorem raw (source : Bool ⊕ Fin n) :
    MonotoneDecides 0 (fun X => source.elim id X = true) := by
  let out := source.elim (fun b => n+b.toNat) Fin.val
  let C : Circuit := ⟨[],out⟩
  have live : out < n+2 := by
    cases source with
    | inl b => cases b <;> simp [out]
    | inr i =>
      change i.val < n+2
      have := i.isLt
      omega
  refine ⟨C,⟨by simp [C,FanInTwo],by simp [C,PEqualNP.MetaComplexity.NestedCover.ReadsBack],
    by simpa [C,Circuit.size] using live,by simp [C,Circuit.size]⟩,
    by simp [C,Monotone2],?_⟩
  intro X
  change (input X).getD out false = true ↔ source.elim id X = true
  cases source with
  | inl b =>
    change (input X).getD (n+b.toNat) false = true ↔ b = true
    rw [input,List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,Nat.add_sub_cancel_left]
    cases b <;> rfl
  | inr i =>
    change (input X).getD i.val false = true ↔ X i = true
    rw [input,List.getD_append _ _ _ _ (by simp)]
    simp

private theorem binary_test (useOr : Bool) {p r : (Fin n → Bool) → Prop}
    (left : MonotoneDecides a p) (right : MonotoneDecides b r) :
    MonotoneDecides (a+b+1) (fun X => if useOr then p X ∨ r X else p X ∧ r X) := by
  classical
  let tests (j : Fin 2) (X : Fin n → Bool) := if j = 0 then decide (p X) else decide (r X)
  let costs : Fin 2 → ℕ := ![a,b]
  have fits (j : Fin 2) : MonotoneDecides (costs j) (fun X => tests j X = true) := by
    fin_cases j
    · exact same left (fun X => by simp [tests])
    · exact same right (fun X => by simp [tests])
  let source (j : Fin 2) : Bool ⊕ (Fin n ⊕ Fin 2) := .inr (.inr j)
  let op : GateOp := if useOr then .or else .and
  let gate : Circuit := ⟨[⟨op,[0,1]⟩],2⟩
  have mono : Monotone2 gate := by
    intro g member
    have eq : g = ⟨op,[0,1]⟩ := by simpa [gate] using member
    subst g
    cases useOr <;> simp [op]
  have built := monotone_decides_substitute_budget tests costs fits source gate mono
  have eq : (∑ j, costs j)+gate.size = a+b+1 := by
    simp [Fin.sum_univ_two,costs,gate,Circuit.size]
  rw [eq] at built
  refine same built (fun X => ?_)
  change gate.eval (List.ofFn fun j => tests j X) = true ↔ _
  have ports : List.ofFn (fun j => tests j X) = [decide (p X),decide (r X)] := by
    simp [tests,List.ofFn_succ]
  rw [ports]
  cases useOr <;> by_cases hp : p X <;> by_cases hr : r X <;>
    simp [gate,op,hp,hr,Circuit.eval,Circuit.wires,GateOp.eval]

private theorem and_fits {p r : (Fin n → Bool) → Prop}
    (left : MonotoneDecides a p) (right : MonotoneDecides b r) :
    MonotoneDecides (a+b+1) (fun X => p X ∧ r X) :=
  binary_test false left right

private theorem or_fits {p r : (Fin n → Bool) → Prop}
    (left : MonotoneDecides a p) (right : MonotoneDecides b r) :
    MonotoneDecides (a+b+1) (fun X => p X ∨ r X) :=
  binary_test true left right

private theorem true_fits : MonotoneDecides 0 (fun _ : Fin n → Bool => True) :=
  same (raw (.inl true)) (fun _ => by simp)

private theorem false_fits : MonotoneDecides 0 (fun _ : Fin n → Bool => False) :=
  same (raw (.inl false)) (fun _ => by simp)

private def railCoord (right : Bool) (n q : ℕ) (i : Fin n) : Fin (3*n+1+4*q) :=
  if right then rightRailCoord n q i else leftRailCoord n q i

private def controlCoord (right : Bool) (n q : ℕ) (i : Fin (2*q)) : Fin (3*n+1+4*q) :=
  if right then rightControlCoord n q i else leftControlCoord n q i

private abbrev railBits (right : Bool) (X : Word n q) (i : Fin n) : Bool :=
  X (railCoord right n q i)

private def controlWeight (right : Bool) (X : Word n q) : ℕ :=
  hammingWeight (fun i : Fin (2*q) => X (controlCoord right n q i))

private def doubleRail (right : Bool) (X : Word n q) : Prop :=
  ∃ i, data X i = true ∧ railBits right X i = true

private def coverRail (right : Bool) (X : Word n q) : Prop :=
  ∀ i, data X i = true ∨ railBits right X i = true

private def railValue (C : Circuit) (right : Bool) (X : Word n q) : Bool :=
  C.eval (literalWord (data X) (railBits right X))

private def overflow (right : Bool) (X : Word n q) : Prop :=
  if right then doubleRail true X else
    (side X = true ∨ ∃ i, rightRail X i = true) ∨ doubleRail false X

private def enabled (C : Circuit) (right : Bool) (X : Word n q) : Prop :=
  if right then
    (side X = true ∧ ∀ i, leftRail X i = true) ∧
      (coverRail true X ∧ railValue C true X = true)
  else coverRail false X ∧ railValue C false X = true

open scoped Classical in
private noncomputable def pieceScore (C : Circuit) (right : Bool) (X : Word n q) : ℕ :=
  if overflow right X then 2*q else if enabled C right X then controlWeight right X else 0

private theorem weight_cap (right : Bool) (X : Word n q) : controlWeight right X ≤ 2*q := by
  unfold controlWeight hammingWeight
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

private theorem piece_cap (C : Circuit) (right : Bool) (X : Word n q) :
    pieceScore C right X ≤ 2*q := by
  classical
  unfold pieceScore
  split
  · exact le_rfl
  · split
    · exact weight_cap right X
    · exact Nat.zero_le _

private theorem double_fits (right : Bool) :
    MonotoneDecides (2*n) (doubleRail (n:=n) (q:=q) right) := by
  classical
  have each (i : Fin n) : MonotoneDecides 1 (fun X : Word n q =>
      data X i = true ∧ railBits right X i = true) :=
    and_fits (raw (.inr (dataCoord n q i))) (raw (.inr (railCoord right n q i)))
  change MonotoneDecides (2*n) (fun X : Word n q =>
    ∃ i, data X i = true ∧ railBits right X i = true)
  simpa [mul_comm] using monotone_decides_exists _ each

private theorem cover_fits (right : Bool) :
    MonotoneDecides (2*n) (coverRail (n:=n) (q:=q) right) := by
  classical
  have each (i : Fin n) : MonotoneDecides 1 (fun X : Word n q =>
      data X i = true ∨ railBits right X i = true) :=
    or_fits (raw (.inr (dataCoord n q i))) (raw (.inr (railCoord right n q i)))
  change MonotoneDecides (2*n) (fun X : Word n q =>
    ∀ i, data X i = true ∨ railBits right X i = true)
  simpa [mul_comm] using monotone_decides_forall _ each

private theorem rail_fits {C : Circuit} (mono : Monotone2 C) (right : Bool) :
    MonotoneDecides C.size (fun X : Word n q => railValue C right X = true) := by
  let src : Fin (n+n) → Bool ⊕ (Fin (3*n+1+4*q) ⊕ Fin 0) :=
    Fin.addCases (fun i => .inr (.inl (dataCoord n q i)))
      (fun i => .inr (.inl (railCoord right n q i)))
  let empty (i : Fin 0) : Word n q → Bool := i.elim0
  have built := monotone_decides_substitute (a:=0) empty (fun i => i.elim0) src C mono
  apply same (by simpa only [Nat.mul_zero,Nat.zero_add] using built)
  intro X
  have ports : (fun j => (src j).elim id (Sum.elim X (fun k => empty k X))) =
      Fin.addCases (data X) (railBits right X) := by
    funext i
    refine Fin.addCases (motive := fun j =>
      (src j).elim id (Sum.elim X (fun k => empty k X)) =
        Fin.addCases (data X) (railBits right X) j) ?_ ?_ i
    · intro j
      simp [src,data]
    · intro j
      simp only [src,Fin.addCases_right,Sum.elim_inr,Sum.elim_inl]
  simp [railValue,literalWord,ports]

private theorem overflow_left_fits :
    MonotoneDecides (3*n+2) (overflow (n:=n) (q:=q) false) := by
  classical
  have other : MonotoneDecides n (fun X : Word n q => ∃ i, rightRail X i = true) := by
    simpa [rightRail] using monotone_decides_exists _
      (fun i : Fin n => raw (.inr (rightRailCoord n q i)))
  have built := or_fits (or_fits (raw (.inr (sideCoord n q))) other)
    (double_fits (n:=n) (q:=q) false)
  exact larger (same built (fun _ => by rfl)) (by omega)

private theorem overflow_right_fits :
    MonotoneDecides (2*n) (overflow (n:=n) (q:=q) true) :=
  same (double_fits true) (fun _ => by rfl)

private theorem enabled_left_fits {C : Circuit} (mono : Monotone2 C) :
    MonotoneDecides (2*n+C.size+1) (enabled (n:=n) (q:=q) C false) :=
  same (and_fits (cover_fits false) (rail_fits mono false)) (fun _ => by rfl)

private theorem enabled_right_fits {C : Circuit} (mono : Monotone2 C) :
    MonotoneDecides (3*n+C.size+3) (enabled (n:=n) (q:=q) C true) := by
  classical
  have other : MonotoneDecides n (fun X : Word n q => ∀ i, leftRail X i = true) := by
    simpa [leftRail] using monotone_decides_forall _
      (fun i : Fin n => raw (.inr (leftRailCoord n q i)))
  have built := and_fits (and_fits (raw (.inr (sideCoord n q))) other)
    (and_fits (cover_fits true) (rail_fits mono true))
  exact larger (same built (fun _ => by rfl)) (by omega)

private def controlBudget (q : ℕ) : ℕ := (2*q)*(2*q-1)

private theorem weight_fits (right : Bool) (k : ℕ) :
    MonotoneDecides (controlBudget q) (fun X : Word n q => k ≤ controlWeight right X) := by
  simpa [controlBudget,controlWeight,hammingWeight] using monotone_decides_count_ge
    (fun (i : Fin (2*q)) (X : Word n q) => X (controlCoord right n q i))
    (fun i => raw (.inr (controlCoord right n q i))) k

private def partBudget (n q g : ℕ) : ℕ := 5*n+2*g+10+controlBudget q

private theorem piece_threshold (C : Circuit) (right : Bool) (k : ℕ)
    (mono : Monotone2 C) (small : C.size ≤ 2*(g+2)) :
    MonotoneDecides (partBudget n q g) (fun X : Word n q => k ≤ pieceScore C right X) := by
  classical
  by_cases zero : k = 0
  · exact same (larger true_fits (Nat.zero_le _)) (fun _ => by simp [zero])
  by_cases within : k ≤ 2*q
  swap
  · refine same (larger false_fits (Nat.zero_le _)) (fun X => ?_)
    exact iff_of_false id (fun yes => within (yes.trans (piece_cap C right X)))
  have test (X : Word n q) :
      (overflow right X ∨ enabled C right X ∧ k ≤ controlWeight right X) ↔
        k ≤ pieceScore C right X := by
    by_cases hit : overflow right X
    · simp [pieceScore,hit,within]
    · by_cases on : enabled C right X <;> simp [pieceScore,hit,on,zero]
  cases right
  · have built := or_fits (overflow_left_fits (n:=n) (q:=q))
      (and_fits (enabled_left_fits (n:=n) (q:=q) mono) (weight_fits false k))
    exact larger (same built test) (by unfold partBudget; omega)
  · have built := or_fits (overflow_right_fits (n:=n) (q:=q))
      (and_fits (enabled_right_fits (n:=n) (q:=q) mono) (weight_fits true k))
    exact larger (same built test) (by unfold partBudget; omega)

/-- The same monotone gate bound works for every threshold of the score. -/
def scoreThresholdBudget (n q g : ℕ) : ℕ := (2*q+1)*(2*partBudget n q g+2)

private theorem sum_threshold (A B : Circuit) (k : ℕ)
    (monoA : Monotone2 A) (monoB : Monotone2 B)
    (smallA : A.size ≤ 2*(g+2)) (smallB : B.size ≤ 2*(g+2)) :
    MonotoneDecides (scoreThresholdBudget n q g)
      (fun X : Word n q => k ≤ pieceScore A false X + pieceScore B true X) := by
  classical
  let test (i : Fin (2*q+1)) (X : Word n q) :=
    i.val ≤ pieceScore A false X ∧ k-i.val ≤ pieceScore B true X
  have each (i : Fin (2*q+1)) : MonotoneDecides (2*partBudget n q g+1) (test i) := by
    have compiled := and_fits
      (piece_threshold (n:=n) (q:=q) (g:=g) A false i.val monoA smallA)
      (piece_threshold (n:=n) (q:=q) (g:=g) B true (k-i.val) monoB smallB)
    simpa [test,two_mul] using compiled
  have built := monotone_decides_exists test each
  have budget : Fintype.card (Fin (2*q+1))*(2*partBudget n q g+1+1) =
      scoreThresholdBudget n q g := by simp [scoreThresholdBudget,Nat.add_assoc]
  rw [budget] at built
  refine same built (fun X => ?_)
  constructor
  · rintro ⟨i,leA,leB⟩
    omega
  · intro enough
    have bound := piece_cap A false X
    refine ⟨⟨pieceScore A false X,by omega⟩,le_rfl,?_⟩
    change k - pieceScore A false X ≤ pieceScore B true X
    omega

private theorem piece_odd (C : Circuit) (right : Bool) (X : Word n q) :
    pieceScore C right X % 2 = 1 ↔
      ¬ overflow right X ∧ enabled C right X ∧ controlWeight right X % 2 = 1 := by
  classical
  have even : (2*q)%2 = 0 := by omega
  by_cases hit : overflow right X
  · simp [pieceScore,hit,even]
  · by_cases on : enabled C right X <;> simp [pieceScore,hit,on]

private theorem exact_rails (right : Bool) (X : Word n q) :
    (¬ doubleRail right X ∧ coverRail right X) ↔
      ∀ i, railBits right X i = !(data X i) := by
  constructor
  · rintro ⟨noDouble,cover⟩ i
    have covered := cover i
    have atMostOne : ¬ (data X i = true ∧ railBits right X i = true) :=
      fun hit => noDouble ⟨i,hit⟩
    cases hb : data X i <;> cases hr : railBits right X i <;> simp_all
  · intro exactRail
    constructor
    · rintro ⟨i,onData,onRail⟩
      have exactBit := exactRail i
      rw [onData,onRail] at exactBit
      cases exactBit
    · intro i
      cases bit : data X i
      · exact Or.inr (by simpa [bit] using exactRail i)
      · exact Or.inl rfl

private theorem rail_exact_value {h : (Fin n → Bool) → Bool} {C : Circuit}
    (fits : ∀ z, C.eval (List.ofFn z ++ List.ofFn (fun i => !z i)) = h z)
    (right : Bool) (X : Word n q) (rails : ∀ i, railBits right X i = !(data X i)) :
    railValue C right X = h (data X) := by
  rw [railValue,funext rails,literalWord_eq_append]
  exact fits _

private theorem left_no_overflow (X : Word n q) :
    ¬ overflow false X ↔
      side X = false ∧ (∀ i, rightRail X i = false) ∧ ¬ doubleRail false X := by
  simp [overflow,not_or,not_exists,and_assoc]

private theorem left_odd {h : (Fin n → Bool) → Bool} {A : Circuit}
    (fits : ∀ z, A.eval (List.ofFn z ++ List.ofFn (fun i => !z i)) = h z)
    (X : Word n q) :
    pieceScore A false X % 2 = 1 ↔
      leftGuard h X ∧ hammingWeight (leftControl X) % 2 = 1 := by
  rw [piece_odd]
  constructor
  · rintro ⟨out,on,odd⟩
    obtain ⟨sideOff,otherOff,noDouble⟩ := (left_no_overflow X).mp out
    obtain ⟨cover,yes⟩ : coverRail false X ∧ railValue A false X = true := on
    have rails := (exact_rails false X).mp ⟨noDouble,cover⟩
    exact ⟨⟨sideOff,otherOff,rails,(rail_exact_value fits false X rails).symm.trans yes⟩,odd⟩
  · rintro ⟨⟨sideOff,otherOff,rails,yes⟩,odd⟩
    obtain ⟨noDouble,cover⟩ := (exact_rails false X).mpr rails
    exact ⟨(left_no_overflow X).mpr ⟨sideOff,otherOff,noDouble⟩,
      ⟨cover,(rail_exact_value fits false X rails).trans yes⟩,odd⟩

private theorem right_odd {h : (Fin n → Bool) → Bool} {B : Circuit}
    (fits : ∀ z, B.eval (List.ofFn z ++ List.ofFn (fun i => !z i)) = !(h z))
    (X : Word n q) :
    pieceScore B true X % 2 = 1 ↔
      rightGuard h X ∧ hammingWeight (rightControl X) % 2 = 1 := by
  rw [piece_odd]
  constructor
  · rintro ⟨out,on,odd⟩
    obtain ⟨⟨sideOn,otherOn⟩,cover,yes⟩ :
        (side X = true ∧ ∀ i, leftRail X i = true) ∧
          (coverRail true X ∧ railValue B true X = true) := on
    have rails := (exact_rails true X).mp ⟨out,cover⟩
    have off : !(h (data X)) = true := (rail_exact_value fits true X rails).symm.trans yes
    exact ⟨⟨sideOn,otherOn,rails,by simpa using off⟩,odd⟩
  · rintro ⟨⟨sideOn,otherOn,rails,off⟩,odd⟩
    obtain ⟨noDouble,cover⟩ := (exact_rails true X).mpr rails
    have yes : railValue B true X = true := by
      rw [rail_exact_value fits true X rails,off]
      rfl
    exact ⟨noDouble,⟨⟨sideOn,otherOn⟩,cover,yes⟩,odd⟩

private theorem score_parity {h : (Fin n → Bool) → Bool} {A B : Circuit}
    (fitA : ∀ z, A.eval (List.ofFn z ++ List.ofFn (fun i => !z i)) = h z)
    (fitB : ∀ z, B.eval (List.ofFn z ++ List.ofFn (fun i => !z i)) = !(h z))
    (X : Word n q) :
    (pieceScore A false X + pieceScore B true X) % 2 = (target h X).toNat := by
  have left := left_odd fitA X
  have right := right_odd fitB X
  have exclude (leftOdd : pieceScore A false X % 2 = 1)
      (rightOdd : pieceScore B true X % 2 = 1) : False :=
    Bool.false_ne_true ((left.mp leftOdd).1.1.symm.trans (right.mp rightOdd).1.1)
  have sum :
      (pieceScore A false X + pieceScore B true X) % 2 = 1 ↔
        pieceScore A false X % 2 = 1 ∨ pieceScore B true X % 2 = 1 := by
    rw [Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one (pieceScore A false X) with a0 | a1 <;>
      rcases Nat.mod_two_eq_zero_or_one (pieceScore B true X) with b0 | b1
    · simp [a0,b0]
    · simp [a0,b1]
    · simp [a1,b0]
    · exact (exclude a1 b1).elim
  have iffBit : (pieceScore A false X + pieceScore B true X) % 2 = 1 ↔ target h X = true := by
    simpa [target,left,right] using sum
  cases bit : target h X
  · have notOdd : (pieceScore A false X + pieceScore B true X) % 2 ≠ 1 := by
      simpa [bit] using iffBit
    simpa using (Nat.mod_two_eq_zero_or_one (pieceScore A false X +
      pieceScore B true X)).resolve_right notOdd
  · exact iffBit.mpr bit

/-- The parity target has a bounded integer score with uniformly small
monotone threshold circuits. -/
theorem exists_cheap_score {h : (Fin n → Bool) → Bool} (source : Cb (Fin n) g h) :
    ∃ S : Word n q → ℕ, (∀ X, S X ≤ 4*q) ∧
      (∀ X, S X % 2 = (target h X).toNat) ∧
      ∀ k : ℕ, MonotoneComputes (scoreThresholdBudget n q g) (fun X => decide (k ≤ S X)) := by
  obtain ⟨A,monoA,sizeA,fitA⟩ := dualRail n (g+1) h (hasCircuitSize_of_cb source)
  obtain ⟨B,monoB,sizeB,fitB⟩ :=
    dualRail n (g+2) (fun X => !h X) (hasCircuitSize_of_cb source.not)
  let S (X : Word n q) : ℕ := pieceScore A false X + pieceScore B true X
  refine ⟨S,?_,score_parity fitA fitB,?_⟩
  · intro X
    have boundA := piece_cap A false X
    have boundB := piece_cap B true X
    dsimp [S]
    omega
  · intro k
    classical
    have built := sum_threshold (n:=n) (q:=q) (g:=g) A B k monoA monoB
      (sizeA.trans (by omega)) sizeB
    exact same built (fun X => by simp [S])

def scoreGateBudget (n q g : ℕ) : ℕ :=
  (2*q)*scoreThresholdBudget n q g + (2*q+1)*scoreThresholdBudget n q g +
    4*(2*q)+2*(2*q+1)

theorem negation_compiles_target {h : (Fin n → Bool) → Bool} {r : ℕ}
    (source : Cb (Fin n) g h) (power : q+1 = 2^r) :
    NegationComputes (scoreGateBudget n q g) (r+1) (target (q:=q) h) := by
  obtain ⟨S,cap,parity,thresholds⟩ := exists_cheap_score (q:=q) source
  have room : 2*q+1 ≤ 2^(r+1) := by
    rw [pow_succ,← power]
    omega
  have built := negation_compiles_of_score_thresholds (M:=2*q+1) S parity
    (fun X => by have := cap X; omega) (by omega) room (fun k _ _ => thresholds k)
  simpa [scoreGateBudget] using built

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
