import MinPlusZeroTest
import PEqualNP.Outside.L_lib_1196
import PEqualNP.Outside.L_lib_1274

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit GateOp)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_1196
open PEqualNP.Outside.L_lib_1274_aux
open scoped BigOperators

variable {n : ℕ}

structure Comparator (n : ℕ) where
  high : Fin n
  low : Fin n
  different : high ≠ low

private def Comparator.replace {A : Type*} (c : Comparator n) (old : Fin n → A)
    (high low : A) (i : Fin n) : A :=
  if i = c.high then high else if i = c.low then low else old i

@[simp] private theorem Comparator.replace_high {A : Type*} (c : Comparator n)
    (old : Fin n → A) (high low : A) : c.replace old high low c.high = high := by
  simp [Comparator.replace]

@[simp] private theorem Comparator.replace_low {A : Type*} (c : Comparator n)
    (old : Fin n → A) (high low : A) : c.replace old high low c.low = low := by
  simp [Comparator.replace, c.different.symm]

/-- One comparator replaces the two channels by their maximum and minimum. -/
def Comparator.apply (c : Comparator n) (x : Fin n → Bool) : Fin n → Bool :=
  c.replace x (x c.high || x c.low) (x c.high && x c.low)

def runComparators : List (Comparator n) → (Fin n → Bool) → Fin n → Bool
  | [], x => x
  | c :: rest, x => runComparators rest (c.apply x)

private theorem reverse_plan {S R X : Type} (K : Sort1196.Kit S R X)
    (plan : List (Comparator n)) (s : S) (ins seed : Fin n → Sort1196.Tap K s)
    (ready : ∀ i, (seed i).val = fun x => !(runComparators plan (fun j => (ins j).val x) i)) :
    ∃ (t : S) (out : Fin n → Sort1196.Tap K t), K.Ext s t ∧ K.cost t ≤ K.cost s + 6*plan.length ∧
      K.nots t = K.nots s ∧ ∀ i, (out i).val = fun x => !((ins i).val x) := by
  induction plan generalizing s with
  | nil => exact ⟨s,seed,K.ext_refl _,by simp,rfl,ready⟩
  | cons c rest ih =>
    obtain ⟨u,lo,hi,forwardExt,loVal,hiVal,forwardCost,forwardNots⟩ :=
      Sort1196.compare K s (ins c.high) (ins c.low)
    let forward := c.replace (fun i => Sort1196.Tap.lift K forwardExt (ins i)) hi lo
    let seedUp (i : Fin n) := Sort1196.Tap.lift K forwardExt (seed i)
    have forwardValue (x : X) : (fun i => (forward i).val x) = c.apply (fun i => (ins i).val x) := by
      funext i
      by_cases atHigh : i = c.high
      · subst i
        simpa only [forward, Comparator.apply, Comparator.replace_high] using congrFun hiVal x
      · by_cases atLow : i = c.low
        · subst i
          simpa only [forward, Comparator.apply, Comparator.replace_low] using congrFun loVal x
        · simp only [forward, Comparator.apply, Comparator.replace, ite_eq_right atHigh, ite_eq_right atLow,
            Sort1196.Tap.lift]
    have tailReady (i : Fin n) : (seedUp i).val = fun x =>
        !(runComparators rest (fun j => (forward j).val x) i) := by
      funext x
      change (seed i).val x = !(runComparators rest (fun j => (forward j).val x) i)
      rw [forwardValue x]
      exact congrFun (ready i) x
    obtain ⟨v,neg,restExt,restCost,restNots,negVal⟩ := ih u forward seedUp tailReady
    let lifted (i : Fin n) := Sort1196.Tap.lift K (K.ext_trans forwardExt restExt) (ins i)
    have negLo : (neg c.low).val = fun x => !((lifted c.high).val x && (lifted c.low).val x) := by
      rw [negVal c.low]
      funext x
      simp only [forward, Comparator.replace_low, loVal, lifted, Sort1196.Tap.lift]
    have negHi : (neg c.high).val = fun x => !((lifted c.high).val x || (lifted c.low).val x) := by
      rw [negVal c.high]
      funext x
      simp only [forward, Comparator.replace_high, hiVal, lifted, Sort1196.Tap.lift]
    obtain ⟨t,negHigh,negLow,reverseExt,reverseHigh,reverseLow,reverseCost,reverseNots⟩ :=
      Sort1196.inverse_compare K v (lifted c.high) (lifted c.low) (neg c.low) (neg c.high) negLo negHi
    let out := c.replace (fun i => Sort1196.Tap.lift K reverseExt (neg i)) negHigh negLow
    refine ⟨t,out,K.ext_trans (K.ext_trans forwardExt restExt) reverseExt, ?_,
      reverseNots.trans (restNots.trans forwardNots), ?_⟩
    · simp only [List.length_cons, Nat.mul_succ]
      omega
    · intro i
      by_cases atHigh : i = c.high
      · subst i
        simpa only [out, Comparator.replace_high, lifted, Sort1196.Tap.lift] using reverseHigh
      · by_cases atLow : i = c.low
        · subst i
          simpa only [out, Comparator.replace_low, lifted, Sort1196.Tap.lift] using reverseLow
        · simpa only [out, forward, Comparator.replace, ite_eq_right atHigh, ite_eq_right atLow,
            Sort1196.Tap.lift] using negVal i

private theorem raw_input_read (X : Fin n → Bool) (i : Fin n) :
    (input X).getD i.val false = X i := by
  change (List.ofFn X ++ [false,true]).getD i.val false = X i
  rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem constant_input_read (X : Fin n → Bool) (b : Bool) :
    (input X).getD (n+b.toNat) false = b := by
  change (List.ofFn X ++ [false,true]).getD (n+b.toNat) false = b
  rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  cases b <;> rfl

private def wireOfSource (p : Bool ⊕ Fin n) : ℕ := p.elim (fun b => n+b.toNat) Fin.val

private theorem wireOfSource_lt (p : Bool ⊕ Fin n) : wireOfSource p < n+2 := by
  rcases p with b | i
  · cases b <;> simp [wireOfSource]
  · have bound := i.isLt
    change i.val < n+2
    omega

private theorem read_source (X : Fin n → Bool) (p : Bool ⊕ Fin n) :
    (input X).getD (wireOfSource p) false = p.elim id X := by
  rcases p with b | i
  · exact constant_input_read X b
  · exact raw_input_read X i

private theorem monotone_of_no_not (C : Circuit) (fan : FanInTwo C)
    (none : PEqualNP.NotBracket.notCount C = 0) : Monotone2 C := by
  intro g found
  obtain ⟨kind,arity⟩ := fan g found
  refine ⟨?_,arity⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at kind ⊢
  rcases kind with a | o | negative
  · exact Or.inl a
  · exact Or.inr o
  · have empty := List.length_eq_zero_iff.mp none
    have absent := List.filter_eq_nil_iff.mp empty g found
    simp [negative] at absent

/-- Reverse a known final comparator word with projected raw inputs. The
projection lets additional channels read a constant, as in padded sorting. -/
theorem exists_inverter_of_projected_sorter {m : ℕ} (plan : List (Comparator m))
    (source : Fin m → Bool ⊕ Fin n) (target : Fin m → Bool) :
    ∃ (D : Circuit) (tap : Fin m → ℕ), Admissible n (6*plan.length) D ∧ Monotone2 D ∧
      (∀ i, tap i < n+2+D.size) ∧
      ∀ X, runComparators plan (fun i => (source i).elim id X) = target →
        ∀ i, (D.wires (input X)).getD (tap i) false = !((source i).elim id X) := by
  let Valid := {X : Fin n → Bool // runComparators plan (fun i => (source i).elim id X) = target}
  let words (X : Valid) := input X.val
  have length (X : Valid) : (words X).length = n+2 := by simp [words,input]
  let s := DervishBuild1196.Build.empty (n+2)
  let K := DervishBuild1196.Build.sortKit length
  let fromSource (p : Bool ⊕ Fin n) : Sort1196.Tap K s :=
    ⟨wireOfSource p, fun X => p.elim id X.val, by
      have read := DervishBuild1196.Build.read_input length s (wireOfSource p) (wireOfSource_lt p)
      exact ⟨read.1,fun X => (read.2 X).trans (read_source X.val p)⟩⟩
  let ins (i : Fin m) := fromSource (source i)
  let seed (i : Fin m) := fromSource (.inl (!(target i)))
  have ready (i : Fin m) : (seed i).val = fun X => !(runComparators plan (fun j => (ins j).val X) i) := by
    funext X
    change (!(target i)) = !(runComparators plan (fun j => (source j).elim id X.val) i)
    rw [X.property]
  obtain ⟨t,out,_,budget,neg,correct⟩ := reverse_plan K plan s ins seed ready
  let D : Circuit := ⟨t.gates,n⟩
  have cap : D.size ≤ 6*plan.length := by
    change t.cost ≤ s.cost+6*plan.length at budget
    change t.gates.length ≤ _
    simpa [s,DervishBuild1196.Build.cost,DervishBuild1196.Build.empty] using budget
  have noNot : PEqualNP.NotBracket.notCount D = 0 := neg
  have reads (i : Fin m) : DervishBuild1196.Build.Read words t (out i).wire (out i).val := (out i).read
  refine ⟨D,fun i => (out i).wire,⟨t.fan,t.back,?_,cap⟩,monotone_of_no_not D t.fan noNot,
    fun i => (reads i).1,?_⟩
  · change n < n+2+D.size
    omega
  · intro X valid i
    exact ((reads i).2 ⟨X,valid⟩).trans (congrFun (correct i) ⟨X,valid⟩)

/-- Reverse a comparator plan when its final word is fixed. All output taps
share a gate list, and the raw wires provide the positive rails. -/
theorem exists_inverter_of_constant_sorter (plan : List (Comparator n)) (target : Fin n → Bool) :
    ∃ (D : Circuit) (tap : Fin n → ℕ), Admissible n (6*plan.length) D ∧ Monotone2 D ∧
      (∀ i, tap i < n+2+D.size) ∧
      ∀ X, runComparators plan X = target → ∀ i, (D.wires (input X)).getD (tap i) false = !(X i) :=
  exists_inverter_of_projected_sorter plan Sum.inr target

def hammingWeight (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

private theorem Comparator.apply_permutation (c : Comparator n) (x : Fin n → Bool) :
    ∃ p : Equiv.Perm (Fin n), c.apply x = fun i => x (p i) := by
  by_cases switch : x c.high = false ∧ x c.low = true
  · refine ⟨Equiv.swap c.high c.low, ?_⟩
    funext i
    by_cases atHigh : i = c.high
    · subst i
      simp [Comparator.apply, switch.1, switch.2]
    · by_cases atLow : i = c.low
      · subst i
        simp [Comparator.apply, switch.1, switch.2]
      · simp [Comparator.apply, Comparator.replace, atHigh, atLow, Equiv.swap_apply_of_ne_of_ne atHigh atLow]
  · refine ⟨Equiv.refl _, ?_⟩
    funext i
    by_cases atHigh : i = c.high
    · subst i
      cases high : x c.high <;> cases low : x c.low <;> simp_all [Comparator.apply]
    · by_cases atLow : i = c.low
      · subst i
        cases high : x c.high <;> cases low : x c.low <;> simp_all [Comparator.apply]
      · simp [Comparator.apply,Comparator.replace,atHigh,atLow]

private theorem Comparator.weight_apply (c : Comparator n) (x : Fin n → Bool) :
    hammingWeight (c.apply x) = hammingWeight x := by
  obtain ⟨p, permutes⟩ := c.apply_permutation x
  rw [permutes]
  unfold hammingWeight
  let a := Finset.univ.filter (fun i => x (p i) = true)
  let b := Finset.univ.filter (fun i => x i = true)
  have perm : ↥a ≃ ↥b := Equiv.subtypeEquiv p (by intro i; simp [a,b])
  simpa only [Fintype.card_coe, a, b] using Fintype.card_congr perm

theorem runComparators_weight (plan : List (Comparator n)) (x : Fin n → Bool) :
    hammingWeight (runComparators plan x) = hammingWeight x := by
  induction plan generalizing x with
  | nil => rfl
  | cons c rest ih => exact (ih (c.apply x)).trans (c.weight_apply x)

theorem sorted_word (x : Fin n → Bool) (ordered : Monotone x) {q : ℕ} (weight : hammingWeight x = q) :
    x = fun i => decide (n-q ≤ i.val) := by
  let selected := Finset.univ.filter (fun i => x i = true)
  have card : selected.card = q := weight
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro atI
    have sub : Finset.Ici i ⊆ selected := by
      intro j mem
      have val := ordered (Finset.mem_Ici.mp mem)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hit : x j
      · rw [atI,hit] at val
        exact ((by decide : ¬ ((true : Bool) ≤ false)) val).elim
      · rfl
    have enough := Finset.card_le_card sub
    rw [Fin.card_Ici, card] at enough
    have below := i.isLt
    omega
  · intro large
    by_contra absent
    have off : x i = false := Bool.eq_false_of_not_eq_true absent
    have sub : selected ⊆ Finset.Ioi i := by
      intro j mem
      have on : x j = true := (Finset.mem_filter.mp mem).2
      apply Finset.mem_Ioi.mpr
      by_contra notLater
      have impossible := ordered (le_of_not_gt notLater)
      rw [on,off] at impossible
      exact (by decide : ¬ ((true : Bool) ≤ false)) impossible
    have enough := Finset.card_le_card sub
    rw [Fin.card_Ioi, card] at enough
    have below := i.isLt
    omega

/-- A sorting schedule gives a shared monotone inverter on any Hamming layer,
with at most six gates per comparator. -/
theorem exists_slice_inverter (plan : List (Comparator n)) (q : ℕ)
    (sorts : ∀ X, Monotone (runComparators plan X)) :
    ∃ (D : Circuit) (tap : Fin n → ℕ), Admissible n (6*plan.length) D ∧ Monotone2 D ∧
      (∀ i, tap i < n+2+D.size) ∧
      ∀ X, hammingWeight X = q → ∀ i, (D.wires (input X)).getD (tap i) false = !(X i) := by
  let seed : Fin n → Bool := fun i => decide (n-q ≤ i.val)
  obtain ⟨D,tap,fit,mono,live,correct⟩ := exists_inverter_of_constant_sorter plan seed
  refine ⟨D,tap,fit,mono,live,fun X layer => correct X ?_⟩
  exact sorted_word _ (sorts X) ((runComparators_weight plan X).trans layer)

private abbrev RawComparator := ℕ × ℕ × Bool

private abbrev comparatorFits (m : ℕ) (c : RawComparator) : Prop :=
  c.1 < m ∧ c.2.1 < m ∧ c.1 ≠ c.2.1

private def typedComparator {m : ℕ} (c : RawComparator) (fit : comparatorFits m c) : Comparator m := by
  let a : Fin m := ⟨c.1,fit.1⟩
  let b : Fin m := ⟨c.2.1,fit.2.1⟩
  have different : a ≠ b := fun eq => fit.2.2 (congrArg Fin.val eq)
  exact if c.2.2 then ⟨b,a,different.symm⟩ else ⟨a,b,different⟩

private def typedPlan {m : ℕ} (net : List RawComparator) (fit : ∀ c∈net, comparatorFits m c) :
    List (Comparator m) := net.pmap typedComparator fit

private theorem typedComparator_agrees {m : ℕ} (c : RawComparator) (fit : comparatorFits m c)
    (x : ℕ → Bool) :
    (typedComparator c fit).apply (fun i => x i.val) = fun i => Net1274.cmpB c x i.val := by
  obtain ⟨a,b,asc⟩ := c
  have different : a ≠ b := fit.2.2
  funext i
  cases asc <;> by_cases atA : i.val = a <;> by_cases atB : i.val = b <;>
    simp_all [typedComparator, Comparator.apply, Comparator.replace, Net1274.cmpB, Fin.ext_iff,
      Bool.or_comm, Bool.and_comm]

private theorem typedPlan_agrees {m : ℕ} (net : List RawComparator)
    (fit : ∀ c∈net, comparatorFits m c) (x : ℕ → Bool) :
    runComparators (typedPlan net fit) (fun i => x i.val) = fun i => Net1274.runB net x i.val := by
  induction net generalizing x with
  | nil => rfl
  | cons c rest ih =>
    have first := fit c List.mem_cons_self
    simp only [typedPlan, List.pmap_cons, runComparators]
    rw [typedComparator_agrees c first, Net1274.runB_cons c rest x first.2.2]
    exact ih (fun d mem => fit d (List.mem_cons_of_mem _ mem)) (Net1274.cmpB c x)

private def paddedWord (X : Fin n → Bool) (j : ℕ) : Bool := if inside : j<n then X ⟨j,inside⟩ else false

private def paddedSource (p : ℕ) (i : Fin (2^p)) : Bool ⊕ Fin n :=
  if inside : i.val < n then .inr ⟨i.val,inside⟩ else .inl false

private theorem paddedSource_value (p : ℕ) (X : Fin n → Bool) :
    (fun i => (paddedSource p i).elim id X) = fun i => paddedWord X i.val := by
  funext i
  by_cases inside : i.val < n <;> simp [paddedSource,paddedWord,inside]

private theorem cnt_paddedWord {N : ℕ} (room : n ≤ N) (X : Fin n → Bool) :
    Net1274.cnt N (paddedWord X) = hammingWeight X := by
  have extra : ∑ j ∈ Finset.range (N-n), (paddedWord X (n+j)).toNat = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [paddedWord]
  unfold Net1274.cnt
  rw [show N = n+(N-n) by omega, Finset.sum_range_add, extra, add_zero]
  rw [Finset.sum_range (fun j => (paddedWord X j).toNat)]
  have bit (i : Fin n) : (paddedWord X i.val).toNat = if X i = true then 1 else 0 := by
    simp only [paddedWord, dite_eq_left i.isLt]
    cases X i <;> rfl
  simp_rw [bit]
  rw [Finset.sum_boole]
  rfl

/-- Batcher's network gives all complement rails on a Hamming layer with
`3 * 2^p * p * (p+1) / 2` gates. Extra channels use the shared false wire. -/
theorem exists_bitonic_slice_inverter (p q : ℕ) (room : n ≤ 2^p) :
    ∃ (D : Circuit) (tap : Fin n → ℕ), Admissible n (3 * 2^p * p * (p+1) / 2) D ∧ Monotone2 D ∧
      (∀ i, tap i < n+2+D.size) ∧
      ∀ X, hammingWeight X = q → ∀ i, (D.wires (input X)).getD (tap i) false = !(X i) := by
  let plan := typedPlan (Net1274.sortNet p) (Net1274.sortNet_mem p)
  let source : Fin (2^p) → Bool ⊕ Fin n := paddedSource p
  let target (i : Fin (2^p)) := decide (i.val < q)
  obtain ⟨D,tap,fit,mono,live,correct⟩ := exists_inverter_of_projected_sorter plan source target
  have planSize : plan.length = (Net1274.sortNet p).length := by simp [plan, typedPlan]
  have doubled : 2*(6*plan.length) = 3 * 2^p * p * (p+1) := calc
    _ = 3*(4*plan.length) := by ring
    _ = 3*(p*(p+1)*2^p) := by rw [planSize, Net1274.sortNet_length]
    _ = _ := by ring
  have bound : 6*plan.length ≤ (3 * 2^p * p * (p+1))/2 := by omega
  refine ⟨D, fun i => tap (Fin.castLE room i),
    ⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans bound⟩,mono,fun i => live _,?_⟩
  intro X layer i
  have sorted : runComparators plan (fun j => (source j).elim id X) = target := by
    rw [show (fun j => (source j).elim id X) = fun j => paddedWord X j.val from paddedSource_value p X]
    rw [typedPlan_agrees]
    funext j
    have step := Net1274.sortNet_thr p (paddedWord X) (j.val+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, cnt_paddedWord room X, layer] at step
    exact step
  have read := correct X sorted (Fin.castLE room i)
  simpa [source,paddedSource,i.isLt] using read

end PEqualNP.ResolutionCover.SliceComparator
