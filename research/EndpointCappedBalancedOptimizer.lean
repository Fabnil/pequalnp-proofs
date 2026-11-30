import TopCappedBalancedOptimizer

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open BalancedSlice (ApproximatesBalanced)
open PerfectCover (Triple perfectCNF)
open Polytope (point selectedCoordinates weightedScore)
open scoped BigOperators

variable {V : Type} {s : ℕ}

private def append (C : Circuit V s) (g : Gate V s) : Circuit V (s+1) where
  gates := Fin.lastCases (motive := fun i => Gate V i.val) g C.gates
  output := Fin.last s

private theorem append_previous (C : Circuit V s) (g : Gate V s) (i : Fin s) :
    (append C g).gates i.castSucc = C.gates i := by simp [append]

private theorem append_last (C : Circuit V s) (g : Gate V s) :
    (append C g).gates (Fin.last s) = g := by simp [append]

private theorem eval_append_previous (C : Circuit V s) (g : Gate V s) (w : V → ℝ) (i : Fin s) :
    eval (append C g) w i.castSucc = eval C w i := by
  have prior (a : Fin i.val) :
      eval (append C g) w (child i.castSucc a) = eval C w (child i a) :=
    eval_append_previous C g w (child i a)
  conv_lhs => rw [eval, append_previous]
  conv_rhs => rw [eval]
  cases C.gates i <;> simp only [prior]
termination_by i.val
decreasing_by exact child_lt _ _

private theorem eval_append (C : Circuit V s) (g : Gate V s) (w : V → ℝ) :
    eval (append C g) w (append C g).output =
      match g with
      | .input v => w v
      | .constant r => r
      | .add a b => eval C w a + eval C w b
      | .maximum a b => max (eval C w a) (eval C w b)
      | .scale r _ a => r * eval C w a := by
  have prior (a : Fin s) :
      eval (append C g) w (child (Fin.last s) a) = eval C w a :=
    eval_append_previous C g w a
  change eval (append C g) w (Fin.last s) = _
  rw [eval, append_last]
  cases g <;> simp only [prior]

private theorem append_shared (C : Circuit V s) (shape : SharedMinusUnit C) (g : Gate V s)
    (basis : g.IsUnitConstantBasis)
    (fresh : g = .constant (-1) → ∀ i, C.gates i ≠ .constant (-1)) :
    SharedMinusUnit (append C g) := by
  constructor
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · rw [append_previous]
      exact shape.basis j
    · rw [append_last]
      exact basis
  · intro i j hi hj
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨b,rfl⟩ | rfl
    · rw [append_previous] at hi hj
      exact congrArg Fin.castSucc (shape.unique_negative a b hi hj)
    · rw [append_previous] at hi
      rw [append_last] at hj
      exact (fresh hj a hi).elim
    · rw [append_last] at hi
      rw [append_previous] at hj
      exact (fresh hi b hj).elim
    · rfl

private theorem append_without_minus (C : Circuit V s) (shape : SharedMinusUnit C)
    (g : Gate V s) (basis : g.IsUnitConstantBasis) (other : g ≠ .constant (-1)) :
    SharedMinusUnit (append C g) :=
  append_shared C shape g basis (fun h => (other h).elim)

private theorem ensure_minus (C : Circuit V s) (shape : SharedMinusUnit C) :
    ∃ (t : ℕ) (D : Circuit V t) (grow : s ≤ t) (neg : Fin t), t ≤ s+1 ∧
      SharedMinusUnit D ∧ (∀ w i, eval D w (Fin.castLE grow i) = eval C w i) ∧
      ∀ w, eval D w neg = -1 := by
  classical
  by_cases existing : ∃ i, C.gates i = .constant (-1)
  · obtain ⟨i, exactGate⟩ := existing
    exact ⟨s,C,le_rfl,i,by omega,shape,fun _ _ => rfl,fun w => by rw [eval,exactGate]⟩
  · let g : Gate V s := .constant (-1)
    exact ⟨s+1,append C g,Nat.le_succ _,Fin.last s,le_rfl,
      append_shared C shape g (by simp [g, Gate.IsUnitConstantBasis]) (fun _ i hi => existing ⟨i,hi⟩),
      eval_append_previous C g,fun w => eval_append C g w⟩

private noncomputable def combine (takeMax : Bool) (a b : ℝ) : ℝ :=
  if takeMax then max a b else a+b

private noncomputable def inputFold (takeMax : Bool) (w : V → ℝ) (xs : List V) : ℝ :=
  xs.foldr (fun i r => combine takeMax (w i) r) 0

private theorem append_fold (C : Circuit V s) (shape : SharedMinusUnit C)
    (takeMax : Bool) (xs : List V) :
    ∃ (t : ℕ) (D : Circuit V t) (grow : s ≤ t), t ≤ s+2*xs.length+1 ∧
      SharedMinusUnit D ∧ (∀ w i, eval D w (Fin.castLE grow i) = eval C w i) ∧
      ∀ w, eval D w D.output = inputFold takeMax w xs := by
  induction xs with
  | nil =>
    let z : Gate V s := .constant 0
    refine ⟨s+1,append C z,Nat.le_succ _,by simp,?_,eval_append_previous C z,fun w => eval_append C z w⟩
    exact append_without_minus C shape z (by simp [z, Gate.IsUnitConstantBasis]) (by norm_num [z])
  | cons a xs ih =>
    obtain ⟨t,D,grow,cap,good,prior,evaluate⟩ := ih
    let Q := append D (.input a)
    let op : Gate V (t+1) :=
      if takeMax then .maximum Q.output D.output.castSucc else .add Q.output D.output.castSucc
    let al := grow.trans (by omega : t ≤ t+1+1)
    have goodQ : SharedMinusUnit Q := append_without_minus D good (.input a) trivial (by simp)
    have allowed : op.IsUnitConstantBasis := by cases takeMax <;> trivial
    have noMinus : op ≠ .constant (-1) := by cases takeMax <;> simp [op]
    refine ⟨t+1+1,append Q op,al,by simp only [List.length_cons]; omega,
      append_without_minus Q goodQ op allowed noMinus,?_,?_⟩
    · intro w i
      rw [show Fin.castLE al i = (Fin.castLE grow i).castSucc.castSucc from Fin.ext rfl,
        eval_append_previous,eval_append_previous,prior]
    · intro w
      rw [eval_append]
      have head : eval Q w Q.output = w a := eval_append D (.input a) w
      have tail : eval Q w D.output.castSucc = inputFold takeMax w xs :=
        (eval_append_previous D (.input a) w D.output).trans (evaluate w)
      cases takeMax <;> simp [op,combine,inputFold,head,tail]

private theorem add_multiple (C : Circuit V s) (shape : SharedMinusUnit C)
    (base step : Fin s) (k : ℕ) :
    ∃ (t : ℕ) (D : Circuit V t) (grow : s ≤ t) (out : Fin t), t ≤ s+k ∧
      SharedMinusUnit D ∧ (∀ w i, eval D w (Fin.castLE grow i) = eval C w i) ∧
      ∀ w, eval D w out = eval C w base+(k:ℝ)*eval C w step := by
  induction k with
  | zero => exact ⟨s,C,le_rfl,base,by omega,shape,fun _ _ => rfl,fun _ => by simp⟩
  | succ k ih =>
    obtain ⟨t,D,grow,out,cap,good,prior,run⟩ := ih
    let g : Gate V t := .add out (Fin.castLE grow step)
    let al := grow.trans (Nat.le_succ t)
    refine ⟨t+1,append D g,al,Fin.last t,by omega,
      append_without_minus D good g trivial (by simp [g]),?_,?_⟩
    · intro w i
      rw [show Fin.castLE al i = (Fin.castLE grow i).castSucc from Fin.ext rfl,
        eval_append_previous,prior]
    · intro w
      change eval (append D g) w (append D g).output = _
      rw [eval_append]
      simp [g,prior,run,Nat.cast_succ]
      ring

private theorem inputFold_sum (w : V → ℝ) (xs : List V) :
    inputFold false w xs = (xs.map w).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [inputFold,combine, ← ih]

private theorem inputFold_le (w : V → ℝ) (xs : List V) (u : ℝ) (nonnegative : 0 ≤ u)
    (bound : ∀ v∈xs, w v ≤ u) : inputFold true w xs ≤ u := by
  induction xs with
  | nil => exact nonnegative
  | cons a xs ih =>
    exact max_le (bound a (List.mem_cons_self ..)) (ih (fun v hv =>
      bound v (List.mem_cons_of_mem _ hv)))

private theorem le_inputFold (w : V → ℝ) (xs : List V) {a : V} (member : a∈xs) :
    w a ≤ inputFold true w xs := by
  induction xs with
  | nil => simp at member
  | cons v xs ih =>
    change w a ≤ max (w v) (inputFold true w xs)
    rcases List.mem_cons.mp member with rfl | old
    · exact le_max_left ..
    · exact (ih old).trans (le_max_right ..)

private theorem eval_mono_inputs (C : Circuit V s) (w u : V → ℝ)
    (below : ∀ v, w v ≤ u v) (i : Fin s) : eval C w i ≤ eval C u i := by
  have prior (a : Fin i.val) := eval_mono_inputs C w u below (child i a)
  conv_lhs => rw [eval]
  conv_rhs => rw [eval]
  cases C.gates i with
  | input v => exact below v
  | constant r => exact le_rfl
  | add a b => exact add_le_add (prior a) (prior b)
  | maximum a b => exact max_le_max (prior a) (prior b)
  | scale r positive a => exact mul_le_mul_of_nonneg_left (prior a) positive.le
termination_by i.val
decreasing_by exact child_lt _ _

private theorem attach_calibration [Fintype V] (C : Circuit V s) (shape : SharedMinusUnit C)
    (q : ℕ) (rows : Finset V) :
    ∃ (t : ℕ) (D : Circuit V t), t ≤ s+2*Fintype.card V+q+2*rows.card+6 ∧ SharedMinusUnit D ∧
      ∀ w, eval D w D.output = max (∑ i ∈ rows, w i)
        (eval C w C.output+(q:ℝ)*(inputFold true w (Finset.univ : Finset V).toList-2)) := by
  obtain ⟨r,P,grow,neg,cap,minusShape,keep,negative⟩ := ensure_minus C shape
  obtain ⟨t,Q,growQ,capQ,shapeQ,keepQ,fold⟩ :=
    append_fold P minusShape true (Finset.univ : Finset V).toList
  let negQ := Fin.castLE growQ neg
  let g : Gate V t := .add Q.output negQ
  let L := append Q g
  let h : Gate V (t+1) := .add L.output negQ.castSucc
  let P' := append L h
  have shapeL : SharedMinusUnit L := append_without_minus Q shapeQ g trivial (by simp [g])
  have shapeP' : SharedMinusUnit P' := append_without_minus L shapeL h trivial (by simp [h])
  let base := (Fin.castLE growQ (Fin.castLE grow C.output)).castSucc.castSucc
  have eval_base (w : V → ℝ) : eval P' w base = eval C w C.output := by
    dsimp only [P',L,base]
    rw [eval_append_previous,eval_append_previous,keepQ,keep]
  have eval_penalty (w : V → ℝ) :
      eval P' w P'.output = inputFold true w (Finset.univ : Finset V).toList-2 := by
    change eval (append L h) w (append L h).output = _
    rw [eval_append]
    change eval L w L.output+eval (append Q g) w negQ.castSucc = _
    rw [eval_append_previous]
    change eval (append Q g) w (append Q g).output+eval Q w negQ = _
    rw [eval_append]
    change eval Q w Q.output+eval Q w negQ+eval Q w negQ = _
    rw [fold,show eval Q w negQ = -1 from (keepQ w neg).trans (negative w)]
    ring
  obtain ⟨v,E,_,adjusted,capE,shapeE,_,eval_adjusted⟩ := add_multiple P' shapeP' base P'.output q
  obtain ⟨u,R,growR,capR,shapeR,keepR,eval_floor⟩ := append_fold E shapeE false rows.toList
  let op : Gate V u := .maximum R.output (Fin.castLE growR adjusted)
  refine ⟨u+1,append R op,?_,append_without_minus R shapeR op trivial (by simp [op]),?_⟩
  · simp only [Finset.length_toList,Finset.card_univ] at capQ capR
    omega
  · intro w
    rw [eval_append]
    change max (eval R w R.output) (eval R w (Fin.castLE growR adjusted)) = _
    rw [eval_floor,keepR,eval_adjusted,eval_base,eval_penalty,inputFold_sum,Finset.sum_map_toList]

private theorem selected_score {V : Type} [Fintype V] (b : V → Bool) (w : V → ℝ) :
    (∑ v ∈ selectedCoordinates b, w v) = weightedScore w (point b) := by
  classical
  simp [weightedScore,point,selectedCoordinates,mul_ite,← Finset.sum_filter]

private theorem cover_score_uniform {B : Finset Triple} {b : ↥B → Bool}
    (fit : Satisfies b (perfectCNF B)) (u : ℝ) :
    weightedScore (fun _ => u) (point b) = u*((B.image (fun t => t 0)).card:ℝ) := by
  classical
  have count : (selectedCoordinates b).card = (B.image (fun t => t 0)).card :=
    card_selected_eq_of_perfect B b fit
  rw [← selected_score, Finset.sum_const, count]
  simp [nsmul_eq_mul,mul_comm]

/-- Preserve exactness on balanced inputs and make all uniform weights in
`[1,2]` have the correct perfect-cover score. -/
theorem exists_endpoint_capped_extension {B : Finset Triple} {s : ℕ} (C : Circuit ↥B s)
    (shape : SharedMinusUnit C) (possible : Satisfiable (perfectCNF B))
    (exactness : ApproximatesBalanced B (fun w => eval C w C.output) 0)
    (top : eval C (fun _ => 2) C.output ≤ 2*((B.image (fun t => t 0)).card:ℝ)) :
    ∃ (t : ℕ) (D : Circuit ↥B t), t ≤ s+5*B.card+6 ∧ SharedMinusUnit D ∧
      ApproximatesBalanced B (fun w => eval D w D.output) 0 ∧
      ∀ u : ℝ, 1 ≤ u → u ≤ 2 → eval D (fun _ => u) D.output = u*((B.image (fun t => t 0)).card:ℝ) := by
  classical
  obtain ⟨b,fit⟩ := possible
  let q := (B.image (fun t => t 0)).card
  have count : (selectedCoordinates b).card = q := card_selected_eq_of_perfect B b fit
  have qCap : q ≤ B.card := Finset.card_image_le
  obtain ⟨t,D,cap,basis,run⟩ := attach_calibration C shape q (selectedCoordinates b)
  have size : t ≤ s+5*B.card+6 := by rw [Fintype.card_coe,count] at cap; omega
  have diag (u : ℝ) (low : 1 ≤ u) (high : u ≤ 2) :
      eval D (fun _ => u) D.output = u*(q:ℝ) := by
    rw [run,selected_score,cover_score_uniform fit]
    apply max_eq_left
    have source : eval C (fun _ => u) C.output ≤ 2*(q:ℝ) :=
      (eval_mono_inputs C _ _ (fun _ => high) C.output).trans top
    have maxCap := inputFold_le (fun _ : ↥B => u) (Finset.univ : Finset ↥B).toList u
      (by linarith only [low]) (fun _ _ => le_rfl)
    have penalty := mul_le_mul_of_nonneg_left (sub_le_sub_right maxCap 2) (Nat.cast_nonneg (α:=ℝ) q)
    nlinarith only [source,penalty]
  refine ⟨t,D,size,basis,?_,diag⟩
  intro w legal
  have agrees : eval D w D.output = eval C w C.output := by
    by_cases heavy : ∃ v, w v=2
    · obtain ⟨v,heavy⟩ := heavy
      have maxTwo := inputFold_le w (Finset.univ : Finset ↥B).toList 2 (by norm_num)
        (fun j _ => by rcases legal.1 j with equal | equal <;> norm_num [equal])
      have twoMax : 2 ≤ inputFold true w (Finset.univ : Finset ↥B).toList := by
        rw [← heavy]
        exact le_inputFold w _ (Finset.mem_toList.mpr (Finset.mem_univ v))
      rw [run,le_antisymm maxTwo twoMax,selected_score,sub_self,mul_zero,add_zero]
      exact max_eq_right (by simpa using (exactness w legal).1 b fit)
    · have allOne : w = fun _ => 1 := by
        funext v
        rcases legal.1 v with one | two
        · exact one
        · exact (heavy ⟨v,two⟩).elim
      subst w
      obtain ⟨low,d,valid,high⟩ := exactness _ legal
      have eq : eval C (fun _ => 1) C.output = 1*(q:ℝ) := by
        have score := low b fit
        rw [cover_score_uniform fit,add_zero] at score
        rw [cover_score_uniform valid,add_zero] at high
        exact le_antisymm high score
      exact (diag 1 le_rfl (by norm_num)).trans eq.symm
  simpa only [agrees] using exactness w legal

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (NP L032)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.Search (KSAT)
open PEqualNP.ProofComplexity (Satisfiable)
open BalancedSlice (ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open ScaledMaxPlus
open Polynomial

theorem exact_endpoint_normalized_shared_minus_optimizers_of_ksat3_in_PPoly
    (small : KSAT 3 ∈ PPoly) :
    ∃ p : Polynomial ℕ, ∀ (B : Finset Triple),
      (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
      ∃ (s : ℕ) (C : ScaledMaxPlus.Circuit ↥B s), s ≤ p.eval B.card ∧ SharedMinusUnit C ∧
        ApproximatesBalanced B (fun w => ScaledMaxPlus.eval C w C.output) 0 ∧
        ∀ u : ℝ, 1 ≤ u → u ≤ 2 →
          ScaledMaxPlus.eval C (fun _ => u) C.output = u*((B.image (fun t => t 0)).card:ℝ) := by
  obtain ⟨p,base⟩ := exact_top_capped_shared_minus_optimizers_of_ksat3_in_PPoly small
  refine ⟨p+5*X+6,?_⟩
  intro B degree possible
  obtain ⟨s,C,cap,shape,exactness,top⟩ := base B degree possible
  obtain ⟨t,D,extra,basis,agrees,diag⟩ := exists_endpoint_capped_extension C shape possible exactness top
  refine ⟨t,D,?_,basis,agrees,diag⟩
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  omega

theorem exact_endpoint_capped_shared_minus_optimizers_of_ksat3_in_PPoly
    (small : KSAT 3 ∈ PPoly) :
    ∃ p : Polynomial ℕ, ∀ (B : Finset Triple),
      (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
      ∃ (s : ℕ) (C : ScaledMaxPlus.Circuit ↥B s), s ≤ p.eval B.card ∧ SharedMinusUnit C ∧
        ApproximatesBalanced B (fun w => ScaledMaxPlus.eval C w C.output) 0 ∧
        ScaledMaxPlus.eval C (fun _ => 1) C.output ≤ ((B.image (fun t => t 0)).card:ℝ) ∧
        ScaledMaxPlus.eval C (fun _ => 2) C.output ≤ 2*((B.image (fun t => t 0)).card:ℝ) := by
  obtain ⟨p,normalized⟩ := exact_endpoint_normalized_shared_minus_optimizers_of_ksat3_in_PPoly small
  refine ⟨p,?_⟩
  intro B degree possible
  obtain ⟨s,C,cap,basis,exactness,diag⟩ := normalized B degree possible
  refine ⟨s,C,cap,basis,exactness,?_,(diag 2 (by norm_num) le_rfl).le⟩
  simpa only [one_mul] using (diag 1 le_rfl (by norm_num)).le

/-- The binary optimizer can additionally be exact along the entire
uniform segment between the least and greatest binary weights. -/
def DiagonallyExactBalancedOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2/2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : ScaledMaxPlus.Circuit ↥B s), s ≤ p.eval B.card ∧ SharedMinusUnit C ∧
      ApproximatesBalanced B (fun w => ScaledMaxPlus.eval C w C.output) 0 ∧
      ∀ u : ℝ, 1 ≤ u → u ≤ 2 →
        ScaledMaxPlus.eval C (fun _ => u) C.output = u*((B.image (fun t => t 0)).card:ℝ)

theorem np_subset_pPoly_iff_diagonally_exact_balanced_optimizers :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, DiagonallyExactBalancedOptimizers p := by
  constructor
  · intro small
    obtain ⟨p,normalized⟩ := exact_endpoint_normalized_shared_minus_optimizers_of_ksat3_in_PPoly (small L032.1)
    exact ⟨p,fun B _ _ _ degree possible => normalized B degree possible⟩
  · rintro ⟨p,exactness⟩
    apply np_subset_pPoly_iff_top_capped_balanced_optimizers.mpr
    refine ⟨p,?_⟩
    intro B connected girth even degree possible
    obtain ⟨s,C,size,shape,reads,diagonal⟩ := exactness B connected girth even degree possible
    exact ⟨s,C,size,shape,reads,(diagonal 2 (by norm_num) le_rfl).le⟩

end PEqualNP.ResolutionCover.RationalSimulation
