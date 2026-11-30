import SharedMaxAdd
import UnitAffineToSharedMinus

namespace PEqualNP.ResolutionCover.CoverPeaks

open PEqualNP.Outside.L_meta_61145 (Triple)
open ExplicitReal
open SharedMaxAdd
open scoped BigOperators Classical

private noncomputable def fiber (B : Finset Triple) (i : Fin 3) (j : ℕ) : Finset ↥B :=
  Finset.univ.filter (fun t => t.val i = j)

noncomputable def labelValue {B : Finset Triple} (i : Fin 3) (j : ℕ) (w : ↥B → ℝ) : ℝ :=
  (fiber B i j).toList.foldr (fun t acc => max (w t) acc) 0

noncomputable def labelSum (B : Finset Triple) (w : ↥B → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j ∈ B.image (fun t => t i), labelValue i j w

noncomputable def peakValue (B : Finset Triple) (q : ℕ) (w : ↥B → ℝ) : ℝ :=
  (2*(q:ℝ)) * max 0 (labelSum B w - (6*(q:ℝ)-1))

private def maxExpr {V : Type} (xs : List V) : Expr V :=
  xs.foldr (fun t acc => .maximum (.input t) acc) .zero

private def sumExpr {A V : Type} (xs : List A) (f : A → Expr V) : Expr V :=
  xs.foldr (fun a acc => .add (f a) acc) .zero

private theorem maxExpr_eval {V : Type} (xs : List V) (w : V → ℝ) :
    (maxExpr xs).eval w = xs.foldr (fun t acc => max (w t) acc) 0 := by
  induction xs with
  | nil => rfl
  | cons t xs ih => simp [maxExpr, Expr.eval, ← ih]

private theorem maxExpr_size {V : Type} (xs : List V) :
    (maxExpr xs).size = 1+2*xs.length := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change 1+1+(maxExpr xs).size = _
    simp only [ih, List.length_cons]
    omega

private theorem sumExpr_eval {A V : Type} (xs : List A) (f : A → Expr V) (w : V → ℝ) :
    (sumExpr xs f).eval w = (xs.map (fun a => (f a).eval w)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a).eval w + (sumExpr xs f).eval w = _
    rw [ih, List.map_cons, List.sum_cons]

private theorem sumExpr_size {A V : Type} (xs : List A) (f : A → Expr V) :
    (sumExpr xs f).size = 1+(xs.map (fun a => 1+(f a).size)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change 1+(f a).size+(sumExpr xs f).size = _
    simp only [ih, List.map_cons, List.sum_cons]
    omega

private noncomputable def shoreExpr (B : Finset Triple) (i : Fin 3) : Expr ↥B :=
  sumExpr (B.image (fun t => t i)).toList (fun j => maxExpr (fiber B i j).toList)

private noncomputable def boardExpr (B : Finset Triple) : Expr ↥B :=
  sumExpr (Finset.univ : Finset (Fin 3)).toList (shoreExpr B)

private theorem boardExpr_eval (B : Finset Triple) (w : ↥B → ℝ) :
    (boardExpr B).eval w = labelSum B w := by
  simp [boardExpr, shoreExpr, labelSum, labelValue, sumExpr_eval, maxExpr_eval]

private theorem shoreExpr_bound (B : Finset Triple) (i : Fin 3) :
    (shoreExpr B i).size ≤ 1+4*B.card := by
  let tags := B.image (fun t => t i)
  have tag (t : ↥B) (_ : t ∈ (Finset.univ : Finset ↥B)) : t.val i ∈ tags :=
    Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩
  have fiberTotal : ∑ j ∈ tags, (fiber B i j).card = B.card := by
    simpa only [fiber, Finset.card_univ, Fintype.card_coe] using
      (Finset.card_eq_sum_card_fiberwise tag).symm
  have tagsBound : tags.card ≤ B.card := Finset.card_image_le
  change (sumExpr tags.toList (fun j => maxExpr (fiber B i j).toList)).size ≤ _
  rw [sumExpr_size, Finset.sum_map_toList]
  simp only [maxExpr_size, Finset.length_toList, ← Nat.add_assoc,
    show 1+1=2 by decide, Finset.sum_add_distrib, ← Finset.mul_sum, fiberTotal]
  have countLabels : (∑ _j ∈ tags, (2 : ℕ)) = 2*tags.card := by simp [Nat.mul_comm]
  rw [countLabels]
  omega

private theorem boardExpr_bound (B : Finset Triple) : (boardExpr B).size ≤ 12*B.card+7 := by
  rw [boardExpr, sumExpr_size, Finset.sum_map_toList]
  calc
    _ ≤ 1+∑ _i : Fin 3, (1+(1+4*B.card)) := Nat.add_le_add_left
      (Finset.sum_le_sum (fun i _ => Nat.add_le_add_left (shoreExpr_bound B i) 1)) 1
    _ = _ := by simp [Finset.sum_const]; omega

private noncomputable def inputBank (V : Type) [Fintype V] : Circuit V (Fintype.card V+1) where
  gates := Fin.addCases (motive := fun i => Gate V i.val)
    (fun i => .input ((Fintype.equivFin V).symm i)) (fun _ => .affine 0 [])
  output := Fin.last _

private theorem inputBank_unit (V : Type) [Fintype V] : UnitMaxAffine (inputBank V) := by
  intro i
  refine Fin.addCases (motive := fun j => ((inputBank V).gates j).IsUnitMaxAffine) ?_ ?_ i
  · intro j
    simp [inputBank, Gate.IsUnitMaxAffine]
  · intro j
    simp [inputBank, Gate.IsUnitMaxAffine]

private theorem inputBank_eval {V : Type} [Fintype V] (w : V → ℝ) (v : V) :
    eval (inputBank V) w ((Fintype.equivFin V v).castAdd 1) = w v := by
  rw [eval]
  simp [inputBank]

private def ValidGate {V : Type} {j : ℕ} (A : ℕ) (g : Gate V j) : Prop :=
  g.IsBinaryMaxAffine ∧ (∀ a ∈ g.parameters, a.den=1 ∧ a.num.natAbs≤A) ∧
    ∀ b refs, g = .affine b refs → ∀ t ∈ refs, t.2.val=1

private theorem unit_valid {V : Type} {j A : ℕ} {g : Gate V j}
    (unit : g.IsUnitMaxAffine) (atLeast : 1≤A) : ValidGate A g := by
  cases g with
  | input _ | maximum _ _ => simp [ValidGate, Gate.IsBinaryMaxAffine, Gate.parameters]
  | clamp _ | minimum _ _ | neg _ => exact unit.elim
  | affine b refs =>
    obtain ⟨rfl, short, coeff⟩ := unit
    refine ⟨short, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · obtain ⟨t, mem, rfl⟩ := List.mem_map.mp ha
        simp [coeff t mem, atLeast]
    · intro b xs eq
      cases eq
      exact coeff

private theorem append_valid {V : Type} {s A : ℕ} (P : Circuit V s) (g : Gate V s)
    (valid : ∀ i, ValidGate A (P.gates i)) (next : ValidGate A g) :
    ∀ i, ValidGate A ((appendGate P g).gates i) := by
  intro i
  refine Fin.addCases (motive := fun i => ValidGate A ((appendGate P g).gates i)) ?_ ?_ i
  · intro j
    change ValidGate A ((appendGate P g).gates j.castSucc)
    rw [appendGate_previous]
    exact valid j
  · intro j
    have zero : j=0 := Subsingleton.elim _ _
    subst j
    change ValidGate A ((appendGate P g).gates (Fin.last s))
    rw [appendGate_last]
    exact next

private theorem affine_valid {V : Type} {s A : ℕ} (z : ℤ) (refs : List (Fin s × Weight))
    (absBound : z.natAbs≤A) (short : refs.length≤2) (atLeast : 1≤A)
    (unit : ∀ t ∈ refs, t.2.val=1) : ValidGate A (.affine (V:=V) (z:ℚ) refs) := by
  refine ⟨short, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · simpa using absBound
    · obtain ⟨t, inside, rfl⟩ := List.mem_map.mp mem
      simp [unit t inside, atLeast]
  · intro b xs eq
    cases eq
    exact unit

private theorem valid_compile {V : Type} {s A : ℕ} (P : Circuit V s)
    (valid : ∀ i, ValidGate A (P.gates i)) :
    ∃ (t : ℕ) (C : ScaledMaxPlus.Circuit V t), t≤2*s+2*A+3 ∧ ScaledMaxPlus.SharedMinusUnit C ∧
      ∀ w, ScaledMaxPlus.eval C w C.output = eval P w P.output := by
  apply ScaledMaxPlus.exists_shared_minus_of_binary_max_affine P A (fun i => (valid i).1)
  constructor
  · intro a ha
    obtain ⟨L, hL, inside⟩ := List.mem_flatten.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hL
    exact (valid i).2.1 a inside
  · intro i b refs eq
    exact (valid i).2.2 b refs eq

private theorem repeat_output {V : Type} {s A : ℕ} (P : Circuit V s)
    (valid : ∀ i, ValidGate A (P.gates i)) (atLeast : 1≤A) (k : ℕ) :
    ∃ (t : ℕ) (Q : Circuit V t) (grow : s ≤ t), t ≤ s+k+1 ∧
      (∀ i, ValidGate A (Q.gates i)) ∧ (∀ w i, eval Q w (Fin.castLE grow i) = eval P w i) ∧
      ∀ w, eval Q w Q.output = (k:ℝ) * eval P w P.output := by
  induction k with
  | zero =>
    let g : Gate V s := .affine 0 []
    refine ⟨s+1, appendGate P g, Nat.le_succ _, by omega, append_valid P g valid ?_,
      eval_appendGate_previous P g, ?_⟩
    · exact unit_valid (by simp [g, Gate.IsUnitMaxAffine]) atLeast
    · intro w
      change eval (appendGate P g) w (Fin.last s) = _
      rw [eval_appendGate_last]
      simp [g]
  | succ k ih =>
    obtain ⟨t,Q,grow,cap,hQ,keep,run⟩ := ih
    let p := Fin.castLE grow P.output
    let g : Gate V t := .affine 0 [(p,unitWeight),(Q.output,unitWeight)]
    let grow' := grow.trans (Nat.le_succ t)
    refine ⟨t+1, appendGate Q g, grow', by omega, append_valid Q g hQ ?_, ?_, ?_⟩
    · exact unit_valid (by simp [g, Gate.IsUnitMaxAffine, unitWeight]) atLeast
    · intro w i
      rw [show Fin.castLE grow' i = (Fin.castLE grow i).castSucc from Fin.ext rfl,
        eval_appendGate_previous, keep]
    · intro w
      change eval (appendGate Q g) w (Fin.last t) = _
      rw [eval_appendGate_last]
      simp [g, p, unitWeight, keep, run, Nat.cast_succ]
      ring

/-- The rank-cover peak function has a linear-size signed max-plus circuit. -/
theorem exists_cover_peak_circuit (B : Finset Triple) (q : ℕ) (half : B.card = 2*q) :
    ∃ (s : ℕ) (C : ScaledMaxPlus.Circuit ↥B s), s≤86*B.card+61 ∧
      ScaledMaxPlus.SharedMinusUnit C ∧ ∀ w, ScaledMaxPlus.eval C w C.output = peakValue B q w := by
  classical
  let taps (v : ↥B) := (Fintype.equivFin ↥B v).castAdd 1
  obtain ⟨s,P,unit,desc,run⟩ :=
    exists_graft_expr (inputBank ↥B) (inputBank_unit _) taps (boardExpr B)
  have cap : s≤39*B.card+24 := by
    have h := desc.gates
    rw [Fintype.card_coe] at h
    have e := boardExpr_bound B
    omega
  have value (w : ↥B → ℝ) : eval P w P.output = labelSum B w := by
    rw [run, show (fun i => eval (inputBank ↥B) w (taps i)) = w from
      funext (inputBank_eval w), boardExpr_eval]
  let A := 6*q+1
  have one : 1≤A := by omega
  let offset : ℤ := 1-((6*q : ℕ):ℤ)
  have offsetBound : offset.natAbs≤A := by
    simpa only [A, offset, Int.natAbs_one, Int.natAbs_natCast, Nat.add_comm] using
      Int.natAbs_sub_le (1:ℤ) ((6*q:ℕ):ℤ)
  let shift : Gate ↥B s := .affine (offset:ℚ) [(P.output,unitWeight)]
  let Q := appendGate P shift
  let zero : Gate ↥B (s+1) := .affine 0 []
  let R := appendGate Q zero
  let cutoff : Gate ↥B (s+1+1) := .maximum (Fin.last (s+1)) (Fin.last s).castSucc
  let M := appendGate R cutoff
  have hP : ∀ i, ValidGate A (P.gates i) := fun i => unit_valid (unit i) one
  have hQ : ∀ i, ValidGate A (Q.gates i) :=
    append_valid P shift hP (affine_valid offset _ offsetBound (by simp) one
      (by simp [unitWeight]))
  have hR : ∀ i, ValidGate A (R.gates i) :=
    append_valid Q zero hQ (unit_valid (by simp [zero, Gate.IsUnitMaxAffine]) one)
  have hM : ∀ i, ValidGate A (M.gates i) :=
    append_valid R cutoff hR (unit_valid trivial one)
  have maxValue (w : ↥B → ℝ) : eval M w M.output = max 0 (labelSum B w - (6*(q:ℝ)-1)) := by
    change eval (appendGate R cutoff) w (Fin.last _) = _
    rw [eval_appendGate_last]
    change max (eval (appendGate Q zero) w (Fin.last (s+1)))
      (eval (appendGate Q zero) w (Fin.last s).castSucc) = _
    rw [eval_appendGate_previous, eval_appendGate_last]
    change max _ (eval (appendGate P shift) w (Fin.last s)) = _
    rw [eval_appendGate_last]
    simp [zero, shift, offset, unitWeight, value, Nat.cast_mul, sub_eq_add_neg, add_comm,
      add_assoc]
  obtain ⟨u,S,_,sSize,valid,_,result⟩ := repeat_output M hM one (2*q)
  obtain ⟨t,C,tSize,shape,evaluate⟩ := valid_compile S valid
  refine ⟨t,C,by omega,shape,?_⟩
  intro w
  rw [evaluate, result, maxValue]
  simp [peakValue, Nat.cast_mul]

end PEqualNP.ResolutionCover.CoverPeaks
