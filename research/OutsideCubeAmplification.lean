import EndpointCappedBalancedOptimizer

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

variable {V : Type} {s : ℕ}

private theorem append_doublings (C : Circuit V s) (shape : SharedMinusUnit C) (N : ℕ) :
    ∃ (t : ℕ) (D : Circuit V t) (grow : s ≤ t), t ≤ s+N ∧ SharedMinusUnit D ∧
      (∀ w i, eval D w (Fin.castLE grow i) = eval C w i) ∧
      ∀ w, eval D w D.output = (2:ℝ)^N*eval C w C.output := by
  induction N with
  | zero => exact ⟨s,C,le_rfl,by omega,shape,fun _ _ => rfl,fun _ => by simp⟩
  | succ N ih =>
    obtain ⟨t,D,grow,cap,good,prior,run⟩ := ih
    let g : Gate V t := .add D.output D.output
    let al := grow.trans (Nat.le_succ t)
    refine ⟨t+1,append D g,al,by omega,append_without_minus D good g trivial (by simp [g]),?_,?_⟩
    · intro w i
      rw [show Fin.castLE al i = (Fin.castLE grow i).castSucc from Fin.ext rfl,
        eval_append_previous,prior]
    · intro w
      rw [eval_append]
      change eval D w D.output + eval D w D.output = _
      rw [run,pow_succ]
      ring

/-- Add a positive hinge at weight two. Each doubling adds one addition gate
and every occurrence of `-1` uses the same existing or newly supplied leaf. -/
theorem exists_outside_cube_amplification (C : Circuit V s) (shape : SharedMinusUnit C)
    (v : V) (N : ℕ) :
    ∃ (t : ℕ) (D : Circuit V t), t ≤ s+N+7 ∧ SharedMinusUnit D ∧
      ∀ w, eval D w D.output = eval C w C.output+(2:ℝ)^N*max 0 (w v-2) := by
  obtain ⟨r,P,grow,neg,cap,minusShape,keep,negValue⟩ := ensure_minus C shape
  let raw : Gate V r := .input v
  let Q := append P raw
  let first : Gate V (r+1) := .add Q.output neg.castSucc
  let R := append Q first
  let second : Gate V (r+1+1) := .add R.output neg.castSucc.castSucc
  let S := append R second
  let zero : Gate V (r+1+1+1) := .constant 0
  let T := append S zero
  let hinge : Gate V (r+1+1+1+1) := .maximum T.output S.output.castSucc
  let H := append T hinge
  have qShape : SharedMinusUnit Q := append_without_minus P minusShape raw trivial (by simp [raw])
  have rShape : SharedMinusUnit R := append_without_minus Q qShape first trivial (by simp [first])
  have sShape : SharedMinusUnit S := append_without_minus R rShape second trivial (by simp [second])
  have tShape : SharedMinusUnit T := append_without_minus S sShape zero
    (by simp [zero,Gate.IsUnitConstantBasis]) (by norm_num [zero])
  have hShape : SharedMinusUnit H := append_without_minus T tShape hinge trivial (by simp [hinge])
  have qVal (w : V → ℝ) : eval Q w Q.output = w v := eval_append P raw w
  have rVal (w : V → ℝ) : eval R w R.output = w v-1 := by
    change eval (append Q first) w (append Q first).output = _
    rw [eval_append]
    change eval Q w Q.output + eval (append P raw) w neg.castSucc = _
    rw [qVal,eval_append_previous,negValue]
    ring
  have sVal (w : V → ℝ) : eval S w S.output = w v-2 := by
    change eval (append R second) w (append R second).output = _
    rw [eval_append]
    change eval R w R.output + eval (append Q first) w neg.castSucc.castSucc = _
    rw [rVal,eval_append_previous]
    change w v-1+eval (append P raw) w neg.castSucc = _
    rw [eval_append_previous,negValue]
    ring
  have hVal (w : V → ℝ) : eval H w H.output = max 0 (w v-2) := by
    change eval (append T hinge) w (append T hinge).output = _
    rw [eval_append]
    change max (eval (append S zero) w (append S zero).output)
      (eval (append S zero) w S.output.castSucc) = _
    rw [eval_append_previous,eval_append,sVal]
  let source := (Fin.castLE grow C.output).castSucc.castSucc.castSucc.castSucc.castSucc
  have hSource (w : V → ℝ) : eval H w source = eval C w C.output := by
    dsimp only [H,T,S,R,Q,source]
    rw [eval_append_previous,eval_append_previous,eval_append_previous,eval_append_previous,
      eval_append_previous,keep]
  obtain ⟨t,D,larger,steps,good,prior,amplified⟩ := append_doublings H hShape N
  let out : Gate V t := .add (Fin.castLE larger source) D.output
  refine ⟨t+1,append D out,by omega,append_without_minus D good out trivial (by simp [out]),?_⟩
  intro w
  rw [eval_append]
  change eval D w (Fin.castLE larger source) + eval D w D.output = _
  rw [prior,hSource,amplified,hVal]

/-- No upper bound beyond the calibrated inputs follows from the values on
the entire region where the amplified coordinate is at most two. -/
theorem outside_cube_value_unbounded (C : Circuit V s) (shape : SharedMinusUnit C)
    (v : V) (x : V → ℝ) (outside : 2 < x v) (K : ℝ) :
    ∃ (N t : ℕ) (D : Circuit V t), t ≤ s+N+7 ∧ SharedMinusUnit D ∧
      (∀ w, w v ≤ 2 → eval D w D.output = eval C w C.output) ∧
      K < eval D x D.output := by
  have positive : 0 < x v-2 := sub_pos.mpr outside
  obtain ⟨N,large⟩ := pow_unbounded_of_one_lt ((K-eval C x C.output)/(x v-2))
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨t,D,cap,good,run⟩ := exists_outside_cube_amplification C shape v N
  refine ⟨N,t,D,cap,good,?_,?_⟩
  · intro w within
    rw [run,max_eq_left (sub_nonpos.mpr within),mul_zero,add_zero]
  · rw [run,max_eq_right positive.le]
    have reaches := (div_lt_iff₀ positive).mp large
    linarith only [reaches]

end PEqualNP.ResolutionCover.ScaledMaxPlus
