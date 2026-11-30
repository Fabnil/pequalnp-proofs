import MinPlusCircuit
import EndpointCappedBalancedOptimizer
import PathProductAssignment

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PathScale (cap cap_of_le cap_le cap_add_caps cap_min)

variable {V : Type} {s : ℕ}

private noncomputable def topValue (C : Circuit V s) (g : Fin s) : ℝ :=
  eval C (fun _ => 2) g

private noncomputable def gateDeficit (C : Circuit V s) (x : V → ℝ) (g : Fin s) : ℝ :=
  topValue C g - eval C (fun i => 2-x i) g

private theorem gateDeficit_nonneg (C : Circuit V s) (x : V → ℝ)
    (nonnegative : ∀ i, 0 ≤ x i) (g : Fin s) : 0 ≤ gateDeficit C x g := by
  apply sub_nonneg.mpr
  exact eval_mono_inputs C _ _ (fun i => by linarith only [nonnegative i]) g

private theorem topValue_integral (C : Circuit V s) (shape : SharedMinusUnit C) (g : Fin s) :
    ∃ z : ℤ, topValue C g = (z:ℝ) := by
  have constants (a : Fin s) (c : ℝ) (gate : C.gates a = .constant c) :
      ∃ k : ℤ, c = (k:ℝ) := by
    have allowed := shape.basis a
    rw [gate] at allowed
    change c=0 ∨ c=1 ∨ c= -1 at allowed
    rcases allowed with rfl | rfl | rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨-1,by norm_num⟩
  exact eval_integral_of_natural_scales C shape.naturalScales constants g
    (fun _ => 2) (fun _ => ⟨2,by norm_num⟩)

private noncomputable def topInteger (C : Circuit V s) (shape : SharedMinusUnit C) (g : Fin s) : ℤ :=
  Classical.choose (topValue_integral C shape g)

private theorem topInteger_spec (C : Circuit V s) (shape : SharedMinusUnit C) (g : Fin s) :
    topValue C g = (topInteger C shape g:ℝ) :=
  Classical.choose_spec (topValue_integral C shape g)

private noncomputable def topGap (C : Circuit V s) (g : Fin s) (i : Fin g.val) : ℝ :=
  topValue C g - topValue C (child g i)

private noncomputable def boundedGap (C : Circuit V s) (shape : SharedMinusUnit C)
    (q : ℕ) (g : Fin s) (i : Fin g.val) : ℕ :=
  min q (topInteger C shape g-topInteger C shape (child g i)).toNat

private theorem boundedGap_cast (C : Circuit V s) (shape : SharedMinusUnit C)
    (q : ℕ) (g : Fin s) (i : Fin g.val) (nonnegative : 0 ≤ topGap C g i) :
    (boundedGap C shape q g i:ℝ) = cap (q:ℝ) (topGap C g i) := by
  let z := topInteger C shape g-topInteger C shape (child g i)
  have castZ : (z:ℝ) = topGap C g i := by
    rw [topGap, topInteger_spec C shape g, topInteger_spec C shape (child g i)]
    exact Int.cast_sub _ _
  have realNonneg : 0 ≤ (z:ℝ) := castZ.symm ▸ nonnegative
  have intNonneg : 0 ≤ z := by exact_mod_cast realNonneg
  have natCast : (z.toNat:ℝ) = (z:ℝ) := by
    have eq := congrArg (fun k : ℤ => (k:ℝ)) (Int.toNat_of_nonneg intNonneg)
    simpa only [Int.cast_natCast] using eq
  change ((min q z.toNat : ℕ):ℝ) = _
  rw [Nat.cast_min, natCast, castZ]
  rfl

private theorem cap_shifted_min {Q a b l r : ℝ} (qn : 0 ≤ Q)
    (an : 0 ≤ a) (bn : 0 ≤ b) (ln : 0 ≤ l) (rn : 0 ≤ r)
    (zero : l = 0 ∨ r = 0) :
    min (cap Q l + cap Q a) (cap Q r + cap Q b) = cap Q (min (l+a) (r+b)) := by
  have bounded : min (cap Q l + cap Q a) (cap Q r + cap Q b) ≤ Q := by
    rcases zero with left | right
    · refine (min_le_left _ _).trans ?_
      rw [left, cap_of_le qn, zero_add]
      exact cap_le _ _
    · refine (min_le_right _ _).trans ?_
      rw [right, cap_of_le qn, zero_add]
      exact cap_le _ _
  calc
    _ = cap Q (min (cap Q l + cap Q a) (cap Q r + cap Q b)) := (cap_of_le bounded).symm
    _ = min (cap Q (cap Q l + cap Q a)) (cap Q (cap Q r + cap Q b)) := cap_min _ _ _
    _ = _ := by rw [cap_add_caps qn ln an, cap_add_caps qn rn bn, ← cap_min]

private theorem maximumGaps (C : Circuit V s) (g : Fin s) {l r : Fin g.val}
    (gate : C.gates g = .maximum l r) :
    0 ≤ topGap C g l ∧ 0 ≤ topGap C g r ∧ (topGap C g l = 0 ∨ topGap C g r = 0) := by
  have base : topValue C g = max (topValue C (child g l)) (topValue C (child g r)) := by
    unfold topValue
    rw [eval,gate]
  unfold topGap
  rw [base]
  refine ⟨sub_nonneg.mpr (le_max_left _ _),sub_nonneg.mpr (le_max_right _ _),?_⟩
  rcases le_total (topValue C (child g l)) (topValue C (child g r)) with lr | rl
  · exact Or.inr (by rw [max_eq_right lr,sub_self])
  · exact Or.inl (by rw [max_eq_left rl,sub_self])

private theorem maximumDeficit (C : Circuit V s) (x : V → ℝ) (g : Fin s) {l r : Fin g.val}
    (gate : C.gates g = .maximum l r) :
    gateDeficit C x g =
      min (topGap C g l + gateDeficit C x (child g l))
        (topGap C g r + gateDeficit C x (child g r)) := by
  let a := eval C (fun i => 2-x i) (child g l)
  let b := eval C (fun i => 2-x i) (child g r)
  have low : eval C (fun i => 2-x i) g = max a b := by rw [eval,gate]
  have distribute (t : ℝ) : t - max a b = min (t-a) (t-b) := by
    rcases le_total a b with lr | rl
    · rw [max_eq_right lr, min_eq_right (sub_le_sub_left lr t)]
    · rw [max_eq_left rl, min_eq_left (sub_le_sub_left rl t)]
  unfold gateDeficit
  rw [low,distribute]
  congr 1 <;> simp only [topGap,a,b] <;> ring

private abbrev offset (g : Fin s) (slot : Fin 5) : ℕ := 2+(slot.val+5*g.val)

private def atSlot (g : Fin s) (slot : Fin 5) : Fin (2+s*5) :=
  ⟨offset g slot, by
    change 2+(slot.val+5*g.val) < 2+s*5
    have := g.isLt
    have := slot.isLt
    omega⟩

private def previousRef (g : Fin s) (slot : Fin 5) (i : Fin g.val) : Fin (offset g slot) :=
  ⟨2+(4+5*i.val), by
    change 2+(4+5*i.val) < 2+(slot.val+5*g.val)
    have := i.isLt
    omega⟩

private def localRef (g : Fin s) (slot earlier : Fin 5) (before : earlier < slot) :
    Fin (offset g slot) :=
  ⟨offset g earlier, by
    change 2+(earlier.val+5*g.val) < 2+(slot.val+5*g.val)
    have order : earlier.val < slot.val := before
    omega⟩

private def capRef (g : Fin s) (slot : Fin 5) : Fin (offset g slot) :=
  ⟨1,by change 1 < 2+(slot.val+5*g.val); omega⟩

private noncomputable def deficitBlock (C : Circuit V s) (shape : SharedMinusUnit C) (q : ℕ)
    (g : Fin s) (slot : Fin 5) : MinPlus.Gate V (offset g slot) :=
  match slot with
  | ⟨0,_⟩ => match C.gates g with
    | .input v => .input v
    | .maximum l _ => .constant (boundedGap C shape q g l)
    | .add l r => .add (previousRef g 0 l) (previousRef g 0 r)
    | _ => .constant 0
  | ⟨1,_⟩ => match C.gates g with
    | .maximum _ r => .constant (boundedGap C shape q g r)
    | _ => .constant 0
  | ⟨2,_⟩ => match C.gates g with
    | .maximum l _ => .add (localRef g 2 0 (by decide)) (previousRef g 2 l)
    | _ => .constant 0
  | ⟨3,_⟩ => match C.gates g with
    | .maximum _ r => .add (localRef g 3 1 (by decide)) (previousRef g 3 r)
    | _ => .constant 0
  | ⟨4,_⟩ => match C.gates g with
    | .input _ | .add _ _ => .minimum (capRef g 4) (localRef g 4 0 (by decide))
    | .maximum _ _ => .minimum (localRef g 4 2 (by decide)) (localRef g 4 3 (by decide))
    | _ => .constant 0
  | ⟨k+5,tooLarge⟩ => False.elim (by omega)

private abbrev slotEquiv : Fin s × Fin 5 ≃ Fin (s*5) := finProdFinEquiv

private noncomputable def compileDeficit (C : Circuit V s) (shape : SharedMinusUnit C) (q : ℕ) :
    MinPlus.Circuit V (2+s*5) where
  gates := Fin.addCases (motive := fun g => MinPlus.Gate V g.val)
    (fun i : Fin 2 => .constant (if i.val=0 then 0 else q))
    (Equiv.piCongrLeft (fun j : Fin (s*5) => MinPlus.Gate V (2+j.val)) slotEquiv
      (fun p => deficitBlock C shape q p.1 p.2))
  output := atSlot C.output 4

private theorem prefix_gate (C : Circuit V s) (shape : SharedMinusUnit C) (q : ℕ)
    (i : Fin 2) : (compileDeficit C shape q).gates (i.castAdd (s*5)) =
      .constant (if i.val=0 then 0 else q) := by
  simp only [compileDeficit, Fin.addCases_left]

private theorem block_gate (C : Circuit V s) (shape : SharedMinusUnit C) (q : ℕ)
    (g : Fin s) (slot : Fin 5) :
    (compileDeficit C shape q).gates (atSlot g slot) = deficitBlock C shape q g slot := by
  change (compileDeficit C shape q).gates (Fin.natAdd 2 (slotEquiv (g,slot))) = _
  simp only [compileDeficit, Fin.addCases_right]
  exact Equiv.piCongrLeft_apply_apply (fun j : Fin (s*5) => MinPlus.Gate V (2+j.val))
    slotEquiv (fun p => deficitBlock C shape q p.1 p.2) (g,slot)

private theorem block_constant_le (C : Circuit V s) (shape : SharedMinusUnit C)
    (q : ℕ) (g : Fin s) (slot : Fin 5) (n : ℕ)
    (constant : deficitBlock C shape q g slot = .constant n) : n ≤ q := by
  fin_cases slot <;> cases gate : C.gates g <;> simp [deficitBlock,gate] at constant
  all_goals
    subst n
    first | exact Nat.zero_le _ | exact min_le_left _ _

private theorem compileDeficit_bounded (C : Circuit V s) (shape : SharedMinusUnit C) (q : ℕ) :
    (compileDeficit C shape q).BoundedConstants q := by
  intro i
  refine Fin.addCases (motive := fun j =>
    ∀ n, (compileDeficit C shape q).gates j = .constant n → n ≤ q) ?_ ?_ i
  · intro j n constant
    rw [prefix_gate] at constant
    have eq := MinPlus.Gate.constant.inj constant
    rw [← eq]
    split <;> simp
  · intro j
    obtain ⟨⟨g,slot⟩,rfl⟩ := slotEquiv.surjective j
    change ∀ n, (compileDeficit C shape q).gates (atSlot g slot) = .constant n → n ≤ q
    rw [block_gate]
    exact block_constant_le C shape q g slot

private theorem eval_cap (C : Circuit V s) (shape : SharedMinusUnit C) (q : ℕ) (x : V → ℝ) :
    (compileDeficit C shape q).eval x ((1 : Fin 2).castAdd (s*5)) = (q:ℝ) := by
  rw [MinPlus.Circuit.eval, prefix_gate]
  norm_num

private theorem eval_compileDeficit (C : Circuit V s) (shape : SharedMinusUnit C)
    (q : ℕ) (x : V → ℝ) (nonnegative : ∀ i, 0 ≤ x i) (g : Fin s) :
    (compileDeficit C shape q).eval x (atSlot g 4) = cap (q:ℝ) (gateDeficit C x g) := by
  let D := compileDeficit C shape q
  have readSlot (k : Fin 5) : D.gates (atSlot g k) = deficitBlock C shape q g k :=
    block_gate C shape q g k
  have childEval (i : Fin g.val) :
      D.eval x (atSlot (child g i) 4) = cap (q:ℝ) (gateDeficit C x (child g i)) :=
    eval_compileDeficit C shape q x nonnegative (child g i)
  have capValue : D.eval x ((1 : Fin 2).castAdd (s*5)) = (q:ℝ) := eval_cap C shape q x
  have qNonneg : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  change D.eval x (atSlot g 4) = _
  cases gate : C.gates g with
  | input i =>
    have inner : D.eval x (atSlot g 0) = x i := by
      rw [MinPlus.Circuit.eval, readSlot]
      simp [deficitBlock,gate]
    have base : topValue C g = 2 := by rw [topValue,eval,gate]
    have low : eval C (fun v => 2-x v) g = 2-x i := by rw [eval,gate]
    have shift : gateDeficit C x g = x i := by rw [gateDeficit,base,low]; ring
    rw [MinPlus.Circuit.eval,readSlot]
    simp only [deficitBlock,gate]
    change min (D.eval x ((1 : Fin 2).castAdd (s*5))) (D.eval x (atSlot g 0)) = _
    rw [capValue,inner,shift]
    rfl
  | constant c =>
    have base : topValue C g = c := by rw [topValue,eval,gate]
    have low : eval C (fun v => 2-x v) g = c := by rw [eval,gate]
    have shift : gateDeficit C x g = 0 := by rw [gateDeficit,base,low,sub_self]
    rw [MinPlus.Circuit.eval,readSlot]
    simp only [deficitBlock,gate,Nat.cast_zero,shift]
    exact (cap_of_le qNonneg).symm
  | add l r =>
    have base : topValue C g = topValue C (child g l)+topValue C (child g r) := by
      unfold topValue
      rw [eval,gate]
    have low : eval C (fun v => 2-x v) g =
        eval C (fun v => 2-x v) (child g l)+eval C (fun v => 2-x v) (child g r) := by
      rw [eval,gate]
    have shift : gateDeficit C x g = gateDeficit C x (child g l)+gateDeficit C x (child g r) := by
      unfold gateDeficit
      rw [base,low]
      ring
    have inner : D.eval x (atSlot g 0) =
        D.eval x (atSlot (child g l) 4)+ D.eval x (atSlot (child g r) 4) := by
      rw [MinPlus.Circuit.eval, readSlot]
      simp [deficitBlock,gate]
      rfl
    rw [MinPlus.Circuit.eval,readSlot]
    simp only [deficitBlock,gate]
    change cap (D.eval x ((1 : Fin 2).castAdd (s*5))) (D.eval x (atSlot g 0)) = _
    rw [capValue,inner,childEval l,childEval r,shift]
    exact cap_add_caps qNonneg (gateDeficit_nonneg C x nonnegative _)
      (gateDeficit_nonneg C x nonnegative _)
  | maximum l r =>
    obtain ⟨ln,rn,zero⟩ := maximumGaps C g gate
    have leftConstant : D.eval x (atSlot g 0) = cap (q:ℝ) (topGap C g l) := by
      rw [MinPlus.Circuit.eval,readSlot]
      simp only [deficitBlock,gate]
      exact boundedGap_cast C shape q g l ln
    have rightConstant : D.eval x (atSlot g 1) = cap (q:ℝ) (topGap C g r) := by
      rw [MinPlus.Circuit.eval,readSlot]
      simp only [deficitBlock,gate]
      exact boundedGap_cast C shape q g r rn
    have left : D.eval x (atSlot g 2) =
        cap (q:ℝ) (topGap C g l)+cap (q:ℝ) (gateDeficit C x (child g l)) := by
      rw [MinPlus.Circuit.eval,readSlot]
      simp only [deficitBlock,gate]
      change D.eval x (atSlot g 0)+D.eval x (atSlot (child g l) 4) = _
      rw [leftConstant,childEval l]
    have right : D.eval x (atSlot g 3) =
        cap (q:ℝ) (topGap C g r)+cap (q:ℝ) (gateDeficit C x (child g r)) := by
      rw [MinPlus.Circuit.eval,readSlot]
      simp only [deficitBlock,gate]
      change D.eval x (atSlot g 1)+D.eval x (atSlot (child g r) 4) = _
      rw [rightConstant,childEval r]
    rw [MinPlus.Circuit.eval,readSlot]
    simp only [deficitBlock,gate]
    change min (D.eval x (atSlot g 2)) (D.eval x (atSlot g 3)) = _
    rw [left,right,maximumDeficit C x g gate]
    exact cap_shifted_min qNonneg (gateDeficit_nonneg C x nonnegative _)
      (gateDeficit_nonneg C x nonnegative _) ln rn zero
  | scale c positive i =>
    have impossible := shape.basis g
    rw [gate] at impossible
    exact False.elim impossible
termination_by g.val
decreasing_by exact child_lt _ _

/-- Normalize a signed unit max-plus circuit to its capped deficit from the
uniform weight-two input. All auxiliary constants are natural and at most q. -/
theorem exists_bounded_minPlus_deficit (C : Circuit V s) (shape : SharedMinusUnit C) (q : ℕ) :
    ∃ (t : ℕ) (D : MinPlus.Circuit V t), t ≤ 5*s+2 ∧ D.BoundedConstants q ∧
      ∀ x, (∀ i, 0 ≤ x i) →
        D.eval x D.output =
          min (q:ℝ) (eval C (fun _ => 2) C.output - eval C (fun i => 2-x i) C.output) := by
  refine ⟨2+s*5,compileDeficit C shape q,?_,compileDeficit_bounded C shape q,?_⟩
  · omega
  · intro x nonnegative
    exact eval_compileDeficit C shape q x nonnegative C.output

end PEqualNP.ResolutionCover.ScaledMaxPlus
