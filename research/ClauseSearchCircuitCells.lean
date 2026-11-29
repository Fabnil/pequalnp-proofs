import PEqualNP.Defs

namespace ClauseSearchCircuitCells

open PEqualNP.ProofComplexity PEqualNP.CircuitLowerBounds

variable {V : Type}

-- Affine forms and the one-gate evaluation lemma are from the accepted L-pcx-401.
/-- An affine form over the two-element field: coefficients and a constant. -/
abbrev Af (V : Type) := (V → ZMod 2) × ZMod 2

/-- The value of an affine form. -/
def av [Fintype V] (f : Af V) (y : V → ZMod 2) : ZMod 2 := (∑ v, f.1 v * y v) + f.2

lemma av_add [Fintype V] (f g : Af V) (y : V → ZMod 2) : av (f + g) y = av f y + av g y := by
  simp only [av, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma av_zero [Fintype V] (y : V → ZMod 2) : av (0 : Af V) y = 0 := by
  simp [av]

lemma av_one [Fintype V] (y : V → ZMod 2) : av (((0 : V → ZMod 2), (1 : ZMod 2)) : Af V) y = 1 := by
  simp [av]

lemma av_list_sum [Fintype V] (l : List (Af V)) (y : V → ZMod 2) :
    av l.sum y = (l.map (fun f => av f y)).sum := by
  induction l with
  | nil => simp [av_zero]
  | cons f l ih => simp [List.sum_cons, av_add, ih]

lemma av_vadd [Fintype V] (f : Af V) (y u : V → ZMod 2) :
    av f (y + u) = av f y + ∑ v, f.1 v * u v := by
  simp only [av, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

def isNL (g : Gate) : Bool :=
  match g.op with
  | .and => true
  | .or => true
  | _ => false

def nl (gs : List Gate) : ℕ := gs.countP isNL

def rd (w : List (Af V)) (l : List ℕ) : List (Af V) := l.map (fun i => w.getD i 0)

def qform (g : Gate) (w : List (Af V)) : Af V := (rd w g.inputs).headD 0

def stepOp : GateOp → List (Af V) → Bool → Af V
  | .and, l, β => if β then l.getD 1 0 else 0
  | .or, l, β => if β then ((0 : V → ZMod 2), (1 : ZMod 2)) else l.getD 1 0
  | .not, l, _ => ((0 : V → ZMod 2), (1 : ZMod 2)) + l.headD 0
  | .mod _, l, _ => ((0 : V → ZMod 2), (1 : ZMod 2)) + l.sum
  | .maj, _, _ => 0

def stepF (g : Gate) (w : List (Af V)) (β : Bool) : Af V := stepOp g.op (rd w g.inputs) β

def Shape (g : Gate) : Prop :=
  ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2) ∨ g.op = .mod 2 ∨
    (g.op = .not ∧ g.inputs.length = 1)

def Agree [Fintype V] (w : List (Af V)) (wb : List Bool) (y : V → ZMod 2) : Prop :=
  w.length = wb.length ∧ ∀ i, av (w.getD i 0) y = ((wb.getD i false).toNat : ZMod 2)

lemma agree_append [Fintype V] {w : List (Af V)} {wb : List Bool} {y : V → ZMod 2}
    (hA : Agree w wb y) {a : Af V} {c : Bool} (hac : av a y = (c.toNat : ZMod 2)) :
    Agree (w ++ [a]) (wb ++ [c]) y := by
  obtain ⟨hl, h⟩ := hA
  refine ⟨by simp [hl], fun i => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i w.length with hi | hi | hi
  · rw [List.getElem?_append_left hi, List.getElem?_append_left (hl ▸ hi),
      ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
    exact h i
  · subst hi
    rw [List.getElem?_append_right le_rfl, List.getElem?_append_right (le_of_eq hl.symm)]
    simp [hl, hac]
  · rw [List.getElem?_append_right hi.le, List.getElem?_append_right (hl ▸ hi.le)]
    have h1 : [a][i - w.length]? = none := by
      rw [List.getElem?_eq_none_iff]; simp; omega
    have h2 : [c][i - wb.length]? = none := by
      rw [List.getElem?_eq_none_iff]; simp; omega
    rw [h1, h2]
    simp [av_zero]

lemma count_cast (l : List Bool) :
    ((l.count true : ℕ) : ZMod 2) = (l.map (fun c => (c.toNat : ZMod 2))).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    cases c
    · simp [ih]
    · simp [ih]
      ring

lemma mod_cast2 (c : ℕ) : ((decide (c % 2 = 0)).toNat : ZMod 2) = 1 + (c : ZMod 2) := by
  rw [← ZMod.natCast_mod c 2]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] <;> decide

lemma step_ok [Fintype V] (y : V → ZMod 2) (g : Gate) (hg : Shape g) (w : List (Af V))
    (wb : List Bool) (hA : ∀ i, av (w.getD i 0) y = ((wb.getD i false).toNat : ZMod 2))
    (β : Bool) (hβ : isNL g = true → (β = true ↔ av (qform g w) y = 1)) :
    av (stepF g w β) y = ((g.op.eval (g.inputs.map fun i => wb.getD i false)).toNat : ZMod 2) := by
  rcases hg with ⟨hop, hlen⟩ | hop | ⟨hop, hlen⟩
  · obtain ⟨i, j, hij⟩ := List.length_eq_two.mp hlen
    have hnl : isNL g = true := by
      rcases hop with h | h <;> simp [isNL, h]
    have hb := hβ hnl
    simp only [qform, rd, hij, List.map_cons, List.map_nil, List.headD_cons] at hb
    rw [hA i] at hb
    have hi := hA i
    have hj := hA j
    rcases hop with h | h
    · simp only [stepF, rd, hij, h, List.map_cons, List.map_nil, stepOp, GateOp.eval]
      cases hwi : wb.getD i false <;> cases β <;> simp_all [av_zero]
    · simp only [stepF, rd, hij, h, List.map_cons, List.map_nil, stepOp, GateOp.eval]
      cases hwi : wb.getD i false <;> cases β <;> simp_all [av_one]
  · simp only [stepF, rd, hop, stepOp, GateOp.eval]
    rw [av_add, av_one, av_list_sum, mod_cast2, count_cast, List.map_map, List.map_map]
    congr 2
    apply List.map_congr_left
    intro i _
    exact hA i
  · obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hlen
    simp only [stepF, rd, hop, hi, stepOp, GateOp.eval, List.map_cons, List.map_nil,
      List.headD_cons]
    rw [av_add, av_one, hA i]
    cases wb.getD i false <;> decide

lemma init_agree [Fintype V] [DecidableEq V] (n : ℕ) (order : Fin n → V) (y : V → ZMod 2) :
    Agree ([0, ((0 : V → ZMod 2), (1 : ZMod 2))] ++
      List.ofFn (fun i : Fin n => ((Pi.single (order i) (1 : ZMod 2) : V → ZMod 2), (0 : ZMod 2))))
      ([false, true] ++ List.ofFn (fun i : Fin n => decide (y (order i) = 1))) y := by
  refine ⟨by simp, fun i => ?_⟩
  have hz : ∀ c : ZMod 2, c = ((decide (c = 1)).toNat : ZMod 2) := by decide
  rcases i with _ | _ | k
  · simp [av_zero]
  · simp [av_one]
  · simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      List.getElem?_ofFn]
    by_cases hk : k < n
    · simp only [hk, dite_true, Option.getD_some]
      rw [← hz]
      simp [av, Pi.single_apply]
    · simp [hk, av_zero]

def concreteStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def firstBit (g : Gate) (w : List Bool) : Bool :=
  (g.inputs.map fun i => w.getD i false).headD false

def concreteTrace : List Gate → List Bool → List Bool
  | [], _ => []
  | g :: gs, w =>
    let trace := concreteTrace gs (concreteStep w g)
    if isNL g then firstBit g w :: trace else trace

def specialize : List Gate → List (Af V) → List Bool → List (Af V) × List (Af V × Bool)
  | [], w, _ => (w, [])
  | g :: gs, w, bs =>
    if isNL g then
      let bit := bs.headD false
      let part := specialize gs (w ++ [stepF g w bit]) (bs.drop 1)
      (part.1, (qform g w, bit) :: part.2)
    else specialize gs (w ++ [stepF g w false]) bs

def fits [Fintype V] (x : V → ZMod 2) (qs : List (Af V × Bool)) : Prop :=
  ∀ q ∈ qs, av q.1 x = (q.2.toNat : ZMod 2)

theorem traceLength (gs : List Gate) (w : List Bool) : (concreteTrace gs w).length = nl gs := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    by_cases read : isNL g = true <;> simp [concreteTrace, nl, read, ih]

theorem specializationLength (gs : List Gate) (w : List (Af V)) (bs : List Bool) :
    (specialize gs w bs).2.length = nl gs := by
  induction gs generalizing w bs with
  | nil => rfl
  | cons g gs ih =>
    by_cases read : isNL g = true <;> simp [specialize, nl, read, ih]

private theorem qformAgree [Fintype V] (g : Gate) {w : List (Af V)} {wb : List Bool}
    {x : V → ZMod 2} (agree : Agree w wb x) : av (qform g w) x = (firstBit g wb).toNat := by
  cases h : g.inputs with
  | nil => simp [qform, rd, firstBit, h, av_zero]
  | cons i rest => simpa [qform, rd, firstBit, h] using agree.2 i

/-- A specialization fits exactly those inputs with the given concrete
nonlinear trace. On that set its affine wires evaluate to the real wires. -/
theorem specializationCorrect [Fintype V] (x : V → ZMod 2) (gs : List Gate)
    (w : List (Af V)) (wb bs : List Bool) (shape : ∀ g ∈ gs, Shape g)
    (agree : Agree w wb x) (length : bs.length = nl gs) :
    (fits x (specialize gs w bs).2 ↔ concreteTrace gs wb = bs) ∧
      (fits x (specialize gs w bs).2 → Agree (specialize gs w bs).1 (gs.foldl concreteStep wb) x) := by
  induction gs generalizing w wb bs with
  | nil =>
    have empty : bs = [] := List.length_eq_zero_iff.mp length
    subst bs
    simpa [specialize, fits, concreteTrace] using agree
  | cons g gs ih =>
    have gate := shape g (by simp)
    have tail : ∀ g ∈ gs, Shape g := fun h mem => shape h (List.mem_cons_of_mem _ mem)
    by_cases read : isNL g = true
    · have more : nl (g :: gs) = nl gs + 1 := by simp [nl, read]
      cases bs with
      | nil => simp [more] at length
      | cons b bs =>
        have lenTail : bs.length = nl gs := by simpa [more] using length
        let w' := w ++ [stepF g w b]
        let wb' := concreteStep wb g
        have inputEq : av (qform g w) x = (b.toNat : ZMod 2) ↔ firstBit g wb = b := by
          rw [qformAgree g agree]
          cases firstBit g wb <;> cases b <;> decide
        have next (value : firstBit g wb = b) : Agree w' wb' x := by
          apply agree_append agree
          apply step_ok x g gate w wb agree.2 b
          intro _
          rw [(inputEq.mpr value)]
          cases b <;> decide
        simp only [specialize, read, ite_true, List.headD_cons, List.drop_one, List.tail_cons,
          fits, List.forall_mem_cons, concreteTrace, List.cons.injEq, List.foldl_cons]
        change ((av (qform g w) x = (b.toNat : ZMod 2) ∧ fits x (specialize gs w' bs).2) ↔
            firstBit g wb = b ∧ concreteTrace gs wb' = bs) ∧
          ((av (qform g w) x = (b.toNat : ZMod 2) ∧ fits x (specialize gs w' bs).2) →
            Agree (specialize gs w' bs).1 (gs.foldl concreteStep wb') x)
        rw [inputEq]
        refine ⟨?_, ?_⟩
        · exact and_congr_right (fun value => (ih w' wb' bs tail (next value) lenTail).1)
        · rintro ⟨value, rest⟩
          exact (ih w' wb' bs tail (next value) lenTail).2 rest
    · have lenTail : bs.length = nl gs := by simpa [nl, read] using length
      have next : Agree (w ++ [stepF g w false]) (concreteStep wb g) x :=
        agree_append agree (step_ok x g gate w wb agree.2 false (fun h => (read h).elim))
      simpa [specialize, concreteTrace, read] using ih _ _ bs tail next lenTail

noncomputable def linearPart [Fintype V] (f : Af V) : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ v, f.1 v • LinearMap.proj v

private theorem linearApply [Fintype V] (f : Af V) (x : V → ZMod 2) :
    linearPart f x = ∑ v, f.1 v * x v := by
  simp [linearPart, LinearMap.sum_apply]

private theorem diffAffine [Fintype V] (f : Af V) (x y : V → ZMod 2) :
    av f x - av f y = linearPart f (x-y) := by
  have add := av_vadd f y (x-y)
  have split : y + (x-y) = x := by abel
  rw [split] at add
  rw [linearApply]
  exact sub_eq_iff_eq_add.mpr (add.trans (add_comm _ _))

noncomputable def constraintMap [Fintype V] (qs : List (Af V × Bool)) :
    (V → ZMod 2) →ₗ[ZMod 2] (Fin qs.length → ZMod 2) :=
  LinearMap.pi fun i => linearPart (qs.get i).1

private theorem cosetOfFits [Fintype V] (qs : List (Af V × Bool)) {origin : V → ZMod 2}
    (atOrigin : fits origin qs) (x : V → ZMod 2) :
    fits x qs ↔ x - origin ∈ LinearMap.ker (constraintMap qs) := by
  rw [LinearMap.mem_ker, funext_iff]
  constructor
  · intro holds i
    change linearPart (qs.get i).1 (x-origin) = 0
    have here := List.get_mem qs i
    rw [← diffAffine, holds _ here, atOrigin _ here, sub_self]
  · intro holds q mem
    obtain ⟨i, eq⟩ := List.mem_iff_get.mp mem
    subst q
    have vanish : linearPart (qs.get i).1 (x-origin) = 0 := holds i
    rw [← diffAffine] at vanish
    exact (sub_eq_zero.mp vanish).trans (atOrigin _ (List.get_mem qs i))

private theorem rankConstraints [Fintype V] (qs : List (Af V × Bool)) :
    Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ LinearMap.ker (constraintMap qs)) ≤ qs.length := by
  have codim := (LinearMap.ker (constraintMap qs)).finrank_quotient_add_finrank
  have rankNull := (constraintMap qs).finrank_range_add_finrank_ker
  have rangeLe := Submodule.finrank_le (LinearMap.range (constraintMap qs))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at rangeLe
  omega

noncomputable def affineInputs [DecidableEq V] {n : ℕ} (order : Fin n → V) : List (Af V) :=
  [0, ((0 : V → ZMod 2), (1 : ZMod 2))] ++
    List.ofFn (fun i : Fin n => ((Pi.single (order i) (1 : ZMod 2) : V → ZMod 2), (0 : ZMod 2)))

def concreteInputs {n : ℕ} (order : Fin n → V) (x : V → ZMod 2) : List Bool :=
  [false,true] ++ List.ofFn (fun i : Fin n => decide (x (order i) = 1))

def message {n b : ℕ} (H : Circuit) (order : Fin n → V) (pick : Fin b → ℕ) (x : V → ZMod 2) :
    Fin b → ZMod 2 := fun j => ((H.wires (concreteInputs order x)).getD (pick j) false).toNat

/-- Split a circuit into affine cells by the first-input bits at its AND
and OR gates. Within a cell the selected output wires form an affine map. -/
theorem circuitPartition [Fintype V] [DecidableEq V] {n b : ℕ} (H : Circuit)
    (shape : ∀ g ∈ H.gates, Shape g) (order : Fin n → V) (pick : Fin b → ℕ) :
    ∃ (cells : Finset (Fin (nl H.gates) → Bool))
      (origin : (Fin (nl H.gates) → Bool) → V → ZMod 2)
      (U : (Fin (nl H.gates) → Bool) → Submodule (ZMod 2) (V → ZMod 2))
      (M : (Fin (nl H.gates) → Bool) → (V → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2)),
      (∀ i ∈ cells, Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U i) ≤ nl H.gates) ∧
      (∀ x, ∃! i : {j // j ∈ cells}, x - origin i.val ∈ U i.val) ∧
      ∀ i ∈ cells, ∀ x, x - origin i ∈ U i →
        message H order pick x = message H order pick (origin i) + M i (x - origin i) := by
  classical
  let J := Fin (nl H.gates) → Bool
  let run (i : J) := specialize H.gates (affineInputs order) (List.ofFn i)
  let cells := (Finset.univ : Finset J).filter fun i => ∃ x, fits x (run i).2
  have chooseOrigin (i : J) : ∃ origin, i ∈ cells → fits origin (run i).2 := by
    by_cases mem : i ∈ cells
    · obtain ⟨x, ok⟩ := (Finset.mem_filter.mp mem).2
      exact ⟨x, fun _ => ok⟩
    · exact ⟨0, fun bad => (mem bad).elim⟩
  choose origin atOrigin using chooseOrigin
  let U (i : J) := LinearMap.ker (constraintMap (run i).2)
  let form (i : J) (j : Fin b) := (run i).1.getD (pick j) 0
  let M (i : J) : (V → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    LinearMap.pi fun j => linearPart (form i j)
  have fitsOrigin (i : J) (hi : i ∈ cells) (x : V → ZMod 2) :
      fits x (run i).2 ↔ x - origin i ∈ U i := cosetOfFits _ (atOrigin i hi) x
  have runSound (i : J) (x : V → ZMod 2) :
      (fits x (run i).2 ↔ concreteTrace H.gates (concreteInputs order x) = List.ofFn i) ∧
        (fits x (run i).2 → Agree (run i).1 (H.wires (concreteInputs order x)) x) :=
    specializationCorrect x H.gates _ _ _ shape (init_agree n order x) List.length_ofFn
  refine ⟨cells, origin, U, M, ?_, ?_, ?_⟩
  · intro i _
    exact (rankConstraints (run i).2).trans_eq (specializationLength _ _ _)
  · intro x
    let trace := concreteTrace H.gates (concreteInputs order x)
    have len : trace.length = nl H.gates := traceLength _ _
    let i : J := fun k => trace.get (Fin.cast len.symm k)
    have traceEq : trace = List.ofFn i := by
      apply List.ext_getElem (len.trans (List.length_ofFn (f := i)).symm)
      intro k hk hki
      simp [i, List.getElem_ofFn]
    have inTrace (j : J) : fits x (run j).2 ↔ trace = List.ofFn j := (runSound j x).1
    have hi : i ∈ cells := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, (inTrace i).mpr traceEq⟩
    refine ⟨⟨i, hi⟩, (fitsOrigin i hi x).mp ((inTrace i).mpr traceEq), ?_⟩
    intro j hj
    exact Subtype.ext (List.ofFn_injective (((inTrace j.val).mp ((fitsOrigin j.val j.property x).mpr hj)).symm.trans traceEq))
  · intro i hi x hx
    have agreed := (runSound i x).2 ((fitsOrigin i hi x).mpr hx)
    have atBase := (runSound i (origin i)).2 (atOrigin i hi)
    funext j
    have lhs := agreed.2 (pick j)
    have rhs := atBase.2 (pick j)
    change av (form i j) x = message H order pick x j at lhs
    change av (form i j) (origin i) = message H order pick (origin i) j at rhs
    have relation := diffAffine (form i j) x (origin i)
    change message H order pick x j = message H order pick (origin i) j + linearPart (form i j) (x - origin i)
    rw [← lhs, ← rhs]
    exact sub_eq_iff_eq_add.mp relation |>.trans (add_comm _ _)

end ClauseSearchCircuitCells

#print axioms ClauseSearchCircuitCells.circuitPartition
