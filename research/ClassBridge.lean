import PEqualNP.Library.Helpers.TableauRun
import PEqualNP.MetaComplexity.Helpers.PermInputs

set_option linter.style.haveILetI false

namespace PEqualNP.ResolutionCover.ClassBridge

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo HasCircuitSize)
open PEqualNP.MetaComplexity.Helpers.PermInputs (Rel relabel relGate rel_fold wmap)
open PEqualNP.Library.Helpers.Tableau (Basic Rep Sim run run_wires run_append run_single
  length_run getD_run getD_snoc_len sim_mono sim_comp)

/-- A circuit on raw input bits can be appended after an arbitrary circuit prefix. -/
theorem sim_raw_circuit {n : ℕ} (C : Circuit) (legal : FanInTwo C) :
    Sim (fun x : Fin n → Bool => fun _ : Unit => C.eval (List.ofFn x)) (C.size + 1) := by
  classical
  intro N taps
  by_cases tapsValid : ∀ i, taps i < N
  · let place : Fin n → Fin N := fun i => ⟨taps i, tapsValid i⟩
    let D := relabel n N place C
    let zeroGate : Gate := ⟨.or, []⟩
    let out := if C.output < n + C.size then D.output else N + D.size
    have dSize : D.size = C.size := by simp [D, relabel, Circuit.size]
    refine ⟨D.gates ++ [zeroGate], fun _ => out, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · change g ∈ C.gates.map (relGate n N place) at hg
        obtain ⟨old, inC, rfl⟩ := List.mem_map.mp hg
        simpa [Basic, relGate] using legal old inC
      · have same : g = zeroGate := List.mem_singleton.mp hg
        subst g
        simp [Basic, zeroGate]
    · rw [List.length_append, List.length_singleton]
      exact Nat.add_le_add_right dSize.le 1
    · intro W x hW carries _
      have relates : Rel n N place (List.ofFn x) W := by
        refine ⟨by simp, by simp [hW, Nat.add_comm], ?_⟩
        intro i
        by_cases within : i < n
        · simp only [wmap, dite_eq_left within]
          change W.getD (taps ⟨i, within⟩) false = (List.ofFn x).getD i false
          rw [(carries ⟨i, within⟩).2, List.getD_eq_getElem _ _ (by simpa using within)]
          simp
        · simp only [wmap, dite_eq_right within]
          rw [List.getD_eq_default _ _ (by rw [hW]; omega),
            List.getD_eq_default _ _ (by simp; omega)]
      have keeps : (run D.gates W).getD D.output false = C.eval (List.ofFn x) :=
        (rel_fold n N place C.gates _ _ relates).2.2 C.output
      have length : (run D.gates W).length = N + D.size := by
        simp only [length_run, hW, Circuit.size]
      change out < (run (D.gates ++ [zeroGate]) W).length ∧
        (run (D.gates ++ [zeroGate]) W).getD out false = C.eval (List.ofFn x)
      rw [run_append]
      by_cases existsOut : C.output < n + C.size
      · have bound : D.output < N + D.size := by
          rw [dSize]
          change wmap n N place C.output < N + C.size
          unfold wmap
          split
          · exact (tapsValid _).trans_le (Nat.le_add_right _ _)
          · omega
        simp only [out, ite_eq_left existsOut]
        constructor
        · rw [length_run, length, List.length_singleton]
          omega
        · rw [getD_run _ _ _ (by rw [length]; exact bound)]
          exact keeps
      · have zeroOut : C.eval (List.ofFn x) = false := by
          unfold Circuit.eval
          rw [run_wires]
          apply List.getD_eq_default
          rw [length_run, List.length_ofFn]
          exact Nat.le_of_not_gt existsOut
        simp only [out, ite_eq_right existsOut, zeroOut]
        constructor
        · rw [length_run, length, List.length_singleton]
          omega
        · rw [← length, run_single, getD_snoc_len]
          rfl
  · refine ⟨[], fun _ => 0, by simp, by simp, ?_⟩
    intro W x hW carries
    exact (tapsValid (fun i => (carries i).1.trans_le hW.le)).elim

theorem sim_of_hasCircuitSize {n s : ℕ} {f : (Fin n → Bool) → Bool}
    (small : HasCircuitSize n f s) :
    Sim (fun x (_ : Unit) => f x) (s + 1) := by
  obtain ⟨C, legal, count, value⟩ := small
  have equals : (fun x : Fin n → Bool => fun _ : Unit => C.eval (List.ofFn x)) =
      (fun x (_ : Unit) => f x) := by
    funext x i
    exact value x
  rw [← equals]
  exact sim_mono (sim_raw_circuit C legal) (Nat.add_le_add_right count 1)

theorem hasCircuitSize_of_sim {n s : ℕ} {f : (Fin n → Bool) → Bool}
    (build : Sim (fun x (_ : Unit) => f x) s) : HasCircuitSize n f s := by
  obtain ⟨gs, out, legal, count, value⟩ := build n Fin.val
  refine ⟨⟨gs, out ()⟩, legal, count, fun x => ?_⟩
  have input : Rep (List.ofFn x) Fin.val x := by
    intro i
    refine ⟨by simp, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  exact (value (List.ofFn x) x (by simp) input ()).2

/-- Compose a multi-output Boolean preprocessing circuit and any small raw circuit. -/
theorem hasCircuitSize_comp_sim {n m a b : ℕ}
    {F : (Fin n → Bool) → Fin m → Bool} {G : (Fin m → Bool) → Bool}
    (build : Sim F a) (target : HasCircuitSize m G b) :
    HasCircuitSize n (fun x => G (F x)) (a + (b + 1)) :=
  hasCircuitSize_of_sim (sim_comp build (sim_of_hasCircuitSize target))

theorem size_of_slice_sizes (L : Language Bool) (size : ℕ → ℕ)
    (slices : ∀ n, ∃ f, HasCircuitSize n f (size n) ∧
      ∀ x : Fin n → Bool, f x = true ↔ List.ofFn x ∈ L) :
    L ∈ SIZE size := by
  intro n
  obtain ⟨f, ⟨C, legal, count, value⟩, correct⟩ := slices n
  refine ⟨C, legal, count, fun x hx => ?_⟩
  subst n
  let bits : Fin x.length → Bool := fun i => x[i.val]'i.isLt
  have decoded : List.ofFn bits = x := by simp [bits, List.ofFn_getElem]
  rw [← decoded, value bits]
  exact correct bits

/-- Source-length indexed target slices can be supplied directly, for example a
fixed clique quota selected separately at each source length. -/
theorem pPoly_of_composed_slices (L : Language Bool) (m : ℕ → ℕ)
    (F : (n : ℕ) → (Fin n → Bool) → Fin (m n) → Bool)
    (G : (n : ℕ) → (Fin (m n) → Bool) → Bool) (p q : Polynomial ℕ)
    (build : ∀ n, Sim (F n) (p.eval n))
    (target : ∀ n, HasCircuitSize (m n) (G n) (q.eval n))
    (correct : ∀ n x, G n (F n x) = true ↔ List.ofFn x ∈ L) : L ∈ PPoly := by
  refine ⟨p + q + 1, size_of_slice_sizes L _ ?_⟩
  intro n
  obtain ⟨C, legal, count, value⟩ := hasCircuitSize_comp_sim (build n) (target n)
  refine ⟨fun x => G n (F n x), ⟨C, legal, ?_, value⟩, correct n⟩
  simpa only [Polynomial.eval_add, Polynomial.eval_one, Nat.add_assoc] using count

/-- At each input length the reduction delivers one fixed length of target inputs.
The target length and preprocessing cost may both grow polynomially. -/
theorem pPoly_of_fixedLength_sim {L K : Language Bool}
    (m : ℕ → ℕ) (F : (n : ℕ) → (Fin n → Bool) → Fin (m n) → Bool)
    (p q : Polynomial ℕ) (target : K ∈ PPoly) (arity : ∀ n, m n ≤ q.eval n)
    (build : ∀ n, Sim (F n) (p.eval n))
    (correct : ∀ n x, List.ofFn x ∈ L ↔ List.ofFn (F n x) ∈ K) : L ∈ PPoly := by
  obtain ⟨t, circuits⟩ := target
  refine ⟨p + t.comp q + 1, size_of_slice_sizes L _ ?_⟩
  intro n
  obtain ⟨C, legal, count, decides⟩ := circuits (m n)
  change C.size ≤ t.eval (m n) at count
  refine ⟨fun x => C.eval (List.ofFn (F n x)), ?_, fun x => ?_⟩
  · refine hasCircuitSize_of_sim (sim_mono (sim_comp (build n) (sim_raw_circuit C legal)) ?_)
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_one]
    have mono : t.eval (m n) ≤ t.eval (q.eval n) :=
      PEqualNP.Library.Machines.eval_mono t (arity n)
    omega
  · exact (decides _ (by simp)).trans (correct n x).symm

open PEqualNP.Library (ComputableInPolyTime PolyTimeReducible)
open PEqualNP.Library.Helpers.Tableau
open PEqualNP.Library.Helpers.Enum (pushSet pushSet_finite)

/-- Expose an arbitrary ordered selection of existing wires. -/
theorem sim_rewire {α β : Type} (tap : β → α) :
    Sim (fun (x : α → Bool) b => x (tap b)) 0 := by
  intro N w
  exact ⟨[], fun b => w (tap b), by simp, by simp, fun W x _ ready b => ready (tap b)⟩

private theorem sim_collect_list {α β : Type} (F : (α → Bool) → β → Bool) (s : ℕ)
    (individual : ∀ b, Sim (fun x (_ : Unit) => F x b) s) (ls : List β) (N : ℕ)
    (w : α → ℕ) :
    ∃ (gs : List Gate) (out : β → ℕ), (∀ g ∈ gs, Basic g) ∧ gs.length ≤ ls.length * s ∧
      ∀ (W : List Bool) (x : α → Bool), W.length = N → Rep W w x →
        ∀ b ∈ ls, out b < (run gs W).length ∧ (run gs W).getD (out b) false = F x b := by
  classical
  induction ls generalizing N with
  | nil =>
      exact ⟨[], fun _ => 0, by simp, by simp, fun W x _ _ b hb => by simp at hb⟩
  | cons b ls ih =>
      obtain ⟨head, outHead, headBasic, headCost, headValue⟩ := individual b N w
      obtain ⟨tail, outTail, tailBasic, tailCost, tailValue⟩ := ih (N + head.length)
      refine ⟨head ++ tail, fun j => if j = b then outHead () else outTail j, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact headBasic g hg
        · exact tailBasic g hg
      · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · intro W x hW input j hj
        rw [run_append]
        by_cases same : j = b
        · subst j
          obtain ⟨bound, value⟩ := headValue W x hW input ()
          have kept : (run head W).length ≤ (run tail (run head W)).length := by
            rw [length_run tail (run head W)]
            exact Nat.le_add_right _ _
          have correct : (run tail (run head W)).getD (outHead ()) false = F x b :=
            (getD_run tail (run head W) (outHead ()) bound).trans value
          simpa using And.intro (bound.trans_le kept) correct
        · simp only [ite_eq_right same]
          have member : j ∈ ls := (List.mem_cons.mp hj).resolve_left same
          exact tailValue (run head W) x (by rw [length_run, hW]) (rep_run input _) j member

/-- Combine finitely many single-output simulations in a common prefix. -/
theorem sim_collect {α β : Type} [Fintype β] (F : (α → Bool) → β → Bool) (s : ℕ)
    (individual : ∀ b, Sim (fun x (_ : Unit) => F x b) s) :
    Sim F (Fintype.card β * s) := by
  classical
  intro N w
  obtain ⟨gs, out, legal, count, value⟩ := sim_collect_list F s individual
    (Finset.univ : Finset β).toList N w
  refine ⟨gs, out, legal, ?_, fun W x hW input b => ?_⟩
  · simpa only [Finset.length_toList, Finset.card_univ] using count
  · exact value W x hW input b (by simp)

/-- A reversed copy of a word, paired with the occupied-cell flags. -/
def traceWord (H : ℕ) (word : List Bool) :
    Fin H ⊕ Fin H → Bool :=
  Sum.elim (fun i => word.reverse.getD i.val false) (fun i => decide (i.val < word.length))

def outputTrace {n : ℕ} (f : List Bool → List Bool) (H : ℕ) (x : Fin n → Bool) :
    Fin H ⊕ Fin H → Bool :=
  traceWord H (f (List.ofFn x))

/-- Unroll a bit-string transducer and expose the output stack's data and height bits. -/
theorem poly_outputTrace (f : List Bool → List Bool) (computed : ComputableInPolyTime id id f) :
    ∃ p q : Polynomial ℕ,
      (∀ n, Sim (outputTrace (n := n) f (q.eval n)) (p.eval n)) ∧
      ∀ x : List Bool, (f x).length < q.eval x.length := by
  classical
  obtain ⟨cm⟩ := computed
  let tm := cm.tm
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  let ι : Bool → tm.Γ tm.k₀ := cm.inputAlphabet.invFun
  let ι' : Bool → tm.Γ tm.k₁ := cm.outputAlphabet.invFun
  let T : Set (Σ k, tm.Γ k) := ((⋃ l, pushSet (tm.m l)) ∪
    Set.range (fun b => (⟨tm.k₀, ι b⟩ : Σ k, tm.Γ k))) ∪ {⟨tm.k₁, ι' true⟩}
  have Tfinite : T.Finite :=
    ((Set.finite_iUnion fun l => pushSet_finite (tm.m l)).union (Set.finite_range _)).union
      (Set.finite_singleton _)
  letI : Fintype T := Tfinite.fintype
  have pushesT : ∀ l, pushSet (tm.m l) ⊆ T := fun l x hx =>
    Or.inl (Or.inl (Set.mem_iUnion.2 ⟨l, hx⟩))
  have inputT : ∀ b, (⟨tm.k₀, ι b⟩ : Σ k, tm.Γ k) ∈ T :=
    fun b => Or.inl (Or.inr ⟨b, rfl⟩)
  have trueT : (⟨tm.k₁, ι' true⟩ : Σ k, tm.Γ k) ∈ T := Or.inr rfl
  let d : ℕ := Finset.univ.sup fun l => pops (tm.m l)
  let push : ℕ := PEqualNP.Library.Machines.maxPush tm
  have popBound : ∀ l, pops (tm.m l) ≤ d := fun l =>
    Finset.le_sup (f := fun l => pops (tm.m l)) (Finset.mem_univ l)
  have pushBound : ∀ l, PEqualNP.Library.Machines.pushes (tm.m l) ≤ push := fun l =>
    Finset.le_sup (f := fun l => PEqualNP.Library.Machines.pushes (tm.m l)) (Finset.mem_univ l)
  let A : ℕ := Fintype.card (Option tm.Λ) + Fintype.card tm.σ +
    Fintype.card tm.K * Fintype.card T + Fintype.card tm.K
  let W0 : ℕ := Fintype.card (Wix (K := tm.K) tm.Λ tm.σ T d)
  let C0 : ℕ := CB (Λ := tm.Λ) (σ := tm.σ) T d push
  let q : Polynomial ℕ := Polynomial.X + Polynomial.C push * cm.time + 1
  let a : Polynomial ℕ := Polynomial.C A * (q + 1)
  let p : Polynomial ℕ := a * Polynomial.C 14 +
    cm.time * ((a + Polynomial.C W0) * (Polynomial.C 7 * q + 1) + a * Polynomial.C C0)
  have cap (n : ℕ) : q.eval n = n + push * cm.time.eval n + 1 := by simp [q]
  have compatible (x : List Bool) :
      (stepT tm.m)^[cm.time.eval x.length]
        (Turing.initList tm (List.map ι x)) =
        Turing.haltList tm (List.map ι' (f x)) := by
    obtain ⟨⟨steps, trace⟩, within⟩ := cm.outputsFun x
    exact iterate_stepT tm.m steps _ _ trace rfl _ within
  have lengthCap (x : List Bool) : (f x).length < q.eval x.length := by
    let initial : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ := Turing.initList tm (List.map ι x)
    have running (j : ℕ) (k : tm.K) :
        (((stepT tm.m)^[j] initial).stk k).length ≤
          x.length + push * j := by
      induction j with
      | zero =>
          simp only [Function.iterate_zero, id, Nat.mul_zero, Nat.add_zero,
            initial, PEqualNP.Library.Machines.initList_eq]
          by_cases h : k = tm.k₀
          · subst k; simp
          · simp [Function.update_of_ne h]
      | succ j ih =>
          rw [Function.iterate_succ_apply']
          have next := stepT_len push tm.m pushBound ((stepT tm.m)^[j] initial) k
          have total := next.trans (Nat.add_le_add_right ih push)
          simpa only [Nat.mul_succ, Nat.add_assoc] using total
    have bound := running (cm.time.eval x.length) tm.k₁
    have final : (stepT tm.m)^[cm.time.eval x.length] initial =
        Turing.haltList tm (List.map ι' (f x)) := compatible x
    rw [final] at bound
    simp only [PEqualNP.Library.Machines.haltList_eq, Function.update_self, List.length_map] at bound
    rw [cap]
    omega
  refine ⟨p, q, fun n => ?_, lengthCap⟩
  let H := q.eval n
  have enough : n + push * cm.time.eval n ≤ H := by rw [show H = q.eval n from rfl, cap]; omega
  obtain ⟨F, hF, traceF⟩ :=
    run_bits T H d push tm.k₀ tm.main tm.initialState ι tm.m popBound pushBound pushesT inputT
      n (cm.time.eval n) enough
  let acceptSymbol : T := ⟨⟨tm.k₁, ι' true⟩, trueT⟩
  let taps : Fin H ⊕ Fin H → Idx (K := tm.K) tm.Λ tm.σ T H :=
    Sum.elim (fun i => .inr (.inr (.inl (tm.k₁, i, acceptSymbol))))
      (fun i => .inr (.inr (.inr (tm.k₁, i))))
  have readout (x : Fin n → Bool) :
      (fun b => F x (taps b)) = outputTrace f H x := by
    funext b
    have init : Turing.initList tm (List.map ι (List.ofFn x)) =
        initCfg tm.k₀ tm.main tm.initialState ι x :=
      PEqualNP.Library.Machines.initList_eq tm _
    have final := compatible (List.ofFn x)
    rw [init, List.length_ofFn] at final
    rw [traceF, final]
    cases b with
    | inl i =>
        have different : ι' false ≠ ι' true := fun same =>
          Bool.false_ne_true (cm.outputAlphabet.symm.injective same)
        simp only [taps, Sum.elim_inl, outputTrace, traceWord, enc, PEqualNP.Library.Machines.haltList_eq,
          Function.update_self, ← List.map_reverse, List.getElem?_map, symBit,
          List.getD_eq_getElem?_getD]
        cases (f (List.ofFn x)).reverse[i.val]? with
        | none => simp
        | some b => cases b <;> simp [acceptSymbol, different]
    | inr i =>
        simp [taps, outputTrace, traceWord, enc, PEqualNP.Library.Machines.haltList_eq]
  have count : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) ≤ A * (H + 1) := by
    simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, A]
    nlinarith
  have countWindow :
      Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H ⊕ Wix (K := tm.K) tm.Λ tm.σ T d) ≤
        A * (H + 1) + W0 := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add_right count _
  have projected := sim_comp hF (sim_rewire taps)
  rw [show (fun x b => F x (taps b)) = outputTrace f H from funext readout] at projected
  refine sim_mono projected ?_
  simp only [Nat.add_zero]
  have sizeEval : p.eval n = A * (H + 1) * 14 +
      cm.time.eval n * ((A * (H + 1) + W0) * (7 * H + 1) + A * (H + 1) * C0) := by
    simp [p, a, H]
  rw [sizeEval]
  gcongr

private def reverseTap {H : ℕ} (m : Fin H) (i : Fin m.val) : Fin H ⊕ Fin H :=
  .inl ⟨m.val - 1 - i.val, by have := m.isLt; omega⟩

private theorem reversed_input_eq {H : ℕ} (m : Fin H) (word : List Bool)
    (same : word.length = m.val) :
    List.ofFn (fun i => traceWord H word (reverseTap m i)) = word := by
  apply List.ext_getElem (by simpa only [List.length_ofFn] using same.symm)
  intro i hi hw
  rw [List.getElem_ofFn]
  change word.reverse.getD (m.val - 1 - i) false = word[i]'hw
  have valid : m.val - 1 - i < word.length := by omega
  rw [List.getD_reverse _ valid, show word.length - 1 - (m.val - 1 - i) = i by omega,
    List.getD_eq_getElem _ _ hw]

private def lengthFormula {H : ℕ} (m : Fin H) : Ex (Fin H ⊕ Fin H) :=
  .and (.not (.var (.inr m)))
    (if h : 0 < m.val then .var (.inr ⟨m.val - 1, by have := m.isLt; omega⟩) else .const true)

private theorem lengthFormula_size {H : ℕ} (m : Fin H) : (lengthFormula m).size = 4 := by
  unfold lengthFormula
  split <;> rfl

private theorem lengthFormula_correct {H ℓ : ℕ} (m : Fin H) {x : Fin H ⊕ Fin H → Bool}
    (flags : ∀ i : Fin H, x (.inr i) = decide (i.val < ℓ)) :
    Ex.eval x (lengthFormula m) = true ↔ m.val = ℓ := by
  have high : (!x (.inr m)) = true ↔ ℓ ≤ m.val := by
    rw [flags]
    simp
  unfold lengthFormula
  split_ifs with positive
  · simp only [Ex.eval, Bool.and_eq_true_iff]
    rw [high, flags, decide_eq_true_eq]
    change (ℓ ≤ m.val ∧ m.val - 1 < ℓ) ↔ m.val = ℓ
    omega
  · simp only [Ex.eval, Bool.and_eq_true_iff, high, and_true]
    omega

private def choiceFormula {H : ℕ} : List (Fin H) → Ex (Fin H ⊕ Fin H)
  | [] => .const false
  | m :: rest => .or (.and (.var (.inl m)) (lengthFormula m)) (choiceFormula rest)

private theorem choiceFormula_size {H : ℕ} (ls : List (Fin H)) :
    (choiceFormula ls).size = 7 * ls.length + 1 := by
  induction ls with
  | nil => rfl
  | cons head tail ih =>
      simp only [choiceFormula, Ex.size, lengthFormula_size, ih, List.length_cons]
      omega

private theorem choiceFormula_correct {H : ℕ} (x : Fin H ⊕ Fin H → Bool) (ls : List (Fin H)) :
    Ex.eval x (choiceFormula ls) = true ↔
      ∃ m ∈ ls, x (.inl m) = true ∧ Ex.eval x (lengthFormula m) = true := by
  induction ls with
  | nil => simp [choiceFormula, Ex.eval]
  | cons head tail ih =>
      simp only [choiceFormula, Ex.eval, Bool.or_eq_true_iff, Bool.and_eq_true_iff, ih]
      constructor
      · rintro (⟨accepts, selected⟩ | ⟨m, hm, accepts, selected⟩)
        · exact ⟨head, List.mem_cons_self, accepts, selected⟩
        · exact ⟨m, List.mem_cons_of_mem _ hm, accepts, selected⟩
      · rintro ⟨m, hm, accepts, selected⟩
        rcases List.mem_cons.mp hm with rfl | inTail
        · exact Or.inl ⟨accepts, selected⟩
        · exact Or.inr ⟨m, inTail, accepts, selected⟩

private theorem sim_formula {ι : Type} (formula : Ex ι) :
    Sim (fun (x : ι → Bool) (_ : Unit) => Ex.eval x formula) formula.size := by
  simpa using sim_layer (fun _ : Unit => formula)

/-- Combine the target circuits for all possible output lengths. -/
theorem sim_decide_output {K : Language Bool} {t : Polynomial ℕ}
    (target : K ∈ SIZE (fun m => t.eval m)) (H : ℕ) :
    ∃ (accepts : (Fin H ⊕ Fin H → Bool) → Bool),
      Sim (fun x (_ : Unit) => accepts x) (2 * H * (t.eval H + 1) + (7 * H + 1)) ∧
      ∀ word : List Bool, word.length < H →
        (accepts (traceWord H word) = true ↔ word ∈ K) := by
  classical
  have every (m : Fin H) := target m.val
  choose C legal size correct using every
  let intermediate (x : Fin H ⊕ Fin H → Bool) : Fin H ⊕ Fin H → Bool :=
    Sum.elim (fun m => (C m).eval (List.ofFn fun i => x (reverseTap m i))) (fun i => x (.inr i))
  have individually (j : Fin H ⊕ Fin H) :
      Sim (fun x (_ : Unit) => intermediate x j) (t.eval H + 1) := by
    cases j with
    | inl m =>
        have front := sim_rewire (reverseTap m)
        have back := sim_raw_circuit (n := m.val) (C m) (legal m)
        refine sim_mono (sim_comp front back) ?_
        simp only [Nat.zero_add]
        exact Nat.add_le_add_right ((size m).trans
          (PEqualNP.Library.Machines.eval_mono t m.isLt.le)) 1
    | inr i =>
        exact sim_mono (sim_rewire (fun _ : Unit => (Sum.inr i : Fin H ⊕ Fin H))) (Nat.zero_le _)
  have parallel :
      Sim intermediate (2 * H * (t.eval H + 1)) := by
    simpa [two_mul] using sim_collect intermediate (t.eval H + 1) individually
  let formula := choiceFormula (List.finRange H)
  refine ⟨fun x => Ex.eval (intermediate x) formula, ?_, ?_⟩
  · simpa only [formula, choiceFormula_size, List.length_finRange] using
      sim_comp parallel (sim_formula formula)
  · intro word short
    have flags (i : Fin H) : intermediate (traceWord H word) (.inr i) =
        decide (i.val < word.length) := rfl
    have correctBranch (m : Fin H) (which : m.val = word.length) :
        intermediate (traceWord H word) (.inl m) = true ↔ word ∈ K := by
      change (C m).eval (List.ofFn fun i => traceWord H word (reverseTap m i)) = true ↔ word ∈ K
      rw [reversed_input_eq m word which.symm]
      exact correct m word which.symm
    change Ex.eval (intermediate (traceWord H word)) (choiceFormula _) = true ↔ word ∈ K
    rw [choiceFormula_correct]
    constructor
    · rintro ⟨m, _, accepts, selected⟩
      exact (correctBranch m ((lengthFormula_correct m flags).mp selected)).mp accepts
    · intro member
      let m : Fin H := ⟨word.length, short⟩
      exact ⟨m, by simp, (correctBranch m rfl).mpr member,
        (lengthFormula_correct m flags).mpr rfl⟩

/-- Polynomial-size nonuniform circuits are closed under polynomial-time many-one reductions
in the project's actual Turing-machine and language encodings. -/
theorem pPoly_of_polyTimeReducible {L K : Language Bool} (reduces : PolyTimeReducible L K)
    (target : K ∈ PPoly) : L ∈ PPoly := by
  obtain ⟨f, computes, preserves⟩ := reduces
  obtain ⟨p, q, build, short⟩ := poly_outputTrace f computes
  obtain ⟨t, circuits⟩ := target
  let cost : Polynomial ℕ := p + (Polynomial.C 2 * q * (t.comp q + 1) + (Polynomial.C 7 * q + 1))
  refine ⟨cost, size_of_slice_sizes L _ ?_⟩
  intro n
  obtain ⟨accepts, circuit, correct⟩ := sim_decide_output circuits (q.eval n)
  refine ⟨fun x => accepts (outputTrace f (q.eval n) x), ?_, fun x => ?_⟩
  · simpa only [cost, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_one] using
      hasCircuitSize_of_sim (sim_comp (build n) circuit)
  · have fits : (f (List.ofFn x)).length < q.eval n := by simpa using short (List.ofFn x)
    exact (correct _ fits).trans (preserves (List.ofFn x)).symm

/-- Any NP-hard language in P/poly puts every NP language in P/poly. -/
theorem np_subset_pPoly_of_npHard {L : Language Bool} (hard : PEqualNP.Library.NPHard L)
    (small : L ∈ PPoly) : PEqualNP.Library.NP ⊆ PPoly :=
  fun K inNP => pPoly_of_polyTimeReducible (hard K inNP) small

end PEqualNP.ResolutionCover.ClassBridge

