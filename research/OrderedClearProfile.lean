import OrderedTailCut

namespace PEqualNP.ResolutionCover.SliceComparator.OrderedClearProfile

open OrderedCutBlock
open OrderedCutFromWitness
open OrderedTailCut (activeLabel activeLabel_one firstTrace blocksTrace)
open OrderedWitnessCut (clearLayer clearLayer_start clearLayer_finish clearLayer_drop_witness)

def DropsAtWitnesses (tests : List Bool) (marks : Fin (tests.length + 1) → Bool) : Prop :=
  ∀ i : Fin tests.length, marks i.castSucc = true → marks i.succ = false → tests[i.val] = true

def Admissible (tests : List Bool) (marks : Fin (tests.length + 1) → Bool) : Prop :=
  marks 0 = tests.any id ∧ marks (Fin.last tests.length) = false ∧ DropsAtWitnesses tests marks

private theorem follow_clear (hit old next : Bool)
    (drop : old = true → next = false → hit = true) :
    Follows (if hit then clearBit else id) (activeLabel old) (activeLabel next) := by
  cases hit <;> cases old <;> cases next
  all_goals first
    | (intro q; fin_cases q <;> decide)
    | exact Bool.noConfusion (drop rfl rfl)

private def scanTrace : (tests : List Bool) → (marks : Fin (tests.length + 1) → Bool) →
    DropsAtWitnesses tests marks →
    Trace (scan clearBit tests) (activeLabel (marks 0))
      (activeLabel (marks (Fin.last tests.length)))
  | [], marks, _ => .nil (activeLabel (marks 0))
  | hit :: tests, marks, drops =>
      .cons (follow_clear hit _ _ (drops 0))
        (scanTrace tests (fun i => marks i.succ) (fun i => drops i.succ))

private theorem scanTrace_layer (tests : List Bool) (marks : Fin (tests.length + 1) → Bool)
    (drops : DropsAtWitnesses tests marks) (i : Fin (tests.length + 1)) :
    (scanTrace tests marks drops).layer ⟨i.val, by simpa [scan] using i.isLt⟩ =
      activeLabel (marks i) := by
  induction tests with
  | nil =>
    rw [Fin.eq_zero i]
    rfl
  | cons hit tests ih =>
    refine Fin.cases (motive := fun j =>
      (scanTrace (hit :: tests) marks drops).layer ⟨j.val, by simpa [scan] using j.isLt⟩ =
        activeLabel (marks j)) ?_ ?_ i
    · rfl
    · intro j
      exact ih (fun k => marks k.succ) (fun k => drops k.succ) j

private theorem across_scans {before middle after : List Update} {A B C D : Label}
    (headTrace : Trace before A B) (body : Trace middle B C) (suffix : Trace after C D)
    (i : Fin (middle.length + 1)) :
    (headTrace.append (body.append suffix)).layer
      ⟨before.length + i.val, by simp only [List.length_append]; have := i.isLt; omega⟩ =
        body.layer i := by
  induction headTrace with
  | nil label =>
    simp only [Trace.append, List.length_nil, Nat.zero_add]
    induction body with
    | nil label =>
      have zero : i.val = 0 := congrArg Fin.val (Fin.eq_zero i)
      change suffix.layer ⟨i.val, _⟩ = label
      have same : (⟨i.val, by omega⟩ : Fin (after.length + 1)) = 0 :=
        Fin.ext (by simp)
      rw [same, Trace.layer_zero]
    | @cons acts f E F G step rest ih =>
      refine Fin.cases (motive := fun j =>
        ((Trace.cons step rest).append suffix).layer
          ⟨j.val, by simp only [List.length_append]; have := j.isLt; omega⟩ =
            (Trace.cons step rest).layer j) ?_ ?_ i
      · rfl
      · intro j
        exact ih suffix j
  | @cons acts f E F G step rest ih =>
    let j : Fin ((acts ++ (middle ++ after)).length + 1) :=
      ⟨acts.length + i.val, by simp only [List.length_append]; have := i.isLt; omega⟩
    have same : (⟨(f :: acts).length + i.val,
        by simp only [List.length_append, List.length_cons]; have := i.isLt; omega⟩ :
          Fin (((f :: acts) ++ (middle ++ after)).length + 1)) = j.succ := by
      apply Fin.ext
      simp [j]
      omega
    rw [same]
    exact ih body

private theorem trace_is_cut {acts : List Update} (trace : Trace acts low low) :
    LayeredGraphCut (graph acts) (fun i word => trace.layer i (decode word)) := by
  constructor
  · intro word starts
    simpa [low, graph] using starts
  · intro word finishes
    simp only [Trace.layer_last, low, encode_decode]
    change word 1 = true at finishes
    simp [finishes]
  · intro i x y edge
    have next : acts[i.val] (decode x) = decode y := of_decide_eq_true edge
    have step := trace.layer_step i (decode x)
    rwa [next] at step

/-- Every sequence with the required endpoints and legal drops extends to a
coherent cut on the entire schedule, regardless of the witnesses in other blocks. -/
theorem realizable_iff (before : List (List Bool)) (tests : List Bool)
    (after : List (List Bool)) (marks : Fin (tests.length + 1) → Bool) :
    (∃ c, LayeredGraphCut (graph (schedule before tests after)) c ∧
      ∀ i, c (clearLayer before tests after i) (encode 1) = marks i) ↔
      Admissible tests marks := by
  constructor
  · rintro ⟨c, valid, read⟩
    refine ⟨(read 0).symm.trans (clearLayer_start before tests after valid),
      (read _).symm.trans (clearLayer_finish before tests after valid), ?_⟩
    intro i old next
    exact clearLayer_drop_witness before tests after valid i
      ((read _).trans old) ((read _).trans next)
  · rintro ⟨first, last, drops⟩
    have exitStep : Follows exit onlyZero low := by
      intro q
      fin_cases q <;> decide
    let headTrace : Trace (blocks before ++ firstHalf tests) low
        (activeLabel (marks 0)) := first.symm ▸
      (blocksTrace before).append (firstTrace tests)
    let suffix : Trace ([exit] ++ blocks after)
        (activeLabel (marks (Fin.last tests.length))) low := last.symm ▸
      (Trace.single exitStep).append (blocksTrace after)
    let body := scanTrace tests marks drops
    let acts := (blocks before ++ firstHalf tests) ++ (scan clearBit tests ++ ([exit] ++ blocks after))
    let trace : Trace acts low low := headTrace.append (body.append suffix)
    have scheduleEq : schedule before tests after = acts := by
      simp only [schedule, secondHalf, acts, List.append_assoc]
    let shift (i : Fin ((schedule before tests after).length + 1)) : Fin (acts.length + 1) :=
      ⟨i.val, by rw [← scheduleEq]; exact i.isLt⟩
    let c (i : Fin ((schedule before tests after).length + 1)) (word : LayeredWord 2) :=
      trace.layer (shift i) (decode word)
    refine ⟨c, ?_, ?_⟩
    · have invariant {left right : List Update} (same : left = right)
          (t : Trace right low low) :
          LayeredGraphCut (graph left) (fun i word =>
            t.layer ⟨i.val, by rw [← same]; exact i.isLt⟩ (decode word)) := by
        subst left
        exact trace_is_cut t
      exact invariant scheduleEq trace
    · intro i
      let j : Fin ((scan clearBit tests).length + 1) :=
        ⟨i.val, by simpa [scan] using i.isLt⟩
      have atScan := across_scans headTrace body suffix j
      change trace.layer (shift (clearLayer before tests after i)) =
        body.layer j at atScan
      change trace.layer (shift (clearLayer before tests after i)) (decode (encode 1)) = marks i
      rw [atScan, scanTrace_layer, decode_encode, activeLabel_one]

end PEqualNP.ResolutionCover.SliceComparator.OrderedClearProfile
