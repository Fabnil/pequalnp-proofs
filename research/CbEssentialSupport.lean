import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Gate)
open PEqualNP.Outside.L_lib_823 (Cb Cmp Good run val fa_run_length fa_val_append fa_val_snoc)

variable {n s : ℕ}

private theorem val_raw (X : Fin n → Bool) (i : Fin n) :
    val [] (List.ofFn X) i.val = X i := by
  simp [val, run, List.getD_eq_getElem?_getD, i.isLt]

private theorem val_outside (gs : List Gate) (X : Fin n → Bool) (j : ℕ)
    (outside : n+gs.length ≤ j) : val gs (List.ofFn X) j = false := by
  unfold val
  apply List.getD_eq_default
  simpa only [fa_run_length, List.length_ofFn] using outside

/-- Work backwards through a tape, replacing a requested gate by its
predecessors. Each replacement adds at most one requested wire. -/
private theorem tape_support (gs : List Gate)
    (binary : ∀ gate ∈ gs, gate.inputs.length ≤ 2) (wanted : Finset ℕ) :
    ∃ A : Finset (Fin n), A.card ≤ wanted.card+gs.length ∧
      ∀ X Y : Fin n → Bool, (∀ i ∈ A, X i = Y i) →
        ∀ j ∈ wanted, val gs (List.ofFn X) j = val gs (List.ofFn Y) j := by
  induction gs using List.reverseRecOn generalizing wanted with
  | nil =>
    let A := (Finset.univ : Finset (Fin n)).filter (fun i => i.val ∈ wanted)
    have count : A.card ≤ wanted.card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun _ member => (Finset.mem_filter.mp member).2)
        (fun _ _ _ _ same => Fin.ext same)
    refine ⟨A, by simpa using count, ?_⟩
    intro X Y agrees j requested
    by_cases raw : j < n
    · let i : Fin n := ⟨j,raw⟩
      have included : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i,requested⟩
      exact (val_raw X i).trans ((agrees i included).trans (val_raw Y i).symm)
    · have outside : n+([] : List Gate).length ≤ j := by simpa using Nat.le_of_not_gt raw
      exact (val_outside [] X j outside).trans (val_outside [] Y j outside).symm
  | append_singleton gs gate ih =>
    let root := n+gs.length
    let earlier := wanted.erase root ∪ (if root ∈ wanted then gate.inputs.toFinset else ∅)
    have earlier_count : earlier.card ≤ wanted.card+1 := by
      by_cases used : root ∈ wanted
      · have room := Finset.card_union_le (wanted.erase root) gate.inputs.toFinset
        have removed := Finset.card_erase_of_mem used
        have positive := Finset.card_pos.mpr ⟨root,used⟩
        have arity := binary gate (by simp)
        have parents : gate.inputs.toFinset.card ≤ gate.inputs.length := List.toFinset_card_le _
        simp only [earlier, ite_eq_left used]
        omega
      · simp [earlier, used]
    have priorBinary : ∀ h ∈ gs, h.inputs.length ≤ 2 :=
      fun h member => binary h (List.mem_append_left _ member)
    obtain ⟨A, count, depends⟩ := ih priorBinary earlier
    refine ⟨A, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · intro X Y agrees j requested
      by_cases latest : j = root
      · subst j
        have parents : ∀ w ∈ gate.inputs, w ∈ earlier := by
          intro w member
          exact Finset.mem_union_right _
            (by simpa only [ite_eq_left requested, List.mem_toFinset] using member)
        have values : gate.inputs.map (fun w => val gs (List.ofFn X) w) =
            gate.inputs.map (fun w => val gs (List.ofFn Y) w) :=
          List.map_congr_left fun w member => depends X Y agrees w (parents w member)
        have xLast := fa_val_snoc n gs gate (List.ofFn X) (by simp)
        have yLast := fa_val_snoc n gs gate (List.ofFn Y) (by simp)
        exact xLast.trans ((congrArg gate.op.eval values).trans yLast.symm)
      · by_cases inside : j < n+gs.length
        · have belongs : j ∈ earlier :=
            Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨latest,requested⟩)
          have xOld := fa_val_append n gs [gate] (List.ofFn X) j (by simp) inside
          have yOld := fa_val_append n gs [gate] (List.ofFn Y) j (by simp) inside
          exact xOld.trans ((depends X Y agrees j belongs).trans yOld.symm)
        · have outside : n+(gs++[gate]).length ≤ j := by
            change j ≠ n+gs.length at latest
            simp only [List.length_append, List.length_singleton]
            omega
          exact (val_outside (gs++[gate]) X j outside).trans
            (val_outside (gs++[gate]) Y j outside).symm

private theorem cb_essential_support_fin {f : (Fin n → Bool) → Bool} (compiled : Cb (Fin n) s f) :
    ∃ A : Finset (Fin n), A.card ≤ s+1 ∧ ∀ X Y, (∀ i ∈ A, X i = Y i) → f X = f Y := by
  by_cases positive : 0 < n
  · obtain ⟨gs,out,good,bound,_,correct⟩ :=
      compiled n [] (by simp [Good]) positive Fin.val (fun i => i.isLt)
    have binary : ∀ gate ∈ gs, gate.inputs.length ≤ 2 :=
      fun gate member => (good.1 gate (by simpa only [List.nil_append] using member)).2
    obtain ⟨A,count,depends⟩ := tape_support (n:=n) gs binary {out ()}
    have eval (X : Fin n → Bool) : val gs (List.ofFn X) (out ()) = f X := by
      simpa only [val_raw, List.nil_append] using correct (List.ofFn X) (by simp) ()
    refine ⟨A, ?_, ?_⟩
    · simp only [Finset.card_singleton] at count
      omega
    · intro X Y agrees
      exact (eval X).symm.trans ((depends X Y agrees _ (Finset.mem_singleton_self _)).trans (eval Y))
  · obtain rfl : n = 0 := by omega
    refine ⟨∅, by simp, ?_⟩
    intro X Y _
    have equal : X = Y := funext fun i => Fin.elim0 i
    rw [equal]

/-- A single-output circuit of size `s` with fan-in at most two can
depend on at most `s+1` distinct input variables. -/
theorem cb_essential_support {ι : Type} [Fintype ι] {f : (ι → Bool) → Bool} (compiled : Cb ι s f) :
    ∃ A : Finset ι, A.card ≤ s+1 ∧ ∀ X Y, (∀ i ∈ A, X i = Y i) → f X = f Y := by
  let e := Fintype.equivFin ι
  obtain ⟨A,count,depends⟩ := cb_essential_support_fin (Cmp.sel e compiled)
  refine ⟨A.map e.symm.toEmbedding, by simpa using count, ?_⟩
  intro X Y agrees
  have localAgree (i) (member : i ∈ A) : (X ∘ e.symm) i = (Y ∘ e.symm) i :=
    agrees (e.symm i) (Finset.mem_map.mpr ⟨i,member,rfl⟩)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    depends (X ∘ e.symm) (Y ∘ e.symm) localAgree

end PEqualNP.ResolutionCover.SliceComparator
