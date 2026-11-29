import PlaneCompletion
import PlaneCleanCount
import MonotoneNormalize

namespace PlaneCompletion

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity.NestedCover
  PEqualNP.MetaComplexity PEqualNP.EdgeOwnership

private theorem incidenceAgree : ∀ p l : Fin 13,
    incidence p l ↔ PEqualNP.Outside.L_meta_2615.inc p l := by
  unfold PEqualNP.Outside.L_meta_2615.inc
  decide +kernel

theorem cleanOnSmallLower59 (C : Circuit) (ao : IsAO2 25 C)
    (distinct : ∀ g ∈ C.gates, g.inputs.Nodup)
    (correct : ∀ x, AtMostTwo x → (C.eval (List.ofFn x) = true ↔ deleted x))
    (sound : SoundAndOnSmall 25 C) : 59 ≤ C.size := by
  by_contra! size
  have small : (complete C).size ≤ 64 := by rw [completeSize]; omega
  have config : PEqualNP.Outside.L_meta_2615.CleanHyp (complete C) := by
    refine ⟨small, completeAO2 ao correct, ?_, ?_, ?_⟩
    · intro j g eq
      exact completeDistinct distinct g (List.mem_of_getElem? eq)
    · intro u v
      let x := PEqualNP.Outside.L_meta_2615.pair u v
      change (complete C).eval (List.ofFn x) = true ↔ PEqualNP.Outside.L_meta_2615.F x
      rw [completeCorrectOnSmall correct x (pairSmall u v)]
      simp only [plane, PEqualNP.Outside.L_meta_2615.F, incidenceAgree]
    · intro j op u v
      exact completeSoundOnSmall sound j op _ (pairSmall u v)
  have lower := PEqualNP.Outside.L_meta_2615.cleanLower64 config
  rw [completeSize] at lower
  omega

theorem monotoneLower59 (C : Circuit) (mono : Monotone2 C)
    (correct : ∀ x, AtMostTwo x → (C.eval (List.ofFn x) = true ↔ deleted x))
    (sound : SoundAndOnSmall 25 C) : 59 ≤ C.size := by
  let p : Fin 25 → Bool := pairInput 0 16
  have hp : C.eval (List.ofFn p) = true :=
    (correct p (pairSmall 0 16)).mpr ⟨0, 16, by decide, by decide, by decide⟩
  let z : Fin 25 → Bool := fun _ => false
  have two : AtMostTwo z := by
    intro a _ _ ha
    exact (Bool.false_ne_true ha).elim
  have hz : C.eval (List.ofFn z) = false := by
    cases h : C.eval (List.ofFn z)
    · rfl
    · obtain ⟨a, _, _, ha, _⟩ := (correct z two).mp h
      exact (Bool.false_ne_true ha).elim
  let Q (f : CrownRun.BF 25) : Prop :=
    ∀ x, AtMostTwo x → f x = true → C.eval (List.ofFn x) = true
  obtain ⟨D, fewer, ao, distinct, same, retained⟩ :=
    MonotoneNormalize.existsStrict mono ⟨p, hp⟩ ⟨z, hz⟩ Q sound
  have hd : ∀ x, AtMostTwo x → (D.eval (List.ofFn x) = true ↔ deleted x) := by
    intro x hx
    rw [same x]
    exact correct x hx
  have hs : SoundAndOnSmall 25 D := by
    intro j op x hx active
    rw [same x]
    exact retained j op x hx active
  exact le_trans (cleanOnSmallLower59 D ao distinct hd hs) fewer

theorem smallCircuitHasFalseActivation (C : Circuit) (mono : Monotone2 C)
    (correct : ∀ x, AtMostTwo x → (C.eval (List.ofFn x) = true ↔ deleted x))
    (size : C.size ≤ 58) :
    ∃ (j : ℕ) (x : Fin 25 → Bool), (gateAt C j).op = GateOp.and ∧ AtMostTwo x ∧
      (C.wires (List.ofFn x)).getD (25 + j) false = true ∧ C.eval (List.ofFn x) = false := by
  by_contra absent
  have sound : SoundAndOnSmall 25 C := by
    intro j op x hx read
    cases out : C.eval (List.ofFn x)
    · exact (absent ⟨j, x, op, hx, read, out⟩).elim
    · rfl
  have lower := monotoneLower59 C mono correct sound
  omega

end PlaneCompletion
