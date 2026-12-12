import Mathlib

namespace LocalPhaseTurns

def MinorityAt (signs : Fin 3 → Bool) (port : Fin 3) : Prop :=
  ∀ other, other ≠ port → signs other ≠ signs port

theorem minority_of_opposite (signs : Fin 3 → Bool) (i j : Fin 3)
    (hop : signs i ≠ signs j) : MinorityAt signs i ∨ MinorityAt signs j := by
  by_cases hi : MinorityAt signs i
  · exact Or.inl hi
  · right
    intro l hlj hls
    apply hi
    intro k hki hks
    have hij : i ≠ j := fun eq => hop (congrArg signs eq)
    have hkj : k ≠ j := by
      intro eq
      exact hop (by simpa [eq] using hks.symm)
    have hli : l ≠ i := by
      intro eq
      exact hop (by simpa [eq] using hls)
    have hkl : k = l := by
      apply Fin.ext
      have hij' : i.val ≠ j.val := fun eq => hij (Fin.ext eq)
      have hki' : k.val ≠ i.val := fun eq => hki (Fin.ext eq)
      have hkj' : k.val ≠ j.val := fun eq => hkj (Fin.ext eq)
      have hli' : l.val ≠ i.val := fun eq => hli (Fin.ext eq)
      have hlj' : l.val ≠ j.val := fun eq => hlj (Fin.ext eq)
      omega
    exact hop (hks.symm.trans ((congrArg signs hkl).trans hls))

def SupportsMinority (allowed : List (Fin 3 → Bool)) (port : Fin 3) : Prop :=
  ∃ signs ∈ allowed, MinorityAt signs port

theorem supports_minority_of_opposite (allowed : List (Fin 3 → Bool)) (i j : Fin 3)
    (hop : ∃ signs ∈ allowed, signs i ≠ signs j) :
    SupportsMinority allowed i ∨ SupportsMinority allowed j := by
  obtain ⟨signs, hs, hop⟩ := hop
  rcases minority_of_opposite signs i j hop with hi | hj
  · exact Or.inl ⟨signs, hs, hi⟩
  · exact Or.inr ⟨signs, hs, hj⟩

structure RawIncidence where
  port : Bool
  sign : Bool
  deriving DecidableEq

def normalizedSign (phase : Bool) (incidence : RawIncidence) : Bool :=
  incidence.sign ^^ (incidence.port && phase)

theorem opposite_raw_signs_iff (a b : RawIncidence) :
    (∃ phase, normalizedSign phase a ≠ normalizedSign phase b) ↔ a ≠ b := by
  have hphase : (∃ phase, normalizedSign phase a ≠ normalizedSign phase b) ↔
      normalizedSign false a ≠ normalizedSign false b ∨
        normalizedSign true a ≠ normalizedSign true b := by
    constructor
    · rintro ⟨phase, hop⟩
      cases phase
      · exact Or.inl hop
      · exact Or.inr hop
    · rintro (hop | hop)
      · exact ⟨false, hop⟩
      · exact ⟨true, hop⟩
  rw [hphase]
  rcases a with ⟨ap, as⟩
  rcases b with ⟨bp, bs⟩
  cases ap <;> cases as <;> cases bp <;> cases bs <;> decide

theorem raw_minority_of_distinct (raw : Fin 3 → RawIncidence) (i j : Fin 3)
    (hdistinct : raw i ≠ raw j) :
    (∃ phase, MinorityAt (fun k => normalizedSign phase (raw k)) i) ∨
    (∃ phase, MinorityAt (fun k => normalizedSign phase (raw k)) j) := by
  obtain ⟨phase, hop⟩ := (opposite_raw_signs_iff (raw i) (raw j)).2 hdistinct
  rcases minority_of_opposite (fun k => normalizedSign phase (raw k)) i j hop with hi | hj
  · exact Or.inl ⟨phase, hi⟩
  · exact Or.inr ⟨phase, hj⟩

end LocalPhaseTurns
