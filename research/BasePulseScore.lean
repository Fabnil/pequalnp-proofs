import ClockPulseGeometry
import PerTargetRank

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

variable {n : ℕ} {h : (Fin n → Bool) → Bool}

def leftPulseReady (h : (Fin n → Bool) → Bool) (X : Word n 1) : Prop :=
  (∃ i, leftControl X i = true) ∧
    (∀ i, data X i = true ∨ leftRail X i = true) ∧ h (data X) = true

def rightPulseReady (h : (Fin n → Bool) → Bool) (X : Word n 1) : Prop :=
  side X = true ∧ (∀ i, leftRail X i = true) ∧ (∃ i, rightControl X i = true) ∧
    (∀ i, data X i = true ∨ rightRail X i = true) ∧ h (fun i => !rightRail X i) = false

instance (h : (Fin n → Bool) → Bool) (X : Word n 1) : Decidable (leftPulseReady h X) := by
  unfold leftPulseReady
  infer_instance

instance (h : (Fin n → Bool) → Bool) (X : Word n 1) : Decidable (rightPulseReady h X) := by
  unfold rightPulseReady
  infer_instance

private theorem pack_word (X : Word n 1) :
    pack (data X) (leftRail X) (rightRail X) (side X) (leftControl X) (rightControl X) = X := by
  funext i
  simp only [pack,data,leftRail,rightRail,side,leftControl,rightControl]
  split_ifs <;> congr 1 <;> apply Fin.ext <;>
    simp [leftRailCoord,rightRailCoord,sideCoord,leftControlCoord,rightControlCoord] <;> omega

private theorem control_of_odd {u : Fin (2*1) → Bool} (odd : hammingWeight u % 2 = 1) :
    ∃ i, u i = true := by
  have positive : 0 < (Finset.univ.filter fun i => u i = true).card := by
    change 0 < hammingWeight u
    omega
  obtain ⟨i,mem⟩ := Finset.card_pos.mp positive
  exact ⟨i,(Finset.mem_filter.mp mem).2⟩

private def singleControl (i j : Fin (2*1)) : Bool := decide (j = i)

private theorem singleControl_weight (i : Fin (2*1)) : hammingWeight (singleControl i) = 1 := by
  have setEq : (Finset.univ.filter fun j => singleControl i j = true) = {i} := by
    ext j
    simp [singleControl]
  rw [hammingWeight,setEq,Finset.card_singleton]

private theorem singleControl_le {i : Fin (2*1)} {u : Fin (2*1) → Bool} (enabled : u i = true) :
    singleControl i ≤ u := by
  intro j
  by_cases equal : j = i <;> simp [singleControl,equal,enabled]

private theorem rails_cover {a x y : Bool} (positive : a ≤ x) (negative : (!a) ≤ y) :
    x = true ∨ y = true := by
  cases a with
  | false => exact Or.inr (Bool.le_iff_imp.mp negative rfl)
  | true => exact Or.inl (Bool.le_iff_imp.mp positive rfl)

private theorem rail_from_cover {x y : Bool} (covers : x = true ∨ y = true) : (!x) ≤ y := by
  rcases covers with hit | hit <;> simp [hit]

private theorem rail_flip {x y : Bool} (ordered : (!x) ≤ y) : (!y) ≤ x := by
  cases x <;> cases y <;> first | decide | exact ordered

/-- An active left pulse can increase its data freely. An active right pulse
can choose the least data compatible with its allowed rail. -/
theorem exists_base_pulse_iff (mono : Monotone h) (X : Word n 1) :
    (∃ Y ≤ X, target h Y = true) ↔ leftPulseReady h X ∨ rightPulseReady h X := by
  constructor
  · rintro ⟨Y,ordered,hit⟩
    have dataLe : data Y ≤ data X := fun i => ordered (dataCoord n 1 i)
    simp only [target,decide_eq_true_eq] at hit
    rcases hit with ⟨guard,odd⟩ | ⟨guard,odd⟩
    · obtain ⟨i,control⟩ := control_of_odd odd
      have controlLe : leftControl Y i ≤ leftControl X i := ordered (leftControlCoord n 1 i)
      refine Or.inl ⟨⟨i,Bool.le_iff_imp.mp controlLe control⟩,?_,?_⟩
      · intro j
        have railLe : leftRail Y j ≤ leftRail X j := ordered (leftRailCoord n 1 j)
        rw [guard.2.2.1] at railLe
        exact rails_cover (dataLe j) railLe
      · exact Bool.le_iff_imp.mp (mono dataLe) guard.2.2.2
    · obtain ⟨i,control⟩ := control_of_odd odd
      have sideLe : side Y ≤ side X := ordered (sideCoord n 1)
      have leftLe (j : Fin n) : leftRail Y j ≤ leftRail X j := ordered (leftRailCoord n 1 j)
      have controlLe : rightControl Y i ≤ rightControl X i := ordered (rightControlCoord n 1 i)
      have rightLe (j : Fin n) : (!data Y j) ≤ rightRail X j := by
        rw [← guard.2.2.1]
        exact ordered (rightRailCoord n 1 j)
      refine Or.inr ⟨Bool.le_iff_imp.mp sideLe guard.1,
        fun j => Bool.le_iff_imp.mp (leftLe j) (guard.2.1 j),
        ⟨i,Bool.le_iff_imp.mp controlLe control⟩,fun j => rails_cover (dataLe j) (rightLe j),?_⟩
      have forced := mono (show (fun j => !rightRail X j) ≤ data Y from fun j => rail_flip (rightLe j))
      rw [guard.2.2.2] at forced
      cases bit : h (fun j => !rightRail X j) <;> simp [bit] at forced ⊢
      exact (by decide : ¬ (true ≤ false)) forced
  · rintro (⟨⟨i,control⟩,covers,yes⟩ | ⟨pick,left,⟨i,control⟩,covers,no⟩)
    · let Y := pack (q:=1) (data X) (fun j => !data X j) (fun _ => false) false
        (singleControl i) (fun _ => false)
      have below : Y ≤ X := by
        conv_rhs => rw [← pack_word X]
        exact pack_mono le_rfl (fun j => rail_from_cover (covers j))
          (fun _ => Bool.false_le _) (Bool.false_le _) (singleControl_le control) (fun _ => Bool.false_le _)
      refine ⟨Y,below,?_⟩
      rw [target,decide_eq_true_eq]
      exact Or.inl ⟨by simp [Y,leftGuard,yes],by simp [Y,singleControl_weight]⟩
    · let z (j : Fin n) := !rightRail X j
      let Y := pack (q:=1) z (fun _ => true) (rightRail X) true (fun _ => false) (singleControl i)
      have below : Y ≤ X := by
        conv_rhs => rw [← pack_word X]
        exact pack_mono (fun j => rail_from_cover (covers j).symm) (fun j => (left j).ge)
          le_rfl pick.ge (fun _ => Bool.false_le _) (singleControl_le control)
      refine ⟨Y,below,?_⟩
      rw [target,decide_eq_true_eq]
      exact Or.inr ⟨by simp [Y,rightGuard,z,no],by simp [Y,singleControl_weight]⟩

/-- The base score is exactly zero before the first pulse, one at a pulse,
and two after a completed drop. -/
theorem dropScore_eq_base_pulse (mono : Monotone h) (X : Word n 1) :
    dropScore (target h) X = if target h X = true then 1
      else if leftPulseReady h X ∨ rightPulseReady h X then 2 else 0 := by
  have top : X ≤ fun _ => true := fun i => Bool.le_true (X i)
  have topRank := target_dropCount (q:=1) mono
  have bound := (dropCount_mono (target h) top).trans_eq topRank
  by_cases pulse : target h X = true
  · have strict := (dropCount_lt_of_drop (target h) top pulse (clockPulse_base_top h)).trans_le topRank.le
    have zero : dropCount (target h) X = 0 := by omega
    simp [dropScore,pulse,zero]
  · have quiet : target h X = false := by cases bit : target h X <;> simp_all
    by_cases reach : leftPulseReady h X ∨ rightPulseReady h X
    · obtain ⟨Y,below,active⟩ := (exists_base_pulse_iff mono X).mpr reach
      have rise := dropCount_lt_of_drop (target h) below active quiet
      have one : dropCount (target h) X = 1 := by omega
      simp [dropScore,quiet,reach,one]
    · have zero : dropCount (target h) X = 0 := by
        by_contra nonzero
        obtain ⟨W,valid⟩ := (exists_dropCertificate_iff_le_dropCount (target h) X 1).mpr (by omega)
        exact reach ((exists_base_pulse_iff mono X).mp
          ⟨W (dropBefore 0),valid.2.1 _,(valid.2.2 0).1⟩)
      simp [dropScore,quiet,reach,zero]

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
