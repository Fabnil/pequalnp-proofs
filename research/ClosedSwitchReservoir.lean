import TwoModeSwitchCopies
import BoardConnectivity

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple incident perfectCNF perfect_iff_unique matchingCopies copyRows
  card_matchingCopies noShort_matchingCopies satisfies_matchingCopies_iff)

private noncomputable def labelBitEquiv {B : Finset Triple} (i : Fin 3) (flags : ↥B → Bool)
    (cover : Satisfies flags (perfectCNF B))
    (opposite : Satisfies (fun t => !flags t) (perfectCNF B)) :
    ↥B ≃ ↥(B.image (fun t => t i)) × Bool := by
  let label (t : ↥B) : ↥(B.image (fun t => t i)) :=
    ⟨t.val i, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩
  let code (t : ↥B) := (label t, flags t)
  refine Equiv.ofBijective code ⟨?_, ?_⟩
  · intro t u same
    have atLabel : t.val i = u.val i :=
      congrArg (fun p : ↥(B.image (fun t => t i)) × Bool => p.1.val) same
    have value : flags t = flags u := congrArg Prod.snd same
    have occurs : incident B (i,t.val i) := ⟨t.val,t.property,rfl⟩
    cases chosen : flags t
    · obtain ⟨v, _, only⟩ := (perfect_iff_unique B _).mp opposite i (t.val i) occurs
      exact (only t ⟨rfl,by simp [chosen]⟩).trans
        (only u ⟨atLabel.symm,by simp [← value,chosen]⟩).symm
    · obtain ⟨v, _, only⟩ := (perfect_iff_unique B _).mp cover i (t.val i) occurs
      exact (only t ⟨rfl,chosen⟩).trans (only u ⟨atLabel.symm,value.symm.trans chosen⟩).symm
  · rintro ⟨j,b⟩
    obtain ⟨u,mem,left⟩ := Finset.mem_image.mp j.property
    have occurs : incident B (i,j.val) := ⟨u,mem,left⟩
    cases b
    · obtain ⟨t,⟨loc,chosen⟩,_⟩ := (perfect_iff_unique B _).mp opposite i j.val occurs
      exact ⟨t, Prod.ext (Subtype.ext loc) (by simpa only [Bool.not_eq_true_eq_eq_false] using chosen)⟩
    · obtain ⟨t,⟨loc,chosen⟩,_⟩ := (perfect_iff_unique B _).mp cover i j.val occurs
      exact ⟨t, Prod.ext (Subtype.ext loc) chosen⟩

private theorem labelBitEquiv_apply {B : Finset Triple} (i : Fin 3) (flags : ↥B → Bool)
    (cover : Satisfies flags (perfectCNF B))
    (opposite : Satisfies (fun t => !flags t) (perfectCNF B)) (t : ↥B) :
    labelBitEquiv i flags cover opposite t =
      (⟨t.val i, Finset.mem_image.mpr ⟨t.val,t.property,rfl⟩⟩, flags t) :=
  rfl

private theorem degree_two_of_opposite {B : Finset Triple} (flags : ↥B → Bool)
    (cover : Satisfies flags (perfectCNF B))
    (opposite : Satisfies (fun t => !flags t) (perfectCNF B)) (i : Fin 3) (j : ℕ) :
    (degreeFiber B i j).card ≤ 2 := by
  let toRow (t : ↥(degreeFiber B i j)) : ↥B :=
    ⟨t.val, (mem_degreeFiber.mp t.property).1⟩
  let read (t : ↥(degreeFiber B i j)) : Bool := flags (toRow t)
  have injective : Function.Injective read := by
    intro t u same
    have label : (toRow t).val i = (toRow u).val i :=
      (mem_degreeFiber.mp t.property).2.trans (mem_degreeFiber.mp u.property).2.symm
    have codes : labelBitEquiv i flags cover opposite (toRow t) =
        labelBitEquiv i flags cover opposite (toRow u) := by
      rw [labelBitEquiv_apply, labelBitEquiv_apply]
      exact Prod.ext (Subtype.ext label) same
    exact Subtype.ext (congrArg (fun v : ↥B => v.val)
      ((labelBitEquiv i flags cover opposite).injective codes))
  simpa only [Fintype.card_coe, Fintype.card_bool] using Fintype.card_le_of_injective read injective

/-- Complementary covers partition each label fiber into its two selected rows. -/
theorem degree_and_shores_of_opposite_covers {B : Finset Triple} (flags : ↥B → Bool)
    (cover : Satisfies flags (perfectCNF B))
    (opposite : Satisfies (fun t => !flags t) (perfectCNF B)) :
    (∀ i j, (degreeFiber B i j).card ≤ 2) ∧
      ∀ i : Fin 3, B.card = 2*(B.image (fun t => t i)).card := by
  refine ⟨degree_two_of_opposite flags cover opposite, fun i => ?_⟩
  have partition := Fintype.card_congr (labelBitEquiv i flags cover opposite)
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at partition
  omega

/-- Disjoint copies of one closed switch give a degree-two board whose common
shore size is above the target by at most one base switch. -/
theorem exists_closed_switch_reservoir (target h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (s : ℕ) (B : Finset Triple) (cover : ↥B → Bool),
      target < s ∧ s ≤ target + 8*2^h ∧ B.card = 2*s ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = s) ∧
      Satisfies cover (perfectCNF B) ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 2) := by
  obtain ⟨b,A,row,bPos,bUpper,cardA,long,_,covers⟩ :=
    BalancedDag.exists_two_mode_switch_copies h 1 hTwo
  let flags (t : ↥A) : Bool := !((row.symm t).2.1)
  have modeFalse : Satisfies flags (perfectCNF A) := (covers flags).mpr
    ⟨fun _ => false,fun p => by
      change (!((row.symm (row p)).2.1)) = (p.2.1 == false)
      rw [Equiv.symm_apply_apply]
      cases p.2.1 <;> rfl⟩
  have modeTrue : Satisfies (fun t => !flags t) (perfectCNF A) := (covers _).mpr
    ⟨fun _ => true,fun p => by
      change (!(!((row.symm (row p)).2.1))) = (p.2.1 == true)
      rw [Equiv.symm_apply_apply]
      cases p.2.1 <;> rfl⟩
  let k := target / b + 1
  let s := k*b
  let B := matchingCopies k A
  let pick (u : ↥B) : Bool := flags ((copyRows k A).symm u).2
  have before : target < s := by
    have remainder := Nat.mod_lt target bPos
    have split := Nat.mod_add_div target b
    rw [Nat.mul_comm b (target/b)] at split
    dsimp [s,k]
    rw [Nat.add_mul, one_mul]
    omega
  have upper : s ≤ target + 8*2^h := by
    dsimp [s,k]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) bUpper
  have card : B.card = 2*s := by
    change (matchingCopies k A).card = 2*(k*b)
    rw [card_matchingCopies, cardA, one_mul]
    ring
  have valid : Satisfies pick (perfectCNF B) := (satisfies_matchingCopies_iff k A pick).mpr
    fun j => by simpa only [pick,Equiv.symm_apply_apply] using modeFalse
  have other : Satisfies (fun t => !pick t) (perfectCNF B) :=
    (satisfies_matchingCopies_iff k A _).mpr
      fun j => by simpa only [pick,Equiv.symm_apply_apply] using modeTrue
  obtain ⟨degree, partition⟩ := degree_and_shores_of_opposite_covers pick valid other
  have banks (i : Fin 3) : (B.image (fun t => t i)).card = s := by
    have size := partition i
    omega
  exact ⟨s,B,pick,before,upper,card,banks,valid,noShort_matchingCopies k long,
    degree⟩

end PEqualNP.ResolutionCover.ConnectedGap
