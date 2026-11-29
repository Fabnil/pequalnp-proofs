import PEqualNP.Search.Helpers.Duplicator
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity
open PEqualNP.Search.Helpers (DuplicatorStrategy Falsifies duplicator_no_narrow_refutation)

/-- A local Boolean encoding of the variables of `G` by those of `F`, with local axiom proofs. -/
structure LocalEncoding {X Y : Type} [DecidableEq X]
    (F : Set (Clause X)) (G : Set (Clause Y)) (d a : Nat) where
  assign : (X → Bool) → Y → Bool
  support : Y → Finset X
  bounded : ∀ j, (support j).card ≤ d
  depends : ∀ j {α β : X → Bool}, Set.EqOn α β ↑(support j) → assign α j = assign β j
  axiom_local : ∀ C ∈ G, ∃ S : Finset X, S.card ≤ a ∧ ∀ α,
    (∀ D ∈ F, D.image Prod.fst ⊆ S → ClauseSat α D) → ClauseSat (assign α) C

variable {X Y : Type} [DecidableEq X]
variable {F : Set (Clause X)} {G : Set (Clause Y)} {d a k K : Nat}

private def realize (S : Finset X) (α : X → Bool) : Finset (Literal X) :=
  S.image (fun v => (v,α v))

private theorem realize_card (S : Finset X) (α : X → Bool) :
    (realize S α).card = S.card :=
  Finset.card_image_of_injective S (fun _ _ same => congrArg Prod.fst same)

private theorem mem_realize {S : Finset X} {α : X → Bool} {v : X} {b : Bool} :
    (v,b) ∈ realize S α ↔ v ∈ S ∧ α v = b := by
  simp [realize]

private theorem realize_subset {S T : Finset X} (sub : S ⊆ T) (α : X → Bool) :
    realize S α ⊆ realize T α :=
  Finset.image_mono (fun v => (v,α v)) sub

private theorem extend_to (D : DuplicatorStrategy F K) {S T : Finset X}
    {α : X → Bool} (good : realize S α ∈ D.H) (bound : (S ∪ T).card ≤ K+1) :
    ∃ β : X → Bool, Set.EqOn β α ↑S ∧ realize (S ∪ T) β ∈ D.H := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨α,fun _ _ => rfl,by simpa using good⟩
  | @insert v T fresh ih =>
    rw [Finset.union_insert] at bound ⊢
    have previous : (S ∪ T).card ≤ K+1 :=
      (Finset.card_le_card (Finset.subset_insert v _)).trans bound
    obtain ⟨β,agrees,available⟩ := ih previous
    by_cases known : v ∈ S ∪ T
    · rw [Finset.insert_eq_of_mem known]
      exact ⟨β,agrees,available⟩
    · have spare : (realize (S ∪ T) β).card ≤ K := by
        rw [realize_card]
        rw [Finset.card_insert_of_notMem known] at bound
        omega
      obtain ⟨b,grown⟩ := D.extend _ available spare v
      let γ := Function.update β v b
      have preserve (x : X) (hx : x ∈ S ∪ T) : γ x = β x := by
        have ne : x ≠ v := fun same => known (same ▸ hx)
        simp [γ, Function.update_of_ne ne]
      have sameImage : realize (S ∪ T) γ = realize (S ∪ T) β := by
        unfold realize
        apply Finset.image_congr
        intro x hx
        exact congrArg (Prod.mk x) (preserve x hx)
      have newValue : γ v = b := by simp [γ]
      have insertion :
          realize (insert v (S ∪ T)) γ = insert (v,b) (realize (S ∪ T) β) := by
        change (insert v (S ∪ T)).image (fun x => (x,γ x)) = _
        rw [Finset.image_insert, newValue]
        exact congrArg (insert (v,b)) sameImage
      refine ⟨γ, fun x hx => (preserve x (Finset.mem_union_left _ hx)).trans (agrees hx),?_⟩
      rw [insertion]
      exact grown

namespace LocalEncoding

private def footprint (E : LocalEncoding F G d a) (ρ : Finset (Literal Y)) : Finset X :=
  ρ.biUnion (fun l => E.support l.1)

private theorem footprint_card (E : LocalEncoding F G d a) (ρ : Finset (Literal Y)) :
    (E.footprint ρ).card ≤ d * ρ.card := by
  simpa only [footprint, Nat.mul_comm] using
    Finset.card_biUnion_le_card_mul ρ (fun l => E.support l.1) d (fun l _ => E.bounded l.1)

private theorem support_subset (E : LocalEncoding F G d a) {ρ : Finset (Literal Y)}
    {l : Literal Y} (present : l ∈ ρ) : E.support l.1 ⊆ E.footprint ρ :=
  fun _ hit => Finset.mem_biUnion.mpr ⟨l,present,hit⟩

private theorem footprint_subset (E : LocalEncoding F G d a) {ρ τ : Finset (Literal Y)}
    (sub : ρ ⊆ τ) : E.footprint ρ ⊆ E.footprint τ := by
  intro x hx
  obtain ⟨l,hl,hit⟩ := Finset.mem_biUnion.mp hx
  exact E.support_subset (sub hl) hit

private theorem local_axiom_sat (D : DuplicatorStrategy F K) {S T : Finset X}
    {β : X → Bool} (good : realize (T ∪ S) β ∈ D.H)
    (C : Clause X) (ax : C ∈ F) (contained : C.image Prod.fst ⊆ S) : ClauseSat β C := by
  classical
  by_contra fails
  apply D.no_falsify _ good C ax
  intro l hl
  have wrong : β l.1 ≠ l.2 := fun eq => fails ⟨l,hl,eq⟩
  refine mem_realize.mpr ⟨Finset.mem_union_right _ (contained (Finset.mem_image_of_mem _ hl)),?_⟩
  cases bi : β l.1 <;> cases sign : l.2 <;> simp_all

/-- Lift Duplicator's strategy by keeping the source supports of the assigned output variables. -/
def strategy [DecidableEq Y] (E : LocalEncoding F G d a) (D : DuplicatorStrategy F K)
    (budget : d*(k+1)+a ≤ K+1) : DuplicatorStrategy G k := by
  refine {
    H := {ρ | ρ.card ≤ k+1 ∧ ∃ α : X → Bool,
      (∀ l ∈ ρ, E.assign α l.1 = l.2) ∧ realize (E.footprint ρ) α ∈ D.H}
    consistent := ?_
    empty_mem := ?_
    restrict := ?_
    extend := ?_
    no_falsify := ?_
  }
  · intro ρ good j b present opposite
    obtain ⟨_,α,fits,_⟩ := good
    have different := (fits (j,b) present).symm.trans (fits (j,!b) opposite)
    cases b <;> simp at different
  · refine ⟨by simp,fun _ => false,by simp,?_⟩
    simpa [footprint, realize] using D.empty_mem
  · intro ρ good τ sub
    obtain ⟨cap,α,fits,haveSource⟩ := good
    exact ⟨(Finset.card_le_card sub).trans cap,α,fun l hl => fits l (sub hl),
      D.restrict _ haveSource _ (realize_subset (E.footprint_subset sub) α)⟩
  · intro ρ good cap j
    obtain ⟨_,α,fits,haveSource⟩ := good
    have bound : (E.footprint ρ ∪ E.support j).card ≤ K+1 := by
      calc
        _ ≤ d * ρ.card + d :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add (E.footprint_card ρ) (E.bounded j))
        _ = d * (ρ.card+1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ d * (k+1) := Nat.mul_le_mul_left d (Nat.succ_le_succ cap)
        _ ≤ _ := (Nat.le_add_right _ _).trans budget
    obtain ⟨β,keep,available⟩ := extend_to D haveSource bound
    let b := E.assign β j
    have newCap : (insert (j,b) ρ).card ≤ k+1 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ cap)
    refine ⟨b,newCap,β,?_,?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | old
      · rfl
      · exact (E.depends l.1 (fun _ hit => keep (E.support_subset old hit))).trans (fits l old)
    · change realize ((insert (j,b) ρ).biUnion (fun l => E.support l.1)) β ∈ D.H
      rw [Finset.biUnion_insert, Finset.union_comm]
      exact available
  · intro ρ good C ax falseClause
    obtain ⟨cap,α,fits,haveSource⟩ := good
    obtain ⟨S,small,localRules⟩ := E.axiom_local C ax
    have bound : (E.footprint ρ ∪ S).card ≤ K+1 := by
      calc
        _ ≤ d * ρ.card + a :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add (E.footprint_card ρ) small)
        _ ≤ d * (k+1) + a := Nat.add_le_add_right (Nat.mul_le_mul_left d cap) a
        _ ≤ K+1 := budget
    obtain ⟨β,keep,available⟩ := extend_to D haveSource bound
    obtain ⟨l,hl,eval⟩ := localRules β (local_axiom_sat D available)
    have present : (l.1,!l.2) ∈ ρ := falseClause l hl
    have same := E.depends l.1 (fun _ hit => keep (E.support_subset present hit))
    have different : l.2 = !l.2 := eval.symm.trans (same.trans (fits (l.1,!l.2) present))
    cases sign : l.2 <;> simp [sign] at different

end LocalEncoding

theorem local_encoding_no_refutation [DecidableEq Y] (E : LocalEncoding F G d a)
    (D : DuplicatorStrategy F K) (budget : d*(k+1)+a ≤ K+1)
    (π : List (Clause Y)) (refutation : IsRefutation G π) (width : ∀ C ∈ π, C.card ≤ k) :
    False :=
  duplicator_no_narrow_refutation (E.strategy D budget) π refutation width

end PEqualNP.ResolutionCover
