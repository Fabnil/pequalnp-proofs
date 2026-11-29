import SelectorCNF
import PerfectCoverSoS

namespace PEqualNP.ResolutionCover.SelectorCNF

open PEqualNP.ProofComplexity
open PEqualNP.Search (SoSRefutable)

variable {U V : Type} [DecidableEq U] [DecidableEq V]

variable (F : Finset (Clause U)) (G : Finset (Clause V))
variable (nonemptyF : ∀ C ∈ F, C.Nonempty) (nonemptyG : ∀ C ∈ G, C.Nonempty)

private noncomputable def leftAssign (α : U → Bool) : Var F G → Bool
  | some (.inl (.inl u)) => α u
  | some (.inr (.inl c)) =>
      let l := head c.val (nonemptyF c.val c.property)
      decide (α l.1 ≠ l.2)
  | _ => false

private noncomputable def rightAssign (α : V → Bool) : Var F G → Bool
  | none => true
  | some (.inl (.inr v)) => α v
  | some (.inr (.inr c)) =>
      let l := head c.val (nonemptyG c.val c.property)
      decide (α l.1 ≠ l.2)
  | _ => false

private noncomputable def leftSupport : Var F G → Finset U
  | some (.inl (.inl u)) => {u}
  | some (.inr (.inl c)) => {(head c.val (nonemptyF c.val c.property)).1}
  | _ => ∅

private noncomputable def rightSupport : Var F G → Finset V
  | some (.inl (.inr v)) => {v}
  | some (.inr (.inr c)) => {(head c.val (nonemptyG c.val c.property)).1}
  | _ => ∅

/-- Fixing the switch to false gives a local encoding from the left formula. -/
noncomputable def leftEncoding (widthF : ∀ C ∈ F, C.card ≤ 3) :
    LocalEncoding (F : Set (Clause U)) (joint F G nonemptyF nonemptyG : Set (Clause (Var F G))) 1 3 := by
  refine ⟨leftAssign F G nonemptyF,leftSupport F G nonemptyF,?_,?_,?_⟩
  · rintro (_ | ((u | v) | (c | e))) <;> simp [leftSupport]
  · rintro (_ | ((u | v) | (c | e))) α β same
    · rfl
    · exact same (Finset.mem_singleton_self u)
    · rfl
    · let l := head c.val (nonemptyF c.val c.property)
      have agrees : α l.1 = β l.1 := same (Finset.mem_singleton_self _)
      change decide (α l.1 ≠ l.2) = decide (β l.1 ≠ l.2)
      rw [agrees]
    · rfl
  · intro C hit
    rcases (mem_joint F G nonemptyF nonemptyG C).mp hit with
      ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨c,rfl⟩
    · let l := head c.val (nonemptyF c.val c.property)
      refine ⟨∅,by simp,?_⟩
      intro α _
      by_cases hl : α l.1 = l.2
      · exact ⟨(origL (F := F) (G := G) l.1,l.2),leftFirst_raw F G c l,hl⟩
      · refine ⟨(auxL (F := F) (G := G) c,true),leftFirst_aux F G c l,?_⟩
        change decide (α l.1 ≠ l.2) = true
        simp [hl]
    · let l := head c.val (nonemptyF c.val c.property)
      refine ⟨c.val.image Prod.fst,Finset.card_image_le.trans (widthF c.val c.property),?_⟩
      intro α sat
      by_cases hl : α l.1 = l.2
      · refine ⟨(auxL (F := F) (G := G) c,false),leftSecond_aux F G c l,?_⟩
        change decide (α l.1 ≠ l.2) = false
        simp [hl]
      · obtain ⟨k,hk,holds⟩ := sat c.val c.property (fun _ hx => hx)
        have other : k ≠ l := fun same => hl (same ▸ holds)
        exact ⟨(origL (F := F) (G := G) k.1,k.2),
          leftSecond_tail F G c l k (Finset.mem_erase.mpr ⟨other,hk⟩),holds⟩
    · exact ⟨∅,by simp,fun α _ => ⟨(none,false),rightFirst_switch F G c _,rfl⟩⟩
    · exact ⟨∅,by simp,fun α _ => ⟨(auxR (F := F) (G := G) c,false),rightSecond_aux F G c _,rfl⟩⟩

/-- Fixing the switch to true gives a local encoding from the right formula. -/
noncomputable def rightEncoding (widthG : ∀ C ∈ G, C.card ≤ 3) :
    LocalEncoding (G : Set (Clause V)) (joint F G nonemptyF nonemptyG : Set (Clause (Var F G))) 1 3 := by
  refine ⟨rightAssign F G nonemptyG,rightSupport F G nonemptyG,?_,?_,?_⟩
  · rintro (_ | ((u | v) | (c | e))) <;> simp [rightSupport]
  · rintro (_ | ((u | v) | (c | e))) α β same
    · rfl
    · rfl
    · exact same (Finset.mem_singleton_self v)
    · rfl
    · let l := head e.val (nonemptyG e.val e.property)
      have agrees : α l.1 = β l.1 := same (Finset.mem_singleton_self _)
      change decide (α l.1 ≠ l.2) = decide (β l.1 ≠ l.2)
      rw [agrees]
  · intro C hit
    rcases (mem_joint F G nonemptyF nonemptyG C).mp hit with
      ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨c,rfl⟩
    · exact ⟨∅,by simp,fun α _ => ⟨(none,true),leftFirst_switch F G c _,rfl⟩⟩
    · exact ⟨∅,by simp,fun α _ => ⟨(auxL (F := F) (G := G) c,false),leftSecond_aux F G c _,rfl⟩⟩
    · let l := head c.val (nonemptyG c.val c.property)
      refine ⟨∅,by simp,?_⟩
      intro α _
      by_cases hl : α l.1 = l.2
      · exact ⟨(origR (F := F) (G := G) l.1,l.2),rightFirst_raw F G c l,hl⟩
      · refine ⟨(auxR (F := F) (G := G) c,true),rightFirst_aux F G c l,?_⟩
        change decide (α l.1 ≠ l.2) = true
        simp [hl]
    · let l := head c.val (nonemptyG c.val c.property)
      refine ⟨c.val.image Prod.fst,Finset.card_image_le.trans (widthG c.val c.property),?_⟩
      intro α sat
      by_cases hl : α l.1 = l.2
      · refine ⟨(auxR (F := F) (G := G) c,false),rightSecond_aux F G c l,?_⟩
        change decide (α l.1 ≠ l.2) = false
        simp [hl]
      · obtain ⟨k,hk,holds⟩ := sat c.val c.property (fun _ hx => hx)
        have other : k ≠ l := fun same => hl (same ▸ holds)
        exact ⟨(origR (F := F) (G := G) k.1,k.2),
          rightSecond_tail F G c l k (Finset.mem_erase.mpr ⟨other,hk⟩),holds⟩

variable {F G nonemptyF nonemptyG}

/-- The left constituent keeps its polynomial-calculus degree lower bound in the selector. -/
theorem selector_pc_left (widthF : ∀ C ∈ F, C.card ≤ 3)
    (width : ∀ C ∈ joint F G nonemptyF nonemptyG, C.card ≤ 3) {D : Nat}
    (refutes : PCRefutable
      (cnfSystem (joint F G nonemptyF nonemptyG : Set (Clause (Var F G)))) D) :
    PCRefutable (cnfSystem (F : Set (Clause U))) (max D 6) := by
  simpa using (leftEncoding F G nonemptyF nonemptyG widthF).replay_pc_refutation (w := 3) width refutes

/-- The right constituent keeps its sum-of-squares degree lower bound in the selector. -/
theorem selector_sos_right (widthG : ∀ C ∈ G, C.card ≤ 3) {D : Nat}
    (refutes : SoSRefutable
      (SoS.signCNF (joint F G nonemptyF nonemptyG : Set (Clause (Var F G)))) D) :
    SoSRefutable (SoS.signCNF (G : Set (Clause V))) (D+2) := by
  simpa using (rightEncoding F G nonemptyF nonemptyG widthG).replay_sos_refutation refutes

end PEqualNP.ResolutionCover.SelectorCNF
