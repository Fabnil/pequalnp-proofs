import PerfectCoverSoS
import PerfectCoverParityResolution

/-!
# Simultaneous proof-complexity lower bounds for perfect 3DM

One selector variable joins a PC-hard CNF to a real SoS-hard CNF. A two-clause
gadget per input clause preserves width three. Each constituent embeds back
by a local Boolean encoding with one variable per coordinate.

The high-girth perfect matching construction gives a single balanced family
on which PC over F₂, SoS over ℝ, and Res(⊕) have lower bounds. The SoS statement
also applies to the natural selected-row count equations.

Build the earlier cover files in dependency order with the canonical Graph
import from this branch.
-/
namespace PEqualNP.ResolutionCover.SelectorCNF

open PEqualNP.ProofComplexity

variable {U V : Type} (F : Finset (Clause U)) (G : Finset (Clause V))

abbrev Var := Option ((U ⊕ V) ⊕ (↥F ⊕ ↥G))

def origL {F : Finset (Clause U)} {G : Finset (Clause V)} (u : U) : Var F G :=
  some (.inl (.inl u))

def origR {F : Finset (Clause U)} {G : Finset (Clause V)} (v : V) : Var F G :=
  some (.inl (.inr v))

def auxL {F : Finset (Clause U)} {G : Finset (Clause V)} (c : ↥F) : Var F G :=
  some (.inr (.inl c))

def auxR {F : Finset (Clause U)} {G : Finset (Clause V)} (c : ↥G) : Var F G :=
  some (.inr (.inr c))

noncomputable def head {X : Type} (C : Clause X) (nonempty : C.Nonempty) : Literal X :=
  Classical.choose nonempty

theorem head_mem {X : Type} (C : Clause X) (nonempty : C.Nonempty) : head C nonempty ∈ C :=
  Classical.choose_spec nonempty

variable [DecidableEq U] [DecidableEq V]

instance instDecidableEqVar : DecidableEq (Var F G) :=
  @Option.instDecidableEq _ (@instDecidableEqSum _ _
    (inferInstance : DecidableEq (U ⊕ V)) (inferInstance : DecidableEq (↥F ⊕ ↥G)))

def leftFirst (c : ↥F) (l : Literal U) : Clause (Var F G) :=
  {((none : Var F G),true), (origL (F := F) (G := G) l.1,l.2), (auxL (G := G) c,true)}

def leftSecond (c : ↥F) (l : Literal U) : Clause (Var F G) :=
  insert (auxL (G := G) c,false) ((c.val.erase l).image fun k => (origL (F := F) (G := G) k.1,k.2))

def rightFirst (c : ↥G) (l : Literal V) : Clause (Var F G) :=
  {((none : Var F G),false), (origR (F := F) (G := G) l.1,l.2), (auxR (F := F) c,true)}

def rightSecond (c : ↥G) (l : Literal V) : Clause (Var F G) :=
  insert (auxR (F := F) c,false) ((c.val.erase l).image fun k => (origR (F := F) (G := G) k.1,k.2))

theorem leftFirst_switch (c : ↥F) (l : Literal U) :
    (none,true) ∈ leftFirst F G c l := Finset.mem_insert_self _ _

theorem leftFirst_raw (c : ↥F) (l : Literal U) :
    (origL l.1,l.2) ∈ leftFirst F G c l :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem leftFirst_aux (c : ↥F) (l : Literal U) :
    (auxL c,true) ∈ leftFirst F G c l :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem leftSecond_aux (c : ↥F) (l : Literal U) :
    (auxL c,false) ∈ leftSecond F G c l := Finset.mem_insert_self _ _

theorem leftSecond_tail (c : ↥F) (l k : Literal U) (hk : k ∈ c.val.erase l) :
    (origL k.1,k.2) ∈ leftSecond F G c l :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)

theorem rightFirst_switch (c : ↥G) (l : Literal V) :
    (none,false) ∈ rightFirst F G c l := Finset.mem_insert_self _ _

theorem rightFirst_raw (c : ↥G) (l : Literal V) :
    (origR l.1,l.2) ∈ rightFirst F G c l :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem rightFirst_aux (c : ↥G) (l : Literal V) :
    (auxR c,true) ∈ rightFirst F G c l :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem rightSecond_aux (c : ↥G) (l : Literal V) :
    (auxR c,false) ∈ rightSecond F G c l := Finset.mem_insert_self _ _

theorem rightSecond_tail (c : ↥G) (l k : Literal V) (hk : k ∈ c.val.erase l) :
    (origR k.1,k.2) ∈ rightSecond F G c l :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)

variable (nonemptyF : ∀ C ∈ F, (C : Clause U).Nonempty)
  (nonemptyG : ∀ C ∈ G, (C : Clause V).Nonempty)

/-- A CNF encoding of the disjunction of the two input formulas. -/
noncomputable def joint : Finset (Clause (Var F G)) :=
  ((F.attach.image fun c => leftFirst F G c (head c.val (nonemptyF c.val c.property))) ∪
    (F.attach.image fun c => leftSecond F G c (head c.val (nonemptyF c.val c.property)))) ∪
  ((G.attach.image fun c => rightFirst F G c (head c.val (nonemptyG c.val c.property))) ∪
    (G.attach.image fun c => rightSecond F G c (head c.val (nonemptyG c.val c.property))))

theorem mem_joint (C : Clause (Var F G)) : C ∈ joint F G nonemptyF nonemptyG ↔
    (∃ c : ↥F, leftFirst F G c (head c.val (nonemptyF c.val c.property)) = C) ∨
    (∃ c : ↥F, leftSecond F G c (head c.val (nonemptyF c.val c.property)) = C) ∨
    (∃ c : ↥G, rightFirst F G c (head c.val (nonemptyG c.val c.property)) = C) ∨
    (∃ c : ↥G, rightSecond F G c (head c.val (nonemptyG c.val c.property)) = C) := by
  simp only [joint, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, or_assoc]

theorem joint_nonempty (C : Clause (Var F G)) (hC : C ∈ joint F G nonemptyF nonemptyG) :
    C.Nonempty := by
  rcases (mem_joint F G nonemptyF nonemptyG C).mp hC with
    ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨c,rfl⟩
  · exact ⟨_, leftFirst_switch F G c _⟩
  · exact ⟨_, leftSecond_aux F G c _⟩
  · exact ⟨_, rightFirst_switch F G c _⟩
  · exact ⟨_, rightSecond_aux F G c _⟩

private theorem tail_width {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (orig : X → Y) (aux : Y) (C : Clause X) {l : Literal X} (hl : l ∈ C) (width : C.card ≤ 3) :
    (insert (aux,false) ((C.erase l).image fun k => (orig k.1,k.2))).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  have bound := Finset.card_image_le (s := C.erase l) (f := fun k => (orig k.1,k.2))
  rw [Finset.card_erase_of_mem hl] at bound
  omega

theorem joint_width (widthF : ∀ C ∈ F, (C : Clause U).card ≤ 3)
    (widthG : ∀ C ∈ G, (C : Clause V).card ≤ 3)
    (C : Clause (Var F G)) (hC : C ∈ joint F G nonemptyF nonemptyG) : C.card ≤ 3 := by
  rcases (mem_joint F G nonemptyF nonemptyG C).mp hC with
    ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨c,rfl⟩
  · exact Finset.card_le_three
  · exact tail_width origL (auxL c) c.val (head_mem _ _) (widthF c.val c.property)
  · exact Finset.card_le_three
  · exact tail_width origR (auxR c) c.val (head_mem _ _) (widthG c.val c.property)

theorem joint_small (widthF : ∀ C ∈ F, (C : Clause U).card ≤ 3)
    (widthG : ∀ C ∈ G, (C : Clause V).card ≤ 3)
    (C : Clause (Var F G)) (hC : C ∈ joint F G nonemptyF nonemptyG) :
    C.Nonempty ∧ C.card ≤ 3 :=
  ⟨joint_nonempty F G nonemptyF nonemptyG C hC,
    joint_width F G nonemptyF nonemptyG widthF widthG C hC⟩

theorem joint_card : (joint F G nonemptyF nonemptyG).card ≤ 2*(F.card+G.card) := by
  unfold joint
  refine (Finset.card_union_le _ _).trans ?_
  have left := Finset.card_union_le
    (F.attach.image fun c => leftFirst F G c (head c.val (nonemptyF c.val c.property)))
    (F.attach.image fun c => leftSecond F G c (head c.val (nonemptyF c.val c.property)))
  have right := Finset.card_union_le
    (G.attach.image fun c => rightFirst F G c (head c.val (nonemptyG c.val c.property)))
    (G.attach.image fun c => rightSecond F G c (head c.val (nonemptyG c.val c.property)))
  refine (Nat.add_le_add left right).trans ?_
  calc
    _ ≤ (F.attach.card + F.attach.card) + (G.attach.card + G.attach.card) :=
      Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    _ = _ := by simp only [Finset.card_attach]; omega

private theorem recover_split {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (orig : X → Y) (switch aux : Y) (guard : Bool) (C : Clause X) (l : Literal X)
    (inClause : l ∈ C) (a : Y → Bool) (active : a switch ≠ guard)
    (first : ClauseSat a {(switch,guard),(orig l.1,l.2),(aux,true)})
    (second : ClauseSat a (insert (aux,false) ((C.erase l).image fun k => (orig k.1,k.2)))) :
    ClauseSat (fun i => a (orig i)) C := by
  obtain ⟨k,hk,hit⟩ := first
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact (active hit).elim
  · exact ⟨l,inClause,hit⟩
  · obtain ⟨k,hk,hit'⟩ := second
    rcases Finset.mem_insert.mp hk with rfl | tail
    · have impossible : true = false := hit.symm.trans hit'
      contradiction
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp tail
      exact ⟨r,Finset.mem_of_mem_erase hr,hit'⟩

private theorem extend_split {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (orig : X → Y) (switch aux : Y) (guard : Bool) (C : Clause X) (l : Literal X)
    (a : Y → Bool) (good : a switch ≠ guard → ClauseSat (fun i => a (orig i)) C)
    (chooseAux : a aux = if a switch = guard then false else decide (a (orig l.1) ≠ l.2)) :
    ClauseSat a {(switch,guard),(orig l.1,l.2),(aux,true)} ∧
    ClauseSat a (insert (aux,false) ((C.erase l).image fun k => (orig k.1,k.2))) := by
  by_cases inactive : a switch = guard
  · refine ⟨⟨(switch,guard),Finset.mem_insert_self _ _,inactive⟩,?_⟩
    exact ⟨(aux,false),Finset.mem_insert_self _ _,by simpa [inactive] using chooseAux⟩
  · by_cases hit : a (orig l.1) = l.2
    · refine ⟨⟨(orig l.1,l.2),Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),hit⟩,?_⟩
      exact ⟨(aux,false),Finset.mem_insert_self _ _,by simpa [inactive,hit] using chooseAux⟩
    · refine ⟨⟨(aux,true),by simp,by simpa [inactive,hit] using chooseAux⟩,?_⟩
      obtain ⟨k,hk,value⟩ := good inactive
      have distinct : k ≠ l := fun h => hit (h ▸ value)
      refine ⟨(orig k.1,k.2),Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_),value⟩
      exact Finset.mem_erase.mpr ⟨distinct,hk⟩

/-- Canonical auxiliary values. Each active split variable depends on just its head variable. -/
noncomputable def encode (switch : Bool) (a : U → Bool) (b : V → Bool) : Var F G → Bool
  | none => switch
  | some (.inl (.inl u)) => a u
  | some (.inl (.inr v)) => b v
  | some (.inr (.inl c)) =>
      let l := head c.val (nonemptyF c.val c.property)
      if switch = true then false else decide (a l.1 ≠ l.2)
  | some (.inr (.inr c)) =>
      let l := head c.val (nonemptyG c.val c.property)
      if switch = false then false else decide (b l.1 ≠ l.2)

theorem encode_satisfies (switch : Bool) (a : U → Bool) (b : V → Bool)
    (left : switch = false → Satisfies a (F : Set (Clause U)))
    (right : switch = true → Satisfies b (G : Set (Clause V))) :
    Satisfies (encode F G nonemptyF nonemptyG switch a b)
      (joint F G nonemptyF nonemptyG : Set (Clause (Var F G))) := by
  let x := encode F G nonemptyF nonemptyG switch a b
  have hleft (c : ↥F) := extend_split (origL (F := F) (G := G)) none (auxL c) true c.val
    (head c.val (nonemptyF c.val c.property)) x (fun active => by
      change switch ≠ true at active
      have off : switch = false := by cases switch <;> simp_all
      exact left off c.val c.property) rfl
  have hright (c : ↥G) := extend_split (origR (F := F) (G := G)) none (auxR c) false c.val
    (head c.val (nonemptyG c.val c.property)) x (fun active => by
      change switch ≠ false at active
      have on : switch = true := by cases switch <;> simp_all
      exact right on c.val c.property) rfl
  intro C hC
  rcases (mem_joint F G nonemptyF nonemptyG C).mp hC with
    ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨c,rfl⟩ | ⟨c,rfl⟩
  · exact (hleft c).1
  · exact (hleft c).2
  · exact (hright c).1
  · exact (hright c).2

theorem joint_sat_iff :
    Satisfiable (joint F G nonemptyF nonemptyG : Set (Clause (Var F G))) ↔
      Satisfiable (F : Set (Clause U)) ∨ Satisfiable (G : Set (Clause V)) := by
  constructor
  · rintro ⟨x,valid⟩
    let mem (C : Clause (Var F G)) := (mem_joint F G nonemptyF nonemptyG C).mpr
    cases selector : x none
    · left
      refine ⟨fun i => x (origL i),?_⟩
      intro C hC
      let c : ↥F := ⟨C,hC⟩
      let l := head C (nonemptyF C hC)
      have first : leftFirst F G c l ∈ joint F G nonemptyF nonemptyG := mem _ (Or.inl ⟨c,rfl⟩)
      have second : leftSecond F G c l ∈ joint F G nonemptyF nonemptyG :=
        mem _ (Or.inr (Or.inl ⟨c,rfl⟩))
      exact recover_split origL none (auxL c) true C l (head_mem _ _) x (by simp [selector])
        (valid _ first) (valid _ second)
    · right
      refine ⟨fun i => x (origR i),?_⟩
      intro C hC
      let c : ↥G := ⟨C,hC⟩
      let l := head C (nonemptyG C hC)
      have first : rightFirst F G c l ∈ joint F G nonemptyF nonemptyG :=
        mem _ (Or.inr (Or.inr (Or.inl ⟨c,rfl⟩)))
      have second : rightSecond F G c l ∈ joint F G nonemptyF nonemptyG :=
        mem _ (Or.inr (Or.inr (Or.inr ⟨c,rfl⟩)))
      exact recover_split origR none (auxR c) false C l (head_mem _ _) x (by simp [selector])
        (valid _ first) (valid _ second)
  · rintro (⟨a,valid⟩ | ⟨b,valid⟩)
    · refine ⟨encode F G nonemptyF nonemptyG false a (fun _ => false),?_⟩
      exact encode_satisfies F G nonemptyF nonemptyG false a (fun _ => false)
        (fun _ => valid) (fun h => by cases h)
    · refine ⟨encode F G nonemptyF nonemptyG true (fun _ => false) b,?_⟩
      exact encode_satisfies F G nonemptyF nonemptyG true (fun _ => false) b
        (fun h => by cases h) (fun _ => valid)

end PEqualNP.ResolutionCover.SelectorCNF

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

namespace PEqualNP.ResolutionCover.ReindexCNF

open PEqualNP.ProofComplexity
open PEqualNP.ProofComplexity.Helpers (pcDerivable_replay totalDegree_bind₁_le)
open PEqualNP.Search (SoSRefutable)
open MvPolynomial

variable {V W : Type}

def literalEquiv (e : V ≃ W) : Literal V ≃ Literal W :=
  Equiv.prodCongr e (Equiv.refl Bool)

def clauseEquiv (e : V ≃ W) : Clause V ≃ Clause W :=
  (literalEquiv e).finsetCongr

def reindex (e : V ≃ W) (F : Finset (Clause V)) : Finset (Clause W) :=
  F.map (clauseEquiv e).toEmbedding

theorem mem_reindex {e : V ≃ W} {F : Finset (Clause V)} {D : Clause W} :
    D ∈ reindex e F ↔ ∃ C ∈ F, clauseEquiv e C = D :=
  Finset.mem_map

@[simp] theorem card (e : V ≃ W) (F : Finset (Clause V)) : (reindex e F).card = F.card :=
  Finset.card_map _

@[simp] theorem clause_card (e : V ≃ W) (C : Clause V) : (clauseEquiv e C).card = C.card :=
  Finset.card_map _

@[simp] theorem clause_nonempty (e : V ≃ W) (C : Clause V) :
    (clauseEquiv e C).Nonempty ↔ C.Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, clause_card]

theorem nonempty (e : V ≃ W) (F : Finset (Clause V))
    (h : ∀ C ∈ F, C.Nonempty) : ∀ D ∈ reindex e F, D.Nonempty := by
  intro D hd
  obtain ⟨C,hc,rfl⟩ := mem_reindex.mp hd
  exact (clause_nonempty e C).mpr (h C hc)

theorem width (e : V ≃ W) (F : Finset (Clause V)) (w : Nat)
    (h : ∀ C ∈ F, C.card ≤ w) : ∀ D ∈ reindex e F, D.card ≤ w := by
  intro D hd
  obtain ⟨C,hc,rfl⟩ := mem_reindex.mp hd
  exact (clause_card e C).le.trans (h C hc)

private theorem clause_sat_iff (e : V ≃ W) (a : W → Bool) (C : Clause V) :
    ClauseSat a (clauseEquiv e C) ↔ ClauseSat (fun v => a (e v)) C := by
  constructor
  · rintro ⟨l,hl,value⟩
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hl
    exact ⟨s,hs,value⟩
  · rintro ⟨s,hs,value⟩
    exact ⟨literalEquiv e s,Finset.mem_map.mpr ⟨s,hs,rfl⟩,value⟩

theorem sat_iff (e : V ≃ W) (F : Finset (Clause V)) :
    Satisfiable (↑(reindex e F) : Set (Clause W)) ↔ Satisfiable (↑F : Set (Clause V)) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun v => a (e v), ?_⟩
    intro C hc
    exact (clause_sat_iff e a C).mp (ha _ (mem_reindex.mpr ⟨C,hc,rfl⟩))
  · rintro ⟨a,ha⟩
    refine ⟨fun w => a (e.symm w), ?_⟩
    intro D hd
    obtain ⟨C,hc,rfl⟩ := mem_reindex.mp hd
    exact (clause_sat_iff e (fun w => a (e.symm w)) C).mpr (by simpa using ha C hc)

private theorem pc_clause_back (e : V ≃ W) (C : Clause V) :
    bind₁ (fun w => X (e.symm w)) (clausePoly (clauseEquiv e C)) = clausePoly C := by
  unfold clausePoly clauseEquiv
  rw [Equiv.finsetCongr_apply,map_prod,Finset.prod_map]
  refine Finset.prod_congr rfl ?_
  rintro ⟨v,b⟩ _
  cases b <;> simp [literalEquiv]

/-- Pull a polynomial-calculus refutation back through a variable renaming at the same degree. -/
theorem pc_back (e : V ≃ W) (F : Finset (Clause V)) (D : Nat)
    (proof : PCRefutable (cnfSystem (↑(reindex e F) : Set (Clause W))) D) :
    PCRefutable (cnfSystem (↑F : Set (Clause V))) D := by
  let φ : W → MvPolynomial V (ZMod 2) := fun w => X (e.symm w)
  have degree (w : W) : (φ w).totalDegree ≤ 1 := by simp [φ]
  have axioms : ∀ a ∈ cnfSystem (↑(reindex e F) : Set (Clause W)), a.totalDegree ≤ D →
      PCDerivable (cnfSystem (↑F : Set (Clause V))) (1 * D + 0) (1 * bind₁ φ a) := by
    intro a ha hdeg
    simp only [one_mul,Nat.add_zero]
    apply PCDerivable.ax
    · rcases ha with ⟨w,rfl⟩ | ⟨C,hC,rfl⟩
      · exact Or.inl ⟨e.symm w,by simp [φ]⟩
      · obtain ⟨C₀,hC₀,rfl⟩ := mem_reindex.mp hC
        exact Or.inr ⟨C₀,hC₀,pc_clause_back e C₀⟩
    · simpa using (totalDegree_bind₁_le φ degree a).trans (Nat.mul_le_mul_left 1 hdeg)
  have replayed := pcDerivable_replay (T := 1) (s := 0) φ degree 1 (by simp) axioms proof
  simpa [PCRefutable] using replayed

private theorem sos_clause_back (e : V ≃ W) (C : Clause V) :
    bind₁ (fun w => X (e.symm w)) (SoS.clausePoly (clauseEquiv e C)) = SoS.clausePoly C := by
  unfold SoS.clausePoly clauseEquiv
  rw [Equiv.finsetCongr_apply,map_prod,Finset.prod_map]
  refine Finset.prod_congr rfl ?_
  rintro ⟨v,b⟩ _
  simp [SoS.factor,literalEquiv]

/-- Pull a sum-of-squares refutation back through a variable renaming at the same half degree. -/
theorem sos_back (e : V ≃ W) (F : Finset (Clause V)) (D : Nat)
    (proof : SoSRefutable (SoS.signCNF (↑(reindex e F) : Set (Clause W))) D) :
    SoSRefutable (SoS.signCNF (↑F : Set (Clause V))) D := by
  let φ : W → MvPolynomial V ℝ := fun w => X (e.symm w)
  have degree (w : W) : (φ w).totalDegree ≤ 1 := by simp [φ]
  refine SoS.replay (d := 1) (slack := 0) φ degree (by simp) ?_ proof
  intro a ha
  refine SoS.axiom_mem_eqSpan ?_ (by simpa using SoS.totalDegree_substitute_le φ degree a)
  rcases ha with ⟨w,rfl⟩ | ⟨C,hC,rfl⟩
  · exact Or.inl ⟨e.symm w,by simp [φ,SoS.signAx]⟩
  · obtain ⟨C₀,hC₀,rfl⟩ := mem_reindex.mp hC
    exact Or.inr ⟨C₀,hC₀,(sos_clause_back e C₀).symm⟩

end PEqualNP.ResolutionCover.ReindexCNF

namespace PEqualNP.ResolutionCover.PerfectCover

open MvPolynomial PEqualNP.ProofComplexity PEqualNP.ProofComplexity.Helpers
open PEqualNP.Search (SoSRefutable)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree
  coverBoard_long cover_axiom_width cover_satisfiable_source localEncoding)
open PEqualNP.SparseTriples (budget slots occurrences)
open PEqualNP.SparseDegree (count)

private theorem indexed_source {n : Nat} (C : Finset (Clause (Fin n))) :
    sourceCNF (ClauseIndex.formula C) = (↑C : Set (Clause (Fin n))) := by
  ext A
  change (∃ j, Finset.univ.image (ClauseIndex.formula C j) = A) ↔ A ∈ C
  simp only [← ClauseIndex.row_eq_image, ← ClauseIndex.mem_family_iff]

private theorem sos_degree_mono {V : Type} {P : Set (MvPolynomial V ℝ)} {D E : Nat}
    (h : SoSRefutable P D) (le : D ≤ E) : SoSRefutable P E := by
  obtain ⟨g,hg,s,hs,identity⟩ := h
  refine ⟨g,SoS.eqSpan_mono Set.Subset.rfl (Nat.mul_le_mul_left _ le) hg,s,?_,identity⟩
  apply AddSubmonoid.closure_mono _ hs
  rintro x ⟨r,hr,rfl⟩
  exact ⟨r,hr.trans le,rfl⟩

private theorem complete_sos_cnf {V : Type} [Fintype V] {F : Set (Clause V)} {D : Nat}
    (unsat : ¬ Satisfiable F) (enough : Fintype.card V ≤ 2*D) :
    SoSRefutable (SoS.signCNF F) D := by
  classical
  have cert := SoS.finite_entailment F (1 : MvPolynomial V ℝ) (by
    intro b _
    by_contra h
    apply unsat
    refine ⟨b,?_⟩
    intro C hC
    by_contra hfalse
    exact h ⟨C,hC,hfalse⟩)
  have budget : max (1 : MvPolynomial V ℝ).totalDegree (Fintype.card V) ≤ 2*D := by
    simpa only [totalDegree_one, zero_max] using enough
  have contradiction := SoS.eqSpan_mono Set.Subset.rfl budget cert
  exact ⟨-1,(SoS.eqSpan _ _).neg_mem contradiction,0,AddSubmonoid.zero_mem _,by simp⟩

set_option maxHeartbeats 1000000 in
/-- One balanced high-girth perfect 3DM instance inherits both lower bounds from the same
nonempty width-three CNF. PC uses degree and SoS uses half-degree in the named budgets. -/
theorem cover_of_pc_and_sos_hard_cnf {n : Nat} (C : Finset (Clause (Fin n)))
    (small : ∀ A ∈ C, A.Nonempty ∧ A.card ≤ 3) (unsat : ¬ Satisfiable (↑C : Set (Clause (Fin n))))
    (h Dpc DSoS : Nat) (two : 2 ≤ h)
    (pcHard : ¬ PCRefutable (cnfSystem (↑C : Set (Clause (Fin n)))) (max (3*Dpc) 12))
    (sosHard : ¬ SoSRefutable (SoS.signCNF (↑C : Set (Clause (Fin n)))) (3*DSoS+8)) :
    ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
      2*DSoS < B.card ∧ B.card ≤ 882*2^h*(n+C.card) ∧ NoShort h B ∧
      0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      (∀ A ∈ perfectCNF B, A.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
      (¬ ∃ x : ↥B → ℝ, ∀ p ∈ matchingSystem B, eval x p = 0) ∧
      ¬ PCRefutable (cnfSystem (perfectCNF B)) Dpc ∧
      ¬ SoSRefutable (SoS.signCNF (perfectCNF B)) DSoS ∧
      ¬ SoSRefutable (matchingSystem B) DSoS := by
  classical
  let len := ClauseIndex.lengths C
  let F := ClauseIndex.formula C
  have positive (j : Fin C.card) : 0 < len j :=
    Finset.card_pos.mpr (small _ (ClauseIndex.row_mem C j)).1
  have widthF (j : Fin C.card) : len j ≤ 3 :=
    (small _ (ClauseIndex.row_mem C j)).2
  obtain ⟨s,hs,upper,⟨switch⟩⟩ := switch_exists h two
  let board := coverBoard hs switch F
  let need := coverDemand s F
  let P := trimBoard board need
  have degreeB := coverBoard_degree hs switch F
  have axiomB := cover_axiom_width board need degreeB
  let enc := localEncoding hs switch F positive widthF
  have rawPC (D : Nat) (cap : max (3*D) 12 ≤ max (3*Dpc) 12) :
      ¬ PCRefutable (cnfSystem (boardCNF board need)) D := by
    intro proof
    have src := enc.replay_pc_refutation axiomB proof
    change PCRefutable (cnfSystem (sourceCNF (ClauseIndex.formula C))) (max (3*D) 12) at src
    rw [indexed_source] at src
    exact pcHard (pcDerivable_mono src cap subset_rfl)
  have rawSoS (D : Nat) (cap : D ≤ DSoS+2) :
      ¬ SoSRefutable (SoS.signCNF (boardCNF board need)) D := by
    intro proof
    have src := enc.replay_sos_refutation proof
    change SoSRefutable (SoS.signCNF (sourceCNF (ClauseIndex.formula C))) (3*D+2) at src
    rw [indexed_source] at src
    exact sosHard (sos_degree_mono src (by omega))
  have full : ∀ p, incident P p ↔ need p :=
    trim_required_iff_of_pc board need axiomB (rawPC 3 (by omega))
  have unsatP : ¬ Satisfiable (perfectCNF P) := by
    intro sat
    have src := cover_satisfiable_source hs switch F (trim_satisfiable_source board need full sat)
    change Satisfiable (sourceCNF (ClauseIndex.formula C)) at src
    rw [indexed_source] at src
    exact unsat src
  have degreeP := degree_trim board need degreeB
  have noPC : ¬ PCRefutable (cnfSystem (perfectCNF P)) Dpc := by
    intro proof
    exact rawPC (max Dpc 3) (by omega) (lift_trim_pc_refutation board need axiomB Dpc proof)
  have noSoSCNF : ¬ SoSRefutable (SoS.signCNF (perfectCNF P)) DSoS := by
    intro proof
    exact rawSoS (DSoS+1) (by omega) (lift_trim_sos_refutation board need axiomB DSoS proof)
  have noSoS : ¬ SoSRefutable (matchingSystem P) DSoS := by
    intro proof
    have fromCNF := lift_matching_sos_refutation P DSoS degreeP proof
    exact rawSoS (DSoS+2) le_rfl (lift_trim_sos_refutation board need axiomB (DSoS+1) fromCNF)
  have infeasible : ¬ ∃ x : ↥P → ℝ, ∀ p ∈ matchingSystem P, eval x p = 0 :=
    fun common => unsatP ((matchingSystem_common_zero_iff P).mp common)
  have minSize : 2*DSoS < P.card := by
    by_contra! tiny
    exact noSoSCNF (complete_sos_cnf unsatP (by simpa only [Fintype.card_coe] using tiny))
  let k := budget n len + 3*s*count ∅ F
  have balanced (i : Fin 3) : (P.image (fun t => t i)).card = k := by
    have same : P.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have kpos : 0 < k := by
    obtain ⟨t,ht⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt minSize)
    rw [← balanced 0]
    exact Finset.card_pos.mpr ⟨t 0,Finset.mem_image_of_mem _ ht⟩
  have occ : occurrences len ≤ 3*C.card := by
    unfold occurrences
    calc
      _ ≤ ∑ _ : Fin C.card, 3 := Finset.sum_le_sum fun j _ => widthF j
      _ = 3*C.card := by simp [Nat.mul_comm]
  have raw : count ∅ F ≤ 18*(n+C.card) := by
    have countBound : count ∅ F ≤ 6 * slots n len := PEqualNP.SparseTriples.board_card ∅ F
    unfold slots at countBound
    omega
  have switchBound : 6*s+1 ≤ 49*2^h := by
    have positive : 0 < (2:Nat)^h := by positivity
    omega
  have size : P.card ≤ 882*2^h*(n+C.card) := by
    calc
      P.card ≤ board.card := Finset.card_le_card (trim_subset board need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs switch F
      _ ≤ (49*2^h)*(18*(n+C.card)) := Nat.mul_le_mul switchBound raw
      _ = _ := by ring
  exact ⟨P,k,minSize,size,noShort_trim (coverBoard_long hs switch F) need,kpos,
    balanced,degreeP,cover_axiom_width P (incident P) degreeP,unsatP,infeasible,noPC,noSoSCNF,noSoS⟩

end PEqualNP.ResolutionCover.PerfectCover

namespace PEqualNP.ResolutionCover.SelectorCNF

open MvPolynomial PEqualNP.ProofComplexity PEqualNP.ProofComplexity.Helpers
open PEqualNP.Search (SoSRefutable)
open PEqualNP.Search.Helpers (tseitin)

private theorem clauses_nonempty_of_no_sos {V : Type} (G : Finset (Clause V))
    (lower : ¬ SoSRefutable (SoS.signCNF (↑G : Set (Clause V))) 0) :
    ∀ C ∈ G, C.Nonempty := by
  intro C hC
  by_contra empty
  have isEmpty := Finset.not_nonempty_iff_eq_empty.mp empty
  subst C
  let P := SoS.signCNF (↑G : Set (Clause V))
  have oneAx : (1 : MvPolynomial V ℝ) ∈ P :=
    Or.inr ⟨∅,hC,by simp [SoS.clausePoly]⟩
  have one := SoS.axiom_mem_eqSpan (D := 0) oneAx (by simp)
  exact lower ⟨-1,(SoS.eqSpan P 0).neg_mem one,0,AddSubmonoid.zero_mem _,by simp⟩

set_option maxHeartbeats 900000 in
/-- Linear-size 3-CNFs that are simultaneously hard over F₂ and over ℝ.
The two branches can have unrelated source variables and proof systems. -/
theorem joint_hard_3cnf_family :
    ∃ K A : Nat, 0 < K ∧ 0 < A ∧ ∀ N : Nat, 32*K ≤ N →
      ∃ (n : Nat) (C : Finset (Clause (Fin n))),
        (∀ L ∈ C, L.Nonempty ∧ L.card ≤ 3) ∧ ¬ Satisfiable (↑C : Set (Clause (Fin n))) ∧
        ¬ PCRefutable (cnfSystem (↑C : Set (Clause (Fin n)))) (max (3*(N/K)) 12) ∧
        ¬ SoSRefutable (SoS.signCNF (↑C : Set (Clause (Fin n)))) (3*(N/K)+8) ∧
        n+C.card ≤ A*N := by
  classical
  obtain ⟨Kp,Ap,Kppos,Appos,pcFamily⟩ := PC.hard_3cnf_family
  let K := 3*Kp+1536
  have Kpos : 0 < K := by dsimp [K]; omega
  refine ⟨K,3*Ap+55,Kpos,by omega,?_⟩
  intro N large
  have largePC : 2*Kp ≤ N := by dsimp [K] at large; omega
  have n0 : 0 < N := by omega
  obtain ⟨n,F,smallF,unsatF,pcHard,fsize⟩ := pcFamily N largePC
  obtain ⟨graph,charge,degree,widthG,unsatG,sosHard⟩ := SoS.cubic_tseitin_signCNF_family N n0
  let G := tseitin graph charge
  have ng : ∀ C ∈ G, C.Nonempty :=
    clauses_nonempty_of_no_sos G (sosHard 0 (by dsimp [K] at large; omega))
  let nf : ∀ C ∈ F, C.Nonempty := fun C hC => (smallF C hC).1
  have widthF : ∀ C ∈ F, C.card ≤ 3 := fun C hC => (smallF C hC).2
  let H := joint F G nf ng
  let n' := Fintype.card (Var F G)
  let e := Fintype.equivFin (Var F G)
  have smallH : ∀ C ∈ H, C.Nonempty ∧ C.card ≤ 3 := joint_small F G nf ng widthF widthG
  have unsatH : ¬ Satisfiable (↑H : Set (Clause (Var F G))) := by
    intro sat
    exact (joint_sat_iff F G nf ng).mp sat |>.elim unsatF unsatG
  let D := N/K
  have d32 : 32 ≤ D := (Nat.le_div_iff_mul_le Kpos).mpr large
  have divBound : D*K ≤ N := Nat.div_mul_le_self N K
  have pcBound : 3*D ≤ N/Kp := by
    apply (Nat.le_div_iff_mul_le Kppos).mpr
    calc
      (3*D)*Kp = D*(3*Kp) := by ring
      _ ≤ D*K := Nat.mul_le_mul_left _ (by dsimp [K]; omega)
      _ ≤ N := divBound
  have sosBound : 256*(3*D+12) < N := by
    have scale : D*1536 ≤ N := (Nat.mul_le_mul_left D (by dsimp [K]; omega)).trans divBound
    dsimp [K] at large
    omega
  have varCount : n' = 1+n+6*N+F.card+G.card := by
    dsimp only [n',Var]
    simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    omega
  have rightSize : G.card ≤ 16*N := by
    dsimp [G]
    have cap := TseitinCover.clauses_le graph charge degree
    omega
  have size : n'+(ReindexCNF.reindex e H).card ≤ (3*Ap+55)*N := by
    rw [ReindexCNF.card,varCount]
    have clauses : H.card ≤ 2*(F.card+G.card) := joint_card F G nf ng
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  refine ⟨n',ReindexCNF.reindex e H,?_,?_,?_,?_,size⟩
  · intro C hc
    obtain ⟨L,hL,rfl⟩ := ReindexCNF.mem_reindex.mp hc
    exact ⟨(ReindexCNF.clause_nonempty e L).mpr (smallH L hL).1,
      (ReindexCNF.clause_card e L).le.trans (smallH L hL).2⟩
  · exact fun sat => unsatH ((ReindexCNF.sat_iff e H).mp sat)
  · intro proof
    have jointProof := ReindexCNF.pc_back e H _ proof
    have leftProof := selector_pc_left (F := F) (G := G) (nonemptyF := nf) (nonemptyG := ng)
      widthF (fun A hA => (smallH A hA).2) jointProof
    change PCRefutable (cnfSystem (↑F : Set (Clause (Fin n)))) (max (max (3*D) 12) 6) at leftProof
    exact pcHard (pcDerivable_mono leftProof (by omega) subset_rfl)
  · intro proof
    have jointProof := ReindexCNF.sos_back e H _ proof
    have rightProof := selector_sos_right (F := F) (G := G) (nonemptyF := nf) (nonemptyG := ng)
      widthG jointProof
    change SoSRefutable (SoS.signCNF (↑G : Set (Clause (Fin (6*N))))) (3*D+10) at rightProof
    exact sosHard (3*D+10) (by omega) rightProof

end PEqualNP.ResolutionCover.SelectorCNF

namespace PEqualNP.ResolutionCover.PerfectCover

open MvPolynomial PEqualNP.ProofComplexity
open PEqualNP.Search (SoSRefutable)
open PEqualNP.Outside.L_meta_61145 (NoShort)

set_option maxHeartbeats 1000000 in
/-- The same balanced perfect 3DM instances are hard for PC over F₂, SoS over ℝ,
and resolution over linear equations over F₂. -/
theorem balanced_perfect_cover_joint_hardness :
    ∃ K A : Nat, 0 < K ∧ 0 < A ∧ ∀ h N : Nat, 2 ≤ h → 32*K ≤ N →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        2*(N/K) < B.card ∧ B.card ≤ A*2^h*N ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ perfectCNF B, C.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
        (¬ ∃ x : ↥B → ℝ, ∀ p ∈ matchingSystem B, eval x p = 0) ∧
        ¬ PCRefutable (cnfSystem (perfectCNF B)) (N/K) ∧
        ¬ SoSRefutable (SoS.signCNF (perfectCNF B)) (N/K) ∧
        ¬ SoSRefutable (matchingSystem B) (N/K) ∧
        ∀ π : List (LinClause ↥B), IsLinRefutation (perfectCNF B) π →
          Real.exp ((N : ℝ)/(1024*(K : ℝ)^2*(A : ℝ)*(2 : ℝ)^h)) ≤ (π.length : ℝ) := by
  obtain ⟨K,C,Kpos,Cpos,family⟩ := SelectorCNF.joint_hard_3cnf_family
  let A := 882*C
  have Apos : 0 < A := by dsimp [A]; positivity
  refine ⟨K,A,Kpos,Apos,?_⟩
  intro h N two large
  obtain ⟨n,F,small,unsat,pcSource,sosSource,sizeSource⟩ := family N large
  let D := N/K
  obtain ⟨B,k,lower,upper,girth,kpos,balance,degree,width,unsatB,infeasible,pcHard,sosCNF,sosHard⟩ :=
    cover_of_pc_and_sos_hard_cnf F small unsat h D D two pcSource sosSource
  have size : B.card ≤ A*2^h*N := by
    calc
      B.card ≤ 882*2^h*(n+F.card) := upper
      _ ≤ 882*2^h*(C*N) := Nat.mul_le_mul_left _ sizeSource
      _ = A*2^h*N := by dsimp [A]; ring
  refine ⟨B,k,lower,size,girth,kpos,balance,degree,width,unsatB,infeasible,pcHard,
    sosCNF,sosHard,?_⟩
  intro π proof
  have d32 : 32 ≤ D := (Nat.le_div_iff_mul_le Kpos).mpr large
  have scale : N ≤ 2*K*D := by
    calc
      N ≤ K*(D+1) := (Nat.lt_mul_div_succ N Kpos).le
      _ ≤ K*(2*D) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have Kreal : (0 : ℝ) < K := by exact_mod_cast Kpos
  have Areal : (0 : ℝ) < A := by exact_mod_cast Apos
  have rows : 0 < B.card := (Nat.zero_le _).trans_lt lower
  have rowsReal : (0 : ℝ) < B.card := by exact_mod_cast rows
  have cap : (B.card : ℝ) ≤ (A : ℝ)*(2 : ℝ)^h*(N : ℝ) := by exact_mod_cast size
  have scaleReal : (N : ℝ) ≤ 2*(K : ℝ)*(D : ℝ) := by exact_mod_cast scale
  have square := pow_le_pow_left₀ (show (0 : ℝ) ≤ N by positivity) scaleReal 2
  let den : ℝ := 1024*(K : ℝ)^2*(A : ℝ)*(2 : ℝ)^h
  have exponent : (N : ℝ)/den ≤ (D : ℝ)^2/(256*(B.card : ℝ)) := by
    apply (div_le_div_iff₀ (by dsimp [den]; positivity) (by positivity)).mpr
    calc
      (N : ℝ)*(256*(B.card : ℝ)) ≤ (N : ℝ)*(256*((A : ℝ)*(2 : ℝ)^h*(N : ℝ))) := by
        gcongr
      _ = (256*(A : ℝ)*(2 : ℝ)^h)*(N : ℝ)^2 := by ring
      _ ≤ (256*(A : ℝ)*(2 : ℝ)^h)*(2*(K : ℝ)*(D : ℝ))^2 :=
        mul_le_mul_of_nonneg_left square (by positivity)
      _ = (D : ℝ)^2*den := by dsimp [den]; ring
  exact (Real.exp_le_exp.mpr exponent).trans (perfect_cover_parity_length_of_degree width d32 pcHard π proof)

/-- A single growing-girth family retains all three proof-complexity bounds. -/
theorem balanced_perfect_cover_joint_growing_girth :
    ∃ K A : Nat, 0 < K ∧ 0 < A ∧ ∀ q h : Nat, 2 ≤ q → 2 ≤ h →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        64*(2^h)^q < B.card ∧ B.card ≤ 32*K*A*(2^h)^(q+1) ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        ¬ Satisfiable (perfectCNF B) ∧
        ¬ PCRefutable (cnfSystem (perfectCNF B)) (32*(2^h)^q) ∧
        ¬ SoSRefutable (matchingSystem B) (32*(2^h)^q) ∧
        ∀ π : List (LinClause ↥B), IsLinRefutation (perfectCNF B) π →
          Real.exp (((2 : ℝ)^h)^(q-1)/(32*(K : ℝ)*(A : ℝ))) ≤ (π.length : ℝ) := by
  obtain ⟨K,A,Kpos,Apos,family⟩ := balanced_perfect_cover_joint_hardness
  refine ⟨K,A,Kpos,Apos,?_⟩
  intro q h qTwo hTwo
  let p : Nat := (2^h)^q
  have ppos : 0 < p := by dsimp [p]; positivity
  have p1 : 1 ≤ p := ppos
  let N := 32*K*p
  have large : 32*K ≤ N := by
    simpa only [N,mul_one] using Nat.mul_le_mul_left (32*K) p1
  obtain ⟨B,k,lower,upper,long,kpos,parts,degree,_,unsat,_,pc,_,sos,parity⟩ :=
    family h N hTwo large
  have quotient : N/K = 32*p := by
    rw [show N = (32*p)*K by dsimp [N]; ring, Nat.mul_div_cancel _ Kpos]
  rw [quotient] at lower pc sos
  have cap : B.card ≤ 32*K*A*(2^h)^(q+1) := by
    calc
      _ ≤ A*2^h*N := upper
      _ = _ := by simp [N,p,pow_succ]; ring
  have minSize : 64*p < B.card := by omega
  refine ⟨B,k,minSize,cap,long,kpos,parts,degree,unsat,pc,sos,?_⟩
  intro π valid
  have Kr : (0 : ℝ) < K := by exact_mod_cast Kpos
  have Ar : (0 : ℝ) < A := by exact_mod_cast Apos
  have pr : (0 : ℝ) < (2 : ℝ)^h := by positivity
  have exponent : ((N : ℝ)/(1024*(K : ℝ)^2*(A : ℝ)*(2 : ℝ)^h)) =
      ((2 : ℝ)^h)^(q-1)/(32*(K : ℝ)*(A : ℝ)) := by
    have split : ((2 : ℝ)^h)^q = ((2 : ℝ)^h)^(q-1)*(2 : ℝ)^h := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ q by omega)]
    simp only [N,p,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [split]
    field_simp [Kr.ne',Ar.ne',pr.ne']
    norm_num
  have bound := parity π valid
  rwa [exponent] at bound

end PEqualNP.ResolutionCover.PerfectCover
