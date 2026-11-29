import PEqualNP.Defs.ProofComplexity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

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
