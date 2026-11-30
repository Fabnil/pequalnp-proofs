import MaxAffineBooleanLift
import SharedMaxAdd

namespace PEqualNP.ResolutionCover.ExplicitReal.TopCappedRails

open RationalSimulation (DescriptionBound)
open SharedMaxAdd (appendGate appendGate_previous appendGate_last
  eval_appendGate_previous eval_appendGate_last)
open scoped BigOperators

def budget (N : ℕ) : ℕ := 3*(2+2*N+3*N^3)

def BinaryInput {V : Type} (w : V → ℝ) : Prop := ∀ v, w v=1 ∨ w v=2

structure Rails (V : Type) [Fintype V] (q : ℕ) where
  s : ℕ
  C : Circuit V s
  pos : V → Fin s
  neg : V → Fin s
  zero : Fin s
  one : Fin s
  shape : BinaryMaxAffine C
  integral : IntegralUnitParameters C 1
  description : DescriptionBound C (budget (Fintype.card V))
  eval_pos : ∀ w v, eval C w (pos v) = w v-1
  eval_zero : ∀ w, eval C w zero = 0
  eval_one : ∀ w, eval C w one = 1
  eval_neg : ∀ w, BinaryInput w → (∑ v, w v) = ((Fintype.card V+q : ℕ):ℝ) →
    ∀ v, eval C w (neg v) = 2-w v
  eval_neg_binary : ∀ w, BinaryInput w → ∀ v, eval C w (neg v)=0 ∨ eval C w (neg v)=1

theorem Rails.eval_neg_top {V : Type} [Fintype V] {q : ℕ} (R : Rails V q) (v : V) :
    eval R.C (fun _ => 2) (R.neg v)=0 ∨ eval R.C (fun _ => 2) (R.neg v)=1 :=
  R.eval_neg_binary _ (fun _ => Or.inr rfl) v

private def SmallGate {V : Type} {s : ℕ} (g : Gate V s) : Prop :=
  g.IsBinaryMaxAffine ∧ (∀ a ∈ g.parameters, a.den=1 ∧ a.num.natAbs≤1) ∧
    ∀ b refs, g=.affine b refs → ∀ r∈refs, r.2.val=1

private theorem small_affine {V : Type} {s : ℕ} (b : ℚ) (terms : List (Fin s × Weight))
    (bias : b=0 ∨ b=1 ∨ b= -1) (arity : terms.length≤2)
    (unit : ∀ r∈terms, r.2.val=1) : SmallGate (.affine (V:=V) b terms) := by
  refine ⟨arity, ?_, ?_⟩
  · intro a inside
    rcases List.mem_cons.mp inside with rfl | rest
    · rcases bias with rfl | rfl | rfl <;> decide
    · obtain ⟨r, hit, rfl⟩ := List.mem_map.mp rest
      rw [unit r hit]
      decide
  · intro _ _ same
    cases same
    exact unit

private theorem append_small {V : Type} {s : ℕ} (C : Circuit V s) (g : Gate V s)
    (old : ∀ i, SmallGate (C.gates i)) (new : SmallGate g) :
    ∀ i, SmallGate ((appendGate C g).gates i) := by
  intro i
  refine Fin.addCases (motive := fun j => SmallGate ((appendGate C g).gates j)) ?_ ?_ i
  · intro j
    change SmallGate ((appendGate C g).gates j.castSucc)
    rw [appendGate_previous]
    exact old j
  · intro j
    have zero : j=(0 : Fin 1) := Subsingleton.elim _ _
    subst j
    change SmallGate ((appendGate C g).gates (Fin.last s))
    rw [appendGate_last]
    exact new

private theorem small_integral {V : Type} {s : ℕ} (C : Circuit V s)
    (good : ∀ i, SmallGate (C.gates i)) : IntegralUnitParameters C 1 := by
  refine ⟨?_, fun i => (good i).2.2⟩
  intro a inside
  obtain ⟨xs,h,hit⟩ := List.mem_flatten.mp inside
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact (good i).2.1 a hit

private theorem small_description {V : Type} {s B : ℕ} (C : Circuit V s)
    (good : ∀ i, SmallGate (C.gates i)) (bound : 3*s≤B) : DescriptionBound C B := by
  have reads (i : Fin s) : (C.gates i).readCount≤2 := by
    have h := (good i).1
    cases op : C.gates i <;> simp_all [Gate.IsBinaryMaxAffine,Gate.readCount]
  have params (i : Fin s) : (C.gates i).parameters.length≤3 := by
    have h := (good i).1
    cases op : C.gates i <;> simp_all [Gate.IsBinaryMaxAffine,Gate.parameters]
    omega
  have count : C.parameters.length≤3*s := by
    rw [Circuit.parameters,List.length_flatten,List.map_ofFn,List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin s, 3 := Finset.sum_le_sum fun i _ => params i
      _ = _ := by simp [Nat.mul_comm]
  have small := (small_integral C good).1
  have bits (L : List ℚ) (unit : ∀ a∈L, a.den=1) :
      (L.map (fun a => a.den.log2+1)).sum = L.length := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      have head := unit a (List.mem_cons_self ..)
      have tail := ih (fun c h => unit c (List.mem_cons_of_mem a h))
      simp [head,tail]
      omega
  refine ⟨by omega,?_,?_,?_⟩
  · unfold Circuit.readCount
    calc
      _ ≤ ∑ _ : Fin s, 2 := Finset.sum_le_sum fun i _ => reads i
      _ = 2*s := by simp [Nat.mul_comm]
      _ ≤ _ := by omega
  · rw [bits _ (fun a h => (small a h).1)]
    exact count.trans bound
  · intro a h
    exact (small a h).2.trans Nat.one_le_two_pow

-- Every request specifies the weight vectors where its wire is used.
-- Constants and input translations are correct on all real vectors.
private abbrev Request (V : Type) := ((V → ℝ) → Prop) × ((V → ℝ) → ℝ)

private def always {V : Type} (f : (V → ℝ) → ℝ) : Request V := ⟨fun _ => True, f⟩
private def onBinary {V : Type} (f : (V → ℝ) → ℝ) : Request V := ⟨BinaryInput, f⟩

private def Realizes {V : Type} {s : ℕ} (C : Circuit V s) (d : Request V) : Prop :=
  ∃ i, ∀ w, d.1 w → eval C w i=d.2 w

private def Scheduled {V : Type} (n : ℕ) (S : Set (Request V)) : Prop :=
  ∃ (s : ℕ) (C : Circuit V s), s≤n ∧ (∀ i, SmallGate (C.gates i)) ∧
    ∀ d∈S, Realizes C d

private theorem Scheduled.restrict {V : Type} {n m : ℕ} {S T : Set (Request V)}
    (H : Scheduled n S) (bound : n ≤ m) (sub : T ⊆ S) : Scheduled m T := by
  obtain ⟨s,C,cap,good,taps⟩ := H
  exact ⟨s,C,cap.trans bound,good,fun d h => taps d (sub h)⟩

private theorem Scheduled.derive {V : Type} {n : ℕ} {S T : Set (Request V)}
    (H : Scheduled n S) (reduce : ∀ d∈T, ∃ e∈S, ∀ w, d.1 w → e.1 w ∧ e.2 w=d.2 w) :
    Scheduled n T := by
  obtain ⟨s,C,cap,good,taps⟩ := H
  refine ⟨s,C,cap,good,?_⟩
  intro d hd
  obtain ⟨e,he,same⟩ := reduce d hd
  obtain ⟨i,read⟩ := taps e he
  exact ⟨i,fun w legal => (read w (same w legal).1).trans (same w legal).2⟩

private theorem Scheduled.push {V : Type} {n : ℕ} {S : Set (Request V)}
    (H : Scheduled n S) (d : Request V)
    (chooseGate : ∀ {s} (C : Circuit V s), (∀ e∈S, Realizes C e) →
      ∃ g : Gate V s, SmallGate g ∧ ∀ w, d.1 w → eval (appendGate C g) w (Fin.last s)=d.2 w) :
    Scheduled (n+1) (insert d S) := by
  obtain ⟨s,C,cap,good,taps⟩ := H
  obtain ⟨g,next,run⟩ := chooseGate C taps
  refine ⟨s+1,appendGate C g,by omega,append_small C g good next,?_⟩
  intro e he
  rcases Set.mem_insert_iff.mp he with rfl | he
  · exact ⟨Fin.last s,run⟩
  · obtain ⟨i,read⟩ := taps e he
    exact ⟨i.castSucc,fun w legal => (eval_appendGate_previous C g w i).trans (read w legal)⟩

private theorem batch {V I : Type} [DecidableEq I] {n cost : ℕ} {S : Set (Request V)}
    (items : Finset I) (demand : I → Request V) (initial : Scheduled n S)
    (step : ∀ {b T}, S ⊆ T → Scheduled b T → ∀ i∈items,
      Scheduled (b+cost) (insert (demand i) T)) :
    Scheduled (n+cost*items.card) (S ∪ demand '' (↑items : Set I)) := by
  induction items using Finset.induction_on with
  | empty => simpa using initial
  | @insert i items fresh ih =>
    have earlier := ih (fun sub run j hj => step sub run j (Finset.mem_insert_of_mem hj))
    have grown := step Set.subset_union_left earlier i (Finset.mem_insert_self ..)
    refine grown.restrict ?_ ?_
    · rw [Finset.card_insert_of_notMem fresh,Nat.mul_succ,Nat.add_assoc]
    · rintro d (h | ⟨j,hj,rfl⟩)
      · exact Set.mem_insert_of_mem _ (Or.inl h)
      · rcases Finset.mem_insert.mp hj with rfl | inItems
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨j,inItems,rfl⟩)

private def constReq {V : Type} (c : ℝ) : Request V := always (fun _ => c)
private def rawReq {V : Type} (v : V) : Request V := always (fun w => w v)
private def posReq {V : Type} (v : V) : Request V := always (fun w => w v-1)

private def affineReq {V : Type} (legal : (V → ℝ) → Prop) (bias : ℚ) (d e : Request V) :
    Request V := ⟨legal, fun w => (bias:ℝ)+(d.2 w+e.2 w)⟩

private def maximumReq {V : Type} (legal : (V → ℝ) → Prop) (d e : Request V) :
    Request V := ⟨legal, fun w => max (d.2 w) (e.2 w)⟩

private theorem Scheduled.affine {V : Type} {n : ℕ} {S : Set (Request V)}
    (H : Scheduled n S) {d e : Request V} (hd : d∈S) (he : e∈S)
    (legal : (V → ℝ) → Prop) (first : ∀ w, legal w → d.1 w) (second : ∀ w, legal w → e.1 w)
    (b : ℚ) (bias : b=0 ∨ b=1 ∨ b= -1) :
    Scheduled (n+1) (insert (affineReq legal b d e) S) := by
  apply H.push
  intro s C taps
  obtain ⟨i,di⟩ := taps d hd
  obtain ⟨j,ej⟩ := taps e he
  let gate : Gate V s := .affine b [(i,unitWeight),(j,unitWeight)]
  refine ⟨gate,small_affine b _ bias (by simp) (by simp [unitWeight]),?_⟩
  intro w ok
  rw [eval_appendGate_last]
  simp [gate,affineReq,unitWeight,di w (first w ok),ej w (second w ok)]

private theorem Scheduled.maximum {V : Type} {n : ℕ} {S : Set (Request V)}
    (H : Scheduled n S) {d e : Request V} (hd : d∈S) (he : e∈S)
    (legal : (V → ℝ) → Prop) (first : ∀ w, legal w → d.1 w) (second : ∀ w, legal w → e.1 w) :
    Scheduled (n+1) (insert (maximumReq legal d e) S) := by
  apply H.push
  intro s C taps
  obtain ⟨i,di⟩ := taps d hd
  obtain ⟨j,ej⟩ := taps e he
  refine ⟨.maximum i j,by simp [SmallGate,Gate.IsBinaryMaxAffine,Gate.parameters],?_⟩
  intro w ok
  rw [eval_appendGate_last]
  simp [maximumReq,di w (first w ok),ej w (second w ok)]

private theorem constSchedule (V : Type) :
    Scheduled 2 ({constReq 0,constReq 1} : Set (Request V)) := by
  let C : Circuit V 2 := ⟨fun i => .affine (if i.val=0 then 0 else 1) [], 0⟩
  refine ⟨2,C,le_rfl,?_,?_⟩
  · intro i
    apply small_affine _ _ _ (by simp) (by simp)
    by_cases zero : i.val=0 <;> simp [zero]
  · intro d hd
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · refine ⟨0,fun w _ => ?_⟩
      rw [eval]
      norm_num [C,constReq,always]
    · refine ⟨1,fun w _ => ?_⟩
      rw [eval]
      norm_num [C,constReq,always]

private def core (V : Type) : Set (Request V) :=
  {constReq 0,constReq 1} ∪ Set.range posReq

private theorem core_zero (V : Type) : constReq 0 ∈ core V :=
  Or.inl (Set.mem_insert _ _)

private theorem core_one (V : Type) : constReq 1 ∈ core V :=
  Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private theorem core_pos {V : Type} (v : V) : posReq v ∈ core V := Or.inr ⟨v,rfl⟩

private theorem add_positive {V : Type} {n : ℕ} {S : Set (Request V)}
    (H : Scheduled n S) (zero : constReq 0 ∈ S) (v : V) :
    Scheduled (n+2) (insert (posReq v) S) := by
  have raw := H.push (rawReq v) (fun C _ => ⟨.input v, by
    simp [SmallGate,Gate.IsBinaryMaxAffine,Gate.parameters], fun w _ => by
      rw [eval_appendGate_last]
      rfl⟩)
  let d : Request V := affineReq (fun _ => True) (-1) (rawReq v) (constReq 0)
  have shifted : Scheduled (n+1+1) (insert d (insert (rawReq v) S)) :=
    raw.affine (Set.mem_insert _ _) (Set.mem_insert_of_mem _ zero)
      _ (fun _ _ => trivial) (fun _ _ => trivial) (-1) (Or.inr (Or.inr rfl))
  change Scheduled (n+1+1) _
  apply shifted.derive
  intro e he
  rcases Set.mem_insert_iff.mp he with rfl | he
  · refine ⟨d,Set.mem_insert _ _,fun w _ => ⟨trivial,?_⟩⟩
    change ((-1:ℚ):ℝ)+(w v+0)=w v-1
    push_cast
    ring
  · exact ⟨e,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ he),fun _ legal => ⟨legal,rfl⟩⟩

private theorem coreSchedule (V : Type) [Fintype V] :
    Scheduled (2+2*Fintype.card V) (core V) := by
  classical
  have H := batch (Finset.univ : Finset V) posReq (constSchedule V)
    (cost:=2) (fun sub old v _ => add_positive old (sub (Set.mem_insert _ _)) v)
  simpa [core] using H

private noncomputable def threshold {V : Type} (T : Finset V) (k : ℕ) : Request V :=
  onBinary (fun w => if k≤(T.filter (fun v => w v=2)).card then 1 else 0)

private theorem threshold_update {V : Type} [DecidableEq V] {T : Finset V} {v : V}
    (fresh : v∉T) (k : ℕ) (w : V → ℝ) (binary : BinaryInput w) :
    max ((threshold T (k+1)).2 w) (max 0 (-1+((threshold T k).2 w+(w v-1)))) =
      (threshold (insert v T) (k+1)).2 w := by
  classical
  let hits := T.filter (fun u => w u=2)
  let c := hits.card
  change max (if k+1≤c then 1 else 0) (max 0 (-1+((if k≤c then 1 else 0)+(w v-1)))) =
    (if k+1≤((insert v T).filter (fun u => w u=2)).card then 1 else 0)
  rcases binary v with h | h
  · have filter : (insert v T).filter (fun u => w u=2) = hits := by
      ext u
      by_cases eq : u=v <;> simp [hits,eq,h]
    rw [filter,h]
    change max (if k+1≤c then 1 else 0) (max 0 (-1+((if k≤c then 1 else 0)+((1:ℝ)-1)))) =
      (if k+1≤c then 1 else 0)
    by_cases low : k ≤ c <;> by_cases high : k+1 ≤ c <;> norm_num [low,high]
  · have filter : (insert v T).filter (fun u => w u=2) = insert v hits := by
      ext u
      by_cases eq : u=v <;> simp [hits,eq,h]
    have notHit : v∉hits := fun m => fresh (Finset.mem_filter.mp m).1
    rw [filter,Finset.card_insert_of_notMem notHit,h]
    change max (if k+1≤c then 1 else 0) (max 0 (-1+((if k≤c then 1 else 0)+((2:ℝ)-1)))) =
      (if k+1≤c+1 then 1 else 0)
    simp only [Nat.add_le_add_iff_right]
    by_cases low : k≤c
    · by_cases high : k+1≤c <;> norm_num [low,high]
    · have high : ¬ (k+1≤c) := by omega
      norm_num [low,high]

private theorem add_threshold {V : Type} [DecidableEq V] {n : ℕ} {S : Set (Request V)}
    (H : Scheduled n S) (C : core V ⊆ S) {T : Finset V} {v : V} (fresh : v∉T)
    (k : ℕ) (lower : threshold T k ∈ S) (same : threshold T (k+1) ∈ S) :
    Scheduled (n+3) (insert (threshold (insert v T) (k+1)) S) := by
  let a := affineReq BinaryInput (-1) (threshold T k) (posReq v)
  have A : Scheduled (n+1) (insert a S) := H.affine lower (C (core_pos v))
    BinaryInput (fun _ h => h) (fun _ _ => trivial) (-1) (Or.inr (Or.inr rfl))
  let b := maximumReq BinaryInput (constReq 0) a
  have B : Scheduled (n+1+1) (insert b (insert a S)) :=
    A.maximum (Set.mem_insert_of_mem _ (C (core_zero V))) (Set.mem_insert _ _)
      BinaryInput (fun _ _ => trivial) (fun _ h => h)
  let c := maximumReq BinaryInput (threshold T (k+1)) b
  have C' : Scheduled (n+1+1+1) (insert c (insert b (insert a S))) :=
    B.maximum (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ same)) (Set.mem_insert _ _)
      BinaryInput (fun _ h => h) (fun _ h => h)
  change Scheduled (n+1+1+1) _
  apply C'.derive
  intro d hd
  rcases Set.mem_insert_iff.mp hd with rfl | hd
  · refine ⟨c,Set.mem_insert _ _, fun w binary => ⟨binary,?_⟩⟩
    simpa only [c,b,a,maximumReq,affineReq,Rat.cast_neg,Rat.cast_one,constReq,posReq,always]
      using threshold_update fresh k w binary
  · exact ⟨d,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hd)),
      fun _ ok => ⟨ok,rfl⟩⟩

private noncomputable def table {V : Type} (T : Finset V) (q : ℕ) : Set (Request V) :=
  Set.range (fun i : Fin (q+1) => threshold T i.val)

private theorem thresholds {V : Type} [DecidableEq V] {n : ℕ} {S : Set (Request V)}
    (initial : Scheduled n S) (initialCore : core V ⊆ S) (T : Finset V) (q : ℕ) :
    Scheduled (n+3*q*T.card) (S ∪ table T q) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,mul_zero,add_zero]
    apply initial.derive
    rintro d (old | ⟨i,rfl⟩)
    · exact ⟨d,old,fun _ ok => ⟨ok,rfl⟩⟩
    · by_cases iZero : i.val=0
      · exact ⟨constReq 1,initialCore (core_one V),fun w _ =>
          ⟨trivial,by simp [threshold,onBinary,constReq,always,iZero]⟩⟩
      · exact ⟨constReq 0,initialCore (core_zero V),fun w _ =>
          ⟨trivial,by simp [threshold,onBinary,constReq,always,iZero]⟩⟩
  | @insert v prior fresh earlier =>
    let demand (i : Fin q) := threshold (insert v prior) (i.val+1)
    have next := batch (Finset.univ : Finset (Fin q)) demand earlier (cost:=3)
      (fun sub old i _ =>
        add_threshold old (initialCore.trans (Set.subset_union_left.trans sub)) fresh i.val
          (sub (Or.inr ⟨i.castSucc,rfl⟩)) (sub (Or.inr ⟨i.succ,rfl⟩)))
    have sized : n+3*q*(insert v prior).card = n+3*q*prior.card+3*(Finset.univ : Finset (Fin q)).card := by
      rw [Finset.card_insert_of_notMem fresh, Finset.card_univ,Fintype.card_fin,Nat.mul_succ,Nat.add_assoc]
    rw [sized]
    apply next.derive
    rintro d (old | ⟨i,rfl⟩)
    · exact ⟨d,Or.inl (Or.inl old),fun _ ok => ⟨ok,rfl⟩⟩
    · by_cases iZero : i.val=0
      · exact ⟨constReq 1,Or.inl (Or.inl (initialCore (core_one V))),fun w _ =>
          ⟨trivial,by simp [threshold,onBinary,constReq,always,iZero]⟩⟩
      · let j : Fin q := ⟨i.val-1,by have := i.isLt; omega⟩
        have same : demand j = threshold (insert v prior) i.val := by
          have value : j.val+1 = i.val := by dsimp [j]; omega
          simp [demand,value]
        refine ⟨demand j, Or.inr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
        rw [same]
        intro w ok
        exact ⟨ok,rfl⟩

private theorem complete_schedule (V : Type) [Fintype V] (q : ℕ) (qCap : q≤Fintype.card V) :
    ∃ dec : DecidableEq V,
      letI := dec
      Scheduled (2+2*Fintype.card V+3*(Fintype.card V)^3)
        (core V ∪ Set.range (fun v : V => threshold (Finset.univ.erase v) q)) := by
  classical
  refine ⟨inferInstance,?_⟩
  let N := Fintype.card V
  let demand (v : V) := threshold ((Finset.univ : Finset V).erase v) q
  have step {b : ℕ} {S : Set (Request V)} (retained : core V ⊆ S) (run : Scheduled b S)
      (v : V) (_ : v∈(Finset.univ : Finset V)) : Scheduled (b+3*q*N) (insert (demand v) S) := by
    let T := (Finset.univ : Finset V).erase v
    have complete := thresholds run retained T q
    refine complete.restrict (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_univ T)) b) ?_
    intro d hd
    rcases Set.mem_insert_iff.mp hd with rfl | hd
    · exact Or.inr ⟨Fin.last q,rfl⟩
    · exact Or.inl hd
  have complete := batch (Finset.univ : Finset V) demand (coreSchedule V) step
  have bound : 2+2*N+3*q*N*(Finset.univ : Finset V).card ≤ 2+2*N+3*N^3 := by
    rw [Finset.card_univ]
    apply Nat.add_le_add_left
    have product : 3*q*N*N ≤ 3*N*N*N :=
      Nat.mul_le_mul_right N (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 3 qCap))
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using product
  refine complete.restrict bound ?_
  simpa only [Finset.coe_univ,Set.image_univ] using
    (Set.Subset.rfl : (core V ∪ Set.range demand) ⊆ (core V ∪ Set.range demand))

private theorem heavy_count {V : Type} [Fintype V] (w : V → ℝ) (binary : BinaryInput w)
    (q : ℕ) (total : (∑ v,w v)=((Fintype.card V+q : ℕ):ℝ)) :
    ((Finset.univ : Finset V).filter (fun v => w v=2)).card=q := by
  classical
  have value (v : V) : w v = 1+(if w v=2 then (1:ℝ) else 0) := by
    rcases binary v with h | h <;> norm_num [h]
  have mass : (∑ v,w v) = (Fintype.card V:ℝ)+
      (((Finset.univ : Finset V).filter (fun v => w v=2)).card:ℝ) := by
    calc
      _ = ∑ v, (1+(if w v=2 then (1:ℝ) else 0)) := Finset.sum_congr rfl fun v _ => value v
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_filter]; simp
  push_cast at total
  have cast : (((Finset.univ : Finset V).filter (fun v => w v=2)).card:ℝ)=(q:ℝ) := by
    linarith only [mass,total]
  exact_mod_cast cast

private theorem threshold_eq_complement {V : Type} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (binary : BinaryInput w) (q : ℕ) (total : (∑ v,w v)=((Fintype.card V+q : ℕ):ℝ))
    (v : V) : (threshold (Finset.univ.erase v) q).2 w = 2-w v := by
  classical
  let heavy := (Finset.univ : Finset V).filter (fun u => w u=2)
  have count : heavy.card=q := heavy_count w binary q total
  change (if q≤(((Finset.univ : Finset V).erase v).filter (fun u => w u=2)).card then 1 else 0) =
    2-w v
  rw [Finset.filter_erase]
  change (if q≤(heavy.erase v).card then 1 else 0) = 2-w v
  rcases binary v with light | dark
  · have out : v∉heavy := by simp [heavy,light]
    rw [Finset.erase_eq_of_notMem out,count]
    norm_num [light]
  · have inside : v∈heavy := by simp [heavy,dark]
    have positive : 0<q := count ▸ (Finset.card_pos.mpr ⟨v,inside⟩)
    have fewer : ¬ q≤q-1 := by omega
    rw [Finset.card_erase_of_mem inside,count]
    norm_num [fewer,dark]

private theorem nonempty_rails (V : Type) [Fintype V] (q : ℕ) (qCap : q≤Fintype.card V) :
    Nonempty (Rails V q) := by
  obtain ⟨dec,run⟩ := complete_schedule V q qCap
  let _ : DecidableEq V := dec
  obtain ⟨s,C,cap,good,taps⟩ := run
  obtain ⟨zero,zRead⟩ := taps (constReq 0) (Or.inl (core_zero V))
  obtain ⟨one,oRead⟩ := taps (constReq 1) (Or.inl (core_one V))
  choose pos pRead using fun v : V => taps (posReq v) (Or.inl (core_pos v))
  choose neg nRead using fun v : V => taps (threshold ((Finset.univ : Finset V).erase v) q)
    (Or.inr ⟨v,rfl⟩)
  exact ⟨{ s, C, pos, neg, zero, one
           shape := fun i => (good i).1
           integral := small_integral C good
           description := small_description C good (Nat.mul_le_mul_left 3 cap)
           eval_pos := fun w v => pRead v w trivial
           eval_zero := fun w => zRead w trivial
           eval_one := fun w => oRead w trivial
           eval_neg := fun w binary total v =>
             (nRead v w binary).trans (threshold_eq_complement w binary q total v)
           eval_neg_binary := fun w binary v => by
             rw [nRead v w binary]
             simp only [threshold, onBinary]
             split <;> simp }⟩

/-- Construct the shared bit rails by computing one threshold of the other
coordinates for each omitted coordinate. -/
noncomputable def build (V : Type) [Fintype V] (q : ℕ) (qCap : q≤Fintype.card V) : Rails V q :=
  Classical.choice (nonempty_rails V q qCap)

end PEqualNP.ResolutionCover.ExplicitReal.TopCappedRails
