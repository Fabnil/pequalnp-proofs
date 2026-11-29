import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.SuccPred
import PEqualNP.Defs.SearchRUP
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import PEqualNP.Defs.ProofComplexity

namespace PnpResearch.Php54EarlyUnits

open PEqualNP.ProofComplexity PEqualNP.Search

abbrev Small := Fin 4 × Fin 3
abbrev Big := Fin 5 × Fin 4

-- Basic stable-frame definitions and lemmas from L-meta-9237.
variable {V : Type}

-- The assignment records the literals already true. A stable clause is satisfied
-- or has at least two literals whose complements are still unassigned.
def stable (A : Literal V → Prop) (C : Clause V) : Prop :=
  (∃ l ∈ C, A l) ∨ ∃ l ∈ C, ∃ k ∈ C, l ≠ k ∧ ¬A (negLit l) ∧ ¬A (negLit k)

def dead (A : Literal V → Prop) (C : Clause V) : Prop :=
  ∀ l ∈ C, A (negLit l)

def consistent (A : Literal V → Prop) : Prop := ∀ l, A l → ¬A (negLit l)

theorem stable_nonempty {A : Literal V → Prop} {C : Clause V}
    (ok : consistent A) (h : stable A C) : ¬dead A C := by
  intro d
  rcases h with ⟨l,hl,ha⟩ | ⟨l,hl,k,hk,hne,ha,hb⟩
  · exact ok l ha (d l hl)
  · exact ha (d l hl)

theorem closed_forces {A : Literal V → Prop} {Γ : Set (Clause V)} {B : Set (Literal V)}
    (ok : consistent A) (known : ∀ C ∈ Γ, stable A C) (initial : ∀ l ∈ B, A l)
    {l : Literal V} (h : UPForces Γ B l) : A l := by
  induction h with
  | hyp h => exact initial _ h
  | @unit D l hd hl step ih =>
    rcases known D hd with ⟨k,hk,ha⟩ | ⟨k,hk,t,ht,hkt,h1,h2⟩
    · by_cases eq : k = l
      · simpa [eq] using ha
      · exact False.elim (ok k ha (ih k hk eq))
    · by_cases eq : k = l
      · exact False.elim (h2 (ih t ht (by grind)))
      · exact False.elim (h1 (ih k hk eq))

theorem disallow {A : Literal V → Prop} {Γ : Set (Clause V)} {C : Clause V}
    (ok : consistent A) (known : ∀ D ∈ Γ, stable A D) (h : IsRUP Γ C) : ¬dead A C := by
  intro d
  obtain ⟨D,hD,forces⟩ := h
  apply stable_nonempty ok (known D hD)
  intro l hl
  apply closed_forces ok known _ (forces l hl)
  rintro _ ⟨k,hk,rfl⟩
  exact d k hk

-- This test reads a run from newest to oldest. It asks only what must hold
-- while the older clauses are stable at the selected assignment.
def admissible (A : Literal V → Prop) : List (Clause V) → Prop
  | [] => True
  | C :: cs => admissible A cs ∧ ((∀ D ∈ cs, stable A D) → ¬dead A C)

theorem run_admissible {F : Set (Clause V)} {cs : List (Clause V)}
    (run : IsRUPRun F cs) {A : Literal V → Prop}
    (ok : consistent A) (base : ∀ D ∈ F, stable A D) : admissible A cs := by
  induction run with
  | nil => trivial
  | learn prev h ih =>
    refine ⟨ih,fun hs => disallow ok ?_ h⟩
    intro D hd
    exact hd.elim (base D) (hs D)

def semantic {V : Type} (F : Set (Clause V)) (cs : List (Clause V)) : Prop :=
  ∀ A, consistent A → (∀ D ∈ F, stable A D) → admissible A cs

def rowC {m n : ℕ} (i : Fin m) : Clause (Fin m × Fin n) :=
  Finset.univ.image (fun j : Fin n => ((i,j),true))
def colC {m n : ℕ} (i k : Fin m) (j : Fin n) : Clause (Fin m × Fin n) :=
  {((i,j),false),((k,j),false)}

-- The projection construction of L-meta-9237 for PHP(5,4).
def emb (q : Big) (l : Literal Small) : Literal Big :=
  ((q.1.succAbove l.1.1,q.2.succAbove l.1.2),l.2)

def fixed (q : Big) (l : Literal Big) : Bool :=
  if l.2 then decide (l.1=q)
  else decide (l.1≠q ∧ (l.1.1=q.1 ∨ l.1.2=q.2))

def hit (q : Big) (C : Clause Big) : Bool := decide (∃ l ∈ C, fixed q l = true)
def proj (q : Big) (C : Clause Big) : Clause Small := Finset.univ.filter (fun l => emb q l ∈ C)
def liftA (q : Big) (A : Literal Small → Prop) (l : Literal Big) : Prop :=
  fixed q l = true ∨ ∃ z, emb q z = l ∧ A z

theorem embInj : ∀ q i j, emb q i = emb q j → i = j := by
  rintro q ⟨⟨i,h⟩,b⟩ ⟨⟨j,k⟩,c⟩ eq
  have rows := congrArg (fun x : Literal Big => x.1.1) eq
  have cols := congrArg (fun x : Literal Big => x.1.2) eq
  have sign := congrArg (fun x : Literal Big => x.2) eq
  change q.1.succAbove i = q.1.succAbove j at rows
  change q.2.succAbove h = q.2.succAbove k at cols
  have hi := Fin.succAbove_right_injective rows
  have hh := Fin.succAbove_right_injective cols
  subst j
  subst k
  exact congrArg (fun x => ((i,h),x)) sign

theorem embNeg (q : Big) (z : Literal Small) : negLit (emb q z) = emb q (negLit z) := rfl

theorem notFixed : ∀ q z, fixed q (emb q z) = false := by
  rintro q ⟨⟨i,j⟩,b⟩
  have row := Fin.succAbove_ne q.1 i
  have col := Fin.succAbove_ne q.2 j
  have neq : (q.1.succAbove i, q.2.succAbove j) ≠ q := fun h => row (congrArg Prod.fst h)
  cases b <;> simp [fixed, emb, row, col, neq]

theorem fixedCons : ∀ q l, fixed q l = true → fixed q (negLit l) = false := by
  rintro q ⟨v,b⟩ h
  cases b
  · simp [fixed, negLit] at h ⊢
    exact h.1
  · simp [fixed, negLit] at h ⊢
    simp [h]

theorem partition : ∀ q l, fixed q l = true ∨ fixed q (negLit l) = true ∨ ∃ z, emb q z = l := by
  rintro q ⟨v,b⟩
  by_cases hv : v = q
  · subst v
    cases b <;> simp [fixed, negLit]
  by_cases hr : v.1 = q.1
  · cases b <;> simp [fixed, negLit, hv, hr]
  by_cases hc : v.2 = q.2
  · cases b <;> simp [fixed, negLit, hv, hc]
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hr
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hc
  exact Or.inr (Or.inr ⟨((i,j),b),by simp [emb,hi,hj]⟩)

theorem liftEmb {q A z} : liftA q A (emb q z) ↔ A z := by
  simp only [liftA,notFixed,Bool.false_eq_true,false_or]
  exact ⟨fun ⟨k,he,hk⟩ => embInj q k z he ▸ hk,fun hz => ⟨z,rfl,hz⟩⟩

theorem liftCons {q A} (ok : consistent A) : consistent (liftA q A) := by
  intro l h hn
  rcases h with hf | ⟨z,rfl,hz⟩
  · rcases hn with hg | ⟨z,hz,_⟩
    · simp [fixedCons q l hf] at hg
    · have eq : emb q (negLit z) = l := calc
        _ = negLit (emb q z) := rfl
        _ = negLit (negLit l) := congrArg negLit hz
        _ = l := by simp [negLit]
      simp [← eq,notFixed] at hf
  · exact ok z hz (liftEmb.mp hn)

theorem hitStable {q A C} (h : hit q C = true) : stable (liftA q A) C := by
  obtain ⟨l,hl,ht⟩ := of_decide_eq_true h
  exact Or.inl ⟨l,hl,Or.inl ht⟩

theorem projStable {q A C} (h : stable A (proj q C)) : stable (liftA q A) C := by
  rcases h with ⟨z,hz,ha⟩ | ⟨z,hz,t,ht,hne,a,b⟩
  · exact Or.inl ⟨emb q z,(Finset.mem_filter.mp hz).2,liftEmb.mpr ha⟩
  · exact Or.inr ⟨emb q z,(Finset.mem_filter.mp hz).2,emb q t,(Finset.mem_filter.mp ht).2,
      fun he => hne (embInj q z t he), fun he => a (liftEmb.mp he), fun he => b (liftEmb.mp he)⟩

theorem projDead {q A C} (miss : hit q C = false) (h : dead A (proj q C)) :
    dead (liftA q A) C := by
  intro l hl
  rcases partition q l with ht | hf | ⟨z,rfl⟩
  · have hh : hit q C = true := decide_eq_true ⟨l,hl,ht⟩
    simp [miss] at hh
  · exact Or.inl hf
  · exact liftEmb.mpr (h z (by simpa [proj] using hl))

theorem rowRestrict : ∀ q (i : Fin 5), hit q (rowC i) = true ∨
    ∃ k : Fin 4, proj q (rowC i) = rowC k := by
  intro q i
  by_cases hi : i = q.1
  · subst i
    left
    apply decide_eq_true
    exact ⟨(q,true), Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, rfl⟩, by simp [fixed]⟩
  · right
    obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hi
    refine ⟨a,?_⟩
    ext z
    rcases z with ⟨⟨p,h⟩,b⟩
    simp [proj, emb, rowC, ← ha]

private theorem hitColOf {q : Big} {i k p : Fin 5} {j : Fin 4}
    (mem : p = i ∨ p = k) (ne : (p,j) ≠ q) (on : p = q.1 ∨ j = q.2) :
    hit q (colC i k j) = true := by
  apply decide_eq_true
  refine ⟨((p,j),false), ?_, by simp [fixed,ne,on]⟩
  rcases mem with rfl | rfl <;> simp [colC]

theorem colRestrict : ∀ q (i k : Fin 5) (j : Fin 4), i ≠ k →
    hit q (colC i k j) = true ∨ ∃ a b : Fin 4, ∃ h : Fin 3, a ≠ b ∧
      proj q (colC i k j) = colC a b h := by
  intro q i k j ne
  by_cases hj : j = q.2
  · left
    by_cases hi : (i,j) = q
    · exact hitColOf (Or.inr rfl) (fun eq => ne (congrArg Prod.fst (hi.trans eq.symm))) (Or.inr hj)
    · exact hitColOf (Or.inl rfl) hi (Or.inr hj)
  by_cases hi : i = q.1
  · exact Or.inl (hitColOf (Or.inl rfl) (fun eq => hj (congrArg Prod.snd eq)) (Or.inl hi))
  by_cases hk : k = q.1
  · exact Or.inl (hitColOf (Or.inr rfl) (fun eq => hj (congrArg Prod.snd eq)) (Or.inl hk))
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hk
  obtain ⟨h,hh⟩ := Fin.exists_succAbove_eq hj
  refine Or.inr ⟨a,b,h,fun eq => ne (ha.symm.trans ((congrArg q.1.succAbove eq).trans hb)),?_⟩
  ext z
  rcases z with ⟨⟨p,c⟩,s⟩
  simp [proj, emb, colC, ← ha, ← hb, ← hh]

theorem liftBase {q A} (base : ∀ D ∈ PHP 4 3, stable A D) :
    ∀ D ∈ PHP 5 4, stable (liftA q A) D := by
  rintro D (⟨i,rfl⟩ | ⟨i,k,j,hne,rfl⟩)
  · rcases rowRestrict q i with h | ⟨t,he⟩
    · exact hitStable h
    · apply projStable
      exact he ▸ base _ (Or.inl ⟨t,rfl⟩)
  · rcases colRestrict q i k j hne with h | ⟨a,b,t,ht,he⟩
    · exact hitStable h
    · apply projStable
      exact he ▸ base _ (Or.inr ⟨a,b,t,ht,rfl⟩)

def restrictRun (q : Big) (cs : List (Clause Big)) : List (Clause Small) :=
  (cs.filter (fun c => !hit q c)).map (proj q)

theorem projectAdmissible (q : Big) (A : Literal Small → Prop) (cs : List (Clause Big))
    (h : admissible (liftA q A) cs) : admissible A (restrictRun q cs) := by
  induction cs with
  | nil => trivial
  | cons C cs ih =>
    by_cases hh : hit q C = true
    · simpa [restrictRun,hh] using ih h.1
    · have miss : hit q C = false := by simpa using hh
      simp only [restrictRun,List.filter_cons,miss,Bool.not_false,
        ite_true,List.map_cons]
      refine ⟨ih h.1,?_⟩
      intro hs hd
      apply h.2 ?_ (projDead miss hd)
      intro D hD
      by_cases ht : hit q D = true
      · exact hitStable ht
      · apply projStable (hs _ ?_)
        exact List.mem_map.mpr ⟨D,by simp [hD,ht],rfl⟩

-- The lower bound used below is L_meta_9237.smallLength.
abbrev SmallerLowerBound : Prop :=
  ∀ {cs : List (Clause Small)}, semantic (PHP 4 3) cs →
    (∅ : Clause Small) ∈ cs → 5 ≤ cs.length

private theorem projectSemantic (q : Big) {cs : List (Clause Big)}
    (run : IsRUPRun (PHP 5 4) cs) : semantic (PHP 4 3) (restrictRun q cs) := by
  intro A ok base
  exact projectAdmissible q A cs (run_admissible run (liftCons ok) (liftBase base))

private theorem hit_eq_false_of_dead {q : Big} {C : Clause Big}
    (h : dead (fun l => fixed q l = true) C) : hit q C = false := by
  cases he : hit q C
  · rfl
  · obtain ⟨l, hl, ht⟩ := of_decide_eq_true he
    have hf := h l hl
    change fixed q (negLit l) = true at hf
    rw [fixedCons q l ht] at hf
    cases hf

private theorem proj_eq_empty_of_dead {q : Big} {C : Clause Big}
    (h : dead (fun l => fixed q l = true) C) : proj q C = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hf := h (emb q z) (Finset.mem_filter.mp hz).2
  change fixed q (negLit (emb q z)) = true at hf
  rw [embNeg, notFixed] at hf
  cases hf

theorem projection_length_of_dead (lowerSmall : SmallerLowerBound) {q : Big} {C : Clause Big} {cs : List (Clause Big)}
    (run : IsRUPRun (PHP 5 4) cs) (mem : C ∈ cs)
    (h : dead (fun l => fixed q l = true) C) : 5 ≤ (restrictRun q cs).length := by
  apply lowerSmall (projectSemantic q run)
  exact List.mem_map.mpr ⟨C, by simp [mem, hit_eq_false_of_dead h], proj_eq_empty_of_dead h⟩

theorem countHits_before_positive_unit (lowerSmall : SmallerLowerBound) {u : Big} {older : List (Clause Big)}
    (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older)) {q : Big}
    (kills : fixed q (u, false) = true) : older.countP (hit q) + 5 ≤ older.length + 1 := by
  have hd : dead (fun l => fixed q l = true) ({(u, true)} : Clause Big) := by
    intro l hl
    obtain rfl := Finset.mem_singleton.mp hl
    exact kills
  have lower := projection_length_of_dead lowerSmall run (List.mem_cons_self ..) hd
  simp only [restrictRun, List.length_map, List.filter_cons, hit_eq_false_of_dead hd,
    Bool.not_false, ite_true, List.length_cons] at lower
  have split := List.length_eq_countP_add_countP (hit q) (l := older)
  have eq : (fun a : Clause Big => decide (¬ hit q a = true)) = (fun c => !hit q c) := by
    funext c
    cases hit q c <;> rfl
  simp only [eq, List.countP_eq_length_filter] at split ⊢
  omega

-- Two specified positions can be set to false by a single placement.
private theorem outsidePair {n : Nat} (room : 2 < n) (a b : Fin n) :
    ∃ z : Fin n, z ≠ a ∧ z ≠ b := by
  have size : ({a,b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_two room
  obtain ⟨z,_,notmem⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  exact ⟨z,by simpa [not_or] using notmem⟩

private theorem negFixed {q v : Big} (ne : v ≠ q) (on : v.1 = q.1 ∨ v.2 = q.2) :
    fixed q (v,false) = true := by simp [fixed,ne,on]

private theorem falsePair (u v : Big) :
    ∃ q : Big, fixed q (u, false) = true ∧ fixed q (v, false) = true := by
  by_cases row : u.1 = v.1
  · obtain ⟨j,hu,hv⟩ := outsidePair (by decide) u.2 v.2
    refine ⟨(u.1,j), negFixed ?_ (Or.inl rfl), negFixed ?_ (Or.inl row.symm)⟩
    · exact fun h => hu (congrArg Prod.snd h).symm
    · exact fun h => hv (congrArg Prod.snd h).symm
  by_cases col : u.2 = v.2
  · obtain ⟨i,hu,hv⟩ := outsidePair (by decide) u.1 v.1
    refine ⟨(i,u.2),negFixed ?_ (Or.inr rfl),negFixed ?_ (Or.inr col.symm)⟩
    · exact fun h => hu (congrArg Prod.fst h).symm
    · exact fun h => hv (congrArg Prod.fst h).symm
  refine ⟨(u.1,v.2), negFixed ?_ (Or.inl rfl), negFixed ?_ (Or.inr rfl)⟩
  · intro h
    have same := congrArg (fun w : Big => w.2) h
    exact col same
  · intro h
    have same := congrArg (fun w : Big => w.1) h
    exact row same.symm

private theorem positiveDead {D : Clause Big} (small : D.card ≤ 2)
    (pos : ∀ l ∈ D, l.2 = true) : ∃ q : Big, dead (fun l => fixed q l = true) D := by
  by_cases empty : D.card = 0
  · rw [Finset.card_eq_zero.mp empty]
    exact ⟨(0, 0), by simp [dead]⟩
  by_cases one : D.card = 1
  · obtain ⟨⟨l, b⟩, rfl⟩ := Finset.card_eq_one.mp one
    have hb : b = true := pos (l, b) (by simp)
    obtain rfl := hb
    obtain ⟨q, hq, _⟩ := falsePair l l
    exact ⟨q, by simpa [dead, negLit] using hq⟩
  obtain ⟨⟨l, b⟩, ⟨k, c⟩, _, rfl⟩ := Finset.card_eq_two.mp (show D.card = 2 by omega)
  have hb : b = true := pos (l, b) (by simp)
  have hc : c = true := pos (k, c) (by simp)
  obtain rfl := hb
  obtain rfl := hc
  obtain ⟨q, hl, hk⟩ := falsePair l k
  refine ⟨q, ?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hl
  · obtain rfl := Finset.mem_singleton.mp hv
    exact hk

private theorem neg_ne_of_ne {u : Big} {l : Literal Big} (h : l ≠ (u, true)) :
    negLit l ≠ (u, false) := by
  rintro he
  rcases l with ⟨v, b⟩
  cases b
  · simp [negLit] at he
  · have eq : v = u := by simpa [negLit] using he
    exact h (congrArg (fun z => (z, true)) eq)

private theorem stable_of_three (u : Big) {D : Clause Big} (wide : 2 < D.card) :
    stable (fun l => l = (u,false)) D := by
  have two : 1 < (D.erase (u,true)).card := by
    by_cases h : (u,true) ∈ D
    · rw [Finset.card_erase_of_mem h]
      omega
    · rw [Finset.erase_eq_of_notMem h]
      omega
  obtain ⟨l,hl,k,hk,ne⟩ := Finset.one_lt_card.mp two
  exact Or.inr ⟨l,(Finset.mem_erase.mp hl).2,k,(Finset.mem_erase.mp hk).2,ne,
    neg_ne_of_ne (Finset.mem_erase.mp hl).1,neg_ne_of_ne (Finset.mem_erase.mp hk).1⟩

private theorem testBase (u : Big) : ∀ D ∈ PHP 5 4, stable (fun l => l = (u, false)) D := by
  rintro D (⟨i,rfl⟩ | ⟨i,k,j,ne,rfl⟩)
  · apply stable_of_three u
    change 2 < (rowC (n := 4) i).card
    have eq : (rowC (n := 4) i).card = 4 := by
      unfold rowC
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b h
        exact congrArg (fun l : Literal Big => l.1.2) h
    omega
  · have diff : (((i,j),false) : Literal Big) ≠ ((k,j),false) :=
      fun h => ne (congrArg (fun l : Literal Big => l.1.1) h)
    exact Or.inr ⟨((i,j),false),by simp,((k,j),false),by simp,diff,
      by simp [negLit],by simp [negLit]⟩

/-- Any learned positive unit occurs at step six or later, counting from one. -/
theorem positive_unit_after_five (lowerSmall : SmallerLowerBound) {u : Big} {older : List (Clause Big)}
    (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older)) : 6 ≤ older.length + 1 := by
  by_contra! bound
  have short : older.length ≤ 4 := by omega
  have prev : IsRUPRun (PHP 5 4) older := by cases run with | learn prev _ => exact prev
  have allPos (D : Clause Big) (mem : D ∈ older) (l : Literal Big) (hl : l ∈ D) :
      l.2 = true := by
    rcases l with ⟨v, b⟩
    cases b with
    | true => rfl
    | false =>
      obtain ⟨q, hu, hv⟩ := falsePair u v
      have hp := countHits_before_positive_unit lowerSmall run hu
      have hitD : hit q D = true := decide_eq_true ⟨(v, false), hl, hv⟩
      have pos : 0 < older.countP (hit q) :=
        List.countP_pos_iff.mpr ⟨D, mem, hitD⟩
      omega
  have wide (D : Clause Big) (mem : D ∈ older) : 2 < D.card := by
    by_contra! card
    obtain ⟨q, killed⟩ := positiveDead card (allPos D mem)
    have lower := projection_length_of_dead lowerSmall prev mem killed
    have upper : (restrictRun q older).length ≤ older.length := by
      simpa only [restrictRun, List.length_map] using
        (List.length_filter_le (l := older) (p := fun c => !hit q c))
    omega
  let A : Literal Big → Prop := fun l => l = (u, false)
  have ok : consistent A := by
    rintro l (rfl : l = (u, false))
    simp [A, negLit]
  have olds : ∀ D ∈ older, stable A D := fun D mem => stable_of_three u (wide D mem)
  have admiss := run_admissible run ok (testBase u)
  apply admiss.2 olds
  intro l hl
  obtain rfl := Finset.mem_singleton.mp hl
  rfl



open PEqualNP.ProofComplexity PEqualNP.Search

/-- When the sixth learned clause is the positive unit `u`, no earlier clause contains `¬u`. -/
theorem no_negative_target_before_sixth_positive_unit (lowerSmall : SmallerLowerBound)
    {u : Big} {older : List (Clause Big)} (size : older.length = 5)
    (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older)) :
    ∀ H ∈ older, negLit (u, true) ∉ H := by
  intro H inHistory negativeTarget
  change (u, false) ∈ H at negativeTarget
  have earlier : IsRUPRun (PHP 5 4) older := by
    cases run with | learn earlier _ => exact earlier
  have hitH (q : Big) (killU : fixed q (u, false) = true) : hit q H = true :=
    decide_eq_true ⟨(u, false), negativeTarget, killU⟩
  have otherPositive (D : Clause Big) (inEarlier : D ∈ older) (ne : D ≠ H)
      (l : Literal Big) (mem : l ∈ D) : l.2 = true := by
    obtain ⟨v, b⟩ := l
    cases b with
    | true => rfl
    | false =>
      obtain ⟨q, killU, killV⟩ := falsePair u v
      have hitD : hit q D = true := decide_eq_true ⟨(v, false), mem, killV⟩
      have first : H ∈ older.filter (hit q) := List.mem_filter.mpr ⟨inHistory, hitH q killU⟩
      have second : D ∈ older.filter (hit q) := List.mem_filter.mpr ⟨inEarlier, hitD⟩
      have positive := List.length_pos_of_mem first
      have quota := countHits_before_positive_unit lowerSmall run killU
      rw [List.countP_eq_length_filter, size] at quota
      obtain ⟨C, one⟩ := List.length_eq_one_iff.mp
        (show (older.filter (hit q)).length = 1 by omega)
      rw [one] at first second
      exact (ne ((List.mem_singleton.mp second).trans (List.mem_singleton.mp first).symm)).elim
  let A : Literal Big → Prop := fun l => l = (u, false)
  have ok : consistent A := by
    rintro l (rfl : l = (u, false))
    simp [A, negLit]
  have allStable : ∀ D ∈ older, stable A D := by
    intro D inEarlier
    by_cases same : D = H
    · subst D
      exact Or.inl ⟨(u, false), negativeTarget, rfl⟩
    have wide : 1 < (D.erase (u, true)).card := by
      by_contra! narrow
      obtain ⟨v, only⟩ : ∃ v : Big, ∀ l ∈ D.erase (u, true), l = (v, true) := by
        by_cases empty : (D.erase (u, true)).card = 0
        · exact ⟨u, by simp [Finset.card_eq_zero.mp empty]⟩
        obtain ⟨⟨v, b⟩, eq⟩ := Finset.card_eq_one.mp
          (show (D.erase (u, true)).card = 1 by omega)
        have mem : (v, b) ∈ D.erase (u, true) := by rw [eq]; simp
        have sign : b = true := otherPositive D inEarlier same (v, b) (Finset.mem_erase.mp mem).2
        subst b
        exact ⟨v, fun l hl => Finset.mem_singleton.mp (eq ▸ hl)⟩
      obtain ⟨q, killU, killV⟩ := falsePair u v
      have killed : dead (fun l => fixed q l = true) D := by
        intro l mem
        by_cases isTarget : l = (u, true)
        · simpa [isTarget, negLit] using killU
        · have eq := only l (Finset.mem_erase.mpr ⟨isTarget, mem⟩)
          simpa [eq, negLit] using killV
      have lower := projection_length_of_dead lowerSmall earlier inEarlier killed
      have drop : (restrictRun q older).length < older.length := by
        rw [restrictRun, List.length_map]
        exact List.length_filter_lt_length_iff_exists.mpr ⟨H, inHistory, by simp [hitH q killU]⟩
      omega
    obtain ⟨l, hl, k, hk, ne⟩ := Finset.one_lt_card.mp wide
    exact Or.inr ⟨l, (Finset.mem_erase.mp hl).2, k, (Finset.mem_erase.mp hk).2, ne,
      neg_ne_of_ne (Finset.mem_erase.mp hl).1, neg_ne_of_ne (Finset.mem_erase.mp hk).1⟩
  have admiss := run_admissible run ok (testBase u)
  apply admiss.2 allStable
  intro l hl
  obtain rfl := Finset.mem_singleton.mp hl
  rfl


/-- At step five, a negative unit has a projection onto the occupied target cell
that retains every older clause and refutes PHP(4,3). -/
theorem no_positive_target_before_fifth_negative_unit (lowerSmall : SmallerLowerBound)
    {u : Big} {older : List (Clause Big)} (size : older.length = 4)
    (run : IsRUPRun (PHP 5 4) ({(u, false)} :: older)) :
    ∀ D ∈ older, (u, true) ∉ D := by
  intro D present opposite
  have active : fixed u (u, true) = true := by simp [fixed]
  have deadUnit : dead (fun l => fixed u l = true) ({(u, false)} : Clause Big) := by
    intro l inside
    obtain rfl := Finset.mem_singleton.mp inside
    exact active
  have lower := projection_length_of_dead lowerSmall run (List.mem_cons_self ..) deadUnit
  have hitD : hit u D = true := decide_eq_true ⟨(u, true), opposite, active⟩
  have lose : (older.filter (fun c => !hit u c)).length < older.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨D, present, by simp [hitD]⟩
  simp only [restrictRun, List.length_map, List.filter_cons, hit_eq_false_of_dead deadUnit,
    Bool.not_false, ite_true, List.length_cons] at lower
  omega

end PnpResearch.Php54EarlyUnits

namespace PEqualNP.Outside.L_meta_9237

open PEqualNP.ProofComplexity PEqualNP.Search

variable {V : Type}

abbrev Small := Fin 4 × Fin 3

def stable (A : Literal V → Prop) (C : Clause V) : Prop :=
  (∃ l ∈ C, A l) ∨ ∃ l ∈ C, ∃ k ∈ C, l ≠ k ∧ ¬A (negLit l) ∧ ¬A (negLit k)

def dead (A : Literal V → Prop) (C : Clause V) : Prop :=
  ∀ l ∈ C, A (negLit l)

def consistent (A : Literal V → Prop) : Prop := ∀ l, A l → ¬A (negLit l)

def admissible (A : Literal V → Prop) : List (Clause V) → Prop
  | [] => True
  | C :: cs => admissible A cs ∧ ((∀ D ∈ cs, stable A D) → ¬dead A C)

def semantic {V : Type} (F : Set (Clause V)) (cs : List (Clause V)) : Prop :=
  ∀ A, consistent A → (∀ D ∈ F, stable A D) → admissible A cs

end PEqualNP.Outside.L_meta_9237

namespace PnpResearch.Php54EarlyUnits

open PEqualNP.ProofComplexity
private theorem compatibleAdmissible {V : Type} (A : Literal V → Prop) (cs : List (Clause V)) :
    admissible A cs → PEqualNP.Outside.L_meta_9237.admissible A cs := by
  induction cs with
  | nil => intro _; trivial
  | cons c cs ih =>
    intro run
    exact ⟨ih run.1, fun stable => run.2 stable⟩

theorem accepted_bound_signature_compatible
    (checked : ∀ {cs : List (Clause PEqualNP.Outside.L_meta_9237.Small)},
      PEqualNP.Outside.L_meta_9237.semantic (PHP 4 3) cs → ∅ ∈ cs → 5 ≤ cs.length) :
    SmallerLowerBound := by
  intro cs sem empty
  apply checked (cs := cs) ?_ empty
  intro A ok stable
  exact compatibleAdmissible A cs (sem A ok stable)

end PnpResearch.Php54EarlyUnits
