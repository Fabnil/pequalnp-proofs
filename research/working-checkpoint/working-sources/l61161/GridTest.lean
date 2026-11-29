import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61161.Base

def Rook {n : Nat} (D : Finset (Fin n × Fin n)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b

def rows {n : Nat} (D : Finset (Fin n × Fin n)) : Finset (Fin n) := D.image Prod.fst

def cols {n : Nat} (D : Finset (Fin n × Fin n)) : Finset (Fin n) := D.image Prod.snd

def Off {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  z.1 ∈ rows D ∧ z.2 ∈ cols D ∧ z ∉ D

def Blank {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  z.1 ∉ rows D ∧ z.2 ∉ cols D

def mask {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  Off D z ∨ Blank D z

noncomputable def avoid (s k : Nat) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun π : Equiv.Perm (Fin s) =>
    ∀ i : Fin s, i.val < k → π i ≠ i)).card

noncomputable def raw {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π z.1 = z.2 ∧
    ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card

noncomputable def cofactor {n : Nat} (M : Nat) (D : Finset (Fin n × Fin n))
    (z : Fin n × Fin n) : Nat :=
  raw D z % M

end PEqualNP.Outside.L_meta_61161.Base
namespace PEqualNP.Outside.L_meta_61161.Grid

open Base

variable {n : Nat} {D E : Finset (Fin n × Fin n)}

theorem mem_rows {x : Fin n} : x ∈ rows D ↔ ∃ a ∈ D, a.1 = x := Finset.mem_image

theorem mem_cols {y : Fin n} : y ∈ cols D ↔ ∃ a ∈ D, a.2 = y := Finset.mem_image

theorem rows_card (hD : Rook D) : (rows D).card = D.card :=
  Finset.card_image_of_injOn (fun a ha b hb eq => hD a ha b hb (Or.inl eq))

theorem cols_card (hD : Rook D) : (cols D).card = D.card :=
  Finset.card_image_of_injOn (fun a ha b hb eq => hD a ha b hb (Or.inr eq))

theorem card_le (hD : Rook D) : D.card ≤ n := by
  simpa only [rows_card hD, Fintype.card_fin] using (rows D).card_le_univ

theorem row_of_mem {q : Fin n × Fin n} (hq : q ∈ D) : q.1 ∈ rows D :=
  mem_rows.2 ⟨q,hq,rfl⟩

theorem col_of_mem {q : Fin n × Fin n} (hq : q ∈ D) : q.2 ∈ cols D :=
  mem_cols.2 ⟨q,hq,rfl⟩

private theorem row_ne {q : Fin n × Fin n} {x : Fin n} (hD : Rook D)
    (hq : q ∈ D) (hx : q.1 = x) {p : Fin n × Fin n} (hp : p ∈ D) :
    p.1 ≠ x ↔ p ≠ q := by
  rw [ne_eq, ne_eq]
  exact not_congr ⟨fun h => hD p hp q hq (Or.inl (h.trans hx.symm)),
    fun h => (congrArg Prod.fst h).trans hx⟩

private theorem col_ne {q : Fin n × Fin n} {y : Fin n} (hD : Rook D)
    (hq : q ∈ D) (hy : q.2 = y) {p : Fin n × Fin n} (hp : p ∈ D) :
    p.2 ≠ y ↔ p ≠ q := by
  rw [ne_eq, ne_eq]
  exact not_congr ⟨fun h => hD p hp q hq (Or.inr (h.trans hy.symm)),
    fun h => (congrArg Prod.snd h).trans hy⟩

private theorem row_missing {x : Fin n} (h : x ∉ rows D) {p : Fin n × Fin n}
    (hp : p ∈ D) : p.1 ≠ x := fun he => h (mem_rows.2 ⟨p,hp,he⟩)

private theorem col_missing {y : Fin n} (h : y ∉ cols D) {p : Fin n × Fin n}
    (hp : p ∈ D) : p.2 ≠ y := fun he => h (mem_cols.2 ⟨p,hp,he⟩)

theorem off_card_ge (z : Fin n × Fin n) (h : Off D z) : 2 ≤ D.card := by
  obtain ⟨p,hp,pz⟩ := mem_rows.1 h.1
  obtain ⟨q,hq,qz⟩ := mem_cols.1 h.2.1
  have hpq : p ≠ q := by
    intro he
    have hz : p = z := Prod.ext pz ((congrArg Prod.snd he).trans qz)
    exact h.2.2 (hz ▸ hp)
  exact Finset.one_lt_card.mpr ⟨p,hp,q,hq,hpq⟩

theorem residual_card (hD : Rook D) (z : Fin n × Fin n) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (D.filter fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2).card =
      if Off D z then D.card-2 else if Blank D z then D.card else D.card-1 := by
  classical
  by_cases hit : z ∈ D
  · have nooff : ¬ Off D z := fun h => h.2.2 hit
    have noblank : ¬ Blank D z := fun h => h.1 (row_of_mem hit)
    rw [if_neg nooff, if_neg noblank, ← Finset.card_erase_of_mem hit]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases ha : a ∈ D
    · simp [ha,row_ne hD hit rfl ha,col_ne hD hit rfl ha]
    · simp [ha]
  · by_cases rx : z.1 ∈ rows D <;> by_cases cy : z.2 ∈ cols D
    · obtain ⟨p,hp,pz⟩ := mem_rows.1 rx
      obtain ⟨q,hq,qz⟩ := mem_cols.1 cy
      have hpq : q ≠ p := by
        intro he
        have hz : p = z := Prod.ext pz ((congrArg Prod.snd he.symm).trans qz)
        exact hit (hz ▸ hp)
      have hof : Off D z := ⟨rx,cy,hit⟩
      have erase2 : ((D.erase p).erase q).card = D.card-2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq,hq⟩),
          Finset.card_erase_of_mem hp]
        omega
      rw [if_pos hof,← erase2]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases ha : a ∈ D
      · simp only [ha,true_and,and_true,row_ne hD hp pz ha,col_ne hD hq qz ha]
        exact and_comm
      · simp [ha]
    · obtain ⟨p,hp,pz⟩ := mem_rows.1 rx
      have nooff : ¬ Off D z := fun h => cy h.2.1
      have noblank : ¬ Blank D z := fun h => h.1 rx
      rw [if_neg nooff,if_neg noblank,← Finset.card_erase_of_mem hp]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases ha : a ∈ D
      · simp [ha,row_ne hD hp pz ha,col_missing cy ha]
      · simp [ha]
    · obtain ⟨q,hq,qz⟩ := mem_cols.1 cy
      have nooff : ¬ Off D z := fun h => rx h.1
      have noblank : ¬ Blank D z := fun h => h.2 cy
      rw [if_neg nooff,if_neg noblank,← Finset.card_erase_of_mem hq]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases ha : a ∈ D
      · simp [ha,col_ne hD hq qz ha,row_missing rx ha]
      · simp [ha]
    · have nooff : ¬ Off D z := fun h => rx h.1
      have hblank : Blank D z := ⟨rx,cy⟩
      rw [if_neg nooff,if_pos hblank]
      congr 1
      ext a
      simp only [Finset.mem_filter]
      by_cases ha : a ∈ D
      · simp [ha,row_missing rx ha,col_missing cy ha]
      · simp [ha]


theorem off_rows (hD : Rook D) (hr : 2 ≤ D.card) (x : Fin n) :
    (∃ y, Off D (x,y)) ↔ x ∈ rows D := by
  refine ⟨fun ⟨_,h⟩ => h.1,?_⟩
  intro hx
  obtain ⟨p,hp,pz⟩ := mem_rows.1 hx
  have pos : 0 < ((cols D).erase p.2).card := by
    rw [Finset.card_erase_of_mem (col_of_mem hp),cols_card hD]
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
  obtain ⟨hne,hcy⟩ := Finset.mem_erase.mp hy
  refine ⟨y,hx,hcy,?_⟩
  intro hm
  exact hne (congrArg Prod.snd (hD (x,y) hm p hp (Or.inl pz.symm)))

theorem off_cols (hD : Rook D) (hr : 2 ≤ D.card) (y : Fin n) :
    (∃ x, Off D (x,y)) ↔ y ∈ cols D := by
  refine ⟨fun ⟨_,h⟩ => h.2.1,?_⟩
  intro hy
  obtain ⟨p,hp,pz⟩ := mem_cols.1 hy
  have pos : 0 < ((rows D).erase p.1).card := by
    rw [Finset.card_erase_of_mem (row_of_mem hp),rows_card hD]
    omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  obtain ⟨hne,hrx⟩ := Finset.mem_erase.mp hx
  refine ⟨x,hrx,hy,?_⟩
  intro hm
  exact hne (congrArg Prod.fst (hD (x,y) hm p hp (Or.inr pz.symm)))

theorem mem_iff (z : Fin n × Fin n) :
    z ∈ D ↔ z.1 ∈ rows D ∧ z.2 ∈ cols D ∧ ¬ Off D z := by
  classical
  refine ⟨fun hm => ⟨row_of_mem hm,col_of_mem hm,fun h => h.2.2 hm⟩,?_⟩
  rintro ⟨hr,hc,hn⟩
  by_contra hm
  exact hn ⟨hr,hc,hm⟩

theorem eq_of_off (hD : Rook D) (hE : Rook E) (hrD : 2 ≤ D.card) (hrE : 2 ≤ E.card)
    (h : ∀ z, Off D z ↔ Off E z) : D = E := by
  have rows_eq : rows D = rows E := by
    ext x
    rw [← off_rows hD hrD,← off_rows hE hrE]
    exact exists_congr (fun y => h (x,y))
  have cols_eq : cols D = cols E := by
    ext y
    rw [← off_cols hD hrD,← off_cols hE hrE]
    exact exists_congr (fun x => h (x,y))
  ext z
  rw [mem_iff (D:=D),mem_iff (D:=E),rows_eq,cols_eq,h z]

theorem row_exists (hD : Rook D) (hr : D.card < n) : ∃ x, x ∉ rows D := by
  classical
  by_contra! h
  have eq : rows D = Finset.univ := by
    ext x
    simp [h x]
  have he := congrArg Finset.card eq
  simp [rows_card hD] at he
  omega

theorem col_exists (hD : Rook D) (hr : D.card < n) : ∃ y, y ∉ cols D := by
  classical
  by_contra! h
  have eq : cols D = Finset.univ := by
    ext y
    simp [h y]
  have he := congrArg Finset.card eq
  simp [cols_card hD] at he
  omega

theorem blank_rows (hD : Rook D) (hr : D.card < n) (x : Fin n) :
    (∃ y, Blank D (x,y)) ↔ x ∉ rows D := by
  refine ⟨fun ⟨_,h⟩ => h.1,?_⟩
  intro hx
  obtain ⟨y,hy⟩ := col_exists hD hr
  exact ⟨y,hx,hy⟩

theorem blank_cols (hD : Rook D) (hr : D.card < n) (y : Fin n) :
    (∃ x, Blank D (x,y)) ↔ y ∉ cols D := by
  refine ⟨fun ⟨_,h⟩ => h.2,?_⟩
  intro hy
  obtain ⟨x,hx⟩ := row_exists hD hr
  exact ⟨x,hx,hy⟩

theorem projections_of_blank (hD : Rook D) (hE : Rook E) (hrD : D.card < n)
    (hrE : E.card < n) (he : ∀ z, Blank D z ↔ Blank E z) :
    rows D = rows E ∧ cols D = cols E := by
  classical
  constructor
  · ext x
    apply not_iff_not.mp
    rw [← blank_rows hD hrD, ← blank_rows hE hrE]
    exact exists_congr (fun y => he (x,y))
  · ext y
    apply not_iff_not.mp
    rw [← blank_cols hD hrD, ← blank_cols hE hrE]
    exact exists_congr (fun x => he (x,y))

theorem eq_singletons (hD : D.card = 1) (hE : E.card = 1) (he : rows D = rows E ∧ cols D = cols E) :
    D = E := by
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hD
  obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp hE
  have e1 : p.1 = q.1 := by simpa [rows] using he.1
  have e2 : p.2 = q.2 := by simpa [cols] using he.2
  rw [(Prod.ext e1 e2 : p = q)]

theorem full_projections (hD : Rook D) (h : D.card = n) :
    rows D = Finset.univ ∧ cols D = Finset.univ := by
  constructor
  · apply Finset.eq_univ_of_card
    rw [rows_card hD,h,Fintype.card_fin]
  · apply Finset.eq_univ_of_card
    rw [cols_card hD,h,Fintype.card_fin]

theorem eq_small (hn : n < 2) (h : D.card = E.card) : D = E := by
  by_cases hd : D.card = 0
  · rw [Finset.card_eq_zero.mp hd,Finset.card_eq_zero.mp (h.symm.trans hd)]
  have hex : D.Nonempty := Finset.card_pos.mp (by omega)
  have hey : E.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hex
  obtain ⟨b,hb⟩ := hey
  have all (p q : Fin n × Fin n) : p = q := by
    have hx := p.1.isLt
    have hy := p.2.isLt
    have hz := q.1.isLt
    have hw := q.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  ext p
  exact ⟨fun _ => (all b p) ▸ hb,fun _ => (all a p) ▸ ha⟩

end PEqualNP.Outside.L_meta_61161.Grid
