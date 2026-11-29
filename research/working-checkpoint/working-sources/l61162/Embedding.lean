namespace PEqualNP.Outside.L_meta_61162.Embedding

open Finset Donor.Co61155Model Donor.Co61155Cut Donor.Co61155Factor Donor.Co61155Exact

def inclusion (n t : ℕ) : Fin n ↪ Fin (n+t) where
  toFun := Fin.castLE (Nat.le_add_right n t)
  inj' := fun _ _ h => Fin.ext (congrArg (fun z : Fin (n+t) => z.val) h)

def block (n t : ℕ) : Shore (n+t) :=
  univ.map (inclusion n t)

def pairs (n t : ℕ) : Fin n × Fin n ↪ Fin (n+t) × Fin (n+t) :=
  (inclusion n t).prodMap (inclusion n t)

def lift {n : ℕ} (t : ℕ) (D : Board n) : Board (n+t) :=
  D.map (pairs n t)

def permitted {n : ℕ} (t : ℕ) (D : Board n) : Board (n+t) :=
  univ \ lift t D

theorem mem_block {n t : ℕ} {i : Fin (n+t)} : i ∈ block n t ↔ i.val < n := by
  constructor
  · intro h
    obtain ⟨a,_,eq⟩ := mem_map.mp h
    rw [← eq]
    exact a.isLt
  · intro h
    exact mem_map.mpr ⟨⟨i.val,h⟩,mem_univ _,Fin.ext rfl⟩

theorem card_block (n t : ℕ) : (block n t).card = n := by simp [block]

theorem card_lift {n : ℕ} (t : ℕ) (D : Board n) : (lift t D).card = D.card :=
  card_map _

theorem mem_lift {n t : ℕ} {D : Board n} {z : Fin (n+t) × Fin (n+t)} :
    z ∈ lift t D ↔ ∃ a ∈ D, z.1.val = a.1.val ∧ z.2.val = a.2.val := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := mem_map.mp h
    exact ⟨a,ha,congrArg (fun w => w.1.val) eq.symm,congrArg (fun w => w.2.val) eq.symm⟩
  · rintro ⟨a,ha,hx,hy⟩
    exact mem_map.mpr ⟨a,ha,Prod.ext (Fin.ext hx.symm) (Fin.ext hy.symm)⟩

theorem in_block {n : ℕ} (t : ℕ) (D : Board n) :
    lift t D ⊆ block n t ×ˢ block n t := by
  intro z h
  obtain ⟨a,ha,hx,hy⟩ := mem_lift.mp h
  exact mem_product.mpr ⟨mem_block.mpr (hx.symm ▸ a.1.isLt),mem_block.mpr (hy.symm ▸ a.2.isLt)⟩

theorem rook_lift {n : ℕ} (t : ℕ) {D : Board n} (hD : Base.Rook D) :
    Base.Rook (lift t D) := by
  intro x hx y hy hxy
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  have related : a.1 = b.1 ∨ a.2 = b.2 :=
    hxy.imp (fun h => (inclusion n t).injective h) (fun h => (inclusion n t).injective h)
  rw [hD _ ha _ hb related]

theorem lift_inj {n t : ℕ} : Function.Injective (lift (n := n) t) :=
  Finset.map_injective _

theorem rows_lift {n : ℕ} (t : ℕ) (D : Board n) :
    Base.rows (lift t D) = (Base.rows D).map (inclusion n t) := by
  ext x
  simp only [Base.rows,lift,mem_image,mem_map]
  constructor
  · rintro ⟨z,⟨a,ha,rfl⟩,hz⟩
    exact ⟨a.1,⟨a,ha,rfl⟩,hz⟩
  · rintro ⟨u,⟨a,ha,rfl⟩,hx⟩
    exact ⟨pairs n t a,⟨a,ha,rfl⟩,hx⟩

theorem cols_lift {n : ℕ} (t : ℕ) (D : Board n) :
    Base.cols (lift t D) = (Base.cols D).map (inclusion n t) := by
  ext x
  simp only [Base.cols,lift,mem_image,mem_map]
  constructor
  · rintro ⟨z,⟨a,ha,rfl⟩,hz⟩
    exact ⟨a.2,⟨a,ha,rfl⟩,hz⟩
  · rintro ⟨u,⟨a,ha,rfl⟩,hx⟩
    exact ⟨pairs n t a,⟨a,ha,rfl⟩,hx⟩

theorem projections_iff {n : ℕ} (t : ℕ) (D E : Board n) :
    (Base.rows (lift t D) = Base.rows (lift t E) ∧
      Base.cols (lift t D) = Base.cols (lift t E)) ↔
        (Base.rows D = Base.rows E ∧ Base.cols D = Base.cols E) := by
  rw [rows_lift,rows_lift,cols_lift,cols_lift]
  constructor
  · intro h
    exact ⟨Finset.map_injective _ h.1,Finset.map_injective _ h.2⟩
  · intro h
    rw [h.1,h.2]
    exact ⟨rfl,rfl⟩

theorem image_classical {α β : Type*} (f : α → β) (s : Finset α) (d : DecidableEq β) :
    @Finset.image α β d f s =
      @Finset.image α β (fun a b => Classical.propDecidable (a = b)) f s :=
  congrArg (fun dec => @Finset.image α β dec f s) (Subsingleton.elim _ _)

theorem entry_iff {n t : ℕ} (D : Board n) (Y : Board (n+t)) (i j : Fin (n+t)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (i,j) ∈ entries (permitted t D) Y (block n t) (block n t) ↔
      if i.val < n ∧ j.val < n then
        ∀ a ∈ D, i.val ≠ a.1.val ∨ j.val ≠ a.2.val
      else (i,j) ∈ Y := by
  classical
  have xy : (i,j) ∈ block n t ×ˢ block n t ↔ i.val < n ∧ j.val < n := by
    simp only [mem_product,mem_block]
  by_cases hin : i.val < n ∧ j.val < n
  · have hb := xy.mpr hin
    rw [ite_eq_left hin]
    have e : (i,j) ∈ entries (permitted t D) Y (block n t) (block n t) ↔ (i,j) ∉ lift t D := by
      simp [entries,permitted,hb]
    rw [e]
    constructor
    · intro no a ha
      by_cases eq : i.val = a.1.val
      · exact Or.inr (fun ej => no (mem_lift.mpr ⟨a,ha,eq,ej⟩))
      · exact Or.inl eq
    · intro h hz
      obtain ⟨a,ha,hi,hj⟩ := mem_lift.mp hz
      exact (h a ha).elim (fun no => no hi) (fun no => no hj)
  · have hb : (i,j) ∉ block n t ×ˢ block n t := fun h => hin (xy.mp h)
    rw [ite_eq_right hin]
    simp [entries,hb]

noncomputable def readCount {n : ℕ} (t M : ℕ) (D : Board n) (Y : Board (n+t)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ.filter (fun π : Equiv.Perm (Fin (n+t)) => ∀ i : Fin (n+t),
    if i.val < n ∧ (π i).val < n then
      ∀ a ∈ D, i.val ≠ a.1.val ∨ (π i).val ≠ a.2.val
    else (i,π i) ∈ Y)).card % M

theorem readCount_eq {n : ℕ} (t M : ℕ) (D : Board n) (Y : Board (n+t)) :
    readCount t M D Y = Observe.count (block n t) M (lift t D) Y := by
  let classicalDecider : ∀ P : Prop, Decidable P := Classical.propDecidable
  let X := entries (permitted t D) Y (block n t) (block n t)
  have same : (univ.filter (fun π : Equiv.Perm (Fin (n+t)) => ∀ i : Fin (n+t),
      if i.val < n ∧ (π i).val < n then
        ∀ a ∈ D, i.val ≠ a.1.val ∨ (π i).val ≠ a.2.val
      else (i,π i) ∈ Y)) = permSet X := by
    ext p
    rw [mem_filter,mem_permSet]
    simp only [mem_univ,true_and]
    constructor
    · intro h i
      exact (entry_iff D Y i (p i)).mpr (h i)
    · intro h i
      exact (entry_iff D Y i (p i)).mp (h i)
  unfold readCount
  rw [same,perm_count]
  rfl

end PEqualNP.Outside.L_meta_61162.Embedding
