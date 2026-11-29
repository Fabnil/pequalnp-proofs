import DisjointAffineCompression

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145 (Menu Old)
open scoped BigOperators

def pairAt (n : Nat) : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm

def permRows (n : Nat) (r : Fin (n*n)) (i : Fin 3) : Fin n :=
  if i = 1 then (pairAt n r).2 else (pairAt n r).1

def fullMenu (n : Nat) : Menu n := fun _ => Finset.univ

theorem permRows_injective (n : Nat) : Function.Injective (permRows n) := by
  intro r u eq
  apply (pairAt n).injective
  apply Prod.ext
  · simpa [permRows] using congrFun eq (0 : Fin 3)
  · simpa [permRows] using congrFun eq (1 : Fin 3)

private theorem row_unique {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) (b : Fin 3) (i : Fin n) :
    ∃! r, r ∈ R ∧ permRows n r b = i := by
  have one : (R.filter (fun r => permRows n r b = i)).card = 1 := by
    simpa [fullMenu] using old b i
  simpa only [Finset.mem_filter] using Finset.card_eq_one_iff_existsUnique.mp one

private noncomputable def sourceRow {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) (i : Fin n) : Fin (n*n) :=
  Classical.choose (row_unique old 0 i).exists

private theorem source_spec {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) (i : Fin n) :
    sourceRow old i ∈ R ∧ (pairAt n (sourceRow old i)).1 = i := by
  have h := Classical.choose_spec (row_unique old 0 i).exists
  simpa [sourceRow,permRows] using h

private theorem source_eq {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) {r : Fin (n*n)} (hr : r ∈ R) :
    sourceRow old (pairAt n r).1 = r := by
  let i := (pairAt n r).1
  apply (row_unique old 0 i).unique
  · simpa [permRows] using source_spec old i
  · exact ⟨hr,by simp [permRows,i]⟩

private noncomputable def permOfRows {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => (pairAt n (sourceRow old i)).2) (by
    constructor
    · intro i j same
      have eq : sourceRow old i = sourceRow old j := (row_unique old 1
        (pairAt n (sourceRow old j)).2).unique
        ⟨(source_spec old i).1,by simpa [permRows] using same⟩
        ⟨(source_spec old j).1,by simp [permRows]⟩
      exact ((source_spec old i).2.symm.trans (congrArg (fun r => (pairAt n r).1) eq)).trans
        (source_spec old j).2
    · intro j
      obtain ⟨r,⟨hr,hj⟩,_⟩ := row_unique old 1 j
      refine ⟨(pairAt n r).1,?_⟩
      change (pairAt n (sourceRow old (pairAt n r).1)).2 = j
      rw [source_eq old hr]
      simpa [permRows] using hj)

private theorem mem_iff_pair {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) (r : Fin (n*n)) :
    r ∈ R ↔ (pairAt n r).2 = permOfRows old (pairAt n r).1 := by
  change r ∈ R ↔ (pairAt n r).2 = (pairAt n (sourceRow old (pairAt n r).1)).2
  constructor
  · intro hr
    rw [source_eq old hr]
  · intro h
    have spec := source_spec old (pairAt n r).1
    have eq : r = sourceRow old (pairAt n r).1 :=
      (pairAt n).injective (Prod.ext spec.2.symm h)
    exact eq.symm ▸ spec.1

private def rowIndex (n : Nat) (σ : Equiv.Perm (Fin n)) : Fin n ↪ Fin (n*n) :=
  ⟨fun i => (pairAt n).symm (i,σ i),
    fun _ _ eq => congrArg Prod.fst ((pairAt n).symm.injective eq)⟩

@[simp] private theorem pairAt_rowIndex (n : Nat) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    pairAt n (rowIndex n σ i) = (i,σ i) :=
  (pairAt n).apply_symm_apply _

def rowsOfPerm (n : Nat) (σ : Equiv.Perm (Fin n)) : Finset (Fin (n*n)) :=
  Finset.univ.map (rowIndex n σ)

theorem mem_rowsOfPerm (n : Nat) (σ : Equiv.Perm (Fin n)) (r : Fin (n*n)) :
    r ∈ rowsOfPerm n σ ↔ (pairAt n r).2 = σ (pairAt n r).1 := by
  unfold rowsOfPerm
  constructor
  · intro mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp mem
    simp
  · intro eq
    refine Finset.mem_map.mpr ⟨(pairAt n r).1,Finset.mem_univ _,?_⟩
    apply (pairAt n).injective
    rw [pairAt_rowIndex,← eq]

theorem rowsOfPerm_old (n : Nat) (σ : Equiv.Perm (Fin n)) :
    Old (permRows n) (fullMenu n) (rowsOfPerm n σ) := by
  intro b j
  simp only [fullMenu,Finset.mem_univ,ite_true]
  rw [Finset.card_eq_one_iff_existsUnique]
  let i := if b = 1 then σ.symm j else j
  refine ⟨rowIndex n σ i,?_ ,?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    by_cases hb : b = 1 <;> simp [permRows,i,hb]
  · intro r hr
    obtain ⟨mem,coord⟩ := Finset.mem_filter.mp hr
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp mem
    apply congrArg (rowIndex n σ)
    by_cases hb : b = 1
    · have e : σ a = j := by simpa [permRows,hb] using coord
      simpa [i,hb] using congrArg σ.symm e
    · simpa [permRows,i,hb] using coord

noncomputable def perm_row_equiv (n : Nat) :
    {R : Finset (Fin (n*n)) // Old (permRows n) (fullMenu n) R} ≃ Equiv.Perm (Fin n) where
  toFun R := permOfRows R.property
  invFun σ := ⟨rowsOfPerm n σ,rowsOfPerm_old n σ⟩
  left_inv := by
    rintro ⟨R,old⟩
    apply Subtype.ext
    ext r
    exact (mem_rowsOfPerm n (permOfRows old) r).trans (mem_iff_pair old r).symm
  right_inv := by
    intro σ
    apply Equiv.ext
    intro i
    have mem : rowIndex n σ i ∈ rowsOfPerm n σ :=
      Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have e := (mem_iff_pair (rowsOfPerm_old n σ) (rowIndex n σ i)).mp mem
    simpa using e.symm

@[simp] theorem perm_row_equiv_symm_val (n : Nat) (σ : Equiv.Perm (Fin n)) :
    ((perm_row_equiv n).symm σ).val = rowsOfPerm n σ := rfl

theorem perm_weight {n : Nat} {A : Type*} [CommMonoid A] (w : Fin n × Fin n → A)
    (R : Finset (Fin (n*n))) (old : Old (permRows n) (fullMenu n) R) :
    (∏ r ∈ R, w (pairAt n r)) = ∏ i, w (i,perm_row_equiv n ⟨R,old⟩ i) := by
  let σ := perm_row_equiv n ⟨R,old⟩
  have eq : rowsOfPerm n σ = R := congrArg Subtype.val ((perm_row_equiv n).left_inv ⟨R,old⟩)
  change (∏ r ∈ R, w (pairAt n r)) = ∏ i, w (i,σ i)
  rw [← eq,rowsOfPerm,Finset.prod_map]
  simp

end PEqualNP.ResolutionCover.SparseAssignment
