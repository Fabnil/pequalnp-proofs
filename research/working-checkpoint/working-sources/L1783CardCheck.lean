import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1783

def firstLinesInput (n q : Nat) : Fin (n + n) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun l => decide (l.val < q + 1))

theorem firstLinesInput_points (n q : Nat) (p : Fin n) :
    firstLinesInput n q (Fin.castAdd n p) = false := by
  simp [firstLinesInput]

theorem firstLinesInput_live {n q : Nat} (l : Fin n) :
    firstLinesInput n q (Fin.natAdd n l) = true ↔ l.val < q + 1 := by
  simp only [firstLinesInput, Fin.addCases_right, decide_eq_true_eq]

def AllSelectedLinesOn {n : Nat} (q : Nat) (x : Fin (n + n) → Bool) : Prop :=
  ∀ l : Fin n, l.val < q + 1 → x (Fin.natAdd n l) = true

theorem firstLinesInput_allOn (n q : Nat) : AllSelectedLinesOn q (firstLinesInput n q) :=
  fun l hl => (firstLinesInput_live l).2 hl

theorem allSelectedLinesOn_card_ge {n q : Nat} {x : Fin (n + n) → Bool}
    (h : q + 1 ≤ n) (hall : AllSelectedLinesOn q x) :
    q + 1 ≤ Fintype.card {l : Fin n // x (Fin.natAdd n l) = true} := by
  let f (i : Fin (q + 1)) : {l : Fin n // x (Fin.natAdd n l) = true} :=
    ⟨Fin.castLE h i, hall (Fin.castLE h i) i.isLt⟩
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.ext (congrArg (fun l => l.val.val) eq)
  simpa using Fintype.card_le_of_injective f inj

theorem firstLinesInput_card {n q : Nat} (h : q + 1 ≤ n) :
    Fintype.card {l : Fin n // firstLinesInput n q (Fin.natAdd n l) = true} = q + 1 := by
  let e : {l : Fin n // firstLinesInput n q (Fin.natAdd n l) = true} ≃ Fin (q + 1) :=
    { toFun := fun l => ⟨l.val.val, (firstLinesInput_live l.val).1 l.property⟩
      invFun := fun i => ⟨Fin.castLE h i, (firstLinesInput_live _).2 i.isLt⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl }
  simpa using Fintype.card_congr e

private theorem lineIndex_ne {n : Nat} {i l : Fin n} (hi : i ≠ l) :
    Fin.natAdd n i ≠ Fin.natAdd n l := by
  intro eq
  have he := congrArg Fin.val eq
  simp only [Fin.val_natAdd] at he
  exact hi (Fin.ext (Nat.add_left_cancel he))

theorem updateLiveLine_card_succ {n : Nat} (x : Fin (n + n) → Bool) (l : Fin n)
    (hl : x (Fin.natAdd n l) = true) :
    Fintype.card {i : Fin n // Function.update x (Fin.natAdd n l) false (Fin.natAdd n i) = true} + 1 =
      Fintype.card {i : Fin n // x (Fin.natAdd n i) = true} := by
  simp only [Fintype.card_subtype]
  let live := Finset.univ.filter (fun i : Fin n => x (Fin.natAdd n i) = true)
  have er : Finset.univ.filter (fun i : Fin n =>
      Function.update x (Fin.natAdd n l) false (Fin.natAdd n i) = true) = live.erase l := by
    ext i
    by_cases hi : i = l
    · subst i
      simp
    · simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Function.update_of_ne (lineIndex_ne hi)]
      exact ⟨fun h => ⟨hi, h⟩, And.right⟩
  rw [er]
  exact Finset.card_erase_add_one (by simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, hl])

theorem firstLinesInput_update_card {n q : Nat} (h : q + 1 ≤ n) (l : Fin n)
    (hl : firstLinesInput n q (Fin.natAdd n l) = true) :
    Fintype.card {i : Fin n //
      Function.update (firstLinesInput n q) (Fin.natAdd n l) false (Fin.natAdd n i) = true} = q := by
  exact Nat.add_right_cancel ((updateLiveLine_card_succ _ l hl).trans (firstLinesInput_card h))

theorem firstLinesInput_update_points (n q : Nat) (l p : Fin n) :
    Function.update (firstLinesInput n q) (Fin.natAdd n l) false (Fin.castAdd n p) = false := by
  have distinct : Fin.castAdd n p ≠ Fin.natAdd n l := by
    intro eq
    have he := congrArg Fin.val eq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at he
    have hp := p.isLt
    omega
  rw [Function.update_of_ne distinct, firstLinesInput_points]

def selectedLineAnd {n q : Nat} (h : q + 1 ≤ n) (x : Fin (n + n) → Bool) : Bool :=
  (List.finRange (q + 1)).all (fun l => x (Fin.natAdd n (Fin.castLE h l)))

theorem selectedLineAnd_iff {n q : Nat} (h : q + 1 ≤ n) (x : Fin (n + n) → Bool) :
    selectedLineAnd h x = true ↔ AllSelectedLinesOn q x := by
  rw [selectedLineAnd, List.all_eq_true]
  constructor
  · intro all l hl
    let i : Fin (q + 1) := ⟨l.val, hl⟩
    have same : Fin.castLE h i = l := Fin.ext rfl
    simpa only [same] using all i (List.mem_finRange i)
  · intro all i _
    exact all (Fin.castLE h i) i.isLt

theorem selectedLineAnd_card_ge {n q : Nat} (h : q + 1 ≤ n) {x : Fin (n + n) → Bool}
    (all : selectedLineAnd h x = true) :
    q + 1 ≤ Fintype.card {i : Fin n // x (Fin.natAdd n i) = true} :=
  allSelectedLinesOn_card_ge h ((selectedLineAnd_iff h x).1 all)

end PEqualNP.Outside.L_meta_1783
