import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_3255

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
def lineTrigger {n : Nat} (j : Nat) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  {z | ∀ l : Fin n, l.val < j + 2 → z.2 l = true}

private theorem lineTrigger_zero {n : Nat} (hn : 2 ≤ n) :
    lineTrigger (n := n) 0 =
      {z | z.2 ⟨0, by omega⟩ = true} ∩ {z | z.2 ⟨1, by omega⟩ = true} := by
  ext z
  change (∀ l : Fin n, l.val < 0 + 2 → z.2 l = true) ↔
    z.2 ⟨0, by omega⟩ = true ∧ z.2 ⟨1, by omega⟩ = true
  constructor
  · intro h
    exact ⟨h ⟨0, by omega⟩ (by change 0 < 2; decide), h ⟨1, by omega⟩ (by change 1 < 2; decide)⟩
  · rintro ⟨h0, h1⟩ l hl
    have e : l.val = 0 ∨ l.val = 1 := by omega
    rcases e with e | e
    · rw [show l = ⟨0, by omega⟩ from Fin.ext e]
      exact h0
    · rw [show l = ⟨1, by omega⟩ from Fin.ext e]
      exact h1

private theorem lineTrigger_succ {n : Nat} (j : Nat) (hn : j + 2 < n) :
    lineTrigger (n := n) (j + 1) = lineTrigger j ∩ {z | z.2 ⟨j + 2, hn⟩ = true} := by
  ext z
  change (∀ l : Fin n, l.val < (j + 1) + 2 → z.2 l = true) ↔
    (∀ l : Fin n, l.val < j + 2 → z.2 l = true) ∧ z.2 ⟨j + 2, hn⟩ = true
  constructor
  · intro h
    exact ⟨fun l hl => h l (by omega), h ⟨j + 2, hn⟩ (by change j + 2 < j + 1 + 2; omega)⟩
  · rintro ⟨prev, newest⟩ l hl
    by_cases old : l.val < j + 2
    · exact prev l old
    · have e : l.val = j + 2 := by omega
      rw [show l = ⟨j + 2, hn⟩ from Fin.ext e]
      exact newest

theorem lineTrigger_recurrence {n q : Nat} (hn : q + 1 ≤ n)
    {W : Nat → Set ((Fin n → Bool) × (Fin n → Bool))}
    (hinput : ∀ p : Fin n, W p.val = {z | z.1 p = true} ∧ W (n + p.val) = {z | z.2 p = true})
    (hprefix : ∀ j < q, W (n + n + j) = lineTrigger j)
    (j : Nat) (hj : j < q) :
    ∃ a b : Nat, max a b < n + n + j ∧ W (n + n + j) ∈ [W a ∪ W b, W a, ∅, W a ∩ W b] := by
  cases j with
  | zero =>
    have wide : 2 ≤ n := by omega
    have left : W n = {z | z.2 (⟨0, by omega⟩ : Fin n) = true} := by
      simpa only [Nat.add_zero] using (hinput ⟨0, by omega⟩).2
    have right : W (n + 1) = {z | z.2 (⟨1, by omega⟩ : Fin n) = true} := (hinput ⟨1, by omega⟩).2
    have gate : W (n + n + 0) = W n ∩ W (n + 1) := by
      rw [hprefix 0 hj, lineTrigger_zero wide, left, right]
    exact ⟨n, n + 1, by omega, by simp only [gate, List.mem_cons, true_or, or_true]⟩
  | succ j =>
    have bound : j + 2 < n := by omega
    have next : W (n + (j + 2)) = {z | z.2 (⟨j + 2, bound⟩ : Fin n) = true} :=
      (hinput ⟨j + 2, bound⟩).2
    have gate : W (n + n + (j + 1)) = W (n + n + j) ∩ W (n + (j + 2)) := by
      rw [hprefix (j + 1) hj, lineTrigger_succ j bound, hprefix j (by omega), next]
    exact ⟨n + n + j, n + (j + 2), by omega, by simp only [gate, List.mem_cons, true_or, or_true]⟩

theorem lineTrigger_all_on {n : Nat} (j : Nat) :
    ((fun _ : Fin n => false), (fun _ : Fin n => true)) ∈ lineTrigger j :=
  fun _ _ => rfl

theorem lineTrigger_all_off {n : Nat} (hn : 0 < n) (j : Nat) :
    ((fun _ : Fin n => false), (fun _ : Fin n => false)) ∉ lineTrigger j := by
  intro h
  exact Bool.false_ne_true (h ⟨0, hn⟩ (by change 0 < j + 2; omega))

theorem lineTrigger_card_ge {n j : Nat} {z : (Fin n → Bool) × (Fin n → Bool)}
    (hn : j + 2 ≤ n) (h : z ∈ lineTrigger j) :
    j + 2 ≤ Fintype.card {l : Fin n // z.2 l = true} := by
  have all : AllSelectedLinesOn (j + 1) (Fin.append z.1 z.2) := by
    intro l hl
    rw [Fin.append_right]
    exact h l hl
  have bound := allSelectedLinesOn_card_ge (q := j + 1) hn all
  simpa only [Fintype.card_subtype, Fin.append_right] using bound

theorem lineTrigger_false_if_few {n q : Nat} (hq : 0 < q) (hn : q + 1 ≤ n)
    {z : (Fin n → Bool) × (Fin n → Bool)} (few : Fintype.card {l : Fin n // z.2 l = true} ≤ q) :
    z ∉ lineTrigger (q - 1) := by
  intro hit
  have bound := lineTrigger_card_ge (by omega) hit
  omega

theorem no_pure_rectangle {α β : Type*} {W : Nat → Set (α × β)} {i j k : Nat} {z0 z1 : α × β}
    (same : z0.1 = z1.1) (off : z0 ∉ W i) (on : z1 ∈ W k) {P : Set α}
    (rect : W i = P ×ˢ Set.univ) : W k ≠ W i ∩ W j := by
  intro eq
  have parents : z1 ∈ W i ∩ W j := eq ▸ on
  have left : z1 ∈ W i := parents.1
  rw [rect] at left
  apply off
  rw [rect]
  exact ⟨same.symm ▸ left.1, Set.mem_univ _⟩

end PEqualNP.Outside.L_meta_3255
