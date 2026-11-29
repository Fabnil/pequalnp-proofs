import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_3253

private def gadgetPointWire {n : Nat} (p : Fin n) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  {xy | xy.1 p = true}

def supportGadget {n : Nat} (h : 5 ≤ n) (j : Fin 7) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  let A := gadgetPointWire (Fin.castLE h (0 : Fin 5))
  let B := gadgetPointWire (Fin.castLE h (1 : Fin 5))
  let C := gadgetPointWire (Fin.castLE h (2 : Fin 5))
  let D := gadgetPointWire (Fin.castLE h (3 : Fin 5))
  let E := gadgetPointWire (Fin.castLE h (4 : Fin 5))
  match j.val with
  | 0 => D ∪ A
  | 1 => (D ∪ A) ∪ B
  | 2 => ((D ∪ A) ∪ B) ∪ C
  | 3 => E ∪ A
  | 4 => (E ∪ A) ∪ B
  | 5 => ((E ∪ A) ∪ B) ∪ C
  | _ => (((D ∪ A) ∪ B) ∪ C) ∩ (((E ∪ A) ∪ B) ∪ C)

def gadgetPointSupport {n : Nat} (U : Set ((Fin n → Bool) × (Fin n → Bool))) : Set (Fin n) :=
  {p | ((fun i => decide (i = p)), fun _ => false) ∈ U}

def gadgetPointTriple {n : Nat} (h : 5 ≤ n) : Set (Fin n) :=
  {Fin.castLE h (0 : Fin 5), Fin.castLE h (1 : Fin 5), Fin.castLE h (2 : Fin 5)}

theorem supportGadget_recurrence {n : Nat} (h : 5 ≤ n)
    {W : Nat → Set ((Fin n → Bool) × (Fin n → Bool))}
    (hinput : ∀ p : Fin n, W p.val = {xy | xy.1 p = true} ∧ W (n + p.val) = {xy | xy.2 p = true})
    (hprefix : ∀ j : Fin 7, W (n + n + j.val) = supportGadget h j) (j : Fin 7) :
    ∃ a b : Nat, max a b < n + n + j.val ∧ W (n + n + j.val) ∈ [W a ∪ W b, W a, ∅, W a ∩ W b] := by
  have atInput (p : Fin 5) : W p.val = gadgetPointWire (Fin.castLE h p) :=
    (hinput (Fin.castLE h p)).1
  have at0 : W 0 = gadgetPointWire (Fin.castLE h (0 : Fin 5)) := atInput 0
  have at1 : W 1 = gadgetPointWire (Fin.castLE h (1 : Fin 5)) := atInput 1
  have at2 : W 2 = gadgetPointWire (Fin.castLE h (2 : Fin 5)) := atInput 2
  have at3 : W 3 = gadgetPointWire (Fin.castLE h (3 : Fin 5)) := atInput 3
  have at4 : W 4 = gadgetPointWire (Fin.castLE h (4 : Fin 5)) := atInput 4
  have out (i : Nat) (hi : i < 7) : W (n + n + i) = supportGadget h ⟨i, hi⟩ := hprefix ⟨i, hi⟩
  fin_cases j <;> dsimp only
  · refine ⟨3, 0, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 0 (by decide), at3, at0]
    rfl
  · refine ⟨n + n, 1, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 1 (by decide), show W (n + n) = supportGadget h 0 from hprefix 0, at1]
    rfl
  · refine ⟨n + n + 1, 2, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 2 (by decide), out 1 (by decide), at2]
    rfl
  · refine ⟨4, 0, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 3 (by decide), at4, at0]
    rfl
  · refine ⟨n + n + 3, 1, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 4 (by decide), out 3 (by decide), at1]
    rfl
  · refine ⟨n + n + 4, 2, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
    rw [out 5 (by decide), out 4 (by decide), at2]
    rfl
  · refine ⟨n + n + 2, n + n + 5, by omega, ?_⟩
    apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr ?_)))
    rw [out 6 (by decide), out 2 (by decide), out 5 (by decide)]
    rfl

theorem supportGadget_last_points {n : Nat} (h : 5 ≤ n) :
    gadgetPointSupport (supportGadget h 6) = gadgetPointTriple h := by
  have de : Fin.castLE h (3 : Fin 5) ≠ Fin.castLE h (4 : Fin 5) :=
    fun eq => (by decide : (3 : Fin 5) ≠ 4) (Fin.castLE_injective h eq)
  ext p
  simp only [supportGadget, gadgetPointSupport, gadgetPointWire, gadgetPointTriple, Set.mem_ofPred_eq,
    Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨((hd | ha) | hb) | hc, ((he | ha') | hb') | hc'⟩ <;> try tauto
    exact (de (hd.trans he.symm)).elim
  · tauto

private theorem supportGadget_internal_not_subset {n : Nat} (h : 5 ≤ n) (j : Fin 7)
    (early : j.val < 6) : ¬ gadgetPointSupport (supportGadget h j) ⊆ gadgetPointTriple h := by
  have hd : Fin.castLE h (3 : Fin 5) ∉ gadgetPointTriple h := by
    simp only [gadgetPointTriple, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.castLE_inj]
    decide
  have he : Fin.castLE h (4 : Fin 5) ∉ gadgetPointTriple h := by
    simp only [gadgetPointTriple, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.castLE_inj]
    decide
  fin_cases j
  · exact fun sub => hd (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · exact fun sub => hd (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · exact fun sub => hd (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · exact fun sub => he (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · exact fun sub => he (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · exact fun sub => he (sub (by simp [supportGadget, gadgetPointSupport, gadgetPointWire]))
  · change 6 < 6 at early
    exact (Nat.lt_irrefl _ early).elim

theorem supportGadget_prior_subsingleton {n : Nat} (h : 5 ≤ n)
    {W : Nat → Set ((Fin n → Bool) × (Fin n → Bool))}
    (hinput : ∀ p : Fin n, W p.val = {xy | xy.1 p = true} ∧ W (n + p.val) = {xy | xy.2 p = true})
    (hprefix : ∀ j : Fin 7, W (n + n + j.val) = supportGadget h j) {i : Nat} (hi : i < n + n + 6)
    (sub : gadgetPointSupport (W i) ⊆ gadgetPointTriple h) : (gadgetPointSupport (W i)).Subsingleton := by
  by_cases p : i < n
  · let a : Fin n := ⟨i, p⟩
    have e : gadgetPointSupport (W i) = {a} := by
      rw [show W i = {xy : (Fin n → Bool) × (Fin n → Bool) | xy.1 a = true} from (hinput a).1]
      ext x
      change (decide (a = x) = true) ↔ x = a
      rw [decide_eq_true_eq, eq_comm]
    rw [e]
    exact Set.subsingleton_singleton
  · by_cases l : i < n + n
    · let a : Fin n := ⟨i - n, by omega⟩
      have eq : i = n + a.val := by dsimp [a]; omega
      have e : gadgetPointSupport (W i) = ∅ := by
        rw [eq, (hinput a).2]
        ext x
        simp [gadgetPointSupport]
      rw [e]
      exact Set.subsingleton_empty
    · let j : Fin 7 := ⟨i - (n + n), by omega⟩
      have eq : i = n + n + j.val := by dsimp [j]; omega
      have early : j.val < 6 := by dsimp [j]; omega
      rw [eq, hprefix] at sub
      exact (supportGadget_internal_not_subset h j early sub).elim

theorem supportGadget_no_union {n : Nat} (h : 5 ≤ n)
    {W : Nat → Set ((Fin n → Bool) × (Fin n → Bool))}
    (hinput : ∀ p : Fin n, W p.val = {xy | xy.1 p = true} ∧ W (n + p.val) = {xy | xy.2 p = true})
    (hprefix : ∀ j : Fin 7, W (n + n + j.val) = supportGadget h j) :
    ¬ ∃ a < n + n + 6, ∃ b < n + n + 6,
      gadgetPointSupport (W (n + n + 6)) = gadgetPointSupport (W a) ∪ gadgetPointSupport (W b) := by
  rintro ⟨a, ha, b, hb, eq⟩
  have last : gadgetPointSupport (W (n + n + 6)) = gadgetPointTriple h := by
    rw [show W (n + n + 6) = supportGadget h 6 from hprefix 6, supportGadget_last_points]
  rw [last] at eq
  let A := gadgetPointSupport (W a)
  let B := gadgetPointSupport (W b)
  change gadgetPointTriple h = A ∪ B at eq
  have aSmall := supportGadget_prior_subsingleton h hinput hprefix ha (show A ⊆ _ by rw [eq]; exact Set.subset_union_left)
  have bSmall := supportGadget_prior_subsingleton h hinput hprefix hb (show B ⊆ _ by rw [eq]; exact Set.subset_union_right)
  let p := Fin.castLE h (0 : Fin 5)
  let q := Fin.castLE h (1 : Fin 5)
  let r := Fin.castLE h (2 : Fin 5)
  have hp : p ∈ A ∪ B := eq ▸ (by simp [gadgetPointTriple, p] : p ∈ gadgetPointTriple h)
  have hq : q ∈ A ∪ B := eq ▸ (by simp [gadgetPointTriple, q] : q ∈ gadgetPointTriple h)
  have hr : r ∈ A ∪ B := eq ▸ (by simp [gadgetPointTriple, r] : r ∈ gadgetPointTriple h)
  have pq : p ≠ q := fun e => (by decide : (0 : Fin 5) ≠ 1) (Fin.castLE_injective h e)
  have pr : p ≠ r := fun e => (by decide : (0 : Fin 5) ≠ 2) (Fin.castLE_injective h e)
  have qr : q ≠ r := fun e => (by decide : (1 : Fin 5) ≠ 2) (Fin.castLE_injective h e)
  have noPair {S : Set (Fin n)} (small : S.Subsingleton) {x y : Fin n} (ne : x ≠ y) :
      ¬ (x ∈ S ∧ y ∈ S) := fun both => ne (small both.1 both.2)
  have apq := noPair aSmall pq
  have apr := noPair aSmall pr
  have aqr := noPair aSmall qr
  have bpq := noPair bSmall pq
  have bpr := noPair bSmall pr
  have bqr := noPair bSmall qr
  change p ∈ A ∨ p ∈ B at hp
  change q ∈ A ∨ q ∈ B at hq
  change r ∈ A ∨ r ∈ B at hr
  tauto

theorem supportGadget_first_two {n : Nat} (h : 5 ≤ n)
    {W : Nat → Set ((Fin n → Bool) × (Fin n → Bool))}
    (hprefix : ∀ j : Fin 7, W (n + n + j.val) = supportGadget h j) :
    Fin.castLE h (0 : Fin 5) ≠ Fin.castLE h (1 : Fin 5) ∧
      Fin.castLE h (0 : Fin 5) ∈ gadgetPointSupport (W (n + n + 6)) ∧
      Fin.castLE h (1 : Fin 5) ∈ gadgetPointSupport (W (n + n + 6)) := by
  rw [show W (n + n + 6) = supportGadget h 6 from hprefix 6, supportGadget_last_points]
  refine ⟨fun e => (by decide : (0 : Fin 5) ≠ 1) (Fin.castLE_injective h e), ?_, ?_⟩ <;>
    simp [gadgetPointTriple]

end PEqualNP.Outside.L_meta_3253
