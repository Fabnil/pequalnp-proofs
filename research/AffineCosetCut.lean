import AffineContradiction
import CbEssentialSupport
import LayeredCutGraph

namespace PEqualNP.ResolutionCover.SliceComparator.AffineCosetCut

open scoped BigOperators
open PEqualNP.Outside.L_lib_823 (Cb)

abbrev F₂ := ZMod 2
abbrev Vector (n : ℕ) := Fin n → F₂

variable {n k : ℕ}

private def bit (x : Bool) : F₂ := if x then 1 else 0

private def asBool (x : F₂) : Bool := decide (x = 1)

@[simp] private theorem asBool_bit (x : Bool) : asBool (bit x) = x := by
  cases x <;> decide

@[simp] private theorem bit_asBool (x : F₂) : bit (asBool x) = x := by
  fin_cases x
  · change bit (asBool (0 : F₂)) = 0
    decide
  · change bit (asBool (1 : F₂)) = 1
    decide

private theorem bit_xor (x y : Bool) : bit (xor x y) = bit x + bit y := by
  cases x <;> cases y <;> decide

private def lift (v : Vector n) (a : F₂) : Vector (n+1) := Fin.lastCases a v

private def unitAt (j : Fin n) : Vector n := fun i => if j = i then 1 else 0

private def dot (a x : Vector n) : F₂ := ∑ j, a j * x j

private theorem dot_unitAt (x : Vector n) (j : Fin n) : dot (unitAt j) x = x j := by
  rw [dot, Finset.sum_eq_single j]
  · simp [unitAt]
  · intro i _ different
    simp [unitAt, Ne.symm different]
  · simp

private theorem dot_right_unitAt (x : Vector n) (j : Fin n) : dot x (unitAt j) = x j := by
  simpa only [dot, mul_comm] using dot_unitAt x j

variable (G : Fin k → Vector n) (t : Vector n)

/-- XOR with the target converts a codeword into its error vector. -/
def error (u : Vector k) : Vector n := fun j => t j + ∑ i, u i * G i j

noncomputable def errors (u : Vector k) : Finset (Fin n) := Finset.univ.filter (fun j => error G t u j ≠ 0)

noncomputable def readSet (u : Vector k) : Finset (Fin (n+1)) :=
  insert (Fin.last n) ((errors G t u).map Fin.castSuccEmb)

@[simp] theorem readSet_card (u : Vector k) : (readSet G t u).card = (errors G t u).card + 1 := by
  have outside : Fin.last n ∉ (errors G t u).map Fin.castSuccEmb := by
    intro h
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp h
    have wrong := congrArg Fin.val eq
    change j.val = n at wrong
    omega
  simp [readSet, Finset.card_insert_of_notMem outside]

/-- Homogenize the code with one extra coordinate to distinguish the target coset. -/
def rows : Fin (k+1) → Vector (n+1) :=
  Fin.lastCases (lift t 1) (fun i => lift (G i) 0)

/-- The negative space is the orthogonal complement of the augmented code. -/
def negative (x : Vector (n+1)) : Prop := ∀ i, dot (rows G t i) x = 0

/-- This checks the translate of the negative space by the last unit coordinate. -/
def positive (x : Vector (n+1)) : Prop :=
  ∀ i, dot (rows G t i) x = rows G t i (Fin.last n)

private theorem positive_unit : positive G t (unitAt (Fin.last n)) :=
  fun _i => dot_right_unitAt _ _

private theorem disjoint {x : Vector (n+1)} (a : positive G t x) (b : negative G t x) : False := by
  apply (one_ne_zero : (1 : F₂) ≠ 0)
  simpa [rows, lift] using (a (Fin.last k)).symm.trans (b (Fin.last k))

/-- Both edges check just the middle state, with no witnesses or padding. -/
noncomputable def graph : LayeredCutGraph (n+1) 2 := by
  classical
  exact ⟨fun _ => true, fun _ => true, fun i x y =>
    if i = 0 then decide (positive G t (bit ∘ y)) else decide (negative G t (bit ∘ x))⟩

theorem edge_zero_true_iff (x y : LayeredWord (n+1)) :
    (graph G t).edge 0 x y = true ↔ positive G t (bit ∘ y) := by
  simp [graph]

theorem edge_one_true_iff (x y : LayeredWord (n+1)) :
    (graph G t).edge 1 x y = true ↔ negative G t (bit ∘ x) := by
  simp [graph, show (1 : Fin 2) ≠ 0 by decide]

theorem safe : ¬ (graph G t).HasFullPath := by
  rintro ⟨path,h⟩
  exact disjoint G t ((edge_zero_true_iff G t _ _).mp (h.edges 0))
    ((edge_one_true_iff G t _ _).mp (h.edges 1))

def Separates (f : LayeredWord (n+1) → Bool) : Prop :=
  (∀ x, positive G t (bit ∘ x) → f x = true) ∧
  (∀ x, negative G t (bit ∘ x) → f x = false)

theorem middle_separates {c : Fin 3 → LayeredWord (n+1) → Bool}
    (cut : LayeredGraphCut (graph G t) c) : Separates G t (c 1) := by
  constructor
  · intro x yes
    have edge := (edge_zero_true_iff G t x x).mpr yes
    exact Bool.le_iff_imp.mp (cut.step (i:=0) edge) (cut.accepts x rfl)
  · intro x no
    have edge := (edge_one_true_iff G t x x).mpr no
    apply Bool.eq_false_of_not_eq_true
    intro accepted
    have reached := Bool.le_iff_imp.mp (cut.step (i:=1) edge) accepted
    exact Bool.false_ne_true ((cut.rejects x rfl).symm.trans reached)

def cutOf (f : LayeredWord (n+1) → Bool) (i : Fin 3) : LayeredWord (n+1) → Bool :=
  match i.val with
  | 0 => fun _ => true
  | 1 => f
  | _ => fun _ => false

theorem cutOf_valid {f : LayeredWord (n+1) → Bool} (sep : Separates G t f) :
    LayeredGraphCut (graph G t) (cutOf f) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro i x y passed
  fin_cases i
  · exact Bool.le_iff_imp.mpr (fun _ => sep.1 _ ((edge_zero_true_iff G t x y).mp passed))
  · exact le_of_eq (sep.2 _ ((edge_one_true_iff G t x y).mp passed))

def DependsOn (S : Finset (Fin n)) (f : LayeredWord n → Bool) : Prop :=
  ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y

private def normal (y : Vector (k+1)) : Vector (n+1) :=
  fun j => ∑ i, y i * rows G t i j

private theorem normal_last (y : Vector (k+1)) :
    normal G t y (Fin.last n) = y (Fin.last k) := by
  simp [normal, Fin.sum_univ_castSucc, rows, lift]

private theorem normal_first (y : Vector (k+1)) (last : y (Fin.last k) = 1) (j : Fin n) :
    normal G t y j.castSucc = error G t (fun i => y i.castSucc) j := by
  simp [normal, Fin.sum_univ_castSucc, rows, lift, last, error, add_comm]

/-- Fix the retained coordinates to their values in the last unit vector. -/
private def fixedRows (S : Finset (Fin (n+1))) :
    Fin (k+1) ⊕ {j // j ∈ S} → Vector (n+1) :=
  Sum.elim (rows G t) (fun j => unitAt j.val)

private def fixedRhs (S : Finset (Fin (n+1))) : Fin (k+1) ⊕ {j // j ∈ S} → F₂ :=
  Sum.elim (fun _ => 0) (fun j => unitAt j.val (Fin.last n))

private theorem fixed_inconsistent {S : Finset (Fin (n+1))} {f : LayeredWord (n+1) → Bool}
    (sep : Separates G t f) (depends : DependsOn S f) :
    ¬ ∃ x, ∀ r, dot (fixedRows G t S r) x = fixedRhs (k:=k) S r := by
  rintro ⟨x,h⟩
  have xneg : negative G t (bit ∘ asBool ∘ x) := by
    intro i
    simpa [Function.comp_def, fixedRows, fixedRhs] using h (.inl i)
  let e := unitAt (Fin.last n)
  have epos : positive G t (bit ∘ asBool ∘ e) := by
    simpa [Function.comp_def] using positive_unit G t
  have same : f (asBool ∘ x) = f (asBool ∘ e) := by
    apply depends
    intro j inS
    apply congrArg asBool
    simpa [fixedRows, fixedRhs, e, unitAt, eq_comm, dot_unitAt] using h (.inr ⟨j,inS⟩)
  exact Bool.false_ne_true ((sep.2 _ xneg).symm.trans (same.trans (sep.1 _ epos)))

/-- Every separating circuit read set contains the support of a nearest-codeword
candidate, together with the homogenizing coordinate. -/
theorem readSet_subset_of_separates {S : Finset (Fin (n+1))} {f : LayeredWord (n+1) → Bool}
    (sep : Separates G t f) (depends : DependsOn S f) : ∃ u, readSet G t u ⊆ S := by
  obtain ⟨y, linear, rhs⟩ :=
    (AffineParityCut.no_solution_iff (fixedRows G t S) (fixedRhs (k:=k) S)).mp
      (fixed_inconsistent G t sep depends)
  let a : Vector (k+1) := fun i => y (.inl i)
  have expose (j : Fin (n+1)) :
      normal G t a j + (∑ i : {i // i ∈ S}, y (.inr i) * unitAt i.val j) = 0 := by
    simpa only [Fintype.sum_sum_type, fixedRows, Sum.elim_inl, Sum.elim_inr, normal, a] using linear j
  have lastSum : (∑ i : {i // i ∈ S}, y (.inr i) * unitAt i.val (Fin.last n)) = 1 := by
    simpa [Fintype.sum_sum_type, fixedRhs] using rhs
  have lastNormal : normal G t a (Fin.last n) = 1 := by
    have h := expose (Fin.last n)
    rw [lastSum] at h
    have one : (1 : F₂) + 1 = 0 := by decide
    calc
      _ = normal G t a (Fin.last n) + 1 + 1 := by rw [add_assoc, one, add_zero]
      _ = 1 := by rw [h, zero_add]
  have zeroOutside (j : Fin (n+1)) (outside : j ∉ S) : normal G t a j = 0 := by
    have z (i : {i // i ∈ S}) : unitAt i.val j = 0 := by
      have ne : i.val ≠ j := fun eq => outside (eq ▸ i.property)
      simp [unitAt,ne]
    simpa [z] using expose j
  have last : a (Fin.last k) = 1 := (normal_last G t a).symm.trans lastNormal
  refine ⟨fun i => a i.castSucc, ?_⟩
  intro j mem
  by_contra out
  have h := zeroOutside j out
  rcases Finset.mem_insert.mp mem with eq | fin
  · rw [eq, lastNormal] at h
    exact one_ne_zero h
  · obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp fin
    rw [← eq, Fin.castSuccEmb_apply, normal_first G t a last] at h
    exact (Finset.mem_filter.mp hi).2 h

private theorem dot_normal (u : Vector (k+1)) (x : Vector (n+1)) :
    dot (normal G t u) x = ∑ i, u i * dot (rows G t i) x := by
  simp only [dot, normal, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem normal_lift (u : Vector k) :
    normal G t (lift u 1) = lift (error G t u) 1 := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [normal_last, lift]
  · simpa [lift] using
      (normal_first G t (lift u 1) (by simp [lift]) i)

private theorem eq_one_of_ne_zero (x : F₂) (nonzero : x ≠ 0) : x = 1 := by
  have hx := bit_asBool x
  cases equal : asBool x
  · rw [equal] at hx
    exact (nonzero (by simpa [bit] using hx.symm)).elim
  · rw [equal] at hx
    simpa [bit] using hx.symm

private def foldParity (l : List (Fin n)) (x : LayeredWord (n+1)) : Bool :=
  l.foldr (fun j rest => xor (x j.castSucc) rest) (x (Fin.last n))

private theorem bit_foldParity (l : List (Fin n)) (x : LayeredWord (n+1)) :
    bit (foldParity l x) = (l.map (fun j => bit (x j.castSucc))).sum + bit (x (Fin.last n)) := by
  induction l with
  | nil => simp [foldParity]
  | cons j rest ih =>
    change bit (xor (x j.castSucc) (foldParity rest x)) = _
    rw [bit_xor,ih]
    simp [add_assoc]

private theorem cb_foldParity (l : List (Fin n)) :
    Cb (Fin (n+1)) (4*l.length) (foldParity l) := by
  induction l with
  | nil => exact Cb.var (Fin.last n)
  | cons j rest ih =>
    apply ((Cb.var j.castSucc).xor ih).mono
    simp [Nat.mul_add]

noncomputable def parityLabel (u : Vector k) : LayeredWord (n+1) → Bool :=
  foldParity (errors G t u).toList

private theorem dot_errors (u : Vector k) (x : LayeredWord (n+1)) :
    dot (lift (error G t u) 1) (bit ∘ x) =
      (∑ j ∈ errors G t u, bit (x j.castSucc)) + bit (x (Fin.last n)) := by
  rw [dot, Fin.sum_univ_castSucc]
  simp only [Function.comp_apply, lift, Fin.lastCases_last, Fin.lastCases_castSucc, one_mul]
  congr 1
  rw [errors, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases z : error G t u j = 0
  · simp [z]
  · simp [eq_one_of_ne_zero _ z]

private theorem bit_parityLabel (u : Vector k) (x : LayeredWord (n+1)) :
    bit (parityLabel G t u x) = dot (lift (error G t u) 1) (bit ∘ x) := by
  rw [parityLabel, bit_foldParity, Finset.sum_map_toList, dot_errors]

theorem parityLabel_separates (u : Vector k) : Separates G t (parityLabel G t u) := by
  have combine (x : LayeredWord (n+1)) :
      bit (parityLabel G t u x) = ∑ i, lift u 1 i * dot (rows G t i) (bit ∘ x) := by
    rw [bit_parityLabel, ← normal_lift G t, dot_normal]
  constructor
  · intro x yes
    have parity := combine x
    have h (i : Fin (k+1)) :
        dot (rows G t i) (bit ∘ x) = rows G t i (Fin.last n) := yes i
    simp only [h] at parity
    change bit (parityLabel G t u x) = normal G t (lift u 1) (Fin.last n) at parity
    rw [normal_last, show lift u 1 (Fin.last k) = 1 by simp [lift]] at parity
    exact (asBool_bit _).symm.trans (show asBool (bit (parityLabel G t u x)) = true
      from (congrArg asBool parity).trans (by decide))
  · intro x no
    have parity := combine x
    have h (i : Fin (k+1)) : dot (rows G t i) (bit ∘ x) = 0 := no i
    simp [h] at parity
    exact (asBool_bit _).symm.trans (show asBool (bit (parityLabel G t u x)) = false
      from (congrArg asBool parity).trans (by decide))

theorem parityLabel_depends (u : Vector k) :
    DependsOn (readSet G t u) (parityLabel G t u) := by
  intro x y agree
  have last := agree (Fin.last n) (by simp [readSet])
  have same : bit (parityLabel G t u x) = bit (parityLabel G t u y) := by
    rw [bit_parityLabel,bit_parityLabel,dot_errors,dot_errors,last]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have present : j.castSucc ∈ readSet G t u := by
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
    rw [agree _ present]
  exact (asBool_bit _).symm.trans ((congrArg asBool same).trans (asBool_bit _))

/-- Characterize every possible read set, not just the minimum cardinality. -/
theorem exists_supported_cut_iff (S : Finset (Fin (n+1))) :
    (∃ c, LayeredGraphCut (graph G t) c ∧ DependsOn S (c 1)) ↔
      ∃ u, readSet G t u ⊆ S := by
  constructor
  · rintro ⟨c,valid,depends⟩
    exact readSet_subset_of_separates G t (middle_separates G t valid) depends
  · rintro ⟨u,kept⟩
    refine ⟨cutOf (parityLabel G t u), cutOf_valid G t (parityLabel_separates G t u), ?_⟩
    intro x y agree
    exact parityLabel_depends G t u x y (fun i hi => agree i (kept hi))

/-- The optimum read-set cardinality is exactly distance plus one. -/
theorem support_budget_iff (s : ℕ) :
    (∃ c S, LayeredGraphCut (graph G t) c ∧ DependsOn S (c 1) ∧ S.card ≤ s+1) ↔
      ∃ u, (errors G t u).card ≤ s := by
  constructor
  · rintro ⟨c,S,valid,depends,count⟩
    obtain ⟨u,inside⟩ := (exists_supported_cut_iff G t S).mp ⟨c,valid,depends⟩
    have small := (Finset.card_le_card inside).trans count
    exact ⟨u, Nat.le_of_succ_le_succ (by simpa only [readSet_card] using small)⟩
  · rintro ⟨u,small⟩
    let S := readSet G t u
    obtain ⟨c,valid,depends⟩ := (exists_supported_cut_iff G t S).mpr ⟨u, Finset.Subset.rfl⟩
    exact ⟨c,S,valid,depends, by simpa [S] using (Nat.succ_le_succ small)⟩

theorem distance_le_of_compiled {s : ℕ} {c : Fin 3 → LayeredWord (n+1) → Bool}
    (valid : LayeredGraphCut (graph G t) c) (compiled : Cb (Fin (n+1)) s (c 1)) :
    ∃ u, (errors G t u).card ≤ s := by
  obtain ⟨S,count,depends⟩ := cb_essential_support compiled
  exact (support_budget_iff G t s).mp ⟨c,S,valid,depends,count⟩

theorem compiled_cut_of_error (u : Vector k) :
    ∃ c, LayeredGraphCut (graph G t) c ∧
      ∀ i, Cb (Fin (n+1)) (max 1 (4*(errors G t u).card)) (c i) := by
  refine ⟨cutOf (parityLabel G t u), cutOf_valid G t (parityLabel_separates G t u), ?_⟩
  intro i
  fin_cases i
  · exact (Cb.const true).mono (le_max_left _ _)
  · have parity := cb_foldParity (errors G t u).toList
    rw [Finset.length_toList] at parity
    exact parity.mono (le_max_right _ _)
  · exact (Cb.const false).mono (le_max_left _ _)

end PEqualNP.ResolutionCover.SliceComparator.AffineCosetCut
