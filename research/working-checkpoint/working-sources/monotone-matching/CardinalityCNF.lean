import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PEqualNP.MonotoneMatching.Cardinality

variable {α : Type*} {n : Nat}

def Holds (Y : α → Bool) (F : List (List (α × Bool))) : Prop :=
  ∀ C ∈ F, ∃ x ∈ C, Y x.1 = x.2

def prefixCount (Y : α → Bool) (bit : Fin n → α) (i : Fin (n+1)) : Nat :=
  ∑ r : Fin i.val, if Y (bit ⟨r.val, by have := r.isLt; have := i.isLt; omega⟩) then 1 else 0

@[simp] theorem prefixCount_zero (Y : α → Bool) (bit : Fin n → α) :
    prefixCount Y bit 0 = 0 := by
  simp [prefixCount]

theorem prefixCount_succ (Y : α → Bool) (bit : Fin n → α) (i : Fin n) :
    prefixCount Y bit i.succ = prefixCount Y bit i.castSucc + (if Y (bit i) then 1 else 0) := by
  simp only [prefixCount, Fin.val_succ, Fin.val_castSucc, Fin.sum_univ_castSucc, Fin.val_last]

theorem prefixCount_last_eq_card (Y : α → Bool) (bit : Fin n → α) :
    prefixCount Y bit (Fin.last n) = ((Finset.univ : Finset (Fin n)).filter
      (fun i => Y (bit i) = true)).card := by
  unfold prefixCount
  exact Finset.sum_boole (fun i : Fin n => Y (bit i) = true) Finset.univ

private def recurrence (w a x b : α) : List (List (α × Bool)) :=
  [[(w,false),(a,true),(x,true)],
    [(w,false),(a,true),(b,true)],
    [(a,false),(w,true)],
    [(x,false),(b,false),(w,true)]]

theorem holds_cons (Y : α → Bool) (C : List (α × Bool)) (F : List (List (α × Bool))) :
    Holds Y (C :: F) ↔ (∃ x ∈ C, Y x.1 = x.2) ∧ Holds Y F := by
  exact ⟨fun h => ⟨h C (by simp),fun D hd => h D (by simp [hd])⟩,
    fun ⟨hc,hf⟩ D hd => (List.mem_cons.mp hd).elim (fun eq => eq.symm ▸ hc) (hf D)⟩

theorem literal_exists_cons (Y : α → Bool) (x : α × Bool) (C : List (α × Bool)) :
    (∃ y ∈ x :: C, Y y.1 = y.2) ↔ Y x.1 = x.2 ∨ ∃ y ∈ C, Y y.1 = y.2 := by
  constructor
  · rintro ⟨y,hy,ok⟩
    rcases List.mem_cons.mp hy with rfl | mem
    · exact Or.inl ok
    · exact Or.inr ⟨y,mem,ok⟩
  · rintro (ok | ⟨y,mem,ok⟩)
    · exact ⟨x,by simp,ok⟩
    · exact ⟨y,by simp [mem],ok⟩

private theorem holds_recurrence (Y : α → Bool) (w a x b : α) :
    Holds Y (recurrence w a x b) ↔ Y w = (Y a || (Y x && Y b)) := by
  simp only [recurrence, holds_cons, literal_exists_cons]
  cases hw : Y w <;> cases ha : Y a <;> cases hx : Y x <;> cases hb : Y b <;>
    simp_all [Holds]

private def cell (bit : Fin n → α) (state : Fin (n+1) → Fin (n+2) → α)
    (i : Fin n) (j : Fin (n+1)) : List (List (α × Bool)) :=
  recurrence (state i.succ j.succ) (state i.castSucc j.succ) (bit i)
    (state i.castSucc j.castSucc)

/-- The auxiliary states give all prefix thresholds. The last two units force exactly `k`. -/
def formula (bit : Fin n → α) (state : Fin (n+1) → Fin (n+2) → α) (k : Fin (n+1)) :
    List (List (α × Bool)) :=
  (List.ofFn fun i : Fin (n+1) => [(state i 0,true)]) ++
  (List.ofFn fun j : Fin (n+1) => [(state 0 j.succ,false)]) ++
  (List.ofFn fun i : Fin n => (List.ofFn fun j : Fin (n+1) => cell bit state i j).flatten).flatten ++
  [[(state (Fin.last n) k.castSucc,true)],[(state (Fin.last n) k.succ,false)]]

theorem holds_append (Y : α → Bool) (F G : List (List (α × Bool))) :
    Holds Y (F ++ G) ↔ Holds Y F ∧ Holds Y G := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨f,g⟩ c hc
    exact (List.mem_append.mp hc).elim (f c) (g c)

private theorem holds_unit_vec (Y : α → Bool) {d : Nat} (xs : Fin d → α) (b : Bool) :
    Holds Y (List.ofFn fun i => [(xs i,b)]) ↔ ∀ i, Y (xs i) = b := by
  constructor
  · intro hs i
    have h := hs _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simpa using h
  · intro hs c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨(xs i,b),by simp,hs i⟩

private theorem holds_flatten_vec (Y : α → Bool) {d : Nat} (Fs : Fin d → List (List (α × Bool))) :
    Holds Y (List.ofFn Fs).flatten ↔ ∀ i, Holds Y (Fs i) := by
  constructor
  · intro h i c hc
    exact h c (List.mem_flatten.mpr ⟨Fs i,List.mem_ofFn.mpr ⟨i,rfl⟩,hc⟩)
  · intro h c hc
    obtain ⟨F,hF,mem⟩ := List.mem_flatten.mp hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF
    exact h i c mem

theorem holds_constraints (Y : α → Bool) (bit : Fin n → α)
    (state : Fin (n+1) → Fin (n+2) → α) (k : Fin (n+1)) :
    Holds Y (formula bit state k) ↔
      (∀ i, Y (state i 0) = true) ∧
      (∀ j : Fin (n+1), Y (state 0 j.succ) = false) ∧
      (∀ (i : Fin n) (j : Fin (n+1)),
        Y (state i.succ j.succ) =
          (Y (state i.castSucc j.succ) || (Y (bit i) && Y (state i.castSucc j.castSucc)))) ∧
      Y (state (Fin.last n) k.castSucc) = true ∧ Y (state (Fin.last n) k.succ) = false := by
  have last : Holds Y [[(state (Fin.last n) k.castSucc,true)],[(state (Fin.last n) k.succ,false)]] ↔
      Y (state (Fin.last n) k.castSucc) = true ∧ Y (state (Fin.last n) k.succ) = false := by
    simp [Holds]
  simp only [formula, holds_append, holds_unit_vec, holds_flatten_vec, cell, holds_recurrence,
    last, and_assoc]

private theorem threshold_succ (c j : Nat) (b : Bool) :
    decide (j+1 ≤ c+(if b then 1 else 0)) =
      (decide (j+1 ≤ c) || (b && decide (j ≤ c))) := by
  cases b with
  | false => simp
  | true =>
    apply Bool.eq_iff_iff.mpr
    simp only [ite_true, Bool.true_and, Bool.or_eq_true_iff, decide_eq_true_eq]
    omega

theorem holds_iff (Y : α → Bool) (bit : Fin n → α)
    (state : Fin (n+1) → Fin (n+2) → α) (k : Fin (n+1)) :
    Holds Y (formula bit state k) ↔ prefixCount Y bit (Fin.last n) = k.val ∧
      ∀ i j, Y (state i j) = decide (j.val ≤ prefixCount Y bit i) := by
  rw [holds_constraints]
  constructor
  · rintro ⟨zero,initial,step,hit,next⟩
    have states : ∀ i j, Y (state i j) = decide (j.val ≤ prefixCount Y bit i) := by
      intro i
      induction i using Fin.induction with
      | zero =>
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using zero 0
        · simpa using initial j
      | succ i ih =>
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using zero i.succ
        · rw [step i j, ih j.succ, ih j.castSucc, prefixCount_succ]
          exact (threshold_succ (prefixCount Y bit i.castSucc) j.val (Y (bit i))).symm
    rw [states] at hit next
    have lower : k.val ≤ prefixCount Y bit (Fin.last n) := of_decide_eq_true hit
    have upper : ¬ k.val+1 ≤ prefixCount Y bit (Fin.last n) := of_decide_eq_false next
    exact ⟨by omega,states⟩
  · rintro ⟨exactCount,states⟩
    simp_rw [states]
    refine ⟨fun i => by simp,fun j => by simp,fun i j => ?_,by simp [exactCount]⟩
    rw [prefixCount_succ]
    exact threshold_succ (prefixCount Y bit i.castSucc) j.val (Y (bit i))

def literalCount (F : List (List (α × Bool))) : Nat := (F.map List.length).sum

@[simp] theorem literalCount_append (F G : List (List (α × Bool))) :
    literalCount (F ++ G) = literalCount F + literalCount G := by
  simp [literalCount]

private theorem literalCount_flatten (Fs : List (List (List (α × Bool)))) :
    literalCount Fs.flatten = (Fs.map literalCount).sum := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
    change literalCount (F ++ Fs.flatten) = literalCount F + (Fs.map literalCount).sum
    rw [literalCount_append,ih]

private theorem literalCount_flatten_vec {d c : Nat} (Fs : Fin d → List (List (α × Bool)))
    (h : ∀ i, literalCount (Fs i) = c) : literalCount (List.ofFn Fs).flatten = d*c := by
  rw [literalCount_flatten, List.map_ofFn, show literalCount ∘ Fs = (fun _ => c)
    from funext h, List.ofFn_const, List.sum_replicate_nat]

private theorem literalCount_unit_vec {d : Nat} (xs : Fin d → α) (b : Bool) :
    literalCount (List.ofFn fun i => [(xs i,b)]) = d := by
  unfold literalCount
  rw [List.map_ofFn]
  change (List.ofFn fun _ : Fin d => 1).sum = d
  simp only [List.ofFn_const, List.sum_replicate_nat, Nat.mul_one]

theorem literal_count_eq (bit : Fin n → α) (state : Fin (n+1) → Fin (n+2) → α)
    (k : Fin (n+1)) : literalCount (formula bit state k) = (n+1)+(n+1)+11*n*(n+1)+2 := by
  have all : literalCount
      (List.ofFn fun i : Fin n => (List.ofFn fun j : Fin (n+1) => cell bit state i j).flatten).flatten =
      n*((n+1)*11) :=
    literalCount_flatten_vec _ (fun i => literalCount_flatten_vec _ (fun _ => rfl))
  simp only [formula, literalCount_append, literalCount_unit_vec, all]
  change (n+1)+(n+1)+n*((n+1)*11)+2 = (n+1)+(n+1)+11*n*(n+1)+2
  rw [show n*((n+1)*11) = 11*n*(n+1) by ac_rfl]

theorem literal_count_le (bit : Fin n → α) (state : Fin (n+1) → Fin (n+2) → α)
    (k : Fin (n+1)) : literalCount (formula bit state k) ≤ 20*(n+1)^2 := by
  rw [literal_count_eq]
  have linear : n+1 ≤ (n+1)^2 := by
    have one : 1 ≤ n+1 := Nat.succ_pos n
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right (n+1) one
  have quad : 11*n*(n+1) ≤ 11*(n+1)^2 := by
    rw [Nat.mul_assoc, pow_two]
    exact Nat.mul_le_mul_left 11 (Nat.mul_le_mul_right (n+1) (Nat.le_succ n))
  omega

end PEqualNP.MonotoneMatching.Cardinality
