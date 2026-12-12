import GreedyCircuitAddress

namespace IdempotentCutAddresses

open SparseWordAddresses

abbrev Q := Fin 3

def map011 : Q → Q := ![0, 1, 1]
def map022 : Q → Q := ![0, 2, 2]
def map002 : Q → Q := ![0, 0, 2]
def map112 : Q → Q := ![1, 1, 2]

def Alphabet (f : Q → Q) : Prop :=
  f = map011 ∨ f = map022 ∨ f = map002

theorem alphabet_properties (f : Q → Q) (hf : Alphabet f) :
    Monotone f ∧ (∀ x, f (f x) = f x) ∧ rank f = 2 ∧ f 0 = 0 := by
  rcases hf with rfl | rfl | rfl <;>
    change (∀ x y, x ≤ y → _ ≤ _) ∧ _ <;> decide

theorem four_idempotents :
    ∀ f : Q → Q,
      (∀ x y, x ≤ y → f x ≤ f y) → (∀ x, f (f x) = f x) → rank f = 2 →
      f = map011 ∨ f = map022 ∨ f = map002 ∨ f = map112 := by decide

/-- These pairs account for all cases with neither common image nor common kernel. -/
theorem forbidden_adjacencies :
    rank (map112 ∘ map011) = 1 ∧ rank (map011 ∘ map112) = 1 ∧
      rank (map002 ∘ map011) = 1 ∧ rank (map022 ∘ map112) = 1 := by decide

def upperAt (b : Bool) : Q := if b then 1 else 2

def check (b : Bool) : Q → Q := if b then map011 else map002
def move (b : Bool) : Q → Q := if b then map011 else map022

def layers (a : Bool) : List Bool → List (Q → Q)
  | [] => [check a]
  | b :: bs => check a :: move b :: layers b bs

@[simp] theorem check_fixes_upper (a : Bool) : check a (upperAt a) = upperAt a := by
  cases a <;> decide

@[simp] theorem move_upper (a b : Bool) : move b (upperAt a) = upperAt b := by
  cases a <;> cases b <;> decide

theorem check_rejects_middle : check false 1 = 0 := by decide

theorem layers_length (a : Bool) (bs : List Bool) : (layers a bs).length = 2 * bs.length + 1 := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [layers, ih]; omega

theorem layers_alphabet (a : Bool) (bs : List Bool) : ∀ f ∈ layers a bs, Alphabet f := by
  have hcheck (a : Bool) : Alphabet (check a) := by cases a <;> simp [Alphabet, check]
  have hmove (b : Bool) : Alphabet (move b) := by cases b <;> simp [Alphabet, move]
  induction bs generalizing a with
  | nil =>
    intro f h
    simp [layers] at h
    simpa [h] using hcheck a
  | cons b bs ih =>
    intro f hf
    simp only [layers, List.mem_cons] at hf
    rcases hf with rfl | rfl | hf
    · exact hcheck a
    · exact hmove b
    · exact ih b f hf

theorem run_layers_upper (a : Bool) (bs : List Bool) :
    run (layers a bs) (upperAt a) = upperAt (finalBit a bs) := by
  induction bs generalizing a with
  | nil => simp [layers, run, finalBit]
  | cons b bs ih => simpa [layers, finalBit] using ih b

theorem run_append (a b : List (Q → Q)) (q : Q) : run (a ++ b) q = run b (run a q) := by
  simp [run, List.foldl_append]

theorem run_zero (xs : List (Q → Q)) (z : ∀ f ∈ xs, f 0 = 0) : run xs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    simpa [z f (by simp)] using ih (fun g hg => z g (by simp [hg]))

theorem slice_rank (a : Bool) (bs : List Bool) (i k : ℕ)
    (hi : i < (layers a bs).length) (hk : 0 < k) :
    rank (run (((layers a bs).drop i).take k)) = 2 := by
  let w := layers a bs
  let p := w.take i
  let m := (w.drop i).take k
  let s := (w.drop i).drop k
  have hms : m ++ s = w.drop i := List.take_append_drop k _
  have hw : p ++ (m ++ s) = w := by rw [hms]; exact List.take_append_drop i _
  have hmf {f : Q → Q} (hf : f ∈ m) : Alphabet f := by
    apply layers_alphabet a bs
    change f ∈ w
    rw [← hw]
    simp [hf]
  have hs0 : run s 0 = 0 := run_zero _ (by
    intro f hf
    apply (alphabet_properties f (layers_alphabet a bs f ?_)).2.2.2
    change f ∈ w
    rw [← hw]
    simp [hf])
  have hm0 : run m 0 = 0 := run_zero _ (fun f hf => (alphabet_properties f (hmf hf)).2.2.2)
  let r := run p (upperAt a)
  have hmNonzero : run m r ≠ 0 := by
    intro h
    have hu := run_layers_upper a bs
    change run w (upperAt a) = _ at hu
    rw [← hw, run_append, run_append] at hu
    change run s (run m r) = _ at hu
    rw [h, hs0] at hu
    have hne : ∀ b : Bool, (0 : Q) ≠ upperAt b := by decide
    exact hne _ hu
  have hpartial : {0, run m r} ⊆ Finset.univ.image (run m) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Finset.mem_image.mpr ⟨0, by simp, hm0⟩
    · have eq := Finset.mem_singleton.mp hq
      rw [eq]
      exact Finset.mem_image.mpr ⟨r, by simp, rfl⟩
  have hlow : 2 ≤ rank (run m) := by
    simpa [rank, Ne.symm hmNonzero] using Finset.card_le_card hpartial
  have hnotEmpty : m ≠ [] := by
    have len : m.length = min k (w.length - i) := by simp [m]
    intro eq
    rw [eq, List.length_nil] at len
    change i < w.length at hi
    omega
  have hhigh : rank (run m) ≤ 2 := by
    cases hm : m with
    | nil => exact False.elim (hnotEmpty hm)
    | cons f fs =>
      have hal : Alphabet f := hmf (by simp [hm])
      have heq : run (f :: fs) = run fs ∘ f := rfl
      rw [heq, rank, ← Finset.image_image]
      exact Finset.card_image_le.trans_eq (alphabet_properties f hal).2.2.1
  exact le_antisymm hhigh hlow

theorem zero_excluded (C : ℕ → Q → Prop) (t : ℕ) (xs : List (Q → Q))
    (closed : Coherent C t xs) (fixes : ∀ f ∈ xs, f 0 = 0)
    (finish : ¬ C (t + xs.length) 0) : ¬ C t 0 := by
  induction xs generalizing t with
  | nil => simpa using finish
  | cons f fs ih =>
    intro hin
    have hz := fixes f (by simp)
    have hfinish : ¬ C (t + 1 + fs.length) 0 := by
      simpa [Nat.add_assoc, Nat.add_comm 1] using finish
    exact ih (t + 1) closed.2 (fun g hg => fixes g (by simp [hg])) hfinish
      (by simpa [hz] using closed.1 0 hin)

theorem forced_label (C : ℕ → Q → Prop) (t i : ℕ) (a : Bool) (bs : List Bool)
    (valid : i < bs.length + 1)
    (closed : Coherent C t (layers a bs)) (start : C t (upperAt a))
    (finish : ¬ C (t + (layers a bs).length) 0) :
    C (t + 2 * i) 1 ↔ (a :: bs)[i]? = some true := by
  induction bs generalizing t i a with
  | nil =>
    have hi : i = 0 := by simpa using valid
    subst i
    cases a
    · have hnot : ¬ C t 1 := by
        intro hit
        apply finish
        simpa [layers, check_rejects_middle] using closed.1 1 hit
      simpa using hnot
    · simpa [upperAt] using start
  | cons b bs ih =>
    cases i with
    | zero =>
      cases a
      · have hzero : ¬ C (t + 1) 0 := zero_excluded C (t + 1) (move b :: layers b bs)
          closed.2 (by
            intro f hf
            have hm : f ∈ layers false (b :: bs) := by
              change f ∈ check false :: move b :: layers b bs
              exact List.mem_cons_of_mem _ hf
            exact (alphabet_properties f (layers_alphabet false (b :: bs) f hm)).2.2.2) (by
            simpa [layers, Nat.add_assoc, Nat.add_comm 1] using finish)
        have hnot : ¬ C t 1 := by
          intro hit
          exact hzero (by simpa only [check_rejects_middle] using closed.1 1 hit)
        simpa using hnot
      · simpa [upperAt] using start
    | succ i =>
      have hstart : C (t + 1 + 1) (upperAt b) := by
        simpa only [move_upper] using closed.2.1 (upperAt a)
          (by simpa only [check_fixes_upper] using closed.1 (upperAt a) start)
      have hfinish : ¬ C (t + 1 + 1 + (layers b bs).length) 0 := by
        have eq : t + 1 + 1 + (layers b bs).length = t + (layers a (b :: bs)).length := by
          simp only [layers, List.length_cons]
          omega
        rw [eq]
        exact finish
      have hv : i < bs.length + 1 := by simp at valid; omega
      have hcut := ih (t + 1 + 1) i b hv closed.2.2 hstart hfinish
      have index : t + 1 + 1 + 2 * i = t + 2 * (i + 1) := by omega
      rw [index] at hcut
      exact hcut


/-- A single three-letter word serves all initial register contents. -/
theorem register_cut (network : GreedyCircuitAddress.Network) (n : ℕ) :
    ∃ w : List (Q → Q),
      (∀ f ∈ w, Alphabet f) ∧
      w.length + 1 = 2 * GreedyCircuitAddress.place (n + 1) ∧ run w 1 = 1 ∧
      (∀ j < w.length, ∀ k > 0, rank (run ((w.drop j).take k)) = 2) ∧
      ∀ C : ℕ → Q → Prop, Coherent C 0 w → C 0 1 → ¬ C w.length 0 →
        ∀ counts, GreedyCircuitAddress.capacity network n counts →
          (C (2 * GreedyCircuitAddress.encode counts (n + 1)) 1 ↔
            GreedyCircuitAddress.terminal network n counts = 0) := by
  obtain ⟨bs, hword, hlast⟩ := GreedyCircuitAddress.addressWord_ends network n
  have hlen : bs.length + 1 = GreedyCircuitAddress.place (n + 1) := by
    have h := GreedyCircuitAddress.addressWord_length network n
    simpa [hword] using h
  refine ⟨layers true bs, layers_alphabet true bs, ?_, ?_, (fun j hj k hk => slice_rank true bs j k hj hk), ?_⟩
  · rw [layers_length, ← hlen]
    omega
  · simpa [upperAt, hlast] using run_layers_upper true bs
  · intro C closed start finish counts hc
    have ht : GreedyCircuitAddress.encode counts (n + 1) < bs.length + 1 := by
      rw [hlen]
      have hp := GreedyCircuitAddress.placeSum_eq (n + 1)
      have he := GreedyCircuitAddress.encode_le counts (n + 1) (by
        intro j hj
        have h := hc j (by omega)
        omega)
      omega
    have hcut := forced_label C 0 (GreedyCircuitAddress.encode counts (n + 1)) true bs ht closed
      (by simpa [upperAt] using start) (by simpa using finish)
    have href := GreedyCircuitAddress.address_word_iff_terminal_zero network n counts hc
    rw [hword] at href
    simpa using hcut.trans href

end IdempotentCutAddresses
