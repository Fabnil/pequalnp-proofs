import Mathlib

namespace ThreeStatePairParity

abbrev State := Fin 3

/-- The nonidentity rank-two maps whose images are adjacent pairs. -/
inductive Letter
  | idle | stayLow | down | up | stayHigh
  deriving DecidableEq

def Letter.eval (l : Letter) (q : State) : State :=
  match l with
  | .idle => q
  | .stayLow => if q = 0 then 0 else 1
  | .down => if q = 2 then 1 else 0
  | .up => if q = 0 then 1 else 2
  | .stayHigh => if q = 2 then 2 else 1

def Letter.switch (l : Letter) : Bool := decide (l = .down ∨ l = .up)

def Letter.compatible (l : Letter) (b : Bool) : Bool :=
  match l with
  | .idle => true
  | .stayLow | .up => !b
  | .down | .stayHigh => b

def low (b : Bool) : State := if b then 1 else 0
def high (b : Bool) : State := if b then 2 else 1

def bandLabel (b : Bool) (q : State) : Bool := decide (q ≤ low b)

theorem letter_ordered (l : Letter) : Monotone l.eval := by
  cases l <;> decide

theorem compatible_iff_distinct : ∀ (l : Letter) (b : Bool),
    l.compatible b = true ↔ l.eval (low b) ≠ l.eval (high b) := by
  intro l b
  cases l <;> cases b <;> decide

theorem pair_step : ∀ (l : Letter) (b : Bool), l.compatible b = true →
    l.eval (low b) = low (Bool.xor b l.switch) ∧
    l.eval (high b) = high (Bool.xor b l.switch) := by
  intro l b
  cases l <;> cases b <;> decide

theorem active_extremes : ∀ (l : Letter) (b : Bool),
    l ≠ .idle → l.compatible b = true →
    l.eval 0 = l.eval (low b) ∧ l.eval 2 = l.eval (high b) := by
  intro l b
  cases l <;> cases b <;> decide

theorem pair_labels_step : ∀ (l : Letter) (b : Bool), l.compatible b = true →
    ∀ q, bandLabel b q ≤ bandLabel (Bool.xor b l.switch) (l.eval q) := by
  intro l b
  cases l <;> cases b <;> decide

def tableLetter (a b c : State) : Letter :=
  if a = 0 then
    if c = 1 then if b = 0 then .down else .stayLow else .idle
  else if b = 1 then .stayHigh else .up

theorem tableLetter_matches : ∀ a b c : State, a ≤ b → b ≤ c → a ≠ c →
    (a = 1 ∨ b = 1 ∨ c = 1) →
    (tableLetter a b c).eval 0 = a ∧ (tableLetter a b c).eval 1 = b ∧
      (tableLetter a b c).eval 2 = c := by decide

/-- On three states, rank at least two and a middle output leave only these five tables. -/
theorem represent_ordered (f : State → State) (order : Monotone f)
    (rank : f 0 ≠ f 2) (hasMiddle : ∃ q, f q = 1) :
    (tableLetter (f 0) (f 1) (f 2)).eval = f := by
  have mid : f 0 = 1 ∨ f 1 = 1 ∨ f 2 = 1 := by
    obtain ⟨q, h⟩ := hasMiddle
    fin_cases q
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨zero, one, two⟩ := tableLetter_matches _ _ _
    (order (show (0 : State) ≤ 1 by decide)) (order (show (1 : State) ≤ 2 by decide)) rank mid
  funext q
  fin_cases q
  · exact zero
  · exact one
  · exact two

def run (word : List Letter) (q : State) : State :=
  word.foldl (fun x l => l.eval x) q

def band (word : List Letter) (b : Bool) : Bool :=
  word.foldl (fun x l => Bool.xor x l.switch) b

def switchParity (word : List Letter) : Bool := band word false

def Legal : List Letter → Bool → Prop
  | [], _ => True
  | l :: word, b => l.compatible b = true ∧ Legal word (Bool.xor b l.switch)

@[simp] theorem run_nil (q : State) : run [] q = q := rfl
@[simp] theorem run_cons (word : List Letter) (l : Letter) (q : State) :
    run (l :: word) q = run word (l.eval q) := rfl
@[simp] theorem run_append (a b : List Letter) (q : State) :
    run (a ++ b) q = run b (run a q) := by simp [run, List.foldl_append]

@[simp] theorem band_nil (b : Bool) : band [] b = b := rfl
@[simp] theorem band_cons (word : List Letter) (l : Letter) (b : Bool) :
    band (l :: word) b = band word (Bool.xor b l.switch) := rfl
@[simp] theorem band_append (a b : List Letter) (initial : Bool) :
    band (a ++ b) initial = band b (band a initial) := by simp [band, List.foldl_append]

theorem band_xor (word : List Letter) (a b : Bool) :
    band word (Bool.xor a b) = Bool.xor a (band word b) := by
  induction word generalizing b with
  | nil => rfl
  | cons l word ih =>
    simp only [band_cons]
    rw [Bool.xor_assoc, ih]

theorem band_as_parity (word : List Letter) (b : Bool) :
    band word b = Bool.xor b (switchParity word) := by
  simpa [switchParity] using band_xor word b false

theorem legal_of_distinct (word : List Letter) (b : Bool)
    (rank : run word (low b) ≠ run word (high b)) : Legal word b := by
  induction word generalizing b with
  | nil => trivial
  | cons l word ih =>
    have localRank : l.eval (low b) ≠ l.eval (high b) := by
      intro eq
      exact rank (by rw [run_cons, run_cons, eq])
    have fit := (compatible_iff_distinct l b).mpr localRank
    obtain ⟨lo, hi⟩ := pair_step l b fit
    refine ⟨fit, ih (Bool.xor b l.switch) ?_⟩
    simpa [lo, hi] using rank

def Letter.incoming (l : Letter) : Bool :=
  match l with
  | .down | .stayHigh => true
  | _ => false

theorem incoming_fits (l : Letter) : l.compatible l.incoming = true := by cases l <;> decide

theorem legal_exists (word : List Letter) (rank : run word 0 ≠ run word 2) :
    ∃ b, Legal word b := by
  induction word with
  | nil => exact ⟨true, trivial⟩
  | cons l word ih =>
    by_cases idle : l = .idle
    · subst l
      obtain ⟨b, h⟩ := ih rank
      exact ⟨b, rfl, by cases b <;> exact h⟩
    · refine ⟨l.incoming, legal_of_distinct _ _ ?_⟩
      obtain ⟨lo, hi⟩ := active_extremes l l.incoming idle (incoming_fits l)
      simpa only [run_cons, ← lo, ← hi] using rank

theorem Legal.left {a b : List Letter} {initial : Bool} (fits : Legal (a ++ b) initial) :
    Legal a initial := by
  induction a generalizing initial with
  | nil => trivial
  | cons l a ih => exact ⟨fits.1, ih fits.2⟩

theorem tracks (word : List Letter) (b : Bool) (fits : Legal word b) :
    run word (low b) = low (band word b) ∧ run word (high b) = high (band word b) := by
  induction word generalizing b with
  | nil => exact ⟨rfl, rfl⟩
  | cons l word ih =>
    obtain ⟨lo, hi⟩ := pair_step l b fits.1
    simpa only [run_cons, band_cons, lo, hi] using ih _ fits.2

theorem real_tracks_after_active (word : List Letter) (b : Bool) (fits : Legal word b)
    (active : ∃ l ∈ word, l ≠ .idle) :
    run word 0 = low (band word b) ∧ run word 2 = high (band word b) := by
  induction word generalizing b with
  | nil => simp at active
  | cons l word ih =>
    by_cases idle : l = .idle
    · subst l
      have tail : ∃ m ∈ word, m ≠ Letter.idle := by simpa using active
      cases b <;> exact ih _ fits.2 tail
    · obtain ⟨lo, hi⟩ := active_extremes l b idle fits.1
      simpa only [run_cons, lo, hi] using tracks (l :: word) b fits

theorem legal_at {word : List Letter} {b : Bool} (fits : Legal word b) (i : Fin word.length) :
    word[i.val].compatible (band (word.take i.val) b) = true := by
  induction word generalizing b with
  | nil => exact Fin.elim0 i
  | cons l word ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fits.1
    · have tail := ih fits.2 j
      simpa using tail

abbrev Cut := ℕ → State → Bool

structure Coherent (word : List Letter) (c : Cut) : Prop where
  start : c 0 0 = true
  finish : c word.length 2 = false
  step : ∀ (i : Fin word.length) q, c i.val q ≤ c (i.val + 1) (word[i.val].eval q)

def parityCut (word : List Letter) (b : Bool) (t : ℕ) (q : State) : Bool :=
  bandLabel (Bool.xor b (switchParity (word.take t))) q

theorem parityCut_valid (word : List Letter) (b : Bool) (legal : Legal word b) :
    Coherent word (parityCut word b) := by
  constructor
  · cases b <;> rfl
  · unfold parityCut
    cases Bool.xor b (switchParity (word.take word.length)) <;> rfl
  · intro i q
    simp only [parityCut, ← band_as_parity]
    rw [List.take_succ_eq_append_getElem i.isLt, band_append]
    exact pair_labels_step _ _ (legal_at legal i) q

theorem Coherent.segment (pre mid post : List Letter) {c : Cut}
    (cut : Coherent (pre ++ mid ++ post) c) (q : State) :
    c pre.length q ≤ c (pre.length + mid.length) (run mid q) := by
  induction mid generalizing pre q with
  | nil => simp
  | cons l mid ih =>
    have inside : pre.length < (pre ++ l :: mid ++ post).length := by simp
    let i : Fin (pre ++ l :: mid ++ post).length := ⟨pre.length, inside⟩
    have letter : (pre ++ l :: mid ++ post)[i.val] = l := by simp [i, List.getElem_append_right]
    have edge := cut.step i q
    rw [letter] at edge
    have rest : Coherent ((pre ++ [l]) ++ mid ++ post) c := by
      simpa [List.append_assoc] using cut
    have tail := ih (pre ++ [l]) rest (l.eval q)
    have motion := edge.trans (by simpa [i] using tail)
    simpa [i, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using motion

theorem forced_after_activation (pre post : List Letter) (b : Bool)
    (fits : Legal (pre ++ post) b) (active : ∃ l ∈ pre, l ≠ .idle)
    (top : run (pre ++ post) 2 = 2) {c : Cut} (cut : Coherent (pre ++ post) c) :
    c pre.length 1 = Bool.xor b (switchParity pre) := by
  obtain ⟨lo, hi⟩ := real_tracks_after_active pre b fits.left active
  rw [← band_as_parity]
  cases value : band pre b
  · have hiOne : run pre 2 = 1 := by simpa [value, high] using hi
    have toTop : run post 1 = 2 := by simpa [hiOne] using top
    have cut' : Coherent (pre ++ post ++ []) c := by simpa using cut
    have le := Coherent.segment pre post [] cut' 1
    rw [toTop, ← List.length_append, cut.finish] at le
    exact le_antisymm le (Bool.false_le _)
  · have loOne : run pre 0 = 1 := by simpa [value, low] using lo
    have cut' : Coherent ([] ++ pre ++ post) c := by simpa using cut
    have le := Coherent.segment [] pre post cut' 0
    have follows : true ≤ c pre.length 1 := by simpa [loOne, cut.start] using le
    exact le_antisymm (Bool.le_true _) follows

theorem all_idle_run (word : List Letter) (quiet : ¬ ∃ l ∈ word, l ≠ .idle) (q : State) :
    run word q = q := by
  induction word with
  | nil => rfl
  | cons l word ih =>
    have idle : l = .idle := by
      by_contra h
      exact quiet ⟨l, by simp, h⟩
    have rest : ¬ ∃ m ∈ word, m ≠ .idle := by
      rintro ⟨m, hm, neq⟩
      exact quiet ⟨m, by simp [hm], neq⟩
    rw [idle, run_cons]
    exact ih rest

theorem all_idle_parity (word : List Letter) (quiet : ¬ ∃ l ∈ word, l ≠ .idle) :
    switchParity word = false := by
  induction word with
  | nil => rfl
  | cons l word ih =>
    have idle : l = .idle := by
      by_contra h
      exact quiet ⟨l, by simp, h⟩
    have rest : ¬ ∃ m ∈ word, m ≠ .idle := by
      rintro ⟨m, hm, neq⟩
      exact quiet ⟨m, by simp [hm], neq⟩
    rw [idle]
    exact ih rest

/-- When the upper trajectory ends at 2, total switch parity fixes the initial bit. -/
theorem parityCut_from_terminal (word : List Letter)
    (rank : run word 0 ≠ run word 2) (top : run word 2 = 2) :
    Coherent word (parityCut word (!switchParity word)) := by
  apply parityCut_valid
  by_cases active : ∃ l ∈ word, l ≠ .idle
  · obtain ⟨b, fits⟩ := legal_exists word rank
    have hi := (real_tracks_after_active word b fits active).2
    rw [top, band_as_parity] at hi
    have base : b = !switchParity word := by
      cases b <;> cases h : switchParity word <;> simp [h, high] at hi ⊢
    exact base ▸ fits
  · rw [all_idle_parity word active]
    exact legal_of_distinct word true (by simp [all_idle_run word active, low, high])

theorem shared_base_cancels : ∀ b p q : Bool,
    Bool.xor (Bool.xor b p) (Bool.xor b q) = Bool.xor p q := by decide

theorem not_forced_before_first :
    let c : Cut := fun t => bandLabel (decide (1 ≤ t))
    let d : Cut := fun _ => bandLabel true
    Coherent [Letter.stayHigh] c ∧ Coherent [Letter.stayHigh] d ∧
      c 0 1 = false ∧ d 0 1 = true := by
  dsimp
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, rfl, rfl⟩ <;> decide

end ThreeStatePairParity
