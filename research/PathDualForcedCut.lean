import Mathlib

namespace PathDualForcedCut

def run {S : Type*} : List (S → S) → S → S
  | [], s => s
  | f :: w, s => run w (f s)

@[simp] theorem run_nil {S : Type*} (s : S) : run [] s = s := rfl
@[simp] theorem run_cons {S : Type*} (f : S → S) (w : List (S → S)) (s : S) :
    run (f :: w) s = run w (f s) := rfl
@[simp] theorem run_append {S : Type*} (u v : List (S → S)) (s : S) :
    run (u ++ v) s = run v (run u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons f u ih => exact ih (f s)

abbrev Map3 := Fin 3 → Fin 3
abbrev Map4 := Fin 4 → Fin 4

def promote (x : Bool) : Map3 := if x then ![0, 2, 2] else id
def close : Map3 := ![0, 0, 1]
def stepPath (a : Bool) : Map3 := if a then promote true else close
def needSingle (c : Bool) : Map3 := if c then id else ![0, 1, 1]

structure Path where
  x₁ : Bool
  a₁ : Bool
  x₂ : Bool
  a₂ : Bool
  x₃ : Bool

structure PortPair where
  a : Bool
  b : Bool
  c : Bool
  x : Bool

def pathWord (p : Path) : List Map3 :=
  [promote p.x₁, stepPath p.a₁, promote p.x₂, stepPath p.a₂, promote p.x₃, close]
def pathOK (p : Path) : Bool :=
  (p.x₁ || p.a₁) && (p.a₁ || p.x₂ || p.a₂) && (p.a₂ || p.x₃)
def pairWord (p : PortPair) : List Map3 :=
  [promote p.a, promote p.b, needSingle p.c, promote p.x, close]
def pairOK (p : PortPair) : Bool := (p.a || p.b || p.x) && (p.c || p.x)

theorem path_result (p : Path) (s : Fin 3) (hs : s = 0 ∨ s = 1) :
    run (pathWord p) s = if s = 1 ∧ pathOK p then 1 else 0 := by
  rcases p with ⟨x₁, a₁, x₂, a₂, x₃⟩
  rcases hs with rfl | rfl <;> cases x₁ <;> cases a₁ <;> cases x₂ <;>
    cases a₂ <;> cases x₃ <;> decide

theorem pair_result (p : PortPair) (s : Fin 3) (hs : s = 0 ∨ s = 1) :
    run (pairWord p) s = if s = 1 ∧ pairOK p then 1 else 0 := by
  rcases p with ⟨a, b, c, x⟩
  rcases hs with rfl | rfl <;> cases a <;> cases b <;> cases c <;> cases x <;> decide

theorem blocks_result {B : Type*} (word : B → List Map3) (ok : B → Bool)
    (localResult : ∀ p (s : Fin 3), s = 0 ∨ s = 1 →
      run (word p) s = if s = 1 ∧ ok p then 1 else 0)
    (bs : List B) (s : Fin 3) (hs : s = 0 ∨ s = 1) :
    run (bs.flatMap word) s = if s = 1 ∧ bs.all ok then 1 else 0 := by
  induction bs generalizing s with
  | nil =>
    rcases hs with rfl | rfl <;> simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, run_append, localResult b s hs]
    by_cases h : s = 1 ∧ ok b
    · rw [ite_eq_left h, ih 1 (Or.inr rfl)]
      simp [h.1, h.2]
    · rw [ite_eq_right h, ih 0 (Or.inl rfl)]
      have no : ¬ (s = 1 ∧ (b :: bs).all ok = true) := by
        intro hh
        rw [List.all_cons] at hh
        cases hbit : ok b
        · simp [hbit] at hh
        · exact h ⟨hh.1, hbit⟩
      rw [ite_eq_right no]
      simp

def P (ps : List Path) : List Map3 := ps.flatMap pathWord
def Q (qs : List PortPair) : List Map3 := qs.flatMap pairWord

def dual (g : Map3) : Map3 := fun i =>
  if i < g 1 then 0 else if i < g 2 then 1 else 2

/-- The backward preimage operation is the action of g on initial-segment sizes. -/
theorem dual_preimage (g : Map3) (hg : Monotone g) (h0 : g 0 = 0) (q k : Fin 3) :
    dual g q < k ↔ q < g k := by
  have h12 : g 1 ≤ g 2 := hg (by decide)
  fin_cases k
  · simp [h0]
  · by_cases h1 : q < g 1 <;> by_cases h2 : q < g 2 <;> simp [dual, h1, h2]
  · by_cases h1 : q < g 1 <;> by_cases h2 : q < g 2 <;> simp [dual, h1, h2]
    exact h2 (h1.trans_le h12)

/-- Composition reverses when passing from size updates to state transitions. -/
theorem reverse_preimage (w : List Map3)
    (h : ∀ g ∈ w, Monotone g ∧ g 0 = 0) (q k : Fin 3) :
    run (w.reverse.map dual) q < k ↔ q < run w k := by
  induction w generalizing k with
  | nil => rfl
  | cons g w ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, run_append,
      run_cons, run_nil]
    have hg := h g (by simp)
    rw [dual_preimage g hg.1 hg.2]
    exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) (g k)

def Coherent {S : Type*} (C : ℕ → S → Prop) (t : ℕ) : List (S → S) → Prop
  | [] => True
  | f :: w => (∀ s, C t s → C (t + 1) (f s)) ∧ Coherent C (t + 1) w

theorem coherent_append {S : Type*} (C : ℕ → S → Prop) (t : ℕ)
    (u v : List (S → S)) :
    Coherent C t (u ++ v) ↔
      Coherent C t u ∧ Coherent C (t + u.length) v := by
  induction u generalizing t with
  | nil => simp [Coherent]
  | cons f w ih =>
    simp only [List.cons_append, Coherent, ih, List.length_cons]
    rw [show t + 1 + w.length = t + (w.length + 1) by omega]
    tauto

theorem coherent_run {S : Type*} (C : ℕ → S → Prop) (t : ℕ)
    (w : List (S → S)) (h : Coherent C t w) (s : S) :
    C t s → C (t + w.length) (run w s) := by
  induction w generalizing t s with
  | nil => simp
  | cons f w ih =>
    have co : Coherent C (t + 1) w := h.2
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (ih (t + 1) co (f s) ∘ h.1 s)

def Good (g : Map3) : Prop := Monotone g ∧ g 0 = 0

theorem good_promote (x : Bool) : Good (promote x) := by
  cases x
  · exact ⟨monotone_id, rfl⟩
  · refine ⟨?_, rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> decide

theorem good_close : Good close := by
  refine ⟨?_, rfl⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem good_step (a : Bool) : Good (stepPath a) := by
  cases a
  · exact good_close
  · exact good_promote true

theorem good_need (c : Bool) : Good (needSingle c) := by
  cases c
  · refine ⟨?_, rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  · exact ⟨monotone_id, rfl⟩

theorem p_good (ps : List Path) (g : Map3) (hg : g ∈ P ps) : Good g := by
  have ⟨p, _, h⟩ := List.mem_flatMap.mp hg
  simp only [pathWord, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_promote p.x₁
  · exact good_step p.a₁
  · exact good_promote p.x₂
  · exact good_step p.a₂
  · exact good_promote p.x₃
  · exact good_close

theorem q_good (qs : List PortPair) (g : Map3) (hg : g ∈ Q qs) : Good g := by
  have ⟨p, _, h⟩ := List.mem_flatMap.mp hg
  simp only [pairWord, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact good_promote p.a
  · exact good_promote p.b
  · exact good_need p.c
  · exact good_promote p.x
  · exact good_close

theorem dual_mono (g : Map3) (h : Good g) : Monotone (dual g) := by
  intro i j hij
  by_contra! backwards
  have bad := (dual_preimage g h.1 h.2 j (dual g i)).mp backwards
  exact (lt_irrefl _) ((dual_preimage g h.1 h.2 i (dual g i)).mpr (hij.trans_lt bad))

/-- With agreeing block predicates, every coherent cut at the same junction
has the negated predicate at state zero. The realized trajectory is safe. -/
theorem every_cut_width_three (ps : List Path) (qs : List PortPair)
    (same : ps.all pathOK = qs.all pairOK) :
    let pre := P ps
    let post := (Q qs).reverse.map dual
    (∀ g ∈ pre ++ post, Monotone g) ∧
    run (pre ++ post) 1 ≠ 0 ∧
    ∀ (C : ℕ → Fin 3 → Prop), Coherent C 0 (pre ++ post) →
      C 0 1 → ¬ C (pre.length + post.length) 0 →
      (C pre.length 0 ↔ ps.all pathOK = false) := by
  intro pre post
  have hp : run pre 1 = if ps.all pathOK then 1 else 0 := by
    simpa [pre, P] using blocks_result _ _ path_result ps 1 (Or.inr rfl)
  have hq : run (Q qs) 1 = if ps.all pathOK then 1 else 0 := by
    rw [same]
    simpa [Q] using blocks_result _ _ pair_result qs 1 (Or.inr rfl)
  have zero (q : Fin 3) : run post q = 0 ↔ q < run (Q qs) 1 := by
    have eqlt : ∀ a : Fin 3, a = 0 ↔ a < 1 := by decide
    exact (eqlt _).trans (reverse_preimage _ (q_good qs) q 1)
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact (p_good ps g h).1
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
      exact dual_mono f (q_good qs f (List.mem_reverse.mp hf))
  · intro bad
    rw [run_append, zero, hp, hq] at bad
    exact (lt_irrefl _) bad
  · intro C hc start avoid
    have comps := (coherent_append C 0 pre post).mp hc
    have atProbe : C pre.length (run pre 1) := by
      simpa using coherent_run C 0 pre comps.1 1 start
    have follows : C pre.length 0 → C (pre.length + post.length) (run post 0) := by
      simpa using coherent_run C pre.length post (by simpa using comps.2) 0
    cases choice : ps.all pathOK
    · have reached : run pre 1 = 0 := by simpa [choice] using hp
      simp [reached] at atProbe
      simp [atProbe]
    · have forbidden : run post 0 = 0 := by
        rw [zero, hq, choice]
        decide
      simp
      intro cut
      exact avoid (forbidden ▸ follows cut)

def top (g : Map3) : Map4 := ![(g 0).castSucc, (g 1).castSucc, (g 2).castSucc, 3]
def bottom (g : Map3) : Map4 := ![0, (g 0).succ, (g 1).succ, (g 2).succ]
def bridge : Map4 := ![0, 2, 2, 3]

theorem top_at (g : Map3) (i : Fin 3) : top g i.castSucc = (g i).castSucc := by
  fin_cases i <;> rfl

theorem bottom_at (g : Map3) (i : Fin 3) : bottom g i.succ = (g i).succ := by
  fin_cases i <;> rfl

theorem top_mono (g : Map3) (h : Monotone g) : Monotone (top g) := by
  intro i j ij
  fin_cases i <;> fin_cases j
  all_goals first
    | contradiction
    | exact Fin.castSucc_le_castSucc_iff.mpr (h (by decide))
    | exact Fin.le_last _

theorem bottom_mono (g : Map3) (h : Monotone g) : Monotone (bottom g) := by
  intro i j ij
  fin_cases i <;> fin_cases j
  all_goals first
    | contradiction
    | exact Fin.succ_le_succ_iff.mpr (h (by decide))
    | exact Fin.zero_le _

theorem run_mapped {S T : Type*} (e : S → T) (lift : (S → S) → T → T)
    (h : ∀ f s, lift f (e s) = e (f s)) (w : List (S → S)) (s : S) :
    run (w.map lift) (e s) = e (run w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons f w ih => simp only [List.map_cons, run_cons, h, ih]

theorem run_fixes {S : Type*} (w : List (S → S)) (s : S)
    (h : ∀ f ∈ w, f s = s) : run w s = s := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    rw [run_cons, h f (by simp)]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem run_positive (w : List Map4) (s : Fin 4) (pos : s ≠ 0)
    (h : ∀ f ∈ w, ∀ i, i ≠ 0 → f i ≠ 0) : run w s ≠ 0 := by
  induction w generalizing s with
  | nil => exact pos
  | cons f w ih =>
    exact ih (f s) (h f (by simp) s pos) (fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- One tracked state stays zero and another stays positive after the two phases. -/
theorem rank_two_two_phases (u v : List Map4) (k : ℕ)
    (first : ∀ f ∈ u, f 0 = 0 ∧ f 3 = 3)
    (second : ∀ f ∈ v, f 0 = 0 ∧ ∀ s, s ≠ 0 → f s ≠ 0) :
    2 ≤ (Finset.univ.image (run ((u ++ v).take k))).card := by
  have firstLow : run (u.take k) 0 = 0 :=
    run_fixes _ _ (fun f hf => (first f (List.mem_of_mem_take hf)).1)
  have firstHigh : run (u.take k) 3 = 3 :=
    run_fixes _ _ (fun f hf => (first f (List.mem_of_mem_take hf)).2)
  have low : run ((u ++ v).take k) 0 = 0 := by
    rw [List.take_append, run_append, firstLow]
    exact run_fixes _ _ (fun f hf => (second f (List.mem_of_mem_take hf)).1)
  have high : run ((u ++ v).take k) 3 ≠ 0 := by
    rw [List.take_append, run_append, firstHigh]
    exact run_positive _ _ (by decide)
      (fun f hf => (second f (List.mem_of_mem_take hf)).2)
  apply Finset.Nontrivial.two_le_card
  refine ⟨run ((u ++ v).take k) 0, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    run ((u ++ v).take k) 3, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  exact fun eq => high (eq ▸ low)

/-- The positive predicate is forced on a safe width-four word of prefix rank at least two. -/
theorem every_cut_width_four (ps : List Path) (qs : List PortPair)
    (same : ps.all pathOK = qs.all pairOK) :
    let pre := (P ps).map top ++ [bridge]
    let post := (Q qs).map bottom
    let word := pre ++ post
    (∀ g ∈ word, Monotone g) ∧
    (∀ k, 2 ≤ (Finset.univ.image (run (word.take k))).card) ∧
    run word 1 ≠ 1 ∧
    ∀ (C : ℕ → Fin 4 → Prop), Coherent C 0 word →
      C 0 1 → ¬ C (pre.length + post.length) 1 →
      (C pre.length 2 ↔ ps.all pathOK = true) := by
  intro pre post word
  have hp₃ : run (P ps) 1 = if ps.all pathOK then 1 else 0 := by
    simpa [P] using blocks_result _ _ path_result ps 1 (Or.inr rfl)
  have hq₃ : run (Q qs) 1 = if ps.all pathOK then 1 else 0 := by
    rw [same]
    simpa [Q] using blocks_result _ _ pair_result qs 1 (Or.inr rfl)
  have hp : run pre 1 = if ps.all pathOK then 2 else 0 := by
    rw [show pre = (P ps).map top ++ [bridge] from rfl, run_append]
    change run [bridge] (run ((P ps).map top) (Fin.castSucc (1 : Fin 3))) = _
    rw [run_mapped Fin.castSucc top top_at, hp₃]
    cases ps.all pathOK <;> rfl
  have hq : run post 2 = if ps.all pathOK then 2 else 1 := by
    change run ((Q qs).map bottom) ((1 : Fin 3).succ) = _
    rw [run_mapped Fin.succ bottom bottom_at, hq₃]
    cases ps.all pathOK <;> rfl
  have preEnds (f : Map4) (hf : f ∈ pre) : f 0 = 0 ∧ f 3 = 3 := by
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      change (g 0).castSucc = 0 ∧ (3 : Fin 4) = 3
      rw [(p_good ps g hg).2]
      decide
    · rcases List.mem_singleton.mp h with rfl
      decide
  have postInvariant (f : Map4) (hf : f ∈ post) :
      f 0 = 0 ∧ ∀ s, s ≠ 0 → f s ≠ 0 := by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
    refine ⟨rfl, ?_⟩
    intro s pos
    fin_cases s
    · contradiction
    · exact Fin.succ_ne_zero _
    · exact Fin.succ_ne_zero _
    · exact Fin.succ_ne_zero _
  have postZero : run post 0 = 0 := run_fixes post 0 (fun f hf => (postInvariant f hf).1)
  refine ⟨?_, fun k => rank_two_two_phases pre post k preEnds postInvariant, ?_, ?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with h | h
    · rcases List.mem_append.mp h with ht | hb
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
        exact top_mono g (p_good ps g hg).1
      · rcases List.mem_singleton.mp hb with rfl
        intro i j
        fin_cases i <;> fin_cases j <;> decide
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      exact bottom_mono g (q_good qs g hg).1
  · change run (pre ++ post) 1 ≠ 1
    rw [run_append, hp]
    cases choice : ps.all pathOK
    · simp [postZero]
    · simpa [choice] using (show run post 2 ≠ 1 by rw [hq, choice]; decide)
  · intro C hc start avoid
    have comps := (coherent_append C 0 pre post).mp hc
    have atProbe : C pre.length (run pre 1) := by
      simpa using coherent_run C 0 pre comps.1 1 start
    have follows : C pre.length 2 → C (pre.length + post.length) (run post 2) := by
      simpa using coherent_run C pre.length post (by simpa using comps.2) 2
    cases choice : ps.all pathOK
    · have forbidden : run post 2 = 1 := by rw [hq, choice]; rfl
      simp
      intro cut
      exact avoid (forbidden ▸ follows cut)
    · have reached : run pre 1 = 2 := by rw [hp, choice]; rfl
      simp [reached] at atProbe
      simp [atProbe]

end PathDualForcedCut

#print axioms PathDualForcedCut.every_cut_width_three
#print axioms PathDualForcedCut.every_cut_width_four
