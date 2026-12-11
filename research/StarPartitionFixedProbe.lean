import Mathlib

namespace StarPartitionFixedProbe

abbrev State := Fin 5
abbrev Port := Bool × Bool
abbrev Match := Bool × Bool × Bool

inductive Letter where
  | keep | start | needSpoke | spokeOn | spokeOff | closeStar
  | raise | killLive | closePair | closeCenter
  deriving DecidableEq

def Letter.act : Letter → State → State
  | .keep => id
  | .start => ![2, 2, 2, 2, 4]
  | .needSpoke => ![0, 1, 1, 1, 4]
  | .spokeOn => ![0, 3, 3, 3, 4]
  | .spokeOff => ![0, 0, 2, 3, 4]
  | .closeStar => ![0, 0, 0, 2, 4]
  | .raise => ![0, 1, 3, 3, 4]
  | .killLive => ![0, 1, 1, 3, 4]
  | .closePair => ![0, 1, 2, 2, 4]
  | .closeCenter => ![0, 1, 1, 2, 4]

theorem letter_mono (f : Letter) : Monotone f.act := by
  change ∀ a b : State, a ≤ b → f.act a ≤ f.act b
  cases f <;> decide
@[simp] theorem letter_top (f : Letter) : f.act 4 = 4 := by cases f <;> decide
theorem letter_lower (f : Letter) (s : State) (h : s ≠ 4) : f.act s ≠ 4 := by
  cases f <;> fin_cases s <;> simp_all <;> decide

def run (w : List Letter) (q : State) : State := w.foldl (fun q f => f.act q) q
@[simp] theorem run_nil (q : State) : run [] q = q := rfl
@[simp] theorem run_cons (f : Letter) (w : List Letter) (q : State) :
    run (f :: w) q = run w (f.act q) := rfl
@[simp] theorem run_append (a b : List Letter) (q : State) :
    run (a ++ b) q = run b (run a q) := by simp [run, List.foldl_append]

private theorem run_fixed (w : List Letter) (q : State) (h : ∀ f ∈ w, f.act q = q) :
    run w q = q := by
  induction w with
  | nil => rfl
  | cons f fs ih =>
    rw [run_cons, h f (List.mem_cons_self ..)]
    exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)

private theorem run_blocks {α : Type*} (blocks : List α) (word : α → List Letter)
    (good : α → Bool) (bad : State)
    (fix : ∀ b f, f ∈ word b → f.act bad = bad)
    (step : ∀ b, run (word b) 2 = if good b then 2 else bad) :
    run (blocks.flatMap word) 2 = if blocks.all good then 2 else bad := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, run_append, step, List.all_cons]
    by_cases h : good b = true
    · simp [h, ih]
    · have fixed : run (bs.flatMap word) bad = bad := by
        apply run_fixed
        intro f hf
        obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hf
        exact fix a f ha
      simp [h, fixed]

def outside (x : Bool) : Letter := if x then .keep else .needSpoke
def inside (a : Bool) : Letter := if a then .spokeOn else .spokeOff
def portWord (p : Port) : List Letter := [outside p.1, inside p.2]
def starWord (ports : List Port) : List Letter := ports.flatMap portWord ++ [.closeStar]
def covered (p : Port) : Bool := p.1 || p.2
def centerOK (ports : List Port) : Bool := ports.any Prod.snd
def starOK (ports : List Port) : Bool := ports.all covered && centerOK ports

private theorem star_fixed (ports : List Port) (f : Letter) (hf : f ∈ starWord ports) :
    f.act 0 = 0 := by
  simp only [starWord, portWord, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ⟨⟨x, a⟩, _, rfl | rfl⟩ | rfl
  · change (outside x).act 0 = 0
    cases x <;> decide
  · change (inside a).act 0 = 0
    cases a <;> decide
  · decide

def preSeen (b : Bool) : State := if b then 3 else 2
private theorem star_step (x a b : Bool) :
    (inside a).act ((outside x).act (preSeen b)) =
      if x || a then preSeen (b || a) else 0 := by
  cases x <;> cases a <;> cases b <;> decide

private theorem star_result_aux (ports : List Port) (seen : Bool) :
    run (starWord ports) (preSeen seen) =
      if ports.all covered && (seen || centerOK ports) then 2 else 0 := by
  induction ports generalizing seen with
  | nil => cases seen <;> decide
  | cons p ps ih =>
    obtain ⟨x, a⟩ := p
    have next : run (starWord ((x, a) :: ps)) (preSeen seen) =
        run (starWord ps) ((inside a).act ((outside x).act (preSeen seen))) := by
      simp [starWord, portWord]
    rw [next, star_step]
    cases h : x || a
    · have fix := run_fixed (starWord ps) 0 (star_fixed ps)
      simp [h, fix, covered]
    · simpa [h, covered, centerOK, Bool.or_assoc] using ih (seen || a)

private theorem star_result (ports : List Port) :
    run (starWord ports) 2 = if starOK ports then 2 else 0 := by
  simpa [preSeen, starOK] using star_result_aux ports false

def up (b : Bool) : Letter := if b then .raise else .keep
def checkSpoke (b : Bool) : Letter := if b then .keep else .killLive
def pairWord (m : Match) : List Letter :=
  [up m.1, checkSpoke m.2.1, checkSpoke m.2.2, .closePair]
def pairOK (m : Match) : Bool := (m.1 || m.2.1) && (m.1 || m.2.2)
def centerWord (ports : List Port) : List Letter :=
  ports.map (up ∘ Prod.snd) ++ [.closeCenter]

private theorem pair_fixed (m : Match) (f : Letter) (h : f ∈ pairWord m) : f.act 1 = 1 := by
  obtain ⟨x, a, b⟩ := m
  simp only [pairWord, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · cases x <;> decide
  · cases a <;> decide
  · cases b <;> decide
  · decide

private theorem pair_result (m : Match) : run (pairWord m) 2 = if pairOK m then 2 else 1 := by
  obtain ⟨x, a, b⟩ := m
  cases x <;> cases a <;> cases b <;> decide

private theorem center_fixed (ports : List Port) (f : Letter) (h : f ∈ centerWord ports) :
    f.act 1 = 1 := by
  simp only [centerWord, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨⟨x,a⟩, _, rfl⟩ | rfl
  · change (up a).act 1 = 1
    cases a <;> decide
  · decide

private theorem center_result_aux (ports : List Port) (seen : Bool) :
    run (centerWord ports) (preSeen seen) = if seen || centerOK ports then 2 else 1 := by
  induction ports generalizing seen with
  | nil => cases seen <;> decide
  | cons p ps ih =>
    obtain ⟨x, a⟩ := p
    have move : (up a).act (preSeen seen) = preSeen (seen || a) := by
      cases a <;> cases seen <;> decide
    simpa [centerWord, centerOK, move, Bool.or_assoc] using ih (seen || a)

private theorem center_result (ports : List Port) :
    run (centerWord ports) 2 = if centerOK ports then 2 else 1 := by
  simpa [preSeen] using center_result_aux ports false

def portPairs (matching : List Match) : List Port :=
  matching.flatMap (fun m => [(m.1, m.2.1), (m.1, m.2.2)])

def preWord (stars : List (List Port)) : List Letter := .start :: stars.flatMap starWord
def postWord (stars : List (List Port)) (matching : List Match) : List Letter :=
  matching.flatMap pairWord ++ stars.flatMap centerWord

private theorem same_check (stars : List (List Port)) (matching : List Match)
    (same : (portPairs matching).Perm stars.flatten) :
    stars.all starOK = (matching.all pairOK && stars.all centerOK) := by
  apply Bool.eq_iff_iff.mpr
  have port_equiv : (∀ p ∈ portPairs matching, covered p = true) ↔
      ∀ p ∈ stars.flatten, covered p = true := by
    constructor
    · intro h p hp
      exact h p (same.mem_iff.mpr hp)
    · intro h p hp
      exact h p (same.mem_iff.mp hp)
  have pair_equiv : matching.all pairOK = true ↔
      ∀ p ∈ portPairs matching, covered p = true := by
    simp [pairOK, portPairs, covered, List.all_eq_true, List.mem_flatMap]
  simp only [Bool.and_eq_true]
  rw [pair_equiv, port_equiv]
  simp only [List.all_eq_true, starOK, Bool.and_eq_true, List.mem_flatten]
  constructor
  · intro h
    exact ⟨fun _ ⟨r, hr, hp⟩ => (h r hr).1 _ hp, fun r hr => (h r hr).2⟩
  · rintro ⟨h, centers⟩ r hr
    exact ⟨fun p hp => h p ⟨r, hr, hp⟩, centers r hr⟩

theorem prefix_eval (stars : List (List Port)) :
    run (preWord stars) 2 = if stars.all starOK then 2 else 0 := by
  simpa [preWord, show Letter.start.act 2 = 2 from rfl] using
    run_blocks stars starWord starOK 0 star_fixed star_result

private theorem suffix_fixed_zero (stars : List (List Port)) (matching : List Match) :
    run (postWord stars matching) 0 = 0 := by
  apply run_fixed
  intro f hf
  have notStart : f ≠ .start := by
    simp only [postWord, List.mem_append, List.mem_flatMap, pairWord, centerWord,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hf
    rcases hf with ⟨⟨x,a,b⟩, _, rfl | rfl | rfl | rfl⟩ |
      ⟨r, _, ⟨⟨x,a⟩, _, rfl⟩ | rfl⟩
    · change up x ≠ .start
      cases x <;> decide
    · change checkSpoke a ≠ .start
      cases a <;> decide
    · change checkSpoke b ≠ .start
      cases b <;> decide
    · decide
    · change up a ≠ .start
      cases a <;> decide
    · decide
  cases f <;> simp_all <;> decide

theorem suffix_eval (stars : List (List Port)) (matching : List Match) :
    run (postWord stars matching) 2 = if matching.all pairOK && stars.all centerOK then 2 else 1 := by
  have p := run_blocks matching pairWord pairOK 1 pair_fixed pair_result
  have s := run_blocks stars centerWord centerOK 1 center_fixed center_result
  have fixed : run (stars.flatMap centerWord) 1 = 1 := by
    apply run_fixed
    intro f h
    obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h
    exact center_fixed r f hr
  simp only [postWord, run_append, p]
  cases h : matching.all pairOK <;> simp [s, fixed]

def Coherent (C : ℕ → State → Prop) (t : ℕ) : List Letter → Prop
  | [] => True
  | f :: fs => (∀ q, C t q → C (t+1) (f.act q)) ∧ Coherent C (t+1) fs

private theorem coherent_append (C : ℕ → State → Prop) (t : ℕ) (p q : List Letter) :
    Coherent C t (p ++ q) ↔ Coherent C t p ∧ Coherent C (t+p.length) q := by
  induction p generalizing t with
  | nil => simp [Coherent]
  | cons f fs ih =>
    simp only [List.cons_append, Coherent, ih, and_assoc, List.length_cons]
    rw [show t + 1 + fs.length = t + (fs.length + 1) by omega]

private theorem coherent_run (C : ℕ → State → Prop) (t : ℕ) (w : List Letter)
    (q : State) (closed : Coherent C t w) (start : C t q) :
    C (t+w.length) (run w q) := by
  induction w generalizing t q with
  | nil => simpa using start
  | cons f fs ih =>
    change (∀ q, C t q → C (t+1) (f.act q)) ∧ Coherent C (t+1) fs at closed
    simp only [List.length_cons, run_cons]
    rw [show t + (fs.length + 1) = t + 1 + fs.length by omega]
    exact ih (t+1) (f.act q) closed.2 (closed.1 _ start)

def rank (f : State → State) : ℕ := (Finset.univ.image f).card

private theorem rank_start (w : List Letter) : rank (run (.start :: w)) = 2 := by
  have low (q : State) (h : q ≠ 4) : run w q ≠ 4 := by
    induction w generalizing q with
    | nil => exact h
    | cons f fs ih => exact ih (f.act q) (letter_lower f q h)
  have top : run w 4 = 4 := run_fixed _ _ fun f _ => letter_top f
  have start_table (q : State) : Letter.start.act q = if q = 4 then 4 else 2 := by
    fin_cases q <;> decide
  have image : Finset.univ.image (run (.start :: w)) = {4, run w 2} := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, run_cons, start_table]
    constructor
    · rintro ⟨s, hs⟩
      by_cases fixed : s = 4
      · exact Or.inl (by simpa [fixed, top] using hs.symm)
      · exact Or.inr (by simpa [fixed] using hs.symm)
    · rintro (rfl | rfl)
      · exact ⟨4, by simpa using top⟩
      · exact ⟨2, by simp⟩
  simp [rank, image, (low 2 (by decide)).symm]

theorem ranked_star_probe (stars : List (List Port)) (matching : List Match)
    (same : (portPairs matching).Perm stars.flatten) :
    let pre := preWord stars
    let word := pre ++ postWord stars matching
    (∀ f ∈ word, Monotone f.act) ∧
      (∀ k > 0, rank (run (word.take k)) = 2) ∧ run word 2 ≠ 1 ∧
      ∀ C : ℕ → State → Prop, Coherent C 0 word → C 0 2 →
        ¬ C word.length 1 → (C pre.length 2 ↔ stars.all starOK = true) := by
  dsimp only
  have post := suffix_eval stars matching
  rw [← same_check stars matching same] at post
  have pre := prefix_eval stars
  have zero := suffix_fixed_zero stars matching
  refine ⟨fun f _ => letter_mono f, ?_, ?_, ?_⟩
  · intro k positive
    cases k with
    | zero => contradiction
    | succ j =>
      change rank (run (.start :: (stars.flatMap starWord ++ postWord stars matching).take j)) = 2
      exact rank_start _
  · rw [run_append, pre]
    cases h : stars.all starOK <;> simp [h, post, zero]
  · intro C closed start finish
    obtain ⟨clPre, clPost⟩ := (coherent_append C 0 _ _).mp closed
    simp only [Nat.zero_add] at clPost
    constructor
    · intro label
      cases h : stars.all starOK
      · have bad := coherent_run C _ _ _ clPost label
        exact (finish (by simpa [post, h] using bad)).elim
      · rfl
    · intro yes
      simpa [pre, yes] using coherent_run C 0 _ _ clPre start

private theorem coherent_of_tables (C : ℕ → State → Prop) (t : ℕ) (w : List Letter)
    (step : ∀ i f, (w.map Letter.act)[i]? = some f → ∀ q, C (t+i) q → C (t+i+1) (f q)) :
    Coherent C t w := by
  induction w generalizing t with
  | nil => trivial
  | cons a as ih =>
    refine ⟨fun q h => ?_, ih (t+1) ?_⟩
    · simpa using step 0 a.act (by simp) q h
    · intro i g hg q atStart
      have h := step (i+1) g (by simpa using hg) q
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using atStart)

private theorem act_outside (b : Bool) :
    (outside b).act = if b then id else ![0,1,1,1,4] := by cases b <;> rfl
private theorem act_inside (b : Bool) :
    (inside b).act = if b then ![0,3,3,3,4] else ![0,0,2,3,4] := by cases b <;> rfl
private theorem act_up (b : Bool) :
    (up b).act = if b then ![0,1,3,3,4] else id := by cases b <;> rfl
private theorem act_checkSpoke (b : Bool) :
    (checkSpoke b).act = if b then id else ![0,1,1,3,4] := by cases b <;> rfl

theorem closed_ranked_star_probe :
    ∀ (stars : List (List (Bool × Bool))) (pairs : List (Bool × Bool × Bool)),
      let F := Fin 5 → Fin 5
      let up : Bool → F := fun b => if b then ![0,1,3,3,4] else id
      let test : Bool → F := fun b => if b then id else ![0,1,1,3,4]
      let pre : List F := ![2,2,2,2,4] :: stars.flatMap (fun r =>
        r.flatMap (fun p => [if p.1 then id else ![0,1,1,1,4],
          if p.2 then ![0,3,3,3,4] else ![0,0,2,3,4]]) ++ [![0,0,0,2,4]])
      let post : List F := pairs.flatMap (fun (x,a,b) => [up x,test a,test b,![0,1,2,2,4]]) ++
        stars.flatMap (fun r => r.map (up ∘ Prod.snd) ++ [![0,1,1,2,4]])
      let W := pre ++ post
      let run := fun (w : List F) (q : Fin 5) => w.foldl (fun r f => f r) q
      (pairs.flatMap (fun (x,a,b) => [(x,a),(x,b)])).Perm stars.flatten →
      (∀ f ∈ W, Monotone f) ∧ (∀ k > 0, (Finset.univ.image (run (W.take k))).card = 2) ∧
      run W 2 ≠ 1 ∧ ∀ C : ℕ → Fin 5 → Prop,
        (∀ i f, W[i]? = some f → ∀ q, C i q → C (i+1) (f q)) →
        C 0 2 → ¬ C W.length 1 →
        (C pre.length 2 ↔ ∀ r ∈ stars, (∃ p ∈ r, p.2 = true) ∧
          (∀ p ∈ r, p.1 = true ∨ p.2 = true)) := by
  intro stars pairs F upMap test pre post W eval perm
  have hpre : pre = (preWord stars).map Letter.act := by
    simp [pre, preWord, starWord, portWord, List.map_flatMap, act_outside, act_inside,
      show Letter.start.act = ![2,2,2,2,4] from rfl,
      show Letter.closeStar.act = ![0,0,0,2,4] from rfl]
  have hpost : post = (postWord stars pairs).map Letter.act := by
    simp [post, postWord, pairWord, centerWord, upMap, test, List.map_flatMap, List.map_map,
      act_up, act_checkSpoke, Function.comp_def,
      show Letter.closePair.act = ![0,1,2,2,4] from rfl,
      show Letter.closeCenter.act = ![0,1,1,2,4] from rfl]
  have eqW : W = (preWord stars ++ postWord stars pairs).map Letter.act := by
    simp [W, hpre, hpost]
  have ⟨order, ranks, safe, forced⟩ := ranked_star_probe stars pairs perm
  rw [eqW, hpre]
  refine ⟨fun f hf => ?_, fun k h => ?_, ?_, fun C edges start finish => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    exact order a ha
  · have eq := ranks k h
    simp only [eval, ← List.map_take, List.foldl_map]
    exact eq
  · simpa [eval, List.foldl_map, run, Function.comp_def] using safe
  · have h := coherent_of_tables C 0 (preWord stars ++ postWord stars pairs) (by
      simpa only [List.map_append, Nat.zero_add] using edges)
    simpa [starOK, centerOK, covered, List.all_eq_true, List.any_eq_true, and_comm] using
      forced C h start (by simpa using finish)

end StarPartitionFixedProbe
