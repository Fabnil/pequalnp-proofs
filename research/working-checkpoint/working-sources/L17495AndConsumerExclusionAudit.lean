import PEqualNP.Defs

/-!
False deletion along AND paths in a monotone gate list.

The fold-index and filtered-rank lemmas below are adapted from the accepted
`PEqualNP.Outside.L_meta_17649_aux`, with which this file shares its wire indexing.
-/

namespace PEqualNP.Research.DeleteAndConsumer

open PEqualNP.CircuitLowerBounds

def F (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl F x := rfl

lemma getD_F (w : List Bool) (g : Gate) (i : ℕ) : (F w g).getD i false =
    if i < w.length then w.getD i false
    else if i = w.length then g.op.eval (g.inputs.map fun i => w.getD i false) else false := by
  unfold F
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2; rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

lemma pref (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl F w).getD i false = w.getD i false := by
  induction gs with
  | nil => intros; rfl
  | cons g gs ih =>
    intro w i h
    rw [List.foldl_cons, ih _ i (by simp [F]; omega), getD_F, ite_eq_left h]

lemma gateval (gs : List Gate) : ∀ (w : List Bool) (k : ℕ) (hk : k < gs.length),
    (gs.foldl F w).getD (w.length + k) false =
      (gs[k]).op.eval ((gs[k]).inputs.map fun i =>
        if i < w.length + k then (gs.foldl F w).getD i false else false) := by
  induction gs with
  | nil => intro w k hk; simp at hk
  | cons g gs ih =>
    intro w k hk
    cases k with
    | zero =>
      simp only [List.foldl_cons, List.getElem_cons_zero, Nat.add_zero]
      rw [pref gs (F w g) w.length (by simp [F]), getD_F, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      congr 1
      apply List.map_congr_left
      intro i _
      split_ifs with h
      · rw [pref gs (F w g) i (by simp [F]; omega), getD_F, ite_eq_left h]
      · rw [List.getD_eq_default _ _ (by omega)]
    | succ k =>
      simp only [List.foldl_cons, List.getElem_cons_succ]
      have h1 := ih (F w g) k (by simpa using hk)
      have hl : (F w g).length = w.length + 1 := by simp [F]
      rw [hl] at h1
      rw [show w.length + (k + 1) = w.length + 1 + k by omega, h1]

open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

variable {n : Nat}

abbrev bits (n : Nat) := Fin n → Bool

def v (c : Circuit) (x : bits n) (i : Nat) := (c.wires (List.ofFn x)).getD i false

theorem inp (c : Circuit) (x : bits n) (i : Nat) (h : i < n) :
    v c x i = x ⟨i,h⟩ := by
  unfold v
  rw [wires_eq, pref _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
  simp only [List.getElem_ofFn]

def atG (c : Circuit) (j : Nat) := gateAt c j

theorem at_eq (c : Circuit) {j : Nat} (h : j < c.size) : atG c j = c.gates[j]'h :=
  List.getD_eq_getElem _ _ h

theorem at_value (c : Circuit) (back : ReadsBack n c) (x : bits n) {j : Nat} (hj : j<c.size) :
    v c x (n+j) = (atG c j).op.eval ((atG c j).inputs.map (v c x)) := by
  have h := gateval c.gates (List.ofFn x) j hj
  simp only [List.length_ofFn, ← wires_eq, ← at_eq c hj] at h
  rw [show v c x (n+j) = _ from h]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp [v, back j hj i hi]

def rnk (R : Finset ℕ) (j : ℕ) : ℕ := ((List.range j).filter (fun i => decide (i ∉ R))).length

lemma rnk_mono (R : Finset ℕ) {i j : ℕ} (h : i ≤ j) : rnk R i ≤ rnk R j := by
  unfold rnk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append, List.length_append]
  omega

lemma rnk_succ_of_not_mem (R : Finset ℕ) {j : ℕ} (h : j ∉ R) : rnk R (j + 1) = rnk R j + 1 := by
  unfold rnk
  rw [List.range_succ, List.filter_append, List.length_append]
  simp [h]

lemma rnk_lt (R : Finset ℕ) {i j : ℕ} (hi : i ∉ R) (h : i < j) : rnk R i < rnk R j := by
  have := rnk_mono R (show i + 1 ≤ j by omega)
  rw [rnk_succ_of_not_mem R hi] at this
  omega

lemma filt_get (R : Finset ℕ) (L j : ℕ) (hj : j < L) (hjR : j ∉ R) :
    ∃ h : rnk R j < ((List.range L).filter (fun i => decide (i ∉ R))).length,
      ((List.range L).filter (fun i => decide (i ∉ R)))[rnk R j] = j := by
  obtain ⟨m, rfl⟩ : ∃ m, L = j + (m + 1) := ⟨L - j - 1, by omega⟩
  have hsplit : (List.range (j + (m + 1))).filter (fun i => decide (i ∉ R)) =
      (List.range j).filter (fun i => decide (i ∉ R)) ++
        (j :: ((List.range m).map (fun k => j + (k + 1))).filter (fun i => decide (i ∉ R))) := by
    rw [List.range_add, List.filter_append, List.range_succ_eq_map]
    simp [hjR, List.map_map, Function.comp_def]
  have hl : rnk R j < ((List.range (j + (m + 1))).filter (fun i => decide (i ∉ R))).length := by
    rw [hsplit]; simp [rnk]
  refine ⟨hl, ?_⟩
  simp only [hsplit]
  rw [List.getElem_append_right (by simp [rnk])]
  simp [rnk]

abbrev Live (n : Nat) (R : Finset Nat) (w : Nat) : Prop :=
  n ≤ w → w - n ∉ R

def renumber (n : Nat) (R : Finset Nat) (w : Nat) : Nat :=
  if w < n then w else n + rnk R (w - n)

def kept (C : Circuit) (R : Finset Nat) : List Nat :=
  (List.range C.size).filter (fun j => decide (j ∉ R))

def prunedGate (C : Circuit) (n : Nat) (R : Finset Nat) (j : Nat) : Gate :=
  ⟨(atG C j).op, ((atG C j).inputs.filter (fun w => decide (Live n R w))).map
    (renumber n R)⟩

def compact (C : Circuit) (n : Nat) (R : Finset Nat) : Circuit :=
  ⟨(kept C R).map (prunedGate C n R), 0⟩

theorem compact_size (C : Circuit) (n : Nat) (R : Finset Nat) :
    (compact C n R).size = rnk R C.size :=
  List.length_map _

theorem live_gate {R : Finset Nat} {j : Nat} (h : j ∉ R) :
    Live n R (n + j) := by simpa

theorem renumber_gate (n : Nat) (R : Finset Nat) (j : Nat) :
    renumber n R (n + j) = n + rnk R j := by
  simp [renumber, Nat.not_lt.mpr (Nat.le_add_right _ _)]

theorem renumber_lt {R : Finset Nat} {i j : Nat} (hi : Live n R i) (h : i < j) :
    renumber n R i < renumber n R j := by
  unfold renumber
  split_ifs with a b
  · exact h
  · omega
  · omega
  · exact Nat.add_lt_add_left (rnk_lt R (hi (by omega)) (by omega)) _

theorem renumber_inj {R : Finset Nat} {i j : Nat} (hi : Live n R i) (hj : Live n R j)
    (h : renumber n R i = renumber n R j) : i = j := by
  rcases lt_trichotomy i j with a | a | a
  · have := renumber_lt hi a
    omega
  · exact a
  · have := renumber_lt hj a
    omega

theorem compact_size_lt {C : Circuit} {R : Finset Nat} {j : Nat}
    (hj : j < C.size) (hr : j ∈ R) : (compact C n R).size < C.size := by
  rw [compact_size]
  unfold rnk
  have not_kept : j ∉ (List.range C.size).filter (fun k => decide (k ∉ R)) := by
    simp [hr]
  by_contra h
  have heq := (List.filter_sublist (l := List.range C.size)
    (p := fun k => decide (k ∉ R))).eq_of_length_le (by simpa using Nat.le_of_not_gt h)
  apply not_kept
  rw [heq]
  exact List.mem_range.mpr hj

theorem compact_valid {C : Circuit} {j : Nat} {R : Finset Nat}
    (hj : j < C.size) (hk : j ∉ R) : rnk R j < (compact C n R).size := by
  rw [compact_size]
  exact (filt_get R C.size j hj hk).1

theorem compact_at {C : Circuit} {j : Nat} {R : Finset Nat}
    (hj : j < C.size) (hk : j ∉ R) :
    atG (compact C n R) (rnk R j) = prunedGate C n R j := by
  obtain ⟨h, e⟩ := filt_get R C.size j hj hk
  rw [at_eq _ (compact_valid (n := n) hj hk)]
  have hh : rnk R j < ((kept C R).map (prunedGate C n R)).length := by
    simpa [kept] using h
  change ((kept C R).map (prunedGate C n R))[rnk R j]'hh = _
  rw [List.getElem_map]
  exact congrArg (prunedGate C n R) e

theorem inputs_pruned_iff {C : Circuit} {R : Finset Nat} {j i : Nat} :
    i ∈ (prunedGate C n R j).inputs ↔
      ∃ w ∈ (atG C j).inputs, Live n R w ∧ renumber n R w = i := by
  simp only [prunedGate, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

theorem compact_model {C : Circuit} (mono : Monotone2 C) (back : ReadsBack n C)
    (R : Finset Nat) : Monotone2 (compact C n R) ∧ ReadsBack n (compact C n R) := by
  constructor
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' : j < C.size := List.mem_range.mp (List.mem_filter.mp hj).1
    have hm := mono _ (at_eq C hj' ▸ List.getElem_mem hj')
    refine ⟨hm.1, ?_⟩
    rw [prunedGate, List.length_map]
    exact (List.length_filter_le _ _).trans hm.2
  · intro k hk i hi
    change i ∈ (atG (compact C n R) k).inputs at hi
    let ks := kept C R
    have hlen : k < ks.length := by simpa [ks, kept, compact, Circuit.size] using hk
    let j := ks[k]
    have hm : j ∈ ks := List.getElem_mem hlen
    have hj : j < C.size := List.mem_range.mp (List.mem_filter.mp hm).1
    have hjR : j ∉ R := of_decide_eq_true (List.mem_filter.mp hm).2
    obtain ⟨h', e⟩ := filt_get R C.size j hj hjR
    have nd : ks.Nodup := List.nodup_range.filter _
    have eq : rnk R j = k := nd.getElem_inj_iff.mp e
    rw [← eq, compact_at hj hjR] at hi
    obtain ⟨w, hw, hlive, rfl⟩ := inputs_pruned_iff.mp hi
    rw [← eq, ← renumber_gate n R j]
    exact renumber_lt hlive (back j hj w hw)

theorem compact_unread {C : Circuit} {R : Finset Nat}
    {w : Nat} (hw : Live n R w) (unread : ∀ g ∈ C.gates, w ∉ g.inputs) :
    ∀ g ∈ (compact C n R).gates, renumber n R w ∉ g.inputs := by
  intro g hg hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, hi', hil, he⟩ := inputs_pruned_iff.mp hi
  have hj' : j < C.size := List.mem_range.mp (List.mem_filter.mp hj).1
  have eq := renumber_inj hil hw he
  exact unread _ (at_eq C hj' ▸ List.getElem_mem hj') (eq ▸ hi')

theorem compact_last_or {C : Circuit} {R : Finset Nat} (hne : 0 < C.size)
    (hope : (atG C (C.size - 1)).op = .or) (hlive : C.size - 1 ∉ R) :
    (atG (compact C n R) ((compact C n R).size - 1)).op = .or := by
  have eq := rnk_succ_of_not_mem R hlive
  have hs : C.size - 1 + 1 = C.size := by omega
  rw [hs] at eq
  rw [compact_size, eq, Nat.add_sub_cancel, compact_at (by omega) hlive]
  exact hope

def cutValue (C : Circuit) (n : Nat) (R : Finset Nat) (x : bits n) (w : Nat) : Bool :=
  if Live n R w then v (compact C n R) x (renumber n R w) else false

theorem cutValue_raw {C : Circuit} {R : Finset Nat} (x : bits n) {i : Nat} (hi : i < n) :
    cutValue C n R x i = v C x i := by
  rw [cutValue, ite_eq_left (show Live n R i by intro; omega), renumber, ite_eq_left hi,
    inp _ _ _ hi, inp _ _ _ hi]

theorem and_value_true {C : Circuit} (back : ReadsBack n C) (x : bits n) {j : Nat}
    (hj : j < C.size) (ho : (atG C j).op = .and) :
    v C x (n + j) = true ↔ ∀ w ∈ (atG C j).inputs, v C x w = true := by
  simp [at_value C back x hj, ho, GateOp.eval, List.all_eq_true]

theorem or_value_true {C : Circuit} (back : ReadsBack n C) (x : bits n) {j : Nat}
    (hj : j < C.size) (ho : (atG C j).op = .or) :
    v C x (n + j) = true ↔ ∃ w ∈ (atG C j).inputs, v C x w = true := by
  simp [at_value C back x hj, ho, GateOp.eval, List.any_eq_true]

theorem cut_and_true {C : Circuit} (mono : Monotone2 C) (back : ReadsBack n C)
    {R : Finset Nat} (x : bits n) {j : Nat} (hj : j < C.size) (hk : j ∉ R)
    (ho : (atG C j).op = .and) (hkeep : ∀ w ∈ (atG C j).inputs, Live n R w) :
    cutValue C n R x (n + j) = true ↔
      ∀ w ∈ (atG C j).inputs, cutValue C n R x w = true := by
  have heq := and_value_true (compact_model mono back R).2 x (compact_valid hj hk)
    (by rw [compact_at hj hk]; exact ho)
  rw [cutValue, ite_eq_left (live_gate hk), renumber_gate, heq, compact_at hj hk]
  constructor
  · intro h w hw
    rw [cutValue, ite_eq_left (hkeep w hw)]
    exact h _ (inputs_pruned_iff.mpr ⟨w, hw, hkeep w hw, rfl⟩)
  · intro h i hi
    obtain ⟨w, hw, hl, rfl⟩ := inputs_pruned_iff.mp hi
    have hw' := h w hw
    rwa [cutValue, ite_eq_left hl] at hw'

theorem cut_or_true {C : Circuit} (mono : Monotone2 C) (back : ReadsBack n C)
    {R : Finset Nat} (x : bits n) {j : Nat} (hj : j < C.size) (hk : j ∉ R)
    (ho : (atG C j).op = .or) :
    cutValue C n R x (n + j) = true ↔
      ∃ w ∈ (atG C j).inputs, cutValue C n R x w = true := by
  have heq := or_value_true (compact_model mono back R).2 x (compact_valid hj hk)
    (by rw [compact_at hj hk]; exact ho)
  rw [cutValue, ite_eq_left (live_gate hk), renumber_gate, heq, compact_at hj hk]
  constructor
  · rintro ⟨i, hi, ht⟩
    obtain ⟨w, hw, hl, rfl⟩ := inputs_pruned_iff.mp hi
    exact ⟨w, hw, by rwa [cutValue, ite_eq_left hl]⟩
  · rintro ⟨w, hw, ht⟩
    have hl : Live n R w := by
      by_contra hn
      simp [cutValue, hn] at ht
    refine ⟨renumber n R w, inputs_pruned_iff.mpr ⟨w, hw, hl, rfl⟩, ?_⟩
    rwa [cutValue, ite_eq_left hl] at ht

inductive GatePath (C : Circuit) (n : Nat) (op : GateOp) (start : Nat) : Nat → Prop
  | root : GatePath C n op start start
  | step {i j : Nat} (before : GatePath C n op start i) (valid : j < C.size)
      (kind : (atG C j).op = op) (reads : i ∈ (atG C j).inputs) :
      GatePath C n op start (n + j)

theorem path_order {C : Circuit} {s t : Nat} {op : GateOp} (back : ReadsBack n C)
    (h : GatePath C n op s t) : s ≤ t := by
  induction h with
  | root => rfl
  | @step i j p hj ho hr ih => exact ih.trans (Nat.le_of_lt (back j hj i hr))

theorem path_and_true {C : Circuit} {s t : Nat} (back : ReadsBack n C) (x : bits n)
    (h : GatePath C n .and s t) : v C x t = true → v C x s = true := by
  induction h with
  | root => exact id
  | @step i j p hj ho hr ih =>
    exact fun hv => ih ((and_value_true back x hj ho).mp hv i hr)

theorem path_or_true {C : Circuit} {s t : Nat} (back : ReadsBack n C) (x : bits n)
    (h : GatePath C n .or s t) : v C x s = true → v C x t = true := by
  induction h with
  | root => exact id
  | @step i j p hj ho hr ih =>
    exact fun hv => (or_value_true back x hj ho).mpr ⟨i, hr, ih hv⟩

noncomputable def killed (C : Circuit) (n : Nat) (seed : Nat) : Finset Nat := by
  classical
  exact (Finset.range C.size).filter (fun j => GatePath C n .and (n + seed) (n + j))

theorem mem_killed {C : Circuit} {seed j : Nat} :
    j ∈ killed C n seed ↔ j < C.size ∧ GatePath C n .and (n + seed) (n + j) := by
  classical
  simp [killed]

theorem killed_path {C : Circuit} {seed i : Nat} (h : ¬ Live n (killed C n seed) i) :
    GatePath C n .and (n + seed) i := by
  by_cases hi : n ≤ i
  · have hd : i - n ∈ killed C n seed := by
      by_contra hn
      exact h (fun _ => hn)
    rw [← Nat.add_sub_of_le hi]
    exact (mem_killed.mp hd).2
  · exact False.elim (h (fun hn => (hi hn).elim))

theorem killed_kind {C : Circuit} {seed j : Nat} (h : j ∈ killed C n seed) :
    j = seed ∨ (atG C j).op = .and := by
  have hp := (mem_killed.mp h).2
  generalize he : n + j = target at hp
  cases hp with
  | root => exact Or.inl (by omega)
  | @step i k p hk ho hr =>
    have e : k = j := by omega
    exact Or.inr (e ▸ ho)

theorem or_not_killed {C : Circuit} {seed j : Nat} (hs : (atG C seed).op = .and)
    (ho : (atG C j).op = .or) : j ∉ killed C n seed := by
  intro hk
  rcases killed_kind hk with e | ha
  · subst j
    rw [hs] at ho
    cases ho
  · rw [ho] at ha
    cases ha

theorem and_surviving_inputs {C : Circuit} {seed j i : Nat} (hj : j < C.size)
    (hk : j ∉ killed C n seed) (ho : (atG C j).op = .and) (hi : i ∈ (atG C j).inputs) :
    Live n (killed C n seed) i := by
  by_contra h
  exact hk (mem_killed.mpr ⟨hj, .step (killed_path h) hj ho hi⟩)

theorem path_or_compact {C : Circuit} {seed s t : Nat}
    (hs : (atG C seed).op = .and) (h : GatePath C n .or s t)
    (hLive : Live n (killed C n seed) s) :
    Live n (killed C n seed) t ∧
      GatePath (compact C n (killed C n seed)) n .or
        (renumber n (killed C n seed) s) (renumber n (killed C n seed) t) := by
  induction h with
  | root => exact ⟨hLive, .root⟩
  | @step i j p hj ho hr ih =>
    have keepj := or_not_killed (n := n) hs ho
    refine ⟨live_gate keepj, ?_⟩
    rw [renumber_gate]
    apply GatePath.step ih.2 (compact_valid hj keepj)
    · rw [compact_at hj keepj]
      exact ho
    · rw [compact_at hj keepj]
      exact inputs_pruned_iff.mpr ⟨i, hr, ih.1, rfl⟩

theorem cutValue_sound {C : Circuit} (mono : Monotone2 C) (back : ReadsBack n C)
    (x : bits n) (seed : Nat) {i : Nat} (hi : i < n + C.size) :
    (cutValue C n (killed C n seed) x i = true → v C x i = true) ∧
      ((i < n + seed ∨ v C x (n + seed) = false) →
        cutValue C n (killed C n seed) x i = v C x i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hraw : i < n
    · rw [cutValue_raw x hraw]
      exact ⟨id, fun _ => rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    have hj : j < C.size := by omega
    by_cases hk : j ∉ killed C n seed
    · have hgate := mono _ (at_eq C hj ▸ List.getElem_mem hj)
      have hcases : (atG C j).op = .and ∨ (atG C j).op = .or := by simpa using hgate.1
      have hprev (w : Nat) (hw : w ∈ (atG C j).inputs) :=
        ih w (back j hj w hw) (by have := back j hj w hw; omega)
      have hpropagate {w : Nat} (hw : w ∈ (atG C j).inputs)
          (h : n + j < n + seed ∨ v C x (n + seed) = false) :
          cutValue C n (killed C n seed) x w = v C x w :=
        (hprev w hw).2 (h.imp (lt_trans (back j hj w hw)) id)
      rcases hcases with ha | ho
      · have hcut := cut_and_true mono back x hj hk ha
          (fun _ => and_surviving_inputs hj hk ha)
        have hold := and_value_true back x hj ha
        have hmono (h : cutValue C n (killed C n seed) x (n + j) = true) :
            v C x (n + j) = true :=
          hold.mpr (fun w hw => (hprev w hw).1 (hcut.mp h w hw))
        refine ⟨hmono, fun h => Bool.eq_iff_iff.mpr ⟨hmono, fun ht => ?_⟩⟩
        exact hcut.mpr fun w hw => hpropagate hw h ▸ hold.mp ht w hw
      · have hcut := cut_or_true mono back x hj hk ho
        have hold := or_value_true back x hj ho
        have hmono (h : cutValue C n (killed C n seed) x (n + j) = true) :
            v C x (n + j) = true := by
          obtain ⟨w, hw, ht⟩ := hcut.mp h
          exact hold.mpr ⟨w, hw, (hprev w hw).1 ht⟩
        refine ⟨hmono, fun h => Bool.eq_iff_iff.mpr ⟨hmono, fun ht => ?_⟩⟩
        obtain ⟨w, hw, hwt⟩ := hold.mp ht
        exact hcut.mpr ⟨w, hw, hpropagate hw h ▸ hwt⟩
    · have hd := (mem_killed.mp (of_not_not hk)).2
      have hdrop : ¬ Live n (killed C n seed) (n + j) := by
        simpa using hk
      rw [cutValue, ite_eq_right hdrop]
      refine ⟨by simp, fun h => ?_⟩
      rcases h with hlt | hf
      · exact False.elim (Nat.not_lt_of_ge (path_order back hd) hlt)
      · cases hv : v C x (n + j) with
        | false => rfl
        | true =>
          have hs := path_and_true back x hd hv
          rw [hf] at hs
          cases hs

theorem compact_wire_valid {C : Circuit} {R : Finset Nat} {i : Nat}
    (hi : i < n + C.size) (h : Live n R i) :
    renumber n R i < n + (compact C n R).size := by
  by_cases hraw : i < n
  · rw [renumber, ite_eq_left hraw]
    omega
  · have hw : i = n + (i - n) := by omega
    have hj : i - n < C.size := by omega
    have hk := compact_valid (n := n) (R := R) hj (h (by omega))
    conv_lhs => rw [hw, renumber_gate]
    omega

/-- Delete an AND reading an OR ancestor of the first observation. The new list preserves
    the Boolean union of the two observations and weakly lowers each one individually. -/
theorem deleteAndConsumer {C : Circuit} (mono : Monotone2 C) (back : ReadsBack n C)
    {seed w a b : Nat} (hseed : seed < C.size) (andSeed : (atG C seed).op = .and)
    (reads : w ∈ (atG C seed).inputs) (path : GatePath C n .or w a)
    (ha : a < n + C.size) (hb : b < n + C.size)
    (unread : ∀ g ∈ C.gates, a ∉ g.inputs ∧ b ∉ g.inputs)
    (exclusiveB : ∃ x : bits n, v C x b = true ∧ v C x a = false)
    (lastOr : (atG C (C.size - 1)).op = .or) :
    ∃ (D : Circuit) (a' b' : Nat),
      D.size < C.size ∧ Monotone2 D ∧ ReadsBack n D ∧
      a' < n + D.size ∧ b' < n + D.size ∧
      (∀ g ∈ D.gates, a' ∉ g.inputs ∧ b' ∉ g.inputs) ∧
      (atG D (D.size - 1)).op = .or ∧
      (∀ x : bits n,
        (v D x a' = true → v C x a = true) ∧ (v D x b' = true → v C x b = true) ∧
        (v D x a' || v D x b') = (v C x a || v C x b)) := by
  let R := killed C n seed
  have hw : w < n + seed := back seed hseed w reads
  have hw' : w < n + C.size := by omega
  have hwLive : Live n R w := by
    by_contra hd
    exact (Nat.not_lt_of_ge (path_order back (killed_path hd))) hw
  obtain ⟨haLive, newPath⟩ := path_or_compact andSeed path hwLive
  have hbLive : Live n R b := by
    by_contra hd
    obtain ⟨x, hb', ha'⟩ := exclusiveB
    have hq := path_and_true back x (killed_path hd) hb'
    have hwt := (and_value_true back x hseed andSeed).mp hq w reads
    have hat := path_or_true back x path hwt
    rw [ha'] at hat
    cases hat
  let D := compact C n R
  have hmodel := compact_model mono back R
  have hu := compact_unread haLive (fun g hg => (unread g hg).1)
  have hv := compact_unread hbLive (fun g hg => (unread g hg).2)
  refine ⟨D, renumber n R a, renumber n R b,
    compact_size_lt (n := n) hseed (mem_killed.mpr ⟨hseed, .root⟩),
    hmodel.1, hmodel.2, compact_wire_valid ha haLive, compact_wire_valid hb hbLive,
    fun g hg => ⟨hu g hg, hv g hg⟩,
    compact_last_or (n := n) (by omega) lastOr (or_not_killed andSeed lastOr), ?_⟩
  intro x
  have hA := cutValue_sound mono back x seed ha
  have hB := cutValue_sound mono back x seed hb
  rw [cutValue, ite_eq_left haLive] at hA
  rw [cutValue, ite_eq_left hbLive] at hB
  refine ⟨hA.1, hB.1, Bool.eq_iff_iff.mpr ?_⟩
  simp only [Bool.or_eq_true]
  refine ⟨Or.imp hA.1 hB.1, fun hor => ?_⟩
  cases hs : v C x (n + seed) with
  | false =>
    rw [hA.2 (Or.inr hs), hB.2 (Or.inr hs)]
    exact hor
  | true =>
    apply Or.inl
    apply path_or_true hmodel.2 x newPath
    have hW := (cutValue_sound mono back x seed hw').2 (Or.inl hw)
    rw [cutValue, ite_eq_left hwLive] at hW
    exact hW.trans ((and_value_true back x hseed andSeed).mp hs w reads)

end PEqualNP.Research.DeleteAndConsumer

namespace PEqualNP.Research.L17495

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Research.DeleteAndConsumer (GatePath bits v deleteAndConsumer)

def differences : Finset (Fin 13) := {0, 1, 3, 9}

def isQuadrangle (Q : Finset (Fin 13)) : Prop :=
  Q.card = 4 ∧ ∀ l : Fin 13, {p ∈ Q | p - l ∈ differences}.card ≤ 2

def pairInput (p l : Fin 13) : List Bool :=
  (List.ofFn fun i : Fin 13 => decide (i = p)) ++
  List.ofFn fun i : Fin 13 => decide (i = l)

def quadrangleInput (Q : Finset (Fin 13)) : List Bool :=
  (List.ofFn fun p : Fin 13 => decide (p ∈ Q)) ++
  List.ofFn fun l : Fin 13 => decide (∀ p ∈ Q, p - l ∉ differences)

def observed (C : Circuit) (w : Nat) (input : List Bool) : Bool :=
  (C.wires input).getD w false

/-- The hypotheses of L-meta-17495 with a gate count below 63. -/
structure SmallCounterexample (C : Circuit) (a b : Nat) : Prop where
  mono : Monotone2 C
  back : ReadsBack 26 C
  validA : a < 26 + C.size
  validB : b < 26 + C.size
  unread : ∀ g ∈ C.gates, a ∉ g.inputs ∧ b ∉ g.inputs
  incident : ∀ p l : Fin 13, p - l ∈ differences →
    observed C a (pairInput p l) = true ∨ observed C b (pairInput p l) = true
  silent : ∀ Q : Finset (Fin 13), isQuadrangle Q →
    observed C a (quadrangleInput Q) = false ∧ observed C b (quadrangleInput Q) = false
  exclusiveA : ∃ p l : Fin 13, p - l ∈ differences ∧
    observed C a (pairInput p l) = true ∧ observed C b (pairInput p l) = false
  exclusiveB : ∃ p l : Fin 13, p - l ∈ differences ∧
    observed C b (pairInput p l) = true ∧ observed C a (pairInput p l) = false
  lastOr : (gateAt C (C.size - 1)).op = .or
  small : C.size ≤ 62

theorem SmallCounterexample.swap {C : Circuit} {a b : Nat}
    (h : SmallCounterexample C a b) : SmallCounterexample C b a :=
  ⟨h.mono, h.back, h.validB, h.validA, fun g hg => (h.unread g hg).symm,
    fun p l hp => (h.incident p l hp).symm, fun Q hQ => (h.silent Q hQ).symm,
    h.exclusiveB, h.exclusiveA, h.lastOr, h.small⟩

private theorem pairLength (p l : Fin 13) : (pairInput p l).length = 26 := by
  simp [pairInput]

private theorem quadrangleLength (Q : Finset (Fin 13)) : (quadrangleInput Q).length = 26 := by
  simp [quadrangleInput]

private def inputBits (xs : List Bool) : bits 26 := fun i => xs.getD i.val false

private theorem ofFn_inputBits {xs : List Bool} (h : xs.length = 26) :
    List.ofFn (inputBits xs) = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj

private theorem observed_bits {xs : List Bool} (h : xs.length = 26)
    (C : Circuit) (w : Nat) : v C (inputBits xs) w = observed C w xs := by
  simp only [v, observed, ofFn_inputBits h]

private theorem lower_false {before after : Bool}
    (h : after = true → before = true) (hf : before = false) : after = false := by
  cases he : after with
  | false => rfl
  | true =>
    have ht := h he
    rw [hf] at ht
    cases ht

private theorem no_and_consumer_left {C : Circuit} {a b w j : Nat}
    (h : SmallCounterexample C a b)
    (minimum : ∀ (D : Circuit) (a' b' : Nat), SmallCounterexample D a' b' → C.size ≤ D.size)
    (path : GatePath C 26 .or w a)
    (valid : j < C.size) (andGate : (gateAt C j).op = .and) : w ∉ (gateAt C j).inputs := by
  intro reads
  have exclusive : ∃ x : bits 26, v C x b = true ∧ v C x a = false := by
    obtain ⟨p, l, _, hb, ha⟩ := h.exclusiveB
    exact ⟨inputBits (pairInput p l), by rwa [observed_bits (pairLength p l)],
      by rwa [observed_bits (pairLength p l)]⟩
  obtain ⟨D, a', b', smaller, mono, back, va, vb, unread, lastOr, transport⟩ :=
    deleteAndConsumer h.mono h.back valid andGate reads path h.validA h.validB h.unread
      exclusive h.lastOr
  have onTest (xs : List Bool) (len : xs.length = 26) :
      (observed D a' xs = true → observed C a xs = true) ∧
        (observed D b' xs = true → observed C b xs = true) ∧
        (observed D a' xs || observed D b' xs) = (observed C a xs || observed C b xs) := by
    simpa only [observed_bits len] using transport (inputBits xs)
  have hD : SmallCounterexample D a' b' := by
    refine ⟨mono, back, va, vb, unread, ?_, ?_, ?_, ?_, lastOr, smaller.le.trans h.small⟩
    · intro p l inc
      have same := (onTest (pairInput p l) (pairLength p l)).2.2
      exact Bool.or_eq_true_iff.mp (same.trans (Bool.or_eq_true_iff.mpr (h.incident p l inc)))
    · intro Q hQ
      obtain ⟨ha, hb⟩ := h.silent Q hQ
      obtain ⟨la, lb, _⟩ := onTest (quadrangleInput Q) (quadrangleLength Q)
      exact ⟨lower_false la ha, lower_false lb hb⟩
    · obtain ⟨p, l, near, ha, hb⟩ := h.exclusiveA
      obtain ⟨_, lb, same⟩ := onTest (pairInput p l) (pairLength p l)
      have hb' := lower_false lb hb
      exact ⟨p, l, near, by simpa [ha, hb, hb'] using same, hb'⟩
    · obtain ⟨p, l, near, hb, ha⟩ := h.exclusiveB
      obtain ⟨la, _, same⟩ := onTest (pairInput p l) (pairLength p l)
      have ha' := lower_false la ha
      exact ⟨p, l, near, by simpa [ha, hb, ha'] using same, ha'⟩
  exact (Nat.not_le_of_lt smaller) (minimum D a' b' hD)

/-- No AND can read an OR ancestor of either designated sink in a minimum counterexample. -/
theorem no_and_consumer {C : Circuit} {a b w j : Nat}
    (h : SmallCounterexample C a b)
    (minimum : ∀ (D : Circuit) (a' b' : Nat), SmallCounterexample D a' b' → C.size ≤ D.size)
    (path : GatePath C 26 .or w a ∨ GatePath C 26 .or w b)
    (valid : j < C.size) (andGate : (gateAt C j).op = .and) : w ∉ (gateAt C j).inputs := by
  rcases path with left | right
  · exact no_and_consumer_left h minimum left valid andGate
  · exact no_and_consumer_left h.swap minimum right valid andGate

end PEqualNP.Research.L17495

namespace PEqualNP.Research.L17495

open PEqualNP.CircuitLowerBounds

theorem desk_iff_no_counterexample :
    (∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),   PEqualNP.MetaComplexity.Monotone2 x1 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →       x2 < (26 : ℕ) + x1.size →         x3 < (26 : ℕ) + x1.size →           (∀ x8 ∈ x1.gates, x2 ∉ x8.inputs ∧ x3 ∉ x8.inputs) →             have x9 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};             have x10 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x10 x11 : Fin (13 : ℕ)) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x10)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x11);             have x11 : Finset (Fin (13 : ℕ)) → List Bool := fun (x11 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 ∈ x11)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (∀ x13 ∈ x11, x13 - x12 ∉ x9);             have x12 : Finset (Fin (13 : ℕ)) → Prop := fun (x12 : Finset (Fin (13 : ℕ))) => x12.card = (4 : ℕ) ∧ ∀ (x13 : Fin (13 : ℕ)), {x14 ∈ x12 | x14 - x13 ∈ x9}.card ≤ (2 : ℕ);             have x13 : ℕ → List Bool → Bool := fun (x13 : ℕ) (x14 : List Bool) => (x1.wires x14).getD x13 Bool.false;             (∀ (x14 x15 : Fin (13 : ℕ)), x14 - x15 ∈ x9 → x13 x2 (x10 x14 x15) = Bool.true ∨ x13 x3 (x10 x14 x15) = Bool.true) → (∀ (x15 : Finset (Fin (13 : ℕ))), x12 x15 → x13 x2 (x11 x15) = Bool.false ∧ x13 x3 (x11 x15) = Bool.false) → (∃ (x16 : Fin (13 : ℕ)) (x17 : Fin (13 : ℕ)), x16 - x17 ∈ x9 ∧ x13 x2 (x10 x16 x17) = Bool.true ∧ x13 x3 (x10 x16 x17) = Bool.false) → (∃ (x17 : Fin (13 : ℕ)) (x18 : Fin (13 : ℕ)), x17 - x18 ∈ x9 ∧ x13 x3 (x10 x17 x18) = Bool.true ∧ x13 x2 (x10 x17 x18) = Bool.false) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or → (63 : ℕ) ≤ x1.size) ↔
    ¬ ∃ (C : Circuit) (a b : ℕ), SmallCounterexample C a b := by
  constructor
  · intro full
    rintro ⟨C, a, b, h⟩
    have lower := full C a b h.mono h.back h.validA h.validB h.unread h.incident
      h.silent h.exclusiveA h.exclusiveB h.lastOr
    have upper := h.small
    omega
  · intro absent C a b mono back av bv unread
    dsimp only
    intro incident silent exclusiveA exclusiveB lastOr
    by_contra! small
    exact absent ⟨C, a, b, ⟨mono, back, av, bv, unread, incident, silent, exclusiveA,
      exclusiveB, lastOr, by omega⟩⟩

end PEqualNP.Research.L17495

#print axioms PEqualNP.Research.DeleteAndConsumer.deleteAndConsumer
#print axioms PEqualNP.Research.L17495.no_and_consumer
#print axioms PEqualNP.Research.L17495.desk_iff_no_counterexample
