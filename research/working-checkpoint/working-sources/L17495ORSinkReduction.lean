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

namespace PEqualNP.Research.ORBypass

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.Research.DeleteAndConsumer

variable {n : Nat}

def substitute (n k q i : Nat) : Nat :=
  if i = n + k then q else i

theorem substitute_le {k q : Nat} (hq : q < n + k) (i : Nat) :
    substitute n k q i ≤ i := by
  unfold substitute
  split_ifs <;> omega

theorem live_singleton {i k : Nat} : Live n {k} i ↔ i ≠ n + k := by
  constructor
  · intro h hi
    subst i
    exact (h (by omega)) (by simp)
  · intro h hi hr
    have he := Finset.mem_singleton.mp hr
    apply h
    omega

theorem substitute_live {k q : Nat} (hq : q < n + k) (i : Nat) :
    Live n {k} (substitute n k q i) := by
  rw [live_singleton]
  unfold substitute
  split_ifs <;> omega

def aliasGate (n k q : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (substitute n k q)⟩

def aliased (C : Circuit) (n k q : Nat) : Circuit :=
  ⟨C.gates.map (aliasGate n k q), 0⟩

theorem aliased_size (C : Circuit) (n k q : Nat) : (aliased C n k q).size = C.size :=
  List.length_map _

theorem aliased_at {C : Circuit} {k q j : Nat} (hj : j < C.size) :
    atG (aliased C n k q) j = aliasGate n k q (atG C j) := by
  rw [at_eq _ (by simpa only [aliased_size] using hj), at_eq C hj]
  exact List.getElem_map _

theorem aliased_model {C : Circuit} {k q : Nat} (mono : Monotone2 C) (back : ReadsBack n C)
    (hq : q < n + k) : Monotone2 (aliased C n k q) ∧ ReadsBack n (aliased C n k q) := by
  constructor
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    simpa [aliasGate] using mono a ha
  · intro j hj i hi
    change j < (aliased C n k q).size at hj
    have hj' : j < C.size := by simpa only [aliased_size] using hj
    change i ∈ (atG (aliased C n k q) j).inputs at hi
    rw [aliased_at hj'] at hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    exact lt_of_le_of_lt (substitute_le hq a) (back j hj' a ha)

def bypass (C : Circuit) (n k q : Nat) : Circuit :=
  compact (aliased C n k q) n {k}

abbrev bypassIndex (n k q i : Nat) := renumber n {k} (substitute n k q i)

theorem bypass_model {C : Circuit} {k q : Nat} (mono : Monotone2 C) (back : ReadsBack n C)
    (hq : q < n + k) : Monotone2 (bypass C n k q) ∧ ReadsBack n (bypass C n k q) :=
  compact_model (aliased_model mono back hq).1 (aliased_model mono back hq).2 _

theorem bypass_smaller {C : Circuit} {k q : Nat} (hk : k < C.size) :
    (bypass C n k q).size < C.size := by
  have ht : k < (aliased C n k q).size := by simpa only [aliased_size] using hk
  simpa only [bypass, aliased_size] using compact_size_lt (n := n) ht
    (Finset.mem_singleton_self k)

theorem bypass_index_valid {C : Circuit} {k q i : Nat} (hq : q < n + k)
    (hi : i < n + C.size) : bypassIndex n k q i < n + (bypass C n k q).size :=
  compact_wire_valid (by rw [aliased_size]; exact (substitute_le hq i).trans_lt hi)
    (substitute_live hq i)

theorem bypass_last {C : Circuit} {k q : Nat} (hk : k < C.size - 1)
    (ho : (atG C (C.size - 1)).op = .or) :
    (atG (bypass C n k q) ((bypass C n k q).size - 1)).op = .or := by
  apply compact_last_or
  · rw [aliased_size]; omega
  · rw [aliased_size, aliased_at (by omega : C.size - 1 < C.size)]
    exact ho
  · rw [aliased_size, Finset.mem_singleton]
    omega

theorem bypass_unread {C : Circuit} {k q a : Nat} (hq : q < n + k)
    (h : ∀ j < C.size, j ≠ k → ∀ i ∈ (atG C j).inputs,
      substitute n k q i ≠ substitute n k q a) :
    ∀ g ∈ (bypass C n k q).gates, bypassIndex n k q a ∉ g.inputs := by
  intro g hg hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have hmem := List.mem_filter.mp hj
  have jvalid : j < C.size := by
    rw [← aliased_size C n k q]
    exact List.mem_range.mp hmem.1
  have hne : j ≠ k := by
    simpa using (of_decide_eq_true hmem.2 : j ∉ ({k} : Finset Nat))
  obtain ⟨w, hw, hl, he⟩ := inputs_pruned_iff.mp hr
  rw [aliased_at jvalid] at hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact h j jvalid hne i hi (renumber_inj hl (substitute_live hq a) he)

def valueAfter (C : Circuit) (n k q : Nat) (x : bits n) (i : Nat) : Bool :=
  v (bypass C n k q) x (bypassIndex n k q i)

theorem valueAfter_root {C : Circuit} {k q : Nat} (hq : q < n + k) (x : bits n) :
    valueAfter C n k q x (n + k) = valueAfter C n k q x q := by
  simp [valueAfter, bypassIndex, substitute, show q ≠ n + k by omega]

theorem valueAfter_input {C : Circuit} {k q i : Nat} (x : bits n) (hi : i < n) :
    valueAfter C n k q x i = v C x i := by
  simp only [valueAfter, substitute, ite_eq_right (show i ≠ n + k by omega), renumber,
    ite_eq_left hi, inp _ _ _ hi]

theorem valueAfter_at {C : Circuit} {k q j : Nat} (mono : Monotone2 C) (back : ReadsBack n C)
    (hq : q < n + k) (hj : j < C.size) (hne : j ≠ k) (x : bits n) :
    valueAfter C n k q x (n + j) =
      (atG C j).op.eval ((atG C j).inputs.map (valueAfter C n k q x)) := by
  have hj' : j < (aliased C n k q).size := by simpa only [aliased_size] using hj
  have keep : j ∉ ({k} : Finset Nat) := by simpa using hne
  have he : n + j ≠ n + k := by omega
  have hfilter : (((atG C j).inputs.map (substitute n k q)).filter
      (fun i => decide (Live n {k} i))) = (atG C j).inputs.map (substitute n k q) := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    exact decide_eq_true (substitute_live hq a)
  unfold valueAfter bypassIndex
  have hValue := at_value (compact (aliased C n k q) n {k}) (bypass_model mono back hq).2
    x (compact_valid hj' keep)
  rw [substitute, ite_eq_right he, renumber_gate, bypass, hValue, compact_at hj' keep]
  simp only [prunedGate, aliased_at hj, hfilter, aliasGate, List.map_map, Function.comp_def]

theorem valueAfter_sound {C : Circuit} {k q : Nat} (mono : Monotone2 C)
    (back : ReadsBack n C) (hq : q < n + k) (x : bits n)
    (seedLower : v C x q = true → v C x (n + k) = true) {i : Nat} (hi : i < n + C.size) :
    (valueAfter C n k q x i = true → v C x i = true) ∧
    ((i < n + k ∨ (v C x (n + k) = true → v C x q = true)) →
      valueAfter C n k q x i = v C x i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases raw : i < n
    · rw [valueAfter_input _ raw]
      exact ⟨id, fun _ => rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    have hj : j < C.size := by omega
    by_cases hne : j = k
    · subst j
      rw [valueAfter_root hq, (ih q hq (hq.trans hi)).2 (Or.inl hq)]
      exact ⟨seedLower, fun h => Bool.eq_iff_iff.mpr ⟨seedLower, h.resolve_left (by omega)⟩⟩
    · have hkind : (atG C j).op = .and ∨ (atG C j).op = .or := by
        simpa using (mono _ (at_eq C hj ▸ List.getElem_mem hj)).1
      have earlier (w : Nat) (hw : w ∈ (atG C j).inputs) :=
        ih w (back j hj w hw) ((back j hj w hw).trans hi)
      have same {w : Nat} (hw : w ∈ (atG C j).inputs)
          (h : n + j < n + k ∨ (v C x (n + k) = true → v C x q = true)) :=
        (earlier w hw).2 (h.imp (lt_trans (back j hj w hw)) id)
      rcases hkind with ha | ho
      · have hnew : valueAfter C n k q x (n + j) = true ↔
            ∀ w ∈ (atG C j).inputs, valueAfter C n k q x w = true := by
          simp [valueAfter_at mono back hq hj hne x, ha, GateOp.eval, List.all_eq_true]
        have hold := and_value_true back x hj ha
        have hmono (ht : valueAfter C n k q x (n + j) = true) : v C x (n + j) = true :=
          hold.mpr (fun w hw => (earlier w hw).1 (hnew.mp ht w hw))
        refine ⟨hmono, fun h => Bool.eq_iff_iff.mpr ⟨hmono, fun ht => ?_⟩⟩
        exact hnew.mpr fun w hw => (same hw h).trans (hold.mp ht w hw)
      · have hnew : valueAfter C n k q x (n + j) = true ↔
            ∃ w ∈ (atG C j).inputs, valueAfter C n k q x w = true := by
          simp [valueAfter_at mono back hq hj hne x, ho, GateOp.eval, List.any_eq_true]
        have hold := or_value_true back x hj ho
        have hmono (ht : valueAfter C n k q x (n + j) = true) : v C x (n + j) = true := by
          obtain ⟨w, hw, hwt⟩ := hnew.mp ht
          exact hold.mpr ⟨w, hw, (earlier w hw).1 hwt⟩
        refine ⟨hmono, fun h => Bool.eq_iff_iff.mpr ⟨hmono, fun ht => ?_⟩⟩
        obtain ⟨w, hw, hwt⟩ := hold.mp ht
        exact hnew.mpr ⟨w, hw, (same hw h).trans hwt⟩

theorem valueAfter_or_step {C : Circuit} {k q j i : Nat} (mono : Monotone2 C)
    (back : ReadsBack n C) (hq : q < n + k) (hj : j < C.size) (hne : j ≠ k)
    (ho : (atG C j).op = .or) (hr : i ∈ (atG C j).inputs) (x : bits n)
    (ht : valueAfter C n k q x i = true) : valueAfter C n k q x (n + j) = true := by
  rw [valueAfter_at mono back hq hj hne x, ho, GateOp.eval, List.any_eq_true]
  exact ⟨valueAfter C n k q x i, List.mem_map.mpr ⟨i, hr, rfl⟩, ht⟩

/-- A path that starts after the dropped operand keeps working even if it later crosses
    the bypassed gate. In that case it must use the gate's retained operand. -/
theorem valueAfter_later_or_path {C : Circuit} {k q w s t : Nat} (mono : Monotone2 C)
    (back : ReadsBack n C) (hq : q < n + k)
    (covered : ∀ i ∈ (atG C k).inputs, i = w ∨ i = q)
    (hws : w < s) (path : GatePath C n .or s t) (x : bits n) :
    valueAfter C n k q x s = true → valueAfter C n k q x t = true := by
  induction path with
  | root => exact id
  | @step i j prev hj hjOr hr ih =>
    intro ht
    by_cases he : j = k
    · subst j
      have wi := hws.trans_le (path_order back prev)
      have iq := (covered i hr).resolve_left (by omega)
      rw [valueAfter_root hq]
      exact (congrArg (valueAfter C n k q x) iq).symm.trans (ih ht)
    · exact valueAfter_or_step mono back hq hj he hjOr hr x (ih ht)

theorem no_path_from_unread {C : Circuit} {s t : Nat} {op : GateOp}
    (path : GatePath C n op s t) (unread : ∀ g ∈ C.gates, s ∉ g.inputs) : t = s := by
  induction path with
  | root => rfl
  | @step i j prev hj ho hr ih =>
    subst i
    exact False.elim (unread _ (at_eq C hj ▸ List.getElem_mem hj) hr)

theorem path_first {C : Circuit} {s t : Nat} {op : GateOp}
    (path : GatePath C n op s t) (different : s ≠ t) :
    ∃ j < C.size, (atG C j).op = op ∧ s ∈ (atG C j).inputs ∧
      GatePath C n op (n + j) t := by
  induction path with
  | root => exact (different rfl).elim
  | @step i j prev hj ho hr ih =>
    by_cases h : s = i
    · exact ⟨j, hj, ho, h.symm ▸ hr, .root⟩
    · obtain ⟨k, hk, hko, hkr, pk⟩ := ih h
      exact ⟨k, hk, hko, hkr, .step pk hj ho hr⟩

end PEqualNP.Research.ORBypass

namespace PEqualNP.Research.L17495

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Research.DeleteAndConsumer PEqualNP.Research.ORBypass

abbrev SmallestSize (C : Circuit) : Prop :=
  ∀ (D : Circuit) (a b : Nat), SmallCounterexample D a b → C.size ≤ D.size

theorem SmallCounterexample.transportBits {C D : Circuit} {a b a' b' : Nat}
    (h : SmallCounterexample C a b) (mono : Monotone2 D) (back : ReadsBack 26 D)
    (va : a' < 26 + D.size) (vb : b' < 26 + D.size)
    (unread : ∀ g ∈ D.gates, a' ∉ g.inputs ∧ b' ∉ g.inputs)
    (lastOr : (gateAt D (D.size - 1)).op = .or) (small : D.size ≤ 62)
    (transport : ∀ x : bits 26,
      (v D x a' = true → v C x a = true) ∧ (v D x b' = true → v C x b = true) ∧
      (v D x a' || v D x b') = (v C x a || v C x b)) :
    SmallCounterexample D a' b' := by
  have onTest (xs : List Bool) (len : xs.length = 26) :
      (observed D a' xs = true → observed C a xs = true) ∧
        (observed D b' xs = true → observed C b xs = true) ∧
        (observed D a' xs || observed D b' xs) = (observed C a xs || observed C b xs) := by
    simpa only [observed_bits len] using transport (inputBits xs)
  refine ⟨mono, back, va, vb, unread, ?_, ?_, ?_, ?_, lastOr, small⟩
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

private theorem two_operand_alias (xs : List Nat) {w : Nat}
    (arity : xs.length ≤ 2) (hw : w ∈ xs) :
    ∃ q ∈ xs, ∀ i ∈ xs, i = w ∨ i = q := by
  cases xs with
  | nil => simp at hw
  | cons x rest =>
    cases rest with
    | nil =>
      have e : w = x := by simpa using hw
      subst w
      exact ⟨x, by simp, by simp⟩
    | cons y rest =>
      have er : rest = [] := by
        cases rest with
        | nil => rfl
        | cons z tail => simp at arity
      subst rest
      have h : w = x ∨ w = y := by simpa using hw
      rcases h with rfl | rfl
      · refine ⟨y, by simp, ?_⟩
        simp
      · refine ⟨x, by simp, ?_⟩
        simp [or_comm]

private theorem impossible_bypass {C : Circuit} {a b k q w j t : Nat}
    (h : SmallCounterexample C a b) (minimum : SmallestSize C)
    (hk : k < C.size - 1) (hkind : (gateAt C k).op = .or)
    (hrw : w ∈ (gateAt C k).inputs) (hrq : q ∈ (gateAt C k).inputs)
    (covered : ∀ i ∈ (gateAt C k).inputs, i = w ∨ i = q)
    (hj : j < C.size) (altKind : (gateAt C j).op = .or) (altRead : w ∈ (gateAt C j).inputs)
    (different : j ≠ k) (path : GatePath C 26 .or (26 + j) t)
    (ends : t = a ∨ t = b)
    (unread : ∀ g ∈ (bypass C 26 k q).gates,
      bypassIndex 26 k q a ∉ g.inputs ∧ bypassIndex 26 k q b ∉ g.inputs) : False := by
  have hk' : k < C.size := by omega
  have wBefore := h.back k hk' w hrw
  have qBefore := h.back k hk' q hrq
  have altBefore := h.back j hj w altRead
  have smaller := bypass_smaller (n := 26) (q := q) hk'
  have model := bypass_model h.mono h.back qBefore
  refine (Nat.not_le_of_lt smaller) (minimum _ _ _ (h.transportBits model.1 model.2
    (bypass_index_valid qBefore h.validA) (bypass_index_valid qBefore h.validB)
    unread (bypass_last hk h.lastOr) (smaller.le.trans h.small) ?_))
  intro x
  have oldOr := or_value_true h.back x hk' hkind
  have seedLower (hq : v C x q = true) : v C x (26 + k) = true := oldOr.mpr ⟨q, hrq, hq⟩
  have lowerA := valueAfter_sound h.mono h.back qBefore x seedLower h.validA
  have lowerB := valueAfter_sound h.mono h.back qBefore x seedLower h.validB
  change (valueAfter C 26 k q x a = true → v C x a = true) ∧
    (valueAfter C 26 k q x b = true → v C x b = true) ∧
    (valueAfter C 26 k q x a || valueAfter C 26 k q x b) = (v C x a || v C x b)
  refine ⟨lowerA.1, lowerB.1, Bool.eq_iff_iff.mpr ?_⟩
  simp only [Bool.or_eq_true]
  refine ⟨Or.imp lowerA.1 lowerB.1, fun original => ?_⟩
  cases hw : v C x w with
  | false =>
    have seedAgreement (ht : v C x (26 + k) = true) : v C x q = true := by
      obtain ⟨i, hi, hv⟩ := oldOr.mp ht
      rcases covered i hi with e | e
      · rw [e, hw] at hv
        cases hv
      · exact e ▸ hv
    rw [lowerA.2 (Or.inr seedAgreement), lowerB.2 (Or.inr seedAgreement)]
    exact original
  | true =>
    have en : w < 26 + C.size := by omega
    have afterW := ((valueAfter_sound h.mono h.back qBefore x seedLower en).2
      (Or.inl wBefore)).trans hw
    have afterJ := valueAfter_or_step h.mono h.back qBefore hj different altKind altRead x afterW
    have afterT :=
      valueAfter_later_or_path h.mono h.back qBefore covered altBefore path x afterJ
    rcases ends with e | e
    · exact Or.inl (e ▸ afterT)
    · exact Or.inr (e ▸ afterT)

theorem no_internal_or_branch {C : Circuit} {a b k w j t : Nat}
    (h : SmallCounterexample C a b) (minimum : SmallestSize C)
    (hk : k < C.size - 1) (hkind : (gateAt C k).op = .or)
    (notA : a ≠ 26 + k) (notB : b ≠ 26 + k)
    (hj : j < C.size) (altKind : (gateAt C j).op = .or) (altRead : w ∈ (gateAt C j).inputs)
    (different : j ≠ k) (path : GatePath C 26 .or (26 + j) t)
    (ends : t = a ∨ t = b) : w ∉ (gateAt C k).inputs := by
  intro hrw
  have hk' : k < C.size := by omega
  have gateIn : atG C k ∈ C.gates := at_eq C hk' ▸ List.getElem_mem hk'
  obtain ⟨q, hrq, covered⟩ := two_operand_alias _ (h.mono _ gateIn).2 hrw
  have qBefore := h.back k hk' q hrq
  have qa : q ≠ a := fun he => (h.unread _ gateIn).1 (he ▸ hrq)
  have qb : q ≠ b := fun he => (h.unread _ gateIn).2 (he ▸ hrq)
  have mkUnread (s : Nat) (hs : s ≠ 26 + k) (hq : q ≠ s)
      (silent : ∀ g ∈ C.gates, s ∉ g.inputs) :
      ∀ g ∈ (bypass C 26 k q).gates, bypassIndex 26 k q s ∉ g.inputs := by
    apply bypass_unread qBefore
    intro d hd _ i hi
    have gmem : atG C d ∈ C.gates := at_eq C hd ▸ List.getElem_mem hd
    unfold substitute
    split_ifs with he
    · exact hq
    · exact fun e => silent _ gmem (e ▸ hi)
  exact impossible_bypass h minimum hk hkind hrw hrq covered hj altKind altRead different path ends
    (fun g hg => ⟨mkUnread a notA qa (fun o ho => (h.unread o ho).1) g hg,
      mkUnread b notB qb (fun o ho => (h.unread o ho).2) g hg⟩)

end PEqualNP.Research.L17495

namespace PEqualNP.Research.ORBypass

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.Research.DeleteAndConsumer

def clearLast (C : Circuit) : Circuit :=
  ⟨C.gates.set (C.size - 1) ⟨.or, []⟩, C.output⟩

theorem clearLast_size (C : Circuit) : (clearLast C).size = C.size := by
  simp [clearLast, Circuit.size]

theorem clearLast_at {C : Circuit} {j : Nat} (hj : j < C.size) :
    atG (clearLast C) j = if j = C.size - 1 then ⟨.or, []⟩ else atG C j := by
  have hj' : j < (clearLast C).size := by simpa only [clearLast_size] using hj
  rw [at_eq _ hj', at_eq C hj]
  change (C.gates.set (C.size - 1) ⟨.or, []⟩)[j]'hj' = _
  split_ifs with e
  · subst j
    exact List.getElem_set_self hj'
  · exact List.getElem_set_ne (Ne.symm e) hj'

theorem clearLast_in {C : Circuit} {g : Gate} (hg : g ∈ (clearLast C).gates) :
    g = ⟨.or, []⟩ ∨ g ∈ C.gates := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  have hd : j < C.size := by
    change j < (clearLast C).size at hj
    simpa only [clearLast_size] using hj
  rw [← at_eq _ hj, clearLast_at hd]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (at_eq C hd ▸ List.getElem_mem hd)

theorem clearLast_model {C : Circuit} {n : Nat} (mono : Monotone2 C) (back : ReadsBack n C) :
    Monotone2 (clearLast C) ∧ ReadsBack n (clearLast C) := by
  constructor
  · intro g hg
    rcases clearLast_in hg with rfl | h
    · simp
    · exact mono g h
  · intro j hj i hi
    change j < (clearLast C).size at hj
    have hd : j < C.size := by simpa only [clearLast_size] using hj
    change i ∈ (atG (clearLast C) j).inputs at hi
    rw [clearLast_at hd] at hi
    split_ifs at hi
    · simp at hi
    · exact back j hd i hi

theorem clearLast_value {C : Circuit} {n : Nat} (mono : Monotone2 C) (back : ReadsBack n C)
    (x : bits n) {i : Nat} (hi : i < n + (C.size - 1)) :
    v (clearLast C) x i = v C x i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases raw : i < n
    · rw [inp _ _ _ raw, inp _ _ _ raw]
    obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    have hj : j < C.size := by omega
    have hj' : j < (clearLast C).size := by simpa only [clearLast_size] using hj
    rw [at_value _ (clearLast_model mono back).2 _ hj', at_value _ back _ hj,
      clearLast_at hj, ite_eq_right (show j ≠ C.size - 1 by omega)]
    congr 1
    apply List.map_congr_left
    intro i hi'
    have lt := back j hj i hi'
    exact ih i lt (lt.trans hi)

end PEqualNP.Research.ORBypass

namespace PEqualNP.Research.L17495

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Research.DeleteAndConsumer PEqualNP.Research.ORBypass

private theorem clearLast_counterexample {C : Circuit} {a b : Nat}
    (h : SmallCounterexample C a b) (ha : a < 26 + (C.size - 1))
    (hb : b < 26 + (C.size - 1)) (nonempty : 0 < C.size) :
    SmallCounterexample (clearLast C) a b := by
  have model := clearLast_model h.mono h.back
  have oldLast : C.size - 1 < C.size := by omega
  apply h.transportBits model.1 model.2
    (by simpa only [clearLast_size] using h.validA) (by simpa only [clearLast_size] using h.validB)
  · intro g hg
    rcases clearLast_in hg with rfl | original
    · simp
    · exact h.unread g original
  · change (atG (clearLast C) ((clearLast C).size - 1)).op = .or
    rw [clearLast_size, clearLast_at oldLast, ite_eq_left rfl]
  · simpa only [clearLast_size] using h.small
  · intro x
    rw [clearLast_value h.mono h.back x ha, clearLast_value h.mono h.back x hb]
    exact ⟨id, id, rfl⟩

private theorem left_exclusive_bits {C : Circuit} {a b : Nat}
    (h : SmallCounterexample C a b) : ∃ x : bits 26, v C x a = true ∧ v C x b = false := by
  obtain ⟨p, l, _, ha, hb⟩ := h.exclusiveA
  exact ⟨inputBits (pairInput p l), by rwa [observed_bits (pairLength p l)],
    by rwa [observed_bits (pairLength p l)]⟩

theorem SmallCounterexample.ne {C : Circuit} {a b : Nat} (h : SmallCounterexample C a b) : a ≠ b := by
  intro he
  obtain ⟨x, ha, hb⟩ := left_exclusive_bits h
  rw [he, hb] at ha
  cases ha

private theorem shared_or_ordered_clean {C : Circuit} {i j w : Nat}
    (h : SmallCounterexample C (26 + i) (26 + j)) (minimum : SmallestSize C)
    (ordering : i < j) (clean : C.size - 1 = j ∨ (gateAt C (C.size - 1)).inputs = [])
    (hoi : (gateAt C i).op = .or) (hoj : (gateAt C j).op = .or)
    (hwi : w ∈ (gateAt C i).inputs) (hwj : w ∈ (gateAt C j).inputs) : False := by
  have hi : i < C.size := by have := h.validA; omega
  have hj : j < C.size := by have := h.validB; omega
  have hbefore : i < C.size - 1 := by omega
  have hg : atG C i ∈ C.gates := at_eq C hi ▸ List.getElem_mem hi
  obtain ⟨q, hqi, covered⟩ := two_operand_alias _ (h.mono _ hg).2 hwi
  have qBefore := h.back i hi q hqi
  have pathQ : GatePath C 26 .or q (26 + i) := .step .root hi hoi hqi
  have hqj : q ∉ (gateAt C j).inputs := by
    intro hqj
    obtain ⟨x, yes, no⟩ := left_exclusive_bits h
    obtain ⟨t, hit, ht⟩ := (or_value_true h.back x hi hoi).mp yes
    have tj : t ∈ (gateAt C j).inputs := by
      rcases covered t hit with e | e
      · exact e.symm ▸ hwj
      · exact e.symm ▸ hqj
    have yesB := (or_value_true h.back x hj hoj).mpr ⟨t, tj, ht⟩
    rw [no] at yesB
    cases yesB
  have onlyI (k : Nat) (hk : k < C.size) (hne : k ≠ i) :
      q ∉ (gateAt C k).inputs := by
    by_cases e : k = j
    · subst k
      exact hqj
    by_cases hlast : k = C.size - 1
    · rcases clean with eLast | empty
      · exact (e (hlast.trans eLast)).elim
      · rw [hlast, empty]
        simp
    have looked : atG C k ∈ C.gates := at_eq C hk ▸ List.getElem_mem hk
    have kind : (atG C k).op = .and ∨ (atG C k).op = .or := by
      simpa using (h.mono _ looked).1
    rcases kind with kand | kor
    · exact no_and_consumer h minimum (Or.inl pathQ) hk kand
    · exact no_internal_or_branch h minimum (by omega) kor (by omega) (by omega)
        hi hoi hqi hne.symm .root (Or.inl rfl)
  have mkUnread (g : Gate) (hg : g ∈ (bypass C 26 i q).gates) :
      bypassIndex 26 i q (26 + i) ∉ g.inputs ∧ bypassIndex 26 i q (26 + j) ∉ g.inputs := by
    constructor
    · apply bypass_unread qBefore _ g hg
      intro k hk hne t ht
      have hg' : atG C k ∈ C.gates := at_eq C hk ▸ List.getElem_mem hk
      have wt : t ≠ 26 + i := fun e => (h.unread _ hg').1 (e ▸ ht)
      rw [show substitute 26 i q (26 + i) = q by simp [substitute],
        show substitute 26 i q t = t from ite_eq_right wt]
      exact fun e : t = q => onlyI k hk hne (e ▸ ht)
    · apply bypass_unread qBefore _ g hg
      intro k hk _ t ht
      have hg' : atG C k ∈ C.gates := at_eq C hk ▸ List.getElem_mem hk
      have wt : t ≠ 26 + i := fun e => (h.unread _ hg').1 (e ▸ ht)
      simpa only [substitute, ite_eq_right wt, ite_eq_right (show 26 + j ≠ 26 + i by omega)]
        using (fun e : t = 26 + j => (h.unread _ hg').2 (e ▸ ht))
  exact impossible_bypass h minimum hbefore hoi hwi hqi covered hj hoj hwj
    (by omega) .root (Or.inr rfl) mkUnread

private theorem shared_or_ordered {C : Circuit} {i j w : Nat}
    (h : SmallCounterexample C (26 + i) (26 + j)) (minimum : SmallestSize C)
    (ordering : i < j) (hoi : (gateAt C i).op = .or) (hoj : (gateAt C j).op = .or)
    (hwi : w ∈ (gateAt C i).inputs) (hwj : w ∈ (gateAt C j).inputs) : False := by
  by_cases last : C.size - 1 = j
  · exact shared_or_ordered_clean h minimum ordering (Or.inl last) hoi hoj hwi hwj
  have hi : i < C.size - 1 := by have := h.validB; omega
  have hj : j < C.size - 1 := by have := h.validB; omega
  have positive : 0 < C.size := by omega
  have h' := clearLast_counterexample h (by omega) (by omega) positive
  have min' : SmallestSize (clearLast C) := by
    intro D u v hD
    rw [clearLast_size]
    exact minimum D u v hD
  have clean : (gateAt (clearLast C) ((clearLast C).size - 1)).inputs = [] := by
    change (atG (clearLast C) ((clearLast C).size - 1)).inputs = []
    rw [clearLast_size, clearLast_at (by omega : C.size - 1 < C.size), ite_eq_left rfl]
  have eqi : atG (clearLast C) i = atG C i := by
    rw [clearLast_at (by omega : i < C.size), ite_eq_right (show i ≠ C.size - 1 by omega)]
  have eqj : atG (clearLast C) j = atG C j := by
    rw [clearLast_at (by omega : j < C.size), ite_eq_right (show j ≠ C.size - 1 by omega)]
  exact shared_or_ordered_clean h' min' ordering (Or.inr clean)
    (congrArg Gate.op eqi ▸ hoi) (congrArg Gate.op eqj ▸ hoj)
    (congrArg Gate.inputs eqi ▸ hwi) (congrArg Gate.inputs eqj ▸ hwj)

theorem no_shared_or_operand {C : Circuit} {i j w : Nat}
    (h : SmallCounterexample C (26 + i) (26 + j)) (minimum : SmallestSize C)
    (hoi : (gateAt C i).op = .or) (hoj : (gateAt C j).op = .or)
    (hwi : w ∈ (gateAt C i).inputs) (hwj : w ∈ (gateAt C j).inputs) : False := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact shared_or_ordered h minimum lt hoi hoj hwi hwj
  · exact h.ne (by omega)
  · exact shared_or_ordered h.swap minimum gt hoj hoi hwj hwi

private theorem other_sink_not_start {C : Circuit} {a b s : Nat}
    (h : SmallCounterexample C a b) (p : GatePath C 26 .or s a) : b ≠ s := by
  intro he
  have pa : GatePath C 26 .or b a := he.symm ▸ p
  exact h.ne (no_path_from_unread pa (fun g hg => (h.unread g hg).2))

/-- The two sets of OR ancestors are disjoint, including the two sink wires. -/
theorem no_common_or_ancestor {C : Circuit} {a b w : Nat}
    (h : SmallCounterexample C a b) (minimum : SmallestSize C)
    (left : GatePath C 26 .or w a) : ¬ GatePath C 26 .or w b := by
  have descend (fuel : Nat) : ∀ s, 26 + C.size - s = fuel →
      GatePath C 26 .or s a → GatePath C 26 .or s b → False := by
    induction fuel using Nat.strong_induction_on with
    | ind fuel ih =>
      intro s measure pa pb
      obtain ⟨i, hi, hoi, hsi, pia⟩ := path_first pa (other_sink_not_start h.swap pb).symm
      obtain ⟨j, hj, hoj, hsj, pjb⟩ := path_first pb (other_sink_not_start h pa).symm
      by_cases eq : i = j
      · subst j
        have hs := h.back i hi s hsi
        have decrease : 26 + C.size - (26 + i) < fuel := by omega
        exact ih _ decrease _ rfl pia pjb
      have iEnds : a = 26 + i := by
        by_contra bad
        have beforeLast : i < C.size - 1 := by
          have order := path_order h.back pia
          have bound := h.validA
          omega
        exact no_internal_or_branch h minimum beforeLast hoi bad (other_sink_not_start h pia)
          hj hoj hsj (Ne.symm eq) pjb (Or.inr rfl) hsi
      have jEnds : b = 26 + j := by
        by_contra bad
        have beforeLast : j < C.size - 1 := by
          have order := path_order h.back pjb
          have bound := h.validB
          omega
        exact no_internal_or_branch h.swap minimum beforeLast hoj bad
          (other_sink_not_start h.swap pjb) hi hoi hsi eq pia (Or.inr rfl) hsj
      have h' := h
      rw [iEnds, jEnds] at h'
      exact no_shared_or_operand h' minimum hoi hoj hsi hsj
  exact descend _ w rfl left

/-- Each wire has at most one distinct OR reader inside either sink's OR tree.
    Swapping the sinks gives the other orientation. -/
theorem or_tree_reader_unique {C : Circuit} {a b w i j : Nat}
    (h : SmallCounterexample C a b) (minimum : SmallestSize C)
    (hi : i < C.size) (hj : j < C.size)
    (hoi : (gateAt C i).op = .or) (hoj : (gateAt C j).op = .or)
    (hwi : w ∈ (gateAt C i).inputs) (hwj : w ∈ (gateAt C j).inputs)
    (pi : GatePath C 26 .or (26 + i) a) (pj : GatePath C 26 .or (26 + j) a) :
    i = j := by
  by_contra different
  have block {k m : Nat} (hkm : m ≠ k) (hm : m < C.size)
      (kindK : (gateAt C k).op = .or) (kindM : (gateAt C m).op = .or)
      (readK : w ∈ (gateAt C k).inputs) (readM : w ∈ (gateAt C m).inputs)
      (pK : GatePath C 26 .or (26 + k) a) (pM : GatePath C 26 .or (26 + m) a)
      (hne : a ≠ 26 + k) : False := by
    have beforeLast : k < C.size - 1 := by
      have order := path_order h.back pK
      have bound := h.validA
      omega
    exact no_internal_or_branch h minimum beforeLast kindK hne (other_sink_not_start h pK)
      hm kindM readM hkm pM (Or.inl rfl) readK
  by_cases endI : a = 26 + i
  · exact block different hi hoj hoi hwj hwi pj pi (by omega)
  · exact block (Ne.symm different) hj hoi hoj hwi hwj pi pj endI

end PEqualNP.Research.L17495
