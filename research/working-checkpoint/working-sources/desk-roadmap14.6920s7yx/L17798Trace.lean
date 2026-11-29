import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17798.Trace

abbrev Side (n : ℕ) := Fin n → Bool
abbrev Signal (n : ℕ) := Side n × Side n

def oneHot {n : ℕ} (p : Fin n) : Side n := fun i => decide (i = p)
def off (n : ℕ) : Side n := fun _ => false
def zeroSignal (n : ℕ) : Signal n := (off n, off n)

def Upward {n : ℕ} (X : Set (Signal n)) : Prop :=
  ∀ ⦃u v : Signal n⦄, u ≤ v → u ∈ X → v ∈ X

def Initial {n : ℕ} (W : ℕ → Set (Signal n)) : Prop :=
  ∀ p : Fin n, W p.val = {x | x.1 p = true} ∧ W (n + p.val) = {x | x.2 p = true}

def Pure {n : ℕ} (X Y : Set (Signal n)) : Prop :=
  ∃ A B : Set (Side n), X = A ×ˢ Set.univ ∧ Y = Set.univ ×ˢ B

def Steps {n : ℕ} (s : ℕ) (bad : Finset ℕ) (W : ℕ → Set (Signal n)) : Prop :=
  ∀ j < s, ∃ a b : ℕ, max a b < n + n + j ∧
    (W (n + n + j) ∈ [W a ∪ W b, W a, ∅] ∨
      W (n + n + j) = W a ∩ W b ∧ (j ∈ bad ∨ Pure (W a) (W b)))

theorem wire_mono_zero {n s i : ℕ} {bad : Finset ℕ} {W : ℕ → Set (Signal n)}
    (initial : Initial W) (steps : Steps s bad W) (hi : i < n + n + s) :
    Upward (W i) ∧ zeroSignal n ∉ W i := by
  induction i using Nat.strong_induction_on with
  | ind i earlier =>
    by_cases hp : i < n
    · have h := (initial ⟨i, hp⟩).1
      change W i = {u | u.1 ⟨i, hp⟩ = true} at h
      rw [h]
      refine ⟨?_, by simp [zeroSignal, off]⟩
      intro u v hle hu
      exact Bool.eq_true_of_true_le (hu ▸ hle.1 ⟨i, hp⟩)
    by_cases hl : i < n + n
    · let l : Fin n := ⟨i - n, by omega⟩
      have eq : n + l.val = i := by dsimp [l]; omega
      rw [← eq, (initial l).2]
      refine ⟨?_, by simp [zeroSignal, off]⟩
      intro u v hle hu
      exact Bool.eq_true_of_true_le (hu ▸ hle.2 l)
    · let j := i - (n + n)
      have eq : n + n + j = i := by dsimp [j]; omega
      have hj : j < s := by dsimp [j]; omega
      obtain ⟨a, b, before, form⟩ := steps j hj
      rw [eq] at before form
      have ha : a < i := (le_max_left _ _).trans_lt before
      have hb : b < i := (le_max_right _ _).trans_lt before
      obtain ⟨upA, zeroA⟩ := earlier a ha (ha.trans hi)
      obtain ⟨upB, zeroB⟩ := earlier b hb (hb.trans hi)
      rcases form with choices | ⟨inter, _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
        rcases choices with disj | copy | empty
        · rw [disj]
          refine ⟨?_, ?_⟩
          · intro u v hle hu
            exact hu.elim (fun ha => Or.inl (upA hle ha)) (fun hb => Or.inr (upB hle hb))
          · exact fun h => h.elim zeroA zeroB
        · rw [copy]
          exact ⟨upA, zeroA⟩
        · rw [empty]
          refine ⟨?_, Set.notMem_empty _⟩
          intro _ _ _ h
          exact False.elim h
      · rw [inter]
        refine ⟨?_, fun h => zeroA h.1⟩
        intro _ _ hle h
        exact ⟨upA hle h.1, upB hle h.2⟩

theorem pure_intersection_vanishes {n : ℕ} {X Y : Set (Signal n)}
    (pure : Pure X Y) (zeroX : zeroSignal n ∉ X) (zeroY : zeroSignal n ∉ Y) :
    (∀ p : Side n, (p, off n) ∉ X ∩ Y) ∧
      (∀ l : Side n, (off n, l) ∉ X ∩ Y) := by
  obtain ⟨A, B, hx, hy⟩ := pure
  have noA : off n ∉ A := by
    intro h
    apply zeroX
    rw [hx]
    exact ⟨h, Set.mem_univ _⟩
  have noB : off n ∉ B := by
    intro h
    apply zeroY
    rw [hy]
    exact ⟨Set.mem_univ _, h⟩
  rw [hx, hy]
  exact ⟨fun _ h => noB h.2.2, fun _ h => noA h.1.1⟩

def lineMass {n : ℕ} (y : Side n) : ℕ := Fintype.card {l : Fin n // y l = true}

def missing {n : ℕ} (I : Fin n → Fin n → Prop) [DecidableRel I] (y : Side n) : Side n :=
  fun p => decide (¬ ∃ l, I p l ∧ y l = true)

def Sound {n : ℕ} (q : ℕ) (I : Fin n → Fin n → Prop) [DecidableRel I]
    (X : Set (Signal n)) : Prop :=
  ∀ y : Side n, lineMass y ≤ q → (missing I y, y) ∉ X

theorem sound_of_subset {n q : ℕ} {I : Fin n → Fin n → Prop} [DecidableRel I]
    {X Y : Set (Signal n)} (sub : X ⊆ Y) (sound : Sound q I Y) : Sound q I X :=
  fun y hy hx => sound y hy (sub hx)

private theorem lineMass_off (n : ℕ) : lineMass (off n) = 0 := by
  let : IsEmpty {l : Fin n // off n l = true} :=
    ⟨fun l => by simpa only [off, Bool.false_eq_true] using l.property⟩
  exact Fintype.card_of_isEmpty

private theorem lineMass_oneHot {n : ℕ} (j : Fin n) : lineMass (oneHot j) ≤ 1 := by
  let f : {l : Fin n // oneHot j l = true} → Fin 1 := fun _ => 0
  have inj : Function.Injective f := by
    intro a b _
    apply Subtype.ext
    have ha : a.val = j := by simpa [oneHot] using a.property
    have hb : b.val = j := by simpa [oneHot] using b.property
    exact ha.trans hb.symm
  simpa [lineMass] using Fintype.card_le_of_injective f inj

private theorem inputs_not_sound {n q i : ℕ} {I : Fin n → Fin n → Prop} [DecidableRel I]
    {W : ℕ → Set (Signal n)} (initial : Initial W) (hq : 1 ≤ q) (hi : i < n + n) :
    ¬ Sound q I (W i) := by
  intro sound
  by_cases hp : i < n
  · have h := (initial ⟨i, hp⟩).1
    change W i = {u | u.1 ⟨i, hp⟩ = true} at h
    apply sound (off n) (by rw [lineMass_off]; exact Nat.zero_le _)
    rw [h]
    simp [missing, off]
  · let l : Fin n := ⟨i - n, by omega⟩
    have e : n + l.val = i := by dsimp [l]; omega
    apply sound (oneHot l) ((lineMass_oneHot l).trans hq)
    rw [← e, (initial l).2]
    simp [oneHot]

theorem accepting_sound_intersection
    {n q s i : ℕ} {I : Fin n → Fin n → Prop} [DecidableRel I]
    {bad : Finset ℕ} {W : ℕ → Set (Signal n)}
    (initial : Initial W) (steps : Steps s bad W) (hq : 1 ≤ q)
    (hi : i < n + n + s) {u : Signal n} (accepted : u ∈ W i) (sound : Sound q I (W i)) :
    ∃ j < s, ∃ a b : ℕ, max a b < n + n + j ∧
      W (n + n + j) = W a ∩ W b ∧ (j ∈ bad ∨ Pure (W a) (W b)) ∧
      W (n + n + j) ⊆ W i ∧ u ∈ W (n + n + j) ∧ Sound q I (W (n + n + j)) := by
  induction i using Nat.strong_induction_on with
  | ind i earlier =>
    by_cases isInput : i < n + n
    · exact (inputs_not_sound initial hq isInput sound).elim
    let j := i - (n + n)
    have eq : n + n + j = i := by dsimp [j]; omega
    have hj : j < s := by dsimp [j]; omega
    obtain ⟨a, b, before, form⟩ := steps j hj
    rcases form with choices | ⟨inter, tagged⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
      rw [eq] at before choices
      have ha : a < i := (le_max_left _ _).trans_lt before
      have hb : b < i := (le_max_right _ _).trans_lt before
      have useChild (c : ℕ) (hc : c < i) (sub : W c ⊆ W i) (hacc : u ∈ W c) :
          ∃ j < s, ∃ a b : ℕ, max a b < n + n + j ∧
            W (n + n + j) = W a ∩ W b ∧ (j ∈ bad ∨ Pure (W a) (W b)) ∧
              W (n + n + j) ⊆ W i ∧ u ∈ W (n + n + j) ∧ Sound q I (W (n + n + j)) := by
        obtain ⟨j, hj, a, b, earlier, form, tagged, path, mem, leafSound⟩ :=
          earlier c hc (hc.trans hi) hacc (sound_of_subset sub sound)
        exact ⟨j, hj, a, b, earlier, form, tagged, path.trans sub, mem, leafSound⟩
      rcases choices with disj | copy | empty
      · have member : u ∈ W a ∪ W b := disj ▸ accepted
        rcases member with left | right
        · apply useChild a ha _ left
          rw [disj]
          exact Set.subset_union_left
        · apply useChild b hb _ right
          rw [disj]
          exact Set.subset_union_right
      · exact useChild a ha (by rw [copy]) (copy ▸ accepted)
      · exact (Set.notMem_empty u (empty ▸ accepted)).elim
    · refine ⟨j, hj, a, b, before, inter, tagged, ?_, ?_, ?_⟩
      · rw [eq]
      · exact eq.symm ▸ accepted
      · exact eq.symm ▸ sound

theorem sound_singleton_incidence
    {n q : ℕ} {I : Fin n → Fin n → Prop} [DecidableRel I]
    {X : Set (Signal n)} (hq : 1 ≤ q) (up : Upward X) (sound : Sound q I X)
    {p l : Fin n} (mem : (oneHot p, oneHot l) ∈ X) : I p l := by
  by_contra non
  have leMissing : oneHot p ≤ missing I (oneHot l) := by
    intro p'
    by_cases h : p' = p
    · subst p'
      simp [missing, oneHot, non]
    · simp [oneHot, h]
  have pair_le : (oneHot p, oneHot l) ≤ (missing I (oneHot l), oneHot l) :=
    ⟨leMissing, le_rfl⟩
  exact sound (oneHot l) ((lineMass_oneHot l).trans hq) (up pair_le mem)

noncomputable def singletonSupport {n : ℕ} (X : Set (Side n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun p => oneHot p ∈ X)

theorem mem_singletonSupport {n : ℕ} {X : Set (Side n)} {p : Fin n} :
    p ∈ singletonSupport X ↔ oneHot p ∈ X := by
  classical
  simp [singletonSupport]

theorem centered_sound_rectangle
    {n q : ℕ} {I : Fin n → Fin n → Prop} [DecidableRel I]
    (unique : ∀ p p' : Fin n, p ≠ p' → ∃! l : Fin n, I p l ∧ I p' l)
    {X : Set (Signal n)} {A B : Set (Side n)}
    (hq : 1 ≤ q) (up : Upward X) (sound : Sound q I X) (rect : X = A ×ˢ B) :
    (∀ p ∈ singletonSupport A, ∀ l ∈ singletonSupport B, I p l) ∧
      ((singletonSupport A).card ≤ 1 ∨ (singletonSupport B).card ≤ 1) := by
  classical
  have contained : ∀ p ∈ singletonSupport A, ∀ l ∈ singletonSupport B, I p l := by
    intro p hp l hl
    apply sound_singleton_incidence hq up sound
    rw [rect]
    exact ⟨mem_singletonSupport.mp hp, mem_singletonSupport.mp hl⟩
  refine ⟨contained, ?_⟩
  by_cases single : (singletonSupport A).card ≤ 1
  · exact Or.inl single
  · apply Or.inr
    apply Finset.card_le_one.mpr
    intro l hl l' hl'
    obtain ⟨p, hp, p', hp', distinct⟩ := Finset.one_lt_card.mp (lt_of_not_ge single)
    obtain ⟨common, _, un⟩ := unique p p' distinct
    exact (un l ⟨contained p hp l hl, contained p' hp' l hl⟩).trans
      (un l' ⟨contained p hp l' hl', contained p' hp' l' hl'⟩).symm

theorem incident_leaf
    {n q s out : ℕ} {I : Fin n → Fin n → Prop} [DecidableRel I]
    {bad : Finset ℕ} {W : ℕ → Set (Signal n)}
    (initial : Initial W) (steps : Steps s bad W) (hq : 1 ≤ q)
    (unique : ∀ p p' : Fin n, p ≠ p' → ∃! l : Fin n, I p l ∧ I p' l)
    (hout : out < n + n + s) {p l : Fin n}
    (accepted : (oneHot p, oneHot l) ∈ W out) (sound : Sound q I (W out)) :
    ∃ j < s, W (n + n + j) ⊆ W out ∧ (oneHot p, oneHot l) ∈ W (n + n + j) ∧
      (j ∈ bad ∨
        ∃ a b : ℕ, max a b < n + n + j ∧
          ∃ A B : Set (Side n), W a = A ×ˢ Set.univ ∧ W b = Set.univ ×ˢ B ∧
            W (n + n + j) = A ×ˢ B ∧ p ∈ singletonSupport A ∧ l ∈ singletonSupport B ∧
            (∀ p' ∈ singletonSupport A, ∀ l' ∈ singletonSupport B, I p' l') ∧
            ((singletonSupport A).card ≤ 1 ∨ (singletonSupport B).card ≤ 1)) := by
  obtain ⟨j, hj, a, b, earlier, inter, tag, sub, pair, safe⟩ :=
    accepting_sound_intersection initial steps hq hout accepted sound
  refine ⟨j, hj, sub, pair, ?_⟩
  rcases tag with exceptional | ⟨A, B, left, right⟩
  · exact Or.inl exceptional
  · apply Or.inr
    have rect : W (n + n + j) = A ×ˢ B := by
      rw [inter, left, right]
      ext x
      simp
    rw [rect] at pair
    have up := (wire_mono_zero initial steps (show n + n + j < n + n + s by omega)).1
    obtain ⟨contained, centered⟩ := centered_sound_rectangle unique hq up safe rect
    exact ⟨a, b, earlier, A, B, left, right, rect,
      mem_singletonSupport.mpr pair.1, mem_singletonSupport.mpr pair.2, contained, centered⟩

private noncomputable def supportOn {n : ℕ}
    (sample : Fin n → Signal n) (X : Set (Signal n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun p => sample p ∈ X)

@[simp] private theorem mem_supportOn {n : ℕ}
    {sample : Fin n → Signal n} {X : Set (Signal n)} {p : Fin n} :
    p ∈ supportOn sample X ↔ sample p ∈ X := by
  classical
  simp [supportOn]

noncomputable def pointSupport {n : ℕ}
    (W : ℕ → Set (Signal n)) (i : ℕ) : Finset (Fin n) :=
  supportOn (fun p => (oneHot p, off n)) (W i)

noncomputable def lineSupport {n : ℕ}
    (W : ℕ → Set (Signal n)) (i : ℕ) : Finset (Fin n) :=
  supportOn (fun l => (off n, oneHot l)) (W i)

@[simp] theorem mem_pointSupport {n i : ℕ}
    {W : ℕ → Set (Signal n)} {p : Fin n} :
    p ∈ pointSupport W i ↔ (oneHot p, off n) ∈ W i :=
  mem_supportOn

@[simp] theorem mem_lineSupport {n i : ℕ}
    {W : ℕ → Set (Signal n)} {l : Fin n} :
    l ∈ lineSupport W i ↔ (off n, oneHot l) ∈ W i :=
  mem_supportOn

theorem pointSupport_strip {n i : ℕ} {W : ℕ → Set (Signal n)}
    {A : Set (Side n)} (strip : W i = A ×ˢ Set.univ) :
    pointSupport W i = singletonSupport A := by
  ext p
  simp [strip, mem_singletonSupport]

theorem lineSupport_strip {n i : ℕ} {W : ℕ → Set (Signal n)}
    {B : Set (Side n)} (strip : W i = Set.univ ×ˢ B) :
    lineSupport W i = singletonSupport B := by
  ext l
  simp [strip, mem_singletonSupport]

theorem supports_input_point {n : ℕ} {W : ℕ → Set (Signal n)}
    (initial : Initial W) (p : Fin n) :
    pointSupport W p.val = {p} ∧ lineSupport W p.val = ∅ := by
  constructor
  · ext a
    simpa [(initial p).1, oneHot] using (eq_comm : p = a ↔ a = p)
  · ext a
    simp [(initial p).1, off]

theorem supports_input_line {n : ℕ} {W : ℕ → Set (Signal n)}
    (initial : Initial W) (l : Fin n) :
    pointSupport W (n + l.val) = ∅ ∧ lineSupport W (n + l.val) = {l} := by
  constructor
  · ext a
    simp [(initial l).2, off]
  · ext a
    simpa [(initial l).2, oneHot] using (eq_comm : l = a ↔ a = l)

def gateWires (n s : ℕ) : Finset ℕ := Finset.Ico (n + n) (n + n + s)

theorem card_gateWires (n s : ℕ) : (gateWires n s).card = s := by
  simp [gateWires]

def badWires (n s : ℕ) (bad : Finset ℕ) : Finset ℕ :=
  ((Finset.range s ∩ bad).image fun j => n + n + j)

@[simp] theorem badWires_empty (n s : ℕ) : badWires n s ∅ = ∅ := by
  simp [badWires]

theorem mem_badWires {n s i : ℕ} {bad : Finset ℕ} :
    i ∈ badWires n s bad ↔ ∃ j < s, j ∈ bad ∧ n + n + j = i := by
  simp [badWires, and_assoc]

theorem card_badWires_le (n s : ℕ) (bad : Finset ℕ) :
    (badWires n s bad).card ≤ bad.card :=
  Finset.card_image_le.trans (Finset.card_le_card Finset.inter_subset_right)

private theorem supportOn_step_with_bad {n s : ℕ} {bad : Finset ℕ} {W : ℕ → Set (Signal n)}
    {sample : Fin n → Signal n} (initial : Initial W) (steps : Steps s bad W)
    (smallInput : ∀ i < n + n, (supportOn sample (W i)).card ≤ 1)
    (vanishes : ∀ ⦃X Y : Set (Signal n)⦄, Pure X Y → zeroSignal n ∉ X →
      zeroSignal n ∉ Y → ∀ p, sample p ∉ X ∩ Y) :
    ∀ i < n + n + s, 1 < (supportOn sample (W i)).card →
      (∃ a < i, supportOn sample (W i) = supportOn sample (W a)) ∨
      (i ∈ gateWires n s ∧ ∃ a < i, ∃ b < i,
        supportOn sample (W i) = supportOn sample (W a) ∪ supportOn sample (W b)) ∨
      i ∈ badWires n s bad := by
  intro i hi large
  have inputEnd : n + n ≤ i := Nat.le_of_not_gt fun h => (Nat.not_lt_of_ge (smallInput i h)) large
  let j := i - (n + n)
  have eq : n + n + j = i := by dsimp [j]; omega
  have hj : j < s := by dsimp [j]; omega
  obtain ⟨a, b, earlier, form⟩ := steps j hj
  rw [eq] at earlier form
  have ha : a < i := (le_max_left _ _).trans_lt earlier
  have hb : b < i := (le_max_right _ _).trans_lt earlier
  rcases form with choices | ⟨inter, marked | pure⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
    rcases choices with disj | copy | empty
    · refine Or.inr (Or.inl ⟨Finset.mem_Ico.mpr ⟨inputEnd, hi⟩, a, ha, b, hb, ?_⟩)
      ext p
      simp [disj]
    · exact Or.inl ⟨a, ha, congrArg (supportOn sample) copy⟩
    · have none : supportOn sample (W i) = ∅ := by
        ext p
        simp [empty]
      simp [none] at large
  · exact Or.inr (Or.inr (mem_badWires.mpr ⟨j, hj, marked, eq⟩))
  · have zeroA := (wire_mono_zero initial steps (ha.trans hi)).2
    have zeroB := (wire_mono_zero initial steps (hb.trans hi)).2
    have none : supportOn sample (W i) = ∅ := by
      ext p
      simp [inter, vanishes pure zeroA zeroB p]
    simp [none] at large

theorem pointSupport_step_with_bad {n s : ℕ} {bad : Finset ℕ} {W : ℕ → Set (Signal n)}
    (initial : Initial W) (steps : Steps s bad W) :
    ∀ i < n + n + s, 1 < (pointSupport W i).card →
      (∃ a < i, pointSupport W i = pointSupport W a) ∨
      (i ∈ gateWires n s ∧ ∃ a < i, ∃ b < i,
        pointSupport W i = pointSupport W a ∪ pointSupport W b) ∨
      i ∈ badWires n s bad := by
  apply supportOn_step_with_bad initial steps
  · intro i hi
    change (pointSupport W i).card ≤ 1
    by_cases hp : i < n
    · rw [(supports_input_point initial ⟨i, hp⟩).1]
      simp
    · let l : Fin n := ⟨i - n, by omega⟩
      have eq : n + l.val = i := by dsimp [l]; omega
      rw [← eq, (supports_input_line initial l).1]
      simp
  · exact fun _ _ pure zeroA zeroB p => (pure_intersection_vanishes pure zeroA zeroB).1 (oneHot p)

theorem lineSupport_step_with_bad {n s : ℕ} {bad : Finset ℕ} {W : ℕ → Set (Signal n)}
    (initial : Initial W) (steps : Steps s bad W) :
    ∀ i < n + n + s, 1 < (lineSupport W i).card →
      (∃ a < i, lineSupport W i = lineSupport W a) ∨
      (i ∈ gateWires n s ∧ ∃ a < i, ∃ b < i,
        lineSupport W i = lineSupport W a ∪ lineSupport W b) ∨
      i ∈ badWires n s bad := by
  apply supportOn_step_with_bad initial steps
  · intro i hi
    change (lineSupport W i).card ≤ 1
    by_cases hp : i < n
    · rw [(supports_input_point initial ⟨i, hp⟩).2]
      simp
    · let l : Fin n := ⟨i - n, by omega⟩
      have eq : n + l.val = i := by dsimp [l]; omega
      rw [← eq, (supports_input_line initial l).2]
      simp
  · exact fun _ _ pure zeroA zeroB l => (pure_intersection_vanishes pure zeroA zeroB).2 (oneHot l)

theorem pointSupport_step {n s : ℕ} {W : ℕ → Set (Signal n)}
    (initial : Initial W) (steps : Steps s ∅ W) :
    ∀ i < n + n + s, 1 < (pointSupport W i).card →
      (∃ a < i, pointSupport W i = pointSupport W a) ∨
      (i ∈ gateWires n s ∧ ∃ a < i, ∃ b < i,
        pointSupport W i = pointSupport W a ∪ pointSupport W b) := by
  simpa only [badWires_empty, Finset.notMem_empty, or_false]
    using pointSupport_step_with_bad initial steps

theorem lineSupport_step {n s : ℕ} {W : ℕ → Set (Signal n)}
    (initial : Initial W) (steps : Steps s ∅ W) :
    ∀ i < n + n + s, 1 < (lineSupport W i).card →
      (∃ a < i, lineSupport W i = lineSupport W a) ∨
      (i ∈ gateWires n s ∧ ∃ a < i, ∃ b < i,
        lineSupport W i = lineSupport W a ∪ lineSupport W b) := by
  simpa only [badWires_empty, Finset.notMem_empty, or_false]
    using lineSupport_step_with_bad initial steps

end PEqualNP.Outside.L_meta_17798.Trace
