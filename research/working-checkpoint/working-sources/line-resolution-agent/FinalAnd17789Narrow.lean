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


/-- Replace an OR by four unsound ORs followed by a sound, equivalent AND. -/
theorem split_or_as_final_and {n q : ℕ} {I : Fin n → Fin n → Prop} [DecidableRel I]
    (hq : 1 ≤ q) (p l : Fin n) (edge : I p l) {A B : Set (Signal n)}
    (up : Upward (A ∪ B)) (safe : Sound q I (A ∪ B))
    (accepts : ∀ r k, I r k → (oneHot r, oneHot k) ∈ A ∪ B) :
    let P : Set (Signal n) := {u | u.1 p = true}
    let L : Set (Signal n) := {u | u.2 l = true}
    let U := A ∪ P
    let V := A ∪ L
    let X := U ∪ B
    let Y := V ∪ B
    X ∩ Y = A ∪ B ∧ Sound q I (X ∩ Y) ∧
      (∀ r k, I r k → (oneHot r, oneHot k) ∈ X ∩ Y) ∧
      (¬ Sound q I U) ∧ (¬ Sound q I V) ∧ (¬ Sound q I X) ∧ (¬ Sound q I Y) := by
  let P : Set (Signal n) := {u | u.1 p = true}
  let L : Set (Signal n) := {u | u.2 l = true}
  let U := A ∪ P
  let V := A ∪ L
  let X := U ∪ B
  let Y := V ∪ B
  change X ∩ Y = A ∪ B ∧ Sound q I (X ∩ Y) ∧
    (∀ r k, I r k → (oneHot r, oneHot k) ∈ X ∩ Y) ∧
    (¬ Sound q I U) ∧ (¬ Sound q I V) ∧ (¬ Sound q I X) ∧ (¬ Sound q I Y)
  have both : P ∩ L ⊆ A ∪ B := by
    intro u hu
    obtain ⟨hp, hl⟩ := hu
    change u.1 p = true at hp
    change u.2 l = true at hl
    have lePoint : oneHot p ≤ u.1 := by
      intro r
      by_cases eq : r = p
      · subst r
        simp [oneHot, hp]
      · simp [oneHot, eq]
    have leLine : oneHot l ≤ u.2 := by
      intro k
      by_cases eq : k = l
      · subst k
        simp [oneHot, hl]
      · simp [oneHot, eq]
    exact up ⟨lePoint, leLine⟩ (accepts p l edge)
  have outEq : X ∩ Y = A ∪ B := by
    ext u
    have absorb (hp : u ∈ P) (hl : u ∈ L) : u ∈ A ∨ u ∈ B := both ⟨hp, hl⟩
    simp only [X, Y, U, V, Set.mem_inter_iff, Set.mem_union]
    tauto
  have pointBad {S : Set (Signal n)} (sub : P ⊆ S) : ¬ Sound q I S := by
    intro sound
    have witness : (missing I (off n), off n) ∈ P := by
      simp [P, missing, off]
    exact sound (off n) (by rw [lineMass_off]; exact Nat.zero_le _) (sub witness)
  have lineBad {S : Set (Signal n)} (sub : L ⊆ S) : ¬ Sound q I S := by
    intro sound
    have witness : (missing I (oneHot l), oneHot l) ∈ L := by
      simp [L, oneHot]
    exact sound (oneHot l) ((lineMass_oneHot l).trans hq) (sub witness)
  exact ⟨outEq, outEq.symm ▸ safe, by rw [outEq]; exact accepts,
    pointBad Set.subset_union_right, lineBad Set.subset_union_right,
    pointBad (Set.subset_union_right.trans Set.subset_union_left),
    lineBad (Set.subset_union_right.trans Set.subset_union_left)⟩

#print axioms split_or_as_final_and
end PEqualNP.Outside.L_meta_17798.Trace
