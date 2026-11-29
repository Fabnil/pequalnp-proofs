import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace PnpResearch.L54243SmallDP

abbrev Word := BitVec 9
abbrev Support := Finset (Fin 6)

def rawWord (i : Fin 6) : Word :=
  ([7, 56, 448, 73, 146, 292] : List Word).getD i.val 0

private def full : Word := BitVec.allOnes 9

private def initial (S : Support) (t : Word) : Finset Word := {0, full, t} ∪ S.image rawWord

private def close (t : Word) (V : Finset Word) : Finset Word :=
  V ∪ (V.image (fun a => a &&& t) ∪ V.image (fun a => a ||| t))

private theorem close_intro {t : Word} {V : Finset Word} {a : Word} (ha : a ∈ V) :
    a ∈ close t V := Finset.mem_union_left _ ha

private theorem and_intro {t : Word} {V : Finset Word} {a : Word} (ha : a ∈ V) :
    a &&& t ∈ close t V :=
  Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))

private theorem or_intro {t : Word} {V : Finset Word} {a : Word} (ha : a ∈ V) :
    a ||| t ∈ close t V :=
  Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))

private theorem close_mono {t : Word} {U V : Finset Word} (h : U ⊆ V) :
    close t U ⊆ close t V :=
  Finset.union_subset_union h (Finset.union_subset_union
    (Finset.image_mono (fun a => a &&& t) h) (Finset.image_mono (fun a => a ||| t) h))

private theorem or_and_absorb (a t : Word) : (a ||| t) &&& t = t := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  cases h : a.getLsbD i <;> cases k : t.getLsbD i <;> simp [h, k]

private theorem and_or_absorb (a t : Word) : (a &&& t) ||| t = t := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  cases h : a.getLsbD i <;> cases k : t.getLsbD i <;> simp [h, k]

private theorem close_with_and {t a : Word} {V : Finset Word} (ht : t ∈ V)
    (ha : a ∈ close t V) : a &&& t ∈ close t V := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact and_intro ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    simpa only [BitVec.and_assoc, BitVec.and_self] using and_intro (t := t) hb
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact (or_and_absorb b t).symm ▸ close_intro ht

private theorem close_with_or {t a : Word} {V : Finset Word} (ht : t ∈ V)
    (ha : a ∈ close t V) : a ||| t ∈ close t V := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact or_intro ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact (and_or_absorb b t).symm ▸ close_intro ht
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    simpa only [BitVec.or_assoc, BitVec.or_self] using or_intro (t := t) hb

private def halves (S : Support) : Finset Support :=
  S.powerset.filter (fun A => A.Nonempty ∧ (S \ A).Nonempty)

private def products (V W : Finset Word) : Finset Word :=
  V.biUnion (fun a => W.biUnion (fun b => {a &&& b, a ||| b}))

private def joins (S : Support) (f : Support → Finset Word) : Finset Word :=
  (halves S).biUnion (fun A => products (f A) (f (S \ A)))

private def body (t : Word) : Nat → Support → Finset Word
  | 0, S => initial S t
  | n + 1, S => initial S t ∪ joins S (fun A => close t (body t n A))

def table (S : Support) (t : Word) : Finset Word := close t (body t S.card S)

private theorem initial_body {S : Support} {t : Word} (n : Nat) : initial S t ⊆ body t n S := by
  cases n with
  | zero => exact Finset.Subset.refl _
  | succ n => exact Finset.subset_union_left

private theorem initial_mono {A B : Support} {t : Word} (h : A ⊆ B) :
    initial A t ⊆ initial B t :=
  Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_mono rawWord h)

private theorem joins_mono {A B : Support} {f g : Support → Finset Word} (h : A ⊆ B)
    (hfg : ∀ {X Y}, X ⊆ Y → f X ⊆ g Y) : joins A f ⊆ joins B g := by
  intro w hw
  obtain ⟨P, hP, hw⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨hsub, hp, hq⟩ := Finset.mem_filter.mp hP
  obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨b, hb, hw⟩ := Finset.mem_biUnion.mp hw
  have href : P ⊆ P := Finset.Subset.refl _
  have hdiff : A \ P ⊆ B \ P := fun v hv =>
    Finset.mem_sdiff.mpr ⟨h (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
  refine Finset.mem_biUnion.mpr ⟨P, ?_, Finset.mem_biUnion.mpr
    ⟨a, hfg href ha, Finset.mem_biUnion.mpr ⟨b, hfg hdiff hb, hw⟩⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hsub).trans h),
    hp, hq.mono hdiff⟩

private theorem body_support_mono {t : Word} {A B : Support} (n : Nat) (h : A ⊆ B) :
    body t n A ⊆ body t n B := by
  induction n generalizing A B with
  | zero => exact initial_mono h
  | succ n ih => exact Finset.union_subset_union (initial_mono h) (joins_mono h (fun h' => close_mono (ih h')))

private theorem body_succ_mono (t : Word) (n : Nat) (S : Support) :
    body t n S ⊆ body t (n + 1) S := by
  induction n generalizing S with
  | zero => exact initial_body 1
  | succ n ih =>
    exact Finset.union_subset_union (Finset.Subset.refl _)
      (joins_mono (Finset.Subset.refl _) (fun h => close_mono ((ih _).trans (body_support_mono _ h))))

private theorem body_fuel_mono {t : Word} {S : Support} {a b : Nat} (h : a ≤ b) :
    body t a S ⊆ body t b S := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step h ih => exact ih.trans (body_succ_mono _ _ _)

theorem table_mono {t : Word} {A B : Support} (h : A ⊆ B) : table A t ⊆ table B t :=
  close_mono ((body_support_mono A.card h).trans (body_fuel_mono (Finset.card_le_card h)))

private theorem initial_mem {S : Support} {t a : Word} (h : a ∈ initial S t) : a ∈ table S t :=
  close_intro (initial_body S.card h)

theorem zero_mem (S : Support) (t : Word) : (0 : Word) ∈ table S t :=
  initial_mem (Finset.mem_union_left _ (by simp))

theorem one_mem (S : Support) (t : Word) : (511 : Word) ∈ table S t :=
  initial_mem (Finset.mem_union_left _ (by
    have h : (511 : Word) = full := by decide +kernel
    simp [h]))

theorem shared_mem (S : Support) (t : Word) : t ∈ table S t :=
  initial_mem (Finset.mem_union_left _ (by simp))

theorem raw_mem {S : Support} {t : Word} {i : Fin 6} (hi : i ∈ S) : rawWord i ∈ table S t :=
  initial_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))

private theorem empty_cases {t a : Word} (ha : a ∈ table ∅ t) : a = 0 ∨ a = full ∨ a = t := by
  have hs : (∅ : Support).card = 0 := rfl
  rw [table, hs] at ha
  simp only [body, initial, Finset.image_empty, Finset.union_empty, close,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at ha
  rcases ha with ha | ⟨b, h, rfl⟩ | ⟨b, h, rfl⟩
  · exact ha
  · rcases h with hz | hf | ht
    · exact Or.inl (by simp [hz])
    · exact Or.inr (Or.inr (by rw [hf]; exact BitVec.allOnes_and))
    · exact Or.inr (Or.inr (by simp [ht]))
  · rcases h with hz | hf | ht
    · exact Or.inr (Or.inr (by simp [hz]))
    · exact Or.inr (Or.inl (by rw [hf]; exact BitVec.allOnes_or))
    · exact Or.inr (Or.inr (by simp [ht]))

private theorem and_empty_left {S : Support} {t a b : Word} (ha : a ∈ table ∅ t)
    (hb : b ∈ table S t) : a &&& b ∈ table S t := by
  rcases empty_cases ha with hz | hf | ht
  · simpa [hz] using zero_mem S t
  · rw [hf, show full &&& b = b from BitVec.allOnes_and]
    exact hb
  · rw [ht, BitVec.and_comm t b]
    exact close_with_and (initial_body S.card (Finset.mem_union_left _ (by simp))) hb

private theorem or_empty_left {S : Support} {t a b : Word} (ha : a ∈ table ∅ t)
    (hb : b ∈ table S t) : a ||| b ∈ table S t := by
  rcases empty_cases ha with hz | hf | ht
  · simpa [hz] using hb
  · rw [hf, show full ||| b = full from BitVec.allOnes_or]
    exact initial_mem (Finset.mem_union_left _ (by simp))
  · rw [ht, BitVec.or_comm t b]
    exact close_with_or (initial_body S.card (Finset.mem_union_left _ (by simp))) hb

private theorem combine_nonempty {A B : Support} {t a b w : Word} (h : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (ha : a ∈ table A t) (hb : b ∈ table B t)
    (hw : w ∈ ({a &&& b, a ||| b} : Finset Word)) : w ∈ table (A ∪ B) t := by
  have hdiff : (A ∪ B) \ A = B := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨ha, hn⟩ => ha.resolve_left hn,
      fun hb => ⟨Or.inr hb, fun ha => Finset.disjoint_left.mp h ha hb⟩⟩
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint h
  have ca := Finset.card_pos.mpr hA
  have cb := Finset.card_pos.mpr hB
  set n := (A ∪ B).card - 1 with hn
  have hns : (A ∪ B).card = n + 1 := by omega
  have ha' : a ∈ close t (body t n A) := close_mono (body_fuel_mono (by omega)) ha
  have hb' : b ∈ close t (body t n B) := close_mono (body_fuel_mono (by omega)) hb
  unfold table
  rw [hns]
  apply close_intro
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨A, ?_, Finset.mem_biUnion.mpr ⟨a, ha', ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.subset_union_left, hA,
      by simpa only [hdiff] using hB⟩
  · exact Finset.mem_biUnion.mpr ⟨b, by simpa only [hdiff] using hb', hw⟩

theorem and_mem {A B : Support} {t a b : Word} (h : Disjoint A B)
    (ha : a ∈ table A t) (hb : b ∈ table B t) : a &&& b ∈ table (A ∪ B) t := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · exact combine_nonempty h hA hB ha hb (by simp)
    · have h0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      subst B
      simpa [BitVec.and_comm] using and_empty_left hb ha
  · have h0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simpa using and_empty_left ha hb

theorem or_mem {A B : Support} {t a b : Word} (h : Disjoint A B)
    (ha : a ∈ table A t) (hb : b ∈ table B t) : a ||| b ∈ table (A ∪ B) t := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · exact combine_nonempty h hA hB ha hb (by simp)
    · have h0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      subst B
      simpa [BitVec.or_comm] using or_empty_left hb ha
  · have h0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simpa using or_empty_left ha hb

def maskSupport (s : Nat) : Support := Finset.univ.filter (fun i : Fin 6 => s.testBit i.val)

private abbrev Row := Nat × List Word

private def supportCode (S : Support) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 6 => decide (i ∈ S)))).toNat

private theorem supportCode_lt (S : Support) : supportCode S < 64 := by
  simpa [supportCode] using (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 6 => decide (i ∈ S)))).isLt

private theorem support_decode (S : Support) : maskSupport (supportCode S) = S := by
  ext i
  simp only [maskSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  change (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 6 => decide (j ∈ S)))).getLsbD i.val = true ↔ i ∈ S
  simp only [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

private def rowAt (R : Array Row) (S : Support) : Row := (R[supportCode S]?).getD (0, [])

private def encodeWords (xs : List Word) : Nat :=
  xs.foldr (fun w m => (2 ^ w.toNat) ||| m) 0

private theorem testBit_encodeWords (xs : List Word) (w : Word) :
    (encodeWords xs).testBit w.toNat = true ↔ w ∈ xs := by
  induction xs with
  | nil => simp [encodeWords]
  | cons a xs ih =>
    change ((2 ^ a.toNat) ||| encodeWords xs).testBit w.toNat = true ↔ w ∈ a :: xs
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      BitVec.toNat_inj, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def allows (r : Row) (w : Word) : Bool := r.1.testBit w.toNat

private theorem allows_mem {r : Row} {w : Word} (h : r.1 = encodeWords r.2) :
    allows r w = true ↔ w ∈ r.2 := by
  unfold allows
  rw [h, testBit_encodeWords]

private def verifyRow (t : Word) (rows : Array Row) (S : Support) : Bool :=
  let r := rowAt rows S
  (r.1 == encodeWords r.2) &&
  (decide (∀ w ∈ initial S t, allows r w = true) &&
    (r.2.all (fun w => allows r (w &&& t) && allows r (w ||| t)) &&
    decide (∀ A ∈ halves S,
      (rowAt rows A).2.all (fun a => (rowAt rows (S \ A)).2.all (fun b =>
        allows r (a &&& b) && allows r (a ||| b))) = true)))

private def covered (R : Array Row) (S : Support) : Finset Word := (rowAt R S).2.toFinset

private theorem mem_covered {R : Array Row} {S : Support} {w : Word} :
    w ∈ covered R S ↔ w ∈ (rowAt R S).2 := List.mem_toFinset

private theorem verifyRow_sound {t : Word} {R : Array Row} {S : Support}
    (h : verifyRow t R S = true) :
    initial S t ⊆ covered R S ∧
    (∀ a ∈ covered R S, a &&& t ∈ covered R S ∧ a ||| t ∈ covered R S) ∧
    (∀ A ∈ halves S, products (covered R A) (covered R (S \ A)) ⊆ covered R S) := by
  simp only [verifyRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hbits, hseed, hclose, hcomb⟩ := h
  have lift {w : Word} (hw : allows (rowAt R S) w = true) : w ∈ covered R S :=
    mem_covered.mpr ((allows_mem hbits).mp hw)
  refine ⟨fun w hw => lift (hseed w hw), ?_, ?_⟩
  · intro a ha
    obtain ⟨hl, hr⟩ := hclose a (mem_covered.mp ha)
    exact ⟨lift hl, lift hr⟩
  · intro A hA w hw
    obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨b, hb, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hl, hr⟩ := hcomb A hA a (mem_covered.mp ha) b (mem_covered.mp hb)
    have hw' : w = a &&& b ∨ w = a ||| b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
    rcases hw' with rfl | rfl
    · exact lift hl
    · exact lift hr

private theorem cover_close {t : Word} {R : Array Row} {S : Support} {V : Finset Word}
    (h : verifyRow t R S = true) (hv : V ⊆ covered R S) : close t V ⊆ covered R S := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hv ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ((verifyRow_sound h).2.1 b (hv hb)).1
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ((verifyRow_sound h).2.1 b (hv hb)).2

private theorem cover_body {t : Word} {R : Array Row} {T : Support}
    (h : ∀ S ⊆ T, verifyRow t R S = true) (n : Nat) {S : Support} (hs : S ⊆ T) :
    body t n S ⊆ covered R S := by
  induction n generalizing S with
  | zero => exact (verifyRow_sound (h S hs)).1
  | succ n ih =>
    apply Finset.union_subset
    · exact (verifyRow_sound (h S hs)).1
    · intro w hw
      obtain ⟨A, hA, hw⟩ := Finset.mem_biUnion.mp hw
      have hAS := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hAT := hAS.trans hs
      have hBT : S \ A ⊆ T := Finset.sdiff_subset.trans hs
      obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨b, hb, hw⟩ := Finset.mem_biUnion.mp hw
      exact (verifyRow_sound (h S hs)).2.2 A hA
        (Finset.mem_biUnion.mpr ⟨a, cover_close (h A hAT) (ih hAT) ha,
          Finset.mem_biUnion.mpr ⟨b, cover_close (h (S \ A) hBT) (ih hBT) hb, hw⟩⟩)

private def verify (t : Word) (rows : Array Row) (S : Support) : Bool :=
  decide (∀ A ∈ S.powerset, verifyRow t rows A = true)

private def verifyBlock (t : Word) (rows : Array Row) (S : Support) (i : Nat) : Bool :=
  (List.range' (4 * i) 4).all fun k =>
    let A := maskSupport k
    !(decide (A ⊆ S)) || verifyRow t rows A

private theorem verify_of_blocks {t : Word} {rows : Array Row} {S : Support}
    (h : ∀ i < 16, verifyBlock t rows S i = true) : verify t rows S = true := by
  apply decide_eq_true
  intro A hA
  have ha := Finset.mem_powerset.mp hA
  have hc := supportCode_lt A
  let block := supportCode A / 4
  have hlt : block < 16 := Nat.div_lt_of_lt_mul hc
  have hm : supportCode A ∈ List.range' (4 * block) 4 := List.mem_range'_1.mpr (by dsimp [block]; omega)
  have v := List.all_eq_true.mp (h block hlt) (supportCode A) hm
  simpa only [support_decode, ha, decide_true, Bool.not_true, Bool.false_or] using v

private theorem reject_checked {t : Word} {rows : Array Row} {S : Support}
    (good : verify t rows S = true) (miss : (229 : Word) ∉ (rowAt rows S).2) :
    (229 : Word) ∉ table S t := by
  have all (A : Support) (ha : A ⊆ S) : verifyRow t rows A = true :=
    (of_decide_eq_true good) A (Finset.mem_powerset.mpr ha)
  intro hit
  have hs : S ⊆ S := Finset.Subset.refl _
  exact miss (mem_covered.mp (cover_close (all S hs) (cover_body all S.card hs) hit))


set_option maxRecDepth 15000 in
private def cap0 : Array Row := #[
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, [0, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081, [0, 7, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000001, [0, 56, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000000000081, [0, 7, 56, 63, 511]),
  (0x80000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, [0, 448, 511]),
  (0x80000000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081, [0, 7, 448, 455, 511]),
  (0x81000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000001, [0, 56, 448, 504, 511]),
  (0x81000000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000000000081, [0, 7, 56, 63, 448, 455, 504, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000001, [0, 73, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000000000083, [0, 1, 7, 73, 79, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000002000100000000000101, [0, 8, 56, 73, 121, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000082008300000000008383, [0, 1, 7, 8, 9, 15, 56, 57, 63, 73, 79, 121, 127, 511]),
  (0x80000000000002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002010000000000000001, [0, 64, 73, 448, 457, 511]),
  (0x80000000000082830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082830000000000000083, [0, 1, 7, 64, 65, 71, 73, 79, 448, 449, 455, 457, 463, 511]),
  (0x83000000000003010000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000003010100000000000101, [0, 8, 56, 64, 72, 73, 120, 121, 448, 456, 457, 504, 505, 511]),
  (0x83000000000083830000000000000000000000000000000000000000000000000000000000000000000000000000000083000000000083838300000000008383, [0, 1, 7, 8, 9, 15, 56, 57, 63, 64, 65, 71, 72, 73, 79, 120, 121, 127, 448, 449, 455, 456, 457, 463, 504, 505, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000001, [0, 146, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084000000000000000000000000000000000085, [0, 2, 7, 146, 151, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000040000000004000000000000000000000100000000010001, [0, 16, 56, 146, 186, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000840000000084000000000000000000008500000000850085, [0, 2, 7, 16, 18, 23, 56, 58, 63, 146, 151, 186, 191, 511]),
  (0x80000000000400010000000000000000000000000000000000000000000000000000000000000000000000000004000100000000000000000000000000000001, [0, 128, 146, 448, 466, 511]),
  (0x80000000008400850000000000000000000000000000000000000000000000000000000000000000000000000084008500000000000000000000000000000085, [0, 2, 7, 128, 130, 135, 146, 151, 448, 450, 455, 466, 471, 511]),
  (0x85000000000500010000000000000000000000000000000000000000000000000000000000000000050000000005000100000000000000000100000000010001, [0, 16, 56, 128, 144, 146, 184, 186, 448, 464, 466, 504, 506, 511]),
  (0x85000000008500850000000000000000000000000000000000000000000000000000000000000000850000000085008500000000000000008500000000850085, [0, 2, 7, 16, 18, 23, 56, 58, 63, 128, 130, 135, 144, 146, 151, 184, 186, 191, 448, 450, 455, 464, 466, 471, 504, 506, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000008000000000000000004000000000000000002000000000000000001, [0, 73, 146, 219, 511]),
  (0x8000000000000000000000000000000000000000000000000000000000000000000000008800000000000000008c00000000000000008a00000000000000008f, [0, 1, 2, 3, 7, 73, 75, 79, 146, 147, 151, 219, 223, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000800000008000000040000000404000002000000020002000100000001010101, [0, 8, 16, 24, 56, 73, 89, 121, 146, 154, 186, 219, 251, 511]),
  (0x800000000000000000000000000000000000000000000000000000000000000088000000880000008c0000008c8c00008a0000008a008a008f0000008987878f, [0, 1, 2, 3, 7, 8, 9, 10, 15, 16, 17, 18, 23, 24, 27, 31, 56, 57, 58, 59, 63, 73, 75, 79, 89, 91, 95, 121, 123, 127, 146, 147, 151, 154, 155, 159, 186, 187, 191, 219, 223, 251, 255, 511]),
  (0x80000000080402010000000000000000000000000000000000000000000000000000000008040201000000000004000100000000000002010000000000000001, [0, 64, 73, 128, 146, 192, 201, 210, 219, 448, 457, 466, 475, 511]),
  (0x80000000888c8a8f00000000000000000000000000000000000000000000000000000000888c8a8900000000008c00870000000000008a87000000000000008f, [0, 1, 2, 3, 7, 64, 65, 66, 71, 73, 75, 79, 128, 129, 130, 135, 146, 147, 151, 192, 195, 199, 201, 203, 207, 210, 211, 215, 219, 223, 448, 449, 450, 451, 455, 457, 459, 463, 466, 467, 471, 475, 479, 511]),
  (0x8f0000000f0503010000000000000000000000000000000000000000000000000f0000000f040201050000000405010103000000020103010100000001010101, [0, 8, 16, 24, 56, 64, 72, 73, 80, 89, 120, 121, 128, 136, 144, 146, 154, 184, 186, 192, 201, 210, 216, 217, 218, 219, 248, 249, 250, 251, 448, 456, 457, 464, 466, 472, 473, 474, 475, 504, 505, 506, 507, 511]),
  (0x8f0000008f8f8f8f0000000000000000000000000000000000000000000000008f0000008f8c8a898f0000008c8f87878f0000008a878f878f0000008987878f, [0, 1, 2, 3, 7, 8, 9, 10, 15, 16, 17, 18, 23, 24, 27, 31, 56, 57, 58, 59, 63, 64, 65, 66, 71, 72, 73, 74, 75, 79, 80, 81, 82, 87, 89, 91, 95, 120, 121, 122, 123, 127, 128, 129, 130, 135, 136, 137, 138, 143, 144, 145, 146, 147, 151, 154, 155, 159, 184, 185, 186, 187, 191, 192, 195, 199, 201, 203, 207, 210, 211, 215, 216, 217, 218, 219, 223, 248, 249, 250, 251, 255, 448, 449, 450, 451, 455, 456, 457, 458, 459, 463, 464, 465, 466, 467, 471, 472, 473, 474, 475, 479, 504, 505, 506, 507, 511]),
  (0x80000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000001, [0, 292, 511]),
  (0x80000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000091, [0, 4, 7, 292, 295, 511]),
  (0x80000000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000100000100000001, [0, 32, 56, 292, 316, 511]),
  (0x80000000000000000000000000000000000000000000000090000090000000000000000000000000000000000000000000000000000000009100009100000091, [0, 4, 7, 32, 36, 39, 56, 60, 63, 292, 295, 316, 319, 511]),
  (0x80000010000000010000000000000000000000000000000000000010000000010000000000000000000000000000000000000000000000000000000000000001, [0, 256, 292, 448, 484, 511]),
  (0x80000090000000910000000000000000000000000000000000000090000000910000000000000000000000000000000000000000000000000000000000000091, [0, 4, 7, 256, 260, 263, 292, 295, 448, 452, 455, 484, 487, 511]),
  (0x91000011000000010000000000000000000000000000000011000011000000010000000000000000000000000000000000000000000000000100000100000001, [0, 32, 56, 256, 288, 292, 312, 316, 448, 480, 484, 504, 508, 511]),
  (0x91000091000000910000000000000000000000000000000091000091000000910000000000000000000000000000000000000000000000009100009100000091, [0, 4, 7, 32, 36, 39, 56, 60, 63, 256, 260, 263, 288, 292, 295, 312, 316, 319, 448, 452, 455, 480, 484, 487, 504, 508, 511]),
  (0x80000000000000000000000000000000000020000000000000000010000000000000000000000000000000000000000000000000000002000000000000000001, [0, 73, 292, 365, 511]),
  (0x800000000000000000000000000000000000a00000000000000000b00000000000000000000000000000000000000000000000000000a20000000000000000b3, [0, 1, 4, 5, 7, 73, 77, 79, 292, 293, 295, 365, 367, 511]),
  (0x80000000000000000000000000000000200020000000000010001010000000000000000000000000000000000000000002000200000002000100010100000101, [0, 8, 32, 40, 56, 73, 105, 121, 292, 300, 316, 365, 381, 511]),
  (0x80000000000000000000000000000000a000a00000000000b000b0b00000000000000000000000000000000000000000a200a2000000a200b300a193000093b3, [0, 1, 4, 5, 7, 8, 9, 12, 15, 32, 33, 36, 39, 40, 45, 47, 56, 57, 60, 61, 63, 73, 77, 79, 105, 109, 111, 121, 125, 127, 292, 293, 295, 300, 301, 303, 316, 317, 319, 365, 367, 381, 383, 511]),
  (0x80002010000002010000000000000000000020100000020100000010000000010000000000000000000000000000000000000000000002010000000000000001, [0, 64, 73, 256, 292, 320, 329, 356, 365, 448, 457, 484, 493, 511]),
  (0x8000a0b00000a2b300000000000000000000a0b00000a2a1000000b00000009300000000000000000000000000000000000000000000a29300000000000000b3, [0, 1, 4, 5, 7, 64, 65, 68, 71, 73, 77, 79, 256, 257, 260, 263, 292, 293, 295, 320, 325, 327, 329, 333, 335, 356, 357, 359, 365, 367, 448, 449, 452, 453, 455, 457, 461, 463, 484, 485, 487, 493, 495, 511]),
  (0xb3003311000003010000000000000000330033100000020111001011000001010000000000000000000000000000000003000201000003010100010100000101, [0, 8, 32, 40, 56, 64, 72, 73, 96, 105, 120, 121, 256, 264, 288, 292, 300, 312, 316, 320, 329, 356, 360, 361, 364, 365, 376, 377, 380, 381, 448, 456, 457, 480, 484, 488, 489, 492, 493, 504, 505, 508, 509, 511]),
  (0xb300b3b30000b3b30000000000000000b300b3b00000a2a1b300b0b30000939300000000000000000000000000000000b300a2930000b393b300a193000093b3, [0, 1, 4, 5, 7, 8, 9, 12, 15, 32, 33, 36, 39, 40, 45, 47, 56, 57, 60, 61, 63, 64, 65, 68, 71, 72, 73, 76, 77, 79, 96, 97, 100, 103, 105, 109, 111, 120, 121, 124, 125, 127, 256, 257, 260, 263, 264, 265, 268, 271, 288, 289, 292, 293, 295, 300, 301, 303, 312, 313, 316, 317, 319, 320, 325, 327, 329, 333, 335, 356, 357, 359, 360, 361, 364, 365, 367, 376, 377, 380, 381, 383, 448, 449, 452, 453, 455, 456, 457, 460, 461, 463, 480, 481, 484, 485, 487, 488, 489, 492, 493, 495, 504, 505, 508, 509, 511]),
  (0x80000000000000000040000000000000000000000000000000000010000000000000000000000000000000000004000000000000000000000000000000000001, [0, 146, 292, 438, 511]),
  (0x800000000000000000c00000000000000000000000000000000000d00000000000000000000000000000000000c40000000000000000000000000000000000d5, [0, 2, 4, 6, 7, 146, 150, 151, 292, 294, 295, 438, 439, 511]),
  (0x80000000000000004040000000000000000000000000000010100010000000000000000000000000040400000004000000000000000000000101000100010001, [0, 16, 32, 48, 56, 146, 178, 186, 292, 308, 316, 438, 446, 511]),
  (0x8000000000000000c0c00000000000000000000000000000d0d000d0000000000000000000000000c4c4000000c400000000000000000000d5c10095009500d5, [0, 2, 4, 6, 7, 16, 18, 20, 23, 32, 34, 36, 39, 48, 54, 55, 56, 58, 60, 62, 63, 146, 150, 151, 178, 182, 183, 186, 190, 191, 292, 294, 295, 308, 310, 311, 316, 318, 319, 438, 439, 446, 447, 511]),
  (0x80400010000400010040001000040001000000000000000000000010000000010000000000000000000000000004000100000000000000000000000000000001, [0, 128, 146, 256, 292, 384, 402, 420, 438, 448, 466, 484, 502, 511]),
  (0x80c000d000c400d500c000d000c400c10000000000000000000000d00000009500000000000000000000000000c40095000000000000000000000000000000d5, [0, 2, 4, 6, 7, 128, 130, 132, 135, 146, 150, 151, 256, 258, 260, 263, 292, 294, 295, 384, 390, 391, 402, 406, 407, 420, 422, 423, 438, 439, 448, 450, 452, 454, 455, 466, 470, 471, 484, 486, 487, 502, 503, 511]),
  (0xd5550011000500015555001000040001000000000000000011100011000100010000000000000000050400010005000100000000000000000101000100010001, [0, 16, 32, 48, 56, 128, 144, 146, 160, 178, 184, 186, 256, 272, 288, 292, 308, 312, 316, 384, 402, 420, 432, 434, 436, 438, 440, 442, 444, 446, 448, 464, 466, 480, 484, 496, 498, 500, 502, 504, 506, 508, 510, 511]),
  (0xd5d500d500d500d5d5d500d000c400c10000000000000000d5d000d5009500950000000000000000d5c4009500d500950000000000000000d5c10095009500d5, [0, 2, 4, 6, 7, 16, 18, 20, 23, 32, 34, 36, 39, 48, 54, 55, 56, 58, 60, 62, 63, 128, 130, 132, 135, 144, 146, 148, 150, 151, 160, 162, 164, 167, 178, 182, 183, 184, 186, 188, 190, 191, 256, 258, 260, 263, 272, 274, 276, 279, 288, 290, 292, 294, 295, 308, 310, 311, 312, 314, 316, 318, 319, 384, 390, 391, 402, 406, 407, 420, 422, 423, 432, 434, 436, 438, 439, 440, 442, 444, 446, 447, 448, 450, 452, 454, 455, 464, 466, 468, 470, 471, 480, 482, 484, 486, 487, 496, 498, 500, 502, 503, 504, 506, 508, 510, 511]),
  (0x80000000000000000040000000000000000020000000000000000010000000000000000008000000000000000004000000000000000002000000000000000001, [0, 73, 146, 219, 292, 365, 438, 511]),
  (0x800000000000000000c00000000000000000a00000000000000000f00000000000000000880000000000000000cc0000000000000000aa0000000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 73, 75, 77, 79, 146, 147, 150, 151, 219, 223, 292, 293, 294, 295, 365, 367, 438, 439, 511]),
  (0x80000000000000004040000000000000200020000000000010101010000000000800000008000000040400000404000002000200020002000101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 73, 89, 105, 121, 146, 154, 178, 186, 219, 251, 292, 300, 308, 316, 365, 381, 438, 446, 511]),
  (0x8000000000000000c0c0000000000000a000a00000000000f0f0f0f0000000008800000088000000cccc0000cccc0000aa00aa00aa00aa00ffc3a59f99b7d7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 27, 28, 31, 32, 33, 34, 35, 36, 39, 40, 42, 45, 47, 48, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 73, 75, 77, 79, 89, 91, 93, 95, 105, 107, 109, 111, 121, 123, 125, 127, 146, 147, 150, 151, 154, 155, 158, 159, 178, 179, 182, 183, 186, 187, 190, 191, 219, 223, 251, 255, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 316, 317, 318, 319, 365, 367, 381, 383, 438, 439, 446, 447, 511]),
  (0x80402010080402010040001000040001000020100000020100000010000000010000000008040201000000000004000100000000000002010000000000000001, [0, 64, 73, 128, 146, 192, 201, 210, 219, 256, 292, 320, 329, 356, 365, 384, 402, 420, 438, 448, 457, 466, 475, 484, 493, 502, 511]),
  (0x80c0a0f088ccaaff00c000f000cc00c30000a0f00000aaa5000000f00000009f0000000088ccaa990000000000cc00b7000000000000aad700000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 64, 65, 66, 68, 70, 71, 73, 75, 77, 79, 128, 129, 130, 132, 133, 135, 146, 147, 150, 151, 192, 195, 196, 199, 201, 203, 205, 207, 210, 211, 214, 215, 219, 223, 256, 257, 258, 259, 260, 263, 292, 293, 294, 295, 320, 322, 325, 327, 329, 331, 333, 335, 356, 357, 358, 359, 365, 367, 384, 385, 390, 391, 402, 403, 406, 407, 420, 421, 422, 423, 438, 439, 448, 449, 450, 451, 452, 453, 454, 455, 457, 459, 461, 463, 466, 467, 470, 471, 475, 479, 484, 485, 486, 487, 493, 495, 502, 503, 511]),
  (0xff5533110f0503015555101004040101331033100201020111101011010101010f0402010f040201050401010405010103010201020103010101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 73, 80, 89, 96, 105, 112, 120, 121, 128, 136, 144, 146, 154, 160, 168, 178, 184, 186, 192, 201, 210, 216, 217, 218, 219, 224, 233, 242, 248, 249, 250, 251, 256, 264, 272, 280, 288, 292, 300, 308, 312, 316, 320, 329, 336, 345, 356, 360, 361, 364, 365, 372, 376, 377, 380, 381, 384, 392, 402, 410, 420, 428, 432, 434, 436, 438, 440, 442, 444, 446, 448, 456, 457, 464, 466, 472, 473, 474, 475, 480, 484, 488, 489, 492, 493, 496, 498, 500, 502, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0xfffffffffffffffffffff0f0ccccc3c3fff0fff0aaa5aaa5fff0f0ff9997979fffccaa99ffccaa99ffcca597ccff97b7ffc3aa97aa97ffd7ffc3a59f99b7d7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 27, 28, 31, 32, 33, 34, 35, 36, 39, 40, 42, 45, 47, 48, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 87, 89, 91, 93, 95, 96, 97, 98, 100, 103, 105, 107, 109, 111, 112, 113, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 138, 140, 143, 144, 145, 146, 147, 148, 149, 150, 151, 154, 155, 158, 159, 160, 161, 162, 164, 167, 168, 170, 173, 175, 178, 179, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 195, 196, 199, 201, 203, 205, 207, 210, 211, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 227, 228, 231, 233, 235, 237, 239, 242, 243, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 263, 264, 265, 266, 268, 271, 272, 273, 274, 276, 279, 280, 283, 284, 287, 288, 289, 290, 291, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 322, 325, 327, 329, 331, 333, 335, 336, 338, 341, 343, 345, 347, 349, 351, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 390, 391, 392, 393, 398, 399, 402, 403, 406, 407, 410, 411, 414, 415, 420, 421, 422, 423, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]),
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_0 : verifyBlock 0 cap0 Finset.univ 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_1 : verifyBlock 0 cap0 Finset.univ 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_2 : verifyBlock 0 cap0 Finset.univ 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_3 : verifyBlock 0 cap0 Finset.univ 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_4 : verifyBlock 0 cap0 Finset.univ 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_5 : verifyBlock 0 cap0 Finset.univ 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_6 : verifyBlock 0 cap0 Finset.univ 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_7 : verifyBlock 0 cap0 Finset.univ 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_8 : verifyBlock 0 cap0 Finset.univ 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_9 : verifyBlock 0 cap0 Finset.univ 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_10 : verifyBlock 0 cap0 Finset.univ 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_11 : verifyBlock 0 cap0 Finset.univ 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_12 : verifyBlock 0 cap0 Finset.univ 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_13 : verifyBlock 0 cap0 Finset.univ 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_14 : verifyBlock 0 cap0 Finset.univ 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v0_15 : verifyBlock 0 cap0 Finset.univ 15 = true := by decide +kernel

private theorem checked0 : verify 0 cap0 Finset.univ = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v0_0
  · exact v0_1
  · exact v0_2
  · exact v0_3
  · exact v0_4
  · exact v0_5
  · exact v0_6
  · exact v0_7
  · exact v0_8
  · exact v0_9
  · exact v0_10
  · exact v0_11
  · exact v0_12
  · exact v0_13
  · exact v0_14
  · exact v0_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded0 : (229 : Word) ∉ table Finset.univ 0 :=
  reject_checked checked0 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_0 : verifyBlock 511 cap0 Finset.univ 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_1 : verifyBlock 511 cap0 Finset.univ 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_2 : verifyBlock 511 cap0 Finset.univ 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_3 : verifyBlock 511 cap0 Finset.univ 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_4 : verifyBlock 511 cap0 Finset.univ 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_5 : verifyBlock 511 cap0 Finset.univ 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_6 : verifyBlock 511 cap0 Finset.univ 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_7 : verifyBlock 511 cap0 Finset.univ 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_8 : verifyBlock 511 cap0 Finset.univ 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_9 : verifyBlock 511 cap0 Finset.univ 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_10 : verifyBlock 511 cap0 Finset.univ 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_11 : verifyBlock 511 cap0 Finset.univ 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_12 : verifyBlock 511 cap0 Finset.univ 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_13 : verifyBlock 511 cap0 Finset.univ 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_14 : verifyBlock 511 cap0 Finset.univ 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v1_15 : verifyBlock 511 cap0 Finset.univ 15 = true := by decide +kernel

private theorem checked1 : verify 511 cap0 Finset.univ = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v1_0
  · exact v1_1
  · exact v1_2
  · exact v1_3
  · exact v1_4
  · exact v1_5
  · exact v1_6
  · exact v1_7
  · exact v1_8
  · exact v1_9
  · exact v1_10
  · exact v1_11
  · exact v1_12
  · exact v1_13
  · exact v1_14
  · exact v1_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded1 : (229 : Word) ∉ table Finset.univ 511 :=
  reject_checked checked1 (by decide +kernel)

set_option maxRecDepth 15000 in
private def cap2 : Array Row := #[
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081, [0, 7, 511]),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000000000081, [0, 7, 56, 63, 511]),
  (0x0, []),
  (0x80000000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081, [0, 7, 448, 455, 511]),
  (0x0, []),
  (0x81000000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000000000081, [0, 7, 56, 63, 448, 455, 504, 511]),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000000000083, [0, 1, 7, 73, 79, 511]),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000082008300000000008383, [0, 1, 7, 8, 9, 15, 56, 57, 63, 73, 79, 121, 127, 511]),
  (0x0, []),
  (0x80000000000082830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082830000000000000083, [0, 1, 7, 64, 65, 71, 73, 79, 448, 449, 455, 457, 463, 511]),
  (0x0, []),
  (0x83000000000083830000000000000000000000000000000000000000000000000000000000000000000000000000000083000000000083838300000000008383, [0, 1, 7, 8, 9, 15, 56, 57, 63, 64, 65, 71, 72, 73, 79, 120, 121, 127, 448, 449, 455, 456, 457, 463, 504, 505, 511]),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084000000000000000000000000000000000085, [0, 2, 7, 146, 151, 511]),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000840000000084000000000000000000008500000000850085, [0, 2, 7, 16, 18, 23, 56, 58, 63, 146, 151, 186, 191, 511]),
  (0x0, []),
  (0x80000000008400850000000000000000000000000000000000000000000000000000000000000000000000000084008500000000000000000000000000000085, [0, 2, 7, 128, 130, 135, 146, 151, 448, 450, 455, 466, 471, 511]),
  (0x0, []),
  (0x85000000008500850000000000000000000000000000000000000000000000000000000000000000850000000085008500000000000000008500000000850085, [0, 2, 7, 16, 18, 23, 56, 58, 63, 128, 130, 135, 144, 146, 151, 184, 186, 191, 448, 450, 455, 464, 466, 471, 504, 506, 511]),
  (0x0, []),
  (0x8000000000000000000000000000000000000000000000000000000000000000000000008800000000000000008c00000000000000008a00000000000000008f, [0, 1, 2, 3, 7, 73, 75, 79, 146, 147, 151, 219, 223, 511]),
  (0x0, []),
  (0x800000000000000000000000000000000000000000000000000000000000000088000000880000008c0000008c8c00008a0000008a008a008f000000898f8f8f, [0, 1, 2, 3, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 23, 24, 27, 31, 56, 57, 58, 59, 63, 73, 75, 79, 89, 91, 95, 121, 123, 127, 146, 147, 151, 154, 155, 159, 186, 187, 191, 219, 223, 251, 255, 511]),
  (0x0, []),
  (0x80000000888c8a8f00000000000000000000000000000000000000000000000000000000888c8a8900000000008c008f0000000000008a8f000000000000008f, [0, 1, 2, 3, 7, 64, 65, 66, 67, 71, 73, 75, 79, 128, 129, 130, 131, 135, 146, 147, 151, 192, 195, 199, 201, 203, 207, 210, 211, 215, 219, 223, 448, 449, 450, 451, 455, 457, 459, 463, 466, 467, 471, 475, 479, 511]),
  (0x0, []),
  (0x8f0000008f8f8f8f0000000000000000000000000000000000000000000000008f0000008f8c8a898f0000008c8f8f8f8f0000008a8f8f8f8f000000898f8f8f, [0, 1, 2, 3, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 23, 24, 27, 31, 56, 57, 58, 59, 63, 64, 65, 66, 67, 71, 72, 73, 74, 75, 79, 80, 81, 82, 83, 87, 89, 91, 95, 120, 121, 122, 123, 127, 128, 129, 130, 131, 135, 136, 137, 138, 139, 143, 144, 145, 146, 147, 151, 154, 155, 159, 184, 185, 186, 187, 191, 192, 195, 199, 201, 203, 207, 210, 211, 215, 216, 217, 218, 219, 223, 248, 249, 250, 251, 255, 448, 449, 450, 451, 455, 456, 457, 458, 459, 463, 464, 465, 466, 467, 471, 472, 473, 474, 475, 479, 504, 505, 506, 507, 511]),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000091, [0, 4, 7, 292, 295, 511]),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000090000090000000000000000000000000000000000000000000000000000000009100009100000091, [0, 4, 7, 32, 36, 39, 56, 60, 63, 292, 295, 316, 319, 511]),
  (0x0, []),
  (0x80000090000000910000000000000000000000000000000000000090000000910000000000000000000000000000000000000000000000000000000000000091, [0, 4, 7, 256, 260, 263, 292, 295, 448, 452, 455, 484, 487, 511]),
  (0x0, []),
  (0x91000091000000910000000000000000000000000000000091000091000000910000000000000000000000000000000000000000000000009100009100000091, [0, 4, 7, 32, 36, 39, 56, 60, 63, 256, 260, 263, 288, 292, 295, 312, 316, 319, 448, 452, 455, 480, 484, 487, 504, 508, 511]),
  (0x0, []),
  (0x800000000000000000000000000000000000a00000000000000000b00000000000000000000000000000000000000000000000000000a20000000000000000b3, [0, 1, 4, 5, 7, 73, 77, 79, 292, 293, 295, 365, 367, 511]),
  (0x0, []),
  (0x80000000000000000000000000000000a000a00000000000b000b0b00000000000000000000000000000000000000000a200a2000000a200b300a1b30000b3b3, [0, 1, 4, 5, 7, 8, 9, 12, 13, 15, 32, 33, 36, 37, 39, 40, 45, 47, 56, 57, 60, 61, 63, 73, 77, 79, 105, 109, 111, 121, 125, 127, 292, 293, 295, 300, 301, 303, 316, 317, 319, 365, 367, 381, 383, 511]),
  (0x0, []),
  (0x8000a0b00000a2b300000000000000000000a0b00000a2a1000000b0000000b300000000000000000000000000000000000000000000a2b300000000000000b3, [0, 1, 4, 5, 7, 64, 65, 68, 69, 71, 73, 77, 79, 256, 257, 260, 261, 263, 292, 293, 295, 320, 325, 327, 329, 333, 335, 356, 357, 359, 365, 367, 448, 449, 452, 453, 455, 457, 461, 463, 484, 485, 487, 493, 495, 511]),
  (0x0, []),
  (0xb300b3b30000b3b30000000000000000b300b3b00000a2a1b300b0b30000b3b300000000000000000000000000000000b300a2b30000b3b3b300a1b30000b3b3, [0, 1, 4, 5, 7, 8, 9, 12, 13, 15, 32, 33, 36, 37, 39, 40, 45, 47, 56, 57, 60, 61, 63, 64, 65, 68, 69, 71, 72, 73, 76, 77, 79, 96, 97, 100, 101, 103, 105, 109, 111, 120, 121, 124, 125, 127, 256, 257, 260, 261, 263, 264, 265, 268, 269, 271, 288, 289, 292, 293, 295, 300, 301, 303, 312, 313, 316, 317, 319, 320, 325, 327, 329, 333, 335, 356, 357, 359, 360, 361, 364, 365, 367, 376, 377, 380, 381, 383, 448, 449, 452, 453, 455, 456, 457, 460, 461, 463, 480, 481, 484, 485, 487, 488, 489, 492, 493, 495, 504, 505, 508, 509, 511]),
  (0x0, []),
  (0x800000000000000000c00000000000000000000000000000000000d00000000000000000000000000000000000c40000000000000000000000000000000000d5, [0, 2, 4, 6, 7, 146, 150, 151, 292, 294, 295, 438, 439, 511]),
  (0x0, []),
  (0x8000000000000000c0c00000000000000000000000000000d0d000d0000000000000000000000000c4c4000000c400000000000000000000d5c100d500d500d5, [0, 2, 4, 6, 7, 16, 18, 20, 22, 23, 32, 34, 36, 38, 39, 48, 54, 55, 56, 58, 60, 62, 63, 146, 150, 151, 178, 182, 183, 186, 190, 191, 292, 294, 295, 308, 310, 311, 316, 318, 319, 438, 439, 446, 447, 511]),
  (0x0, []),
  (0x80c000d000c400d500c000d000c400c10000000000000000000000d0000000d500000000000000000000000000c400d5000000000000000000000000000000d5, [0, 2, 4, 6, 7, 128, 130, 132, 134, 135, 146, 150, 151, 256, 258, 260, 262, 263, 292, 294, 295, 384, 390, 391, 402, 406, 407, 420, 422, 423, 438, 439, 448, 450, 452, 454, 455, 466, 470, 471, 484, 486, 487, 502, 503, 511]),
  (0x0, []),
  (0xd5d500d500d500d5d5d500d000c400c10000000000000000d5d000d500d500d50000000000000000d5c400d500d500d50000000000000000d5c100d500d500d5, [0, 2, 4, 6, 7, 16, 18, 20, 22, 23, 32, 34, 36, 38, 39, 48, 54, 55, 56, 58, 60, 62, 63, 128, 130, 132, 134, 135, 144, 146, 148, 150, 151, 160, 162, 164, 166, 167, 178, 182, 183, 184, 186, 188, 190, 191, 256, 258, 260, 262, 263, 272, 274, 276, 278, 279, 288, 290, 292, 294, 295, 308, 310, 311, 312, 314, 316, 318, 319, 384, 390, 391, 402, 406, 407, 420, 422, 423, 432, 434, 436, 438, 439, 440, 442, 444, 446, 447, 448, 450, 452, 454, 455, 464, 466, 468, 470, 471, 480, 482, 484, 486, 487, 496, 498, 500, 502, 503, 504, 506, 508, 510, 511]),
  (0x0, []),
  (0x800000000000000000c00000000000000000a00000000000000000f00000000000000000880000000000000000cc0000000000000000aa0000000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 73, 75, 77, 79, 146, 147, 150, 151, 219, 223, 292, 293, 294, 295, 365, 367, 438, 439, 511]),
  (0x0, []),
  (0x8000000000000000c0c0000000000000a000a00000000000f0f0f0f0000000008800000088000000cccc0000cccc0000aa00aa00aa00aa00ffc3a5ff99ffffff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 47, 48, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 73, 75, 77, 79, 89, 91, 93, 95, 105, 107, 109, 111, 121, 123, 125, 127, 146, 147, 150, 151, 154, 155, 158, 159, 178, 179, 182, 183, 186, 187, 190, 191, 219, 223, 251, 255, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 316, 317, 318, 319, 365, 367, 381, 383, 438, 439, 446, 447, 511]),
  (0x0, []),
  (0x80c0a0f088ccaaff00c000f000cc00c30000a0f00000aaa5000000f0000000ff0000000088ccaa990000000000cc00ff000000000000aaff00000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 77, 79, 128, 129, 130, 131, 132, 133, 134, 135, 146, 147, 150, 151, 192, 195, 196, 199, 201, 203, 205, 207, 210, 211, 214, 215, 219, 223, 256, 257, 258, 259, 260, 261, 262, 263, 292, 293, 294, 295, 320, 322, 325, 327, 329, 331, 333, 335, 356, 357, 358, 359, 365, 367, 384, 385, 390, 391, 402, 403, 406, 407, 420, 421, 422, 423, 438, 439, 448, 449, 450, 451, 452, 453, 454, 455, 457, 459, 461, 463, 466, 467, 470, 471, 475, 479, 484, 485, 486, 487, 493, 495, 502, 503, 511]),
  (0x0, []),
  (0xfffffffffffffffffffff0f0ccccc3c3fff0fff0aaa5aaa5fff0f0ff99ffffffffccaa99ffccaa99ffcca5ffccffffffffc3aaffaaffffffffc3a5ff99ffffff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 47, 48, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 109, 111, 112, 113, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 154, 155, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 170, 173, 175, 178, 179, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 195, 196, 199, 201, 203, 205, 207, 210, 211, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 227, 228, 231, 233, 235, 237, 239, 242, 243, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 283, 284, 287, 288, 289, 290, 291, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 322, 325, 327, 329, 331, 333, 335, 336, 338, 341, 343, 345, 347, 349, 351, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 390, 391, 392, 393, 398, 399, 402, 403, 406, 407, 410, 411, 414, 415, 420, 421, 422, 423, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0x0, []),
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_0 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_1 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_2 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_3 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_4 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_5 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_6 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_7 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_8 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_9 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_10 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_11 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_12 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_13 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_14 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v2_15 : verifyBlock 7 cap2 (Finset.univ \ maskSupport 1) 15 = true := by decide +kernel

private theorem checked2 : verify 7 cap2 (Finset.univ \ maskSupport 1) = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v2_0
  · exact v2_1
  · exact v2_2
  · exact v2_3
  · exact v2_4
  · exact v2_5
  · exact v2_6
  · exact v2_7
  · exact v2_8
  · exact v2_9
  · exact v2_10
  · exact v2_11
  · exact v2_12
  · exact v2_13
  · exact v2_14
  · exact v2_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded2 : (229 : Word) ∉ table (Finset.univ \ maskSupport 1) 7 :=
  reject_checked checked2 (by decide +kernel)

set_option maxRecDepth 15000 in
private def cap3 : Array Row := #[
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000001, [0, 56, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000000000081, [0, 7, 56, 63, 511]),
  (0x0, []),
  (0x0, []),
  (0x81000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000001, [0, 56, 448, 504, 511]),
  (0x81000000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000000000081, [0, 7, 56, 63, 448, 455, 504, 511]),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000002000100000000000101, [0, 8, 56, 73, 121, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000082008300000000008383, [0, 1, 7, 8, 9, 15, 56, 57, 63, 73, 79, 121, 127, 511]),
  (0x0, []),
  (0x0, []),
  (0x83000000000003010000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000003010100000000000101, [0, 8, 56, 64, 72, 73, 120, 121, 448, 456, 457, 504, 505, 511]),
  (0x83000000000083830000000000000000000000000000000000000000000000000000000000000000000000000000000083000000000083838300000000008383, [0, 1, 7, 8, 9, 15, 56, 57, 63, 64, 65, 71, 72, 73, 79, 120, 121, 127, 448, 449, 455, 456, 457, 463, 504, 505, 511]),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000040000000004000000000000000000000100000000010001, [0, 16, 56, 146, 186, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000840000000084000000000000000000008500000000850085, [0, 2, 7, 16, 18, 23, 56, 58, 63, 146, 151, 186, 191, 511]),
  (0x0, []),
  (0x0, []),
  (0x85000000000500010000000000000000000000000000000000000000000000000000000000000000050000000005000100000000000000000100000000010001, [0, 16, 56, 128, 144, 146, 184, 186, 448, 464, 466, 504, 506, 511]),
  (0x85000000008500850000000000000000000000000000000000000000000000000000000000000000850000000085008500000000000000008500000000850085, [0, 2, 7, 16, 18, 23, 56, 58, 63, 128, 130, 135, 144, 146, 151, 184, 186, 191, 448, 450, 455, 464, 466, 471, 504, 506, 511]),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000800000008000000040000000404000002000000020002000100000001010101, [0, 8, 16, 24, 56, 73, 89, 121, 146, 154, 186, 219, 251, 511]),
  (0x800000000000000000000000000000000000000000000000000000000000000088000000880000008c0000008c8c00008a0000008a008a008f0000008f87878f, [0, 1, 2, 3, 7, 8, 9, 10, 15, 16, 17, 18, 23, 24, 25, 26, 27, 31, 56, 57, 58, 59, 63, 73, 75, 79, 89, 91, 95, 121, 123, 127, 146, 147, 151, 154, 155, 159, 186, 187, 191, 219, 223, 251, 255, 511]),
  (0x0, []),
  (0x0, []),
  (0x8f0000000f0503010000000000000000000000000000000000000000000000000f0000000f040201050000000505010103000000030103010100000001010101, [0, 8, 16, 24, 56, 64, 72, 73, 80, 88, 89, 120, 121, 128, 136, 144, 146, 152, 154, 184, 186, 192, 201, 210, 216, 217, 218, 219, 248, 249, 250, 251, 448, 456, 457, 464, 466, 472, 473, 474, 475, 504, 505, 506, 507, 511]),
  (0x8f0000008f8f8f8f0000000000000000000000000000000000000000000000008f0000008f8c8a898f0000008f8f87878f0000008f878f878f0000008f87878f, [0, 1, 2, 3, 7, 8, 9, 10, 15, 16, 17, 18, 23, 24, 25, 26, 27, 31, 56, 57, 58, 59, 63, 64, 65, 66, 71, 72, 73, 74, 75, 79, 80, 81, 82, 87, 88, 89, 90, 91, 95, 120, 121, 122, 123, 127, 128, 129, 130, 135, 136, 137, 138, 143, 144, 145, 146, 147, 151, 152, 153, 154, 155, 159, 184, 185, 186, 187, 191, 192, 195, 199, 201, 203, 207, 210, 211, 215, 216, 217, 218, 219, 223, 248, 249, 250, 251, 255, 448, 449, 450, 451, 455, 456, 457, 458, 459, 463, 464, 465, 466, 467, 471, 472, 473, 474, 475, 479, 504, 505, 506, 507, 511]),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000100000100000001, [0, 32, 56, 292, 316, 511]),
  (0x80000000000000000000000000000000000000000000000090000090000000000000000000000000000000000000000000000000000000009100009100000091, [0, 4, 7, 32, 36, 39, 56, 60, 63, 292, 295, 316, 319, 511]),
  (0x0, []),
  (0x0, []),
  (0x91000011000000010000000000000000000000000000000011000011000000010000000000000000000000000000000000000000000000000100000100000001, [0, 32, 56, 256, 288, 292, 312, 316, 448, 480, 484, 504, 508, 511]),
  (0x91000091000000910000000000000000000000000000000091000091000000910000000000000000000000000000000000000000000000009100009100000091, [0, 4, 7, 32, 36, 39, 56, 60, 63, 256, 260, 263, 288, 292, 295, 312, 316, 319, 448, 452, 455, 480, 484, 487, 504, 508, 511]),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000000000000000000200020000000000010001010000000000000000000000000000000000000000002000200000002000100010100000101, [0, 8, 32, 40, 56, 73, 105, 121, 292, 300, 316, 365, 381, 511]),
  (0x80000000000000000000000000000000a000a00000000000b000b0b00000000000000000000000000000000000000000a200a2000000a200b300b393000093b3, [0, 1, 4, 5, 7, 8, 9, 12, 15, 32, 33, 36, 39, 40, 41, 44, 45, 47, 56, 57, 60, 61, 63, 73, 77, 79, 105, 109, 111, 121, 125, 127, 292, 293, 295, 300, 301, 303, 316, 317, 319, 365, 367, 381, 383, 511]),
  (0x0, []),
  (0x0, []),
  (0xb3003311000003010000000000000000330033100000020111001111000001010000000000000000000000000000000003000301000003010100010100000101, [0, 8, 32, 40, 56, 64, 72, 73, 96, 104, 105, 120, 121, 256, 264, 288, 292, 296, 300, 312, 316, 320, 329, 356, 360, 361, 364, 365, 376, 377, 380, 381, 448, 456, 457, 480, 484, 488, 489, 492, 493, 504, 505, 508, 509, 511]),
  (0xb300b3b30000b3b30000000000000000b300b3b00000a2a1b300b3b30000939300000000000000000000000000000000b300b3930000b393b300b393000093b3, [0, 1, 4, 5, 7, 8, 9, 12, 15, 32, 33, 36, 39, 40, 41, 44, 45, 47, 56, 57, 60, 61, 63, 64, 65, 68, 71, 72, 73, 76, 77, 79, 96, 97, 100, 103, 104, 105, 108, 109, 111, 120, 121, 124, 125, 127, 256, 257, 260, 263, 264, 265, 268, 271, 288, 289, 292, 293, 295, 296, 297, 300, 301, 303, 312, 313, 316, 317, 319, 320, 325, 327, 329, 333, 335, 356, 357, 359, 360, 361, 364, 365, 367, 376, 377, 380, 381, 383, 448, 449, 452, 453, 455, 456, 457, 460, 461, 463, 480, 481, 484, 485, 487, 488, 489, 492, 493, 495, 504, 505, 508, 509, 511]),
  (0x0, []),
  (0x0, []),
  (0x80000000000000004040000000000000000000000000000010100010000000000000000000000000040400000004000000000000000000000101000100010001, [0, 16, 32, 48, 56, 146, 178, 186, 292, 308, 316, 438, 446, 511]),
  (0x8000000000000000c0c00000000000000000000000000000d0d000d0000000000000000000000000c4c4000000c400000000000000000000d5d50095009500d5, [0, 2, 4, 6, 7, 16, 18, 20, 23, 32, 34, 36, 39, 48, 50, 52, 54, 55, 56, 58, 60, 62, 63, 146, 150, 151, 178, 182, 183, 186, 190, 191, 292, 294, 295, 308, 310, 311, 316, 318, 319, 438, 439, 446, 447, 511]),
  (0x0, []),
  (0x0, []),
  (0xd5550011000500015555001000040001000000000000000011110011000100010000000000000000050500010005000100000000000000000101000100010001, [0, 16, 32, 48, 56, 128, 144, 146, 160, 176, 178, 184, 186, 256, 272, 288, 292, 304, 308, 312, 316, 384, 402, 420, 432, 434, 436, 438, 440, 442, 444, 446, 448, 464, 466, 480, 484, 496, 498, 500, 502, 504, 506, 508, 510, 511]),
  (0xd5d500d500d500d5d5d500d000c400c10000000000000000d5d500d5009500950000000000000000d5d5009500d500950000000000000000d5d50095009500d5, [0, 2, 4, 6, 7, 16, 18, 20, 23, 32, 34, 36, 39, 48, 50, 52, 54, 55, 56, 58, 60, 62, 63, 128, 130, 132, 135, 144, 146, 148, 150, 151, 160, 162, 164, 167, 176, 178, 180, 182, 183, 184, 186, 188, 190, 191, 256, 258, 260, 263, 272, 274, 276, 279, 288, 290, 292, 294, 295, 304, 306, 308, 310, 311, 312, 314, 316, 318, 319, 384, 390, 391, 402, 406, 407, 420, 422, 423, 432, 434, 436, 438, 439, 440, 442, 444, 446, 447, 448, 450, 452, 454, 455, 464, 466, 468, 470, 471, 480, 482, 484, 486, 487, 496, 498, 500, 502, 503, 504, 506, 508, 510, 511]),
  (0x0, []),
  (0x0, []),
  (0x80000000000000004040000000000000200020000000000010101010000000000800000008000000040400000404000002000200020002000101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 73, 89, 105, 121, 146, 154, 178, 186, 219, 251, 292, 300, 308, 316, 365, 381, 438, 446, 511]),
  (0x8000000000000000c0c0000000000000a000a00000000000f0f0f0f0000000008800000088000000cccc0000cccc0000aa00aa00aa00aa00ffd7b79f9fb7d7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 44, 45, 47, 48, 49, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 73, 75, 77, 79, 89, 91, 93, 95, 105, 107, 109, 111, 121, 123, 125, 127, 146, 147, 150, 151, 154, 155, 158, 159, 178, 179, 182, 183, 186, 187, 190, 191, 219, 223, 251, 255, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 316, 317, 318, 319, 365, 367, 381, 383, 438, 439, 446, 447, 511]),
  (0x0, []),
  (0x0, []),
  (0xff5533110f0503015555101004040101331033100201020111111111010101010f0402010f040201050501010505010103010301030103010101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 73, 80, 88, 89, 96, 104, 105, 112, 120, 121, 128, 136, 144, 146, 152, 154, 160, 168, 176, 178, 184, 186, 192, 201, 210, 216, 217, 218, 219, 224, 233, 242, 248, 249, 250, 251, 256, 264, 272, 280, 288, 292, 296, 300, 304, 308, 312, 316, 320, 329, 336, 345, 356, 360, 361, 364, 365, 372, 376, 377, 380, 381, 384, 392, 402, 410, 420, 428, 432, 434, 436, 438, 440, 442, 444, 446, 448, 456, 457, 464, 466, 472, 473, 474, 475, 480, 484, 488, 489, 492, 493, 496, 498, 500, 502, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0xfffffffffffffffffffff0f0ccccc3c3fff0fff0aaa5aaa5fff7f7ff9f97979fffccaa99ffccaa99ffdfb797dfff97b7ffd7bf97bf97ffd7ffd7b79f9fb7d7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 44, 45, 47, 48, 49, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 138, 140, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 164, 167, 168, 169, 170, 172, 173, 175, 176, 177, 178, 179, 180, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 195, 196, 199, 201, 203, 205, 207, 210, 211, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 227, 228, 231, 233, 235, 237, 239, 242, 243, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 263, 264, 265, 266, 268, 271, 272, 273, 274, 276, 279, 280, 281, 282, 283, 284, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 300, 301, 302, 303, 304, 305, 306, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 322, 325, 327, 329, 331, 333, 335, 336, 338, 341, 343, 345, 347, 349, 351, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 390, 391, 392, 393, 398, 399, 402, 403, 406, 407, 410, 411, 414, 415, 420, 421, 422, 423, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0x0, []),
  (0x0, []),
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_0 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_1 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_2 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_3 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_4 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_5 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_6 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_7 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_8 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_9 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_10 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_11 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_12 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_13 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_14 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v3_15 : verifyBlock 56 cap3 (Finset.univ \ maskSupport 2) 15 = true := by decide +kernel

private theorem checked3 : verify 56 cap3 (Finset.univ \ maskSupport 2) = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v3_0
  · exact v3_1
  · exact v3_2
  · exact v3_3
  · exact v3_4
  · exact v3_5
  · exact v3_6
  · exact v3_7
  · exact v3_8
  · exact v3_9
  · exact v3_10
  · exact v3_11
  · exact v3_12
  · exact v3_13
  · exact v3_14
  · exact v3_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded3 : (229 : Word) ∉ table (Finset.univ \ maskSupport 2) 56 :=
  reject_checked checked3 (by decide +kernel)

set_option maxRecDepth 15000 in
private def cap4 : Array Row := #[
  (0x80000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, [0, 448, 511]),
  (0x80000000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081, [0, 7, 448, 455, 511]),
  (0x81000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000001, [0, 56, 448, 504, 511]),
  (0x81000000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000000000081, [0, 7, 56, 63, 448, 455, 504, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000000002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002010000000000000001, [0, 64, 73, 448, 457, 511]),
  (0x80000000000082830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082830000000000000083, [0, 1, 7, 64, 65, 71, 73, 79, 448, 449, 455, 457, 463, 511]),
  (0x83000000000003010000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000003010100000000000101, [0, 8, 56, 64, 72, 73, 120, 121, 448, 456, 457, 504, 505, 511]),
  (0x83000000000083830000000000000000000000000000000000000000000000000000000000000000000000000000000083000000000083838300000000008383, [0, 1, 7, 8, 9, 15, 56, 57, 63, 64, 65, 71, 72, 73, 79, 120, 121, 127, 448, 449, 455, 456, 457, 463, 504, 505, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000000400010000000000000000000000000000000000000000000000000000000000000000000000000004000100000000000000000000000000000001, [0, 128, 146, 448, 466, 511]),
  (0x80000000008400850000000000000000000000000000000000000000000000000000000000000000000000000084008500000000000000000000000000000085, [0, 2, 7, 128, 130, 135, 146, 151, 448, 450, 455, 466, 471, 511]),
  (0x85000000000500010000000000000000000000000000000000000000000000000000000000000000050000000005000100000000000000000100000000010001, [0, 16, 56, 128, 144, 146, 184, 186, 448, 464, 466, 504, 506, 511]),
  (0x85000000008500850000000000000000000000000000000000000000000000000000000000000000850000000085008500000000000000008500000000850085, [0, 2, 7, 16, 18, 23, 56, 58, 63, 128, 130, 135, 144, 146, 151, 184, 186, 191, 448, 450, 455, 464, 466, 471, 504, 506, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000080402010000000000000000000000000000000000000000000000000000000008040201000000000004000100000000000002010000000000000001, [0, 64, 73, 128, 146, 192, 201, 210, 219, 448, 457, 466, 475, 511]),
  (0x80000000888c8a8f00000000000000000000000000000000000000000000000000000000888c8a8f00000000008c00870000000000008a87000000000000008f, [0, 1, 2, 3, 7, 64, 65, 66, 71, 73, 75, 79, 128, 129, 130, 135, 146, 147, 151, 192, 193, 194, 195, 199, 201, 203, 207, 210, 211, 215, 219, 223, 448, 449, 450, 451, 455, 457, 459, 463, 466, 467, 471, 475, 479, 511]),
  (0x8f0000000f0503010000000000000000000000000000000000000000000000000f0000000f050301050000000405010103000000020103010100000001010101, [0, 8, 16, 24, 56, 64, 72, 73, 80, 89, 120, 121, 128, 136, 144, 146, 154, 184, 186, 192, 200, 201, 208, 210, 216, 217, 218, 219, 248, 249, 250, 251, 448, 456, 457, 464, 466, 472, 473, 474, 475, 504, 505, 506, 507, 511]),
  (0x8f0000008f8f8f8f0000000000000000000000000000000000000000000000008f0000008f8f8f8f8f0000008c8f87878f0000008a878f878f0000008987878f, [0, 1, 2, 3, 7, 8, 9, 10, 15, 16, 17, 18, 23, 24, 27, 31, 56, 57, 58, 59, 63, 64, 65, 66, 71, 72, 73, 74, 75, 79, 80, 81, 82, 87, 89, 91, 95, 120, 121, 122, 123, 127, 128, 129, 130, 135, 136, 137, 138, 143, 144, 145, 146, 147, 151, 154, 155, 159, 184, 185, 186, 187, 191, 192, 193, 194, 195, 199, 200, 201, 202, 203, 207, 208, 209, 210, 211, 215, 216, 217, 218, 219, 223, 248, 249, 250, 251, 255, 448, 449, 450, 451, 455, 456, 457, 458, 459, 463, 464, 465, 466, 467, 471, 472, 473, 474, 475, 479, 504, 505, 506, 507, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000010000000010000000000000000000000000000000000000010000000010000000000000000000000000000000000000000000000000000000000000001, [0, 256, 292, 448, 484, 511]),
  (0x80000090000000910000000000000000000000000000000000000090000000910000000000000000000000000000000000000000000000000000000000000091, [0, 4, 7, 256, 260, 263, 292, 295, 448, 452, 455, 484, 487, 511]),
  (0x91000011000000010000000000000000000000000000000011000011000000010000000000000000000000000000000000000000000000000100000100000001, [0, 32, 56, 256, 288, 292, 312, 316, 448, 480, 484, 504, 508, 511]),
  (0x91000091000000910000000000000000000000000000000091000091000000910000000000000000000000000000000000000000000000009100009100000091, [0, 4, 7, 32, 36, 39, 56, 60, 63, 256, 260, 263, 288, 292, 295, 312, 316, 319, 448, 452, 455, 480, 484, 487, 504, 508, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80002010000002010000000000000000000020100000020100000010000000010000000000000000000000000000000000000000000002010000000000000001, [0, 64, 73, 256, 292, 320, 329, 356, 365, 448, 457, 484, 493, 511]),
  (0x8000a0b00000a2b300000000000000000000a0b00000a2b3000000b00000009300000000000000000000000000000000000000000000a29300000000000000b3, [0, 1, 4, 5, 7, 64, 65, 68, 71, 73, 77, 79, 256, 257, 260, 263, 292, 293, 295, 320, 321, 324, 325, 327, 329, 333, 335, 356, 357, 359, 365, 367, 448, 449, 452, 453, 455, 457, 461, 463, 484, 485, 487, 493, 495, 511]),
  (0xb3003311000003010000000000000000330033110000030111001011000001010000000000000000000000000000000003000201000003010100010100000101, [0, 8, 32, 40, 56, 64, 72, 73, 96, 105, 120, 121, 256, 264, 288, 292, 300, 312, 316, 320, 328, 329, 352, 356, 360, 361, 364, 365, 376, 377, 380, 381, 448, 456, 457, 480, 484, 488, 489, 492, 493, 504, 505, 508, 509, 511]),
  (0xb300b3b30000b3b30000000000000000b300b3b30000b3b3b300b0b30000939300000000000000000000000000000000b300a2930000b393b300a193000093b3, [0, 1, 4, 5, 7, 8, 9, 12, 15, 32, 33, 36, 39, 40, 45, 47, 56, 57, 60, 61, 63, 64, 65, 68, 71, 72, 73, 76, 77, 79, 96, 97, 100, 103, 105, 109, 111, 120, 121, 124, 125, 127, 256, 257, 260, 263, 264, 265, 268, 271, 288, 289, 292, 293, 295, 300, 301, 303, 312, 313, 316, 317, 319, 320, 321, 324, 325, 327, 328, 329, 332, 333, 335, 352, 353, 356, 357, 359, 360, 361, 364, 365, 367, 376, 377, 380, 381, 383, 448, 449, 452, 453, 455, 456, 457, 460, 461, 463, 480, 481, 484, 485, 487, 488, 489, 492, 493, 495, 504, 505, 508, 509, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80400010000400010040001000040001000000000000000000000010000000010000000000000000000000000004000100000000000000000000000000000001, [0, 128, 146, 256, 292, 384, 402, 420, 438, 448, 466, 484, 502, 511]),
  (0x80c000d000c400d500c000d000c400d50000000000000000000000d00000009500000000000000000000000000c40095000000000000000000000000000000d5, [0, 2, 4, 6, 7, 128, 130, 132, 135, 146, 150, 151, 256, 258, 260, 263, 292, 294, 295, 384, 386, 388, 390, 391, 402, 406, 407, 420, 422, 423, 438, 439, 448, 450, 452, 454, 455, 466, 470, 471, 484, 486, 487, 502, 503, 511]),
  (0xd5550011000500015555001100050001000000000000000011100011000100010000000000000000050400010005000100000000000000000101000100010001, [0, 16, 32, 48, 56, 128, 144, 146, 160, 178, 184, 186, 256, 272, 288, 292, 308, 312, 316, 384, 400, 402, 416, 420, 432, 434, 436, 438, 440, 442, 444, 446, 448, 464, 466, 480, 484, 496, 498, 500, 502, 504, 506, 508, 510, 511]),
  (0xd5d500d500d500d5d5d500d500d500d50000000000000000d5d000d5009500950000000000000000d5c4009500d500950000000000000000d5c10095009500d5, [0, 2, 4, 6, 7, 16, 18, 20, 23, 32, 34, 36, 39, 48, 54, 55, 56, 58, 60, 62, 63, 128, 130, 132, 135, 144, 146, 148, 150, 151, 160, 162, 164, 167, 178, 182, 183, 184, 186, 188, 190, 191, 256, 258, 260, 263, 272, 274, 276, 279, 288, 290, 292, 294, 295, 308, 310, 311, 312, 314, 316, 318, 319, 384, 386, 388, 390, 391, 400, 402, 404, 406, 407, 416, 418, 420, 422, 423, 432, 434, 436, 438, 439, 440, 442, 444, 446, 447, 448, 450, 452, 454, 455, 464, 466, 468, 470, 471, 480, 482, 484, 486, 487, 496, 498, 500, 502, 503, 504, 506, 508, 510, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80402010080402010040001000040001000020100000020100000010000000010000000008040201000000000004000100000000000002010000000000000001, [0, 64, 73, 128, 146, 192, 201, 210, 219, 256, 292, 320, 329, 356, 365, 384, 402, 420, 438, 448, 457, 466, 475, 484, 493, 502, 511]),
  (0x80c0a0f088ccaaff00c000f000cc00d70000a0f00000aab7000000f00000009f0000000088ccaa9f0000000000cc00b7000000000000aad700000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 64, 65, 66, 68, 70, 71, 73, 75, 77, 79, 128, 129, 130, 132, 133, 135, 146, 147, 150, 151, 192, 193, 194, 195, 196, 199, 201, 203, 205, 207, 210, 211, 214, 215, 219, 223, 256, 257, 258, 259, 260, 263, 292, 293, 294, 295, 320, 321, 322, 324, 325, 327, 329, 331, 333, 335, 356, 357, 358, 359, 365, 367, 384, 385, 386, 388, 390, 391, 402, 403, 406, 407, 420, 421, 422, 423, 438, 439, 448, 449, 450, 451, 452, 453, 454, 455, 457, 459, 461, 463, 466, 467, 470, 471, 475, 479, 484, 485, 486, 487, 493, 495, 502, 503, 511]),
  (0xff5533110f0503015555101104050101331033110201030111101011010101010f0402010f050301050401010405010103010201020103010101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 73, 80, 89, 96, 105, 112, 120, 121, 128, 136, 144, 146, 154, 160, 168, 178, 184, 186, 192, 200, 201, 208, 210, 216, 217, 218, 219, 224, 233, 242, 248, 249, 250, 251, 256, 264, 272, 280, 288, 292, 300, 308, 312, 316, 320, 328, 329, 336, 345, 352, 356, 360, 361, 364, 365, 372, 376, 377, 380, 381, 384, 392, 400, 402, 410, 416, 420, 428, 432, 434, 436, 438, 440, 442, 444, 446, 448, 456, 457, 464, 466, 472, 473, 474, 475, 480, 484, 488, 489, 492, 493, 496, 498, 500, 502, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0xfffffffffffffffffffff0f7ccdfd7d7fff0fff7aab7bfb7fff0f0ff9997979fffccaa9fffdfbf9fffcca597ccff97b7ffc3aa97aa97ffd7ffc3a59f99b7d7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 27, 28, 31, 32, 33, 34, 35, 36, 39, 40, 42, 45, 47, 48, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 87, 89, 91, 93, 95, 96, 97, 98, 100, 103, 105, 107, 109, 111, 112, 113, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 138, 140, 143, 144, 145, 146, 147, 148, 149, 150, 151, 154, 155, 158, 159, 160, 161, 162, 164, 167, 168, 170, 173, 175, 178, 179, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 199, 200, 201, 202, 203, 204, 205, 207, 208, 209, 210, 211, 212, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 231, 233, 235, 237, 239, 242, 243, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 263, 264, 265, 266, 268, 271, 272, 273, 274, 276, 279, 280, 283, 284, 287, 288, 289, 290, 291, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 324, 325, 327, 328, 329, 330, 331, 332, 333, 335, 336, 337, 338, 340, 341, 343, 345, 347, 349, 351, 352, 353, 354, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 388, 390, 391, 392, 393, 394, 396, 398, 399, 400, 401, 402, 403, 404, 406, 407, 410, 411, 414, 415, 416, 417, 418, 420, 421, 422, 423, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_0 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_1 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_2 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_3 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_4 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_5 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_6 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_7 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_8 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_9 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_10 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_11 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_12 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_13 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_14 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v4_15 : verifyBlock 448 cap4 (Finset.univ \ maskSupport 4) 15 = true := by decide +kernel

private theorem checked4 : verify 448 cap4 (Finset.univ \ maskSupport 4) = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v4_0
  · exact v4_1
  · exact v4_2
  · exact v4_3
  · exact v4_4
  · exact v4_5
  · exact v4_6
  · exact v4_7
  · exact v4_8
  · exact v4_9
  · exact v4_10
  · exact v4_11
  · exact v4_12
  · exact v4_13
  · exact v4_14
  · exact v4_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded4 : (229 : Word) ∉ table (Finset.univ \ maskSupport 4) 448 :=
  reject_checked checked4 (by decide +kernel)

set_option maxRecDepth 15000 in
private def cap5 : Array Row := #[
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000001, [0, 73, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000000000083, [0, 1, 7, 73, 79, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000002000100000000000101, [0, 8, 56, 73, 121, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000082008300000000008383, [0, 1, 7, 8, 9, 15, 56, 57, 63, 73, 79, 121, 127, 511]),
  (0x80000000000002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002010000000000000001, [0, 64, 73, 448, 457, 511]),
  (0x80000000000082830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082830000000000000083, [0, 1, 7, 64, 65, 71, 73, 79, 448, 449, 455, 457, 463, 511]),
  (0x83000000000003010000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000003010100000000000101, [0, 8, 56, 64, 72, 73, 120, 121, 448, 456, 457, 504, 505, 511]),
  (0x83000000000083830000000000000000000000000000000000000000000000000000000000000000000000000000000083000000000083838300000000008383, [0, 1, 7, 8, 9, 15, 56, 57, 63, 64, 65, 71, 72, 73, 79, 120, 121, 127, 448, 449, 455, 456, 457, 463, 504, 505, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000008000000000000000004000000000000000002000000000000000001, [0, 73, 146, 219, 511]),
  (0x8000000000000000000000000000000000000000000000000000000000000000000000008800000000000000008c00000000000000008a00000000000000008f, [0, 1, 2, 3, 7, 73, 75, 79, 146, 147, 151, 219, 223, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000800000008000000040000000404000002000000020002000100000001010101, [0, 8, 16, 24, 56, 73, 89, 121, 146, 154, 186, 219, 251, 511]),
  (0x800000000000000000000000000000000000000000000000000000000000000088000000880000008c0000008c8c00008a0000008a008a008f0000008b878f8f, [0, 1, 2, 3, 7, 8, 9, 10, 11, 15, 16, 17, 18, 23, 24, 25, 27, 31, 56, 57, 58, 59, 63, 73, 75, 79, 89, 91, 95, 121, 123, 127, 146, 147, 151, 154, 155, 159, 186, 187, 191, 219, 223, 251, 255, 511]),
  (0x80000000080402010000000000000000000000000000000000000000000000000000000008040201000000000004000100000000000002010000000000000001, [0, 64, 73, 128, 146, 192, 201, 210, 219, 448, 457, 466, 475, 511]),
  (0x80000000888c8a8f00000000000000000000000000000000000000000000000000000000888c8a8b00000000008c00870000000000008a8f000000000000008f, [0, 1, 2, 3, 7, 64, 65, 66, 67, 71, 73, 75, 79, 128, 129, 130, 135, 146, 147, 151, 192, 193, 195, 199, 201, 203, 207, 210, 211, 215, 219, 223, 448, 449, 450, 451, 455, 457, 459, 463, 466, 467, 471, 475, 479, 511]),
  (0x8f0000000f0503010000000000000000000000000000000000000000000000000f0000000f040301050000000405010103000000030103010100000001010101, [0, 8, 16, 24, 56, 64, 72, 73, 80, 88, 89, 120, 121, 128, 136, 144, 146, 154, 184, 186, 192, 200, 201, 210, 216, 217, 218, 219, 248, 249, 250, 251, 448, 456, 457, 464, 466, 472, 473, 474, 475, 504, 505, 506, 507, 511]),
  (0x8f0000008f8f8f8f0000000000000000000000000000000000000000000000008f0000008f8c8b8b8f0000008c8f87878f0000008b878f8f8f0000008b878f8f, [0, 1, 2, 3, 7, 8, 9, 10, 11, 15, 16, 17, 18, 23, 24, 25, 27, 31, 56, 57, 58, 59, 63, 64, 65, 66, 67, 71, 72, 73, 74, 75, 79, 80, 81, 82, 87, 88, 89, 91, 95, 120, 121, 122, 123, 127, 128, 129, 130, 135, 136, 137, 138, 143, 144, 145, 146, 147, 151, 154, 155, 159, 184, 185, 186, 187, 191, 192, 193, 195, 199, 200, 201, 203, 207, 210, 211, 215, 216, 217, 218, 219, 223, 248, 249, 250, 251, 255, 448, 449, 450, 451, 455, 456, 457, 458, 459, 463, 464, 465, 466, 467, 471, 472, 473, 474, 475, 479, 504, 505, 506, 507, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000000000000000000000020000000000000000010000000000000000000000000000000000000000000000000000002000000000000000001, [0, 73, 292, 365, 511]),
  (0x800000000000000000000000000000000000a00000000000000000b00000000000000000000000000000000000000000000000000000a20000000000000000b3, [0, 1, 4, 5, 7, 73, 77, 79, 292, 293, 295, 365, 367, 511]),
  (0x80000000000000000000000000000000200020000000000010001010000000000000000000000000000000000000000002000200000002000100010100000101, [0, 8, 32, 40, 56, 73, 105, 121, 292, 300, 316, 365, 381, 511]),
  (0x80000000000000000000000000000000a000a00000000000b000b0b00000000000000000000000000000000000000000a200a2000000a200b300a3930000b3b3, [0, 1, 4, 5, 7, 8, 9, 12, 13, 15, 32, 33, 36, 39, 40, 41, 45, 47, 56, 57, 60, 61, 63, 73, 77, 79, 105, 109, 111, 121, 125, 127, 292, 293, 295, 300, 301, 303, 316, 317, 319, 365, 367, 381, 383, 511]),
  (0x80002010000002010000000000000000000020100000020100000010000000010000000000000000000000000000000000000000000002010000000000000001, [0, 64, 73, 256, 292, 320, 329, 356, 365, 448, 457, 484, 493, 511]),
  (0x8000a0b00000a2b300000000000000000000a0b00000a2a3000000b00000009300000000000000000000000000000000000000000000a2b300000000000000b3, [0, 1, 4, 5, 7, 64, 65, 68, 69, 71, 73, 77, 79, 256, 257, 260, 263, 292, 293, 295, 320, 321, 325, 327, 329, 333, 335, 356, 357, 359, 365, 367, 448, 449, 452, 453, 455, 457, 461, 463, 484, 485, 487, 493, 495, 511]),
  (0xb3003311000003010000000000000000330033100000030111001011000001010000000000000000000000000000000003000301000003010100010100000101, [0, 8, 32, 40, 56, 64, 72, 73, 96, 104, 105, 120, 121, 256, 264, 288, 292, 300, 312, 316, 320, 328, 329, 356, 360, 361, 364, 365, 376, 377, 380, 381, 448, 456, 457, 480, 484, 488, 489, 492, 493, 504, 505, 508, 509, 511]),
  (0xb300b3b30000b3b30000000000000000b300b3b00000a3a3b300b0b30000939300000000000000000000000000000000b300a3930000b3b3b300a3930000b3b3, [0, 1, 4, 5, 7, 8, 9, 12, 13, 15, 32, 33, 36, 39, 40, 41, 45, 47, 56, 57, 60, 61, 63, 64, 65, 68, 69, 71, 72, 73, 76, 77, 79, 96, 97, 100, 103, 104, 105, 109, 111, 120, 121, 124, 125, 127, 256, 257, 260, 263, 264, 265, 268, 271, 288, 289, 292, 293, 295, 300, 301, 303, 312, 313, 316, 317, 319, 320, 321, 325, 327, 328, 329, 333, 335, 356, 357, 359, 360, 361, 364, 365, 367, 376, 377, 380, 381, 383, 448, 449, 452, 453, 455, 456, 457, 460, 461, 463, 480, 481, 484, 485, 487, 488, 489, 492, 493, 495, 504, 505, 508, 509, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000040000000000000000020000000000000000010000000000000000008000000000000000004000000000000000002000000000000000001, [0, 73, 146, 219, 292, 365, 438, 511]),
  (0x800000000000000000c00000000000000000a00000000000000000f00000000000000000880000000000000000cc0000000000000000aa0000000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 73, 75, 77, 79, 146, 147, 150, 151, 219, 223, 292, 293, 294, 295, 365, 367, 438, 439, 511]),
  (0x80000000000000004040000000000000200020000000000010101010000000000800000008000000040400000404000002000200020002000101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 73, 89, 105, 121, 146, 154, 178, 186, 219, 251, 292, 300, 308, 316, 365, 381, 438, 446, 511]),
  (0x8000000000000000c0c0000000000000a000a00000000000f0f0f0f0000000008800000088000000cccc0000cccc0000aa00aa00aa00aa00ffc3af9fbbb7ffff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 27, 28, 29, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 43, 45, 47, 48, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 73, 75, 77, 79, 89, 91, 93, 95, 105, 107, 109, 111, 121, 123, 125, 127, 146, 147, 150, 151, 154, 155, 158, 159, 178, 179, 182, 183, 186, 187, 190, 191, 219, 223, 251, 255, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 316, 317, 318, 319, 365, 367, 381, 383, 438, 439, 446, 447, 511]),
  (0x80402010080402010040001000040001000020100000020100000010000000010000000008040201000000000004000100000000000002010000000000000001, [0, 64, 73, 128, 146, 192, 201, 210, 219, 256, 292, 320, 329, 356, 365, 384, 402, 420, 438, 448, 457, 466, 475, 484, 493, 502, 511]),
  (0x80c0a0f088ccaaff00c000f000cc00c30000a0f00000aaaf000000f00000009f0000000088ccaabb0000000000cc00b7000000000000aaff00000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 77, 79, 128, 129, 130, 132, 133, 135, 146, 147, 150, 151, 192, 193, 195, 196, 197, 199, 201, 203, 205, 207, 210, 211, 214, 215, 219, 223, 256, 257, 258, 259, 260, 263, 292, 293, 294, 295, 320, 321, 322, 323, 325, 327, 329, 331, 333, 335, 356, 357, 358, 359, 365, 367, 384, 385, 390, 391, 402, 403, 406, 407, 420, 421, 422, 423, 438, 439, 448, 449, 450, 451, 452, 453, 454, 455, 457, 459, 461, 463, 466, 467, 470, 471, 475, 479, 484, 485, 486, 487, 493, 495, 502, 503, 511]),
  (0xff5533110f0503015555101004040101331033100301030111101011010101010f0403010f040301050401010405010103010301030103010101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 73, 80, 88, 89, 96, 104, 105, 112, 120, 121, 128, 136, 144, 146, 154, 160, 168, 178, 184, 186, 192, 200, 201, 210, 216, 217, 218, 219, 224, 232, 233, 242, 248, 249, 250, 251, 256, 264, 272, 280, 288, 292, 300, 308, 312, 316, 320, 328, 329, 336, 344, 345, 356, 360, 361, 364, 365, 372, 376, 377, 380, 381, 384, 392, 402, 410, 420, 428, 432, 434, 436, 438, 440, 442, 444, 446, 448, 456, 457, 464, 466, 472, 473, 474, 475, 480, 484, 488, 489, 492, 493, 496, 498, 500, 502, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0xfffffffffffffffffffff0f0ccccc3c3fff0fff0aba7afaffff0f0ff9b979f9fffccab9bffccbbbbffcca797ccffb7b7ffc3af9fbbb7ffffffc3af9fbbb7ffff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 27, 28, 29, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 43, 45, 47, 48, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 109, 111, 112, 113, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 138, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 151, 154, 155, 158, 159, 160, 161, 162, 164, 167, 168, 169, 170, 173, 175, 178, 179, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 195, 196, 197, 199, 200, 201, 203, 204, 205, 207, 210, 211, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 227, 228, 231, 232, 233, 235, 237, 239, 242, 243, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 263, 264, 265, 266, 267, 268, 271, 272, 273, 274, 276, 279, 280, 281, 283, 284, 287, 288, 289, 290, 291, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 325, 327, 328, 329, 330, 331, 333, 335, 336, 337, 338, 341, 343, 344, 345, 347, 349, 351, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 390, 391, 392, 393, 398, 399, 402, 403, 406, 407, 410, 411, 414, 415, 420, 421, 422, 423, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_0 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_1 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_2 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_3 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_4 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_5 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_6 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_7 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_8 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_9 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_10 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_11 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_12 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_13 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_14 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v5_15 : verifyBlock 73 cap5 (Finset.univ \ maskSupport 8) 15 = true := by decide +kernel

private theorem checked5 : verify 73 cap5 (Finset.univ \ maskSupport 8) = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v5_0
  · exact v5_1
  · exact v5_2
  · exact v5_3
  · exact v5_4
  · exact v5_5
  · exact v5_6
  · exact v5_7
  · exact v5_8
  · exact v5_9
  · exact v5_10
  · exact v5_11
  · exact v5_12
  · exact v5_13
  · exact v5_14
  · exact v5_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded5 : (229 : Word) ∉ table (Finset.univ \ maskSupport 8) 73 :=
  reject_checked checked5 (by decide +kernel)

set_option maxRecDepth 15000 in
private def cap6 : Array Row := #[
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000001, [0, 121, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000000000000000000000083, [0, 1, 7, 121, 127, 511]),
  (0x0, []),
  (0x0, []),
  (0x82000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000010000000000000001, [0, 64, 121, 448, 505, 511]),
  (0x82000000000000830000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000000830000000000000083, [0, 1, 7, 64, 65, 71, 121, 127, 448, 449, 455, 505, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000800000000000000000000000004000002000000000000000000000000010001, [0, 16, 121, 146, 251, 511]),
  (0x8000000000000000000000000000000000000000000000000000000000000000880000000000000000000000008c00008a00000000000000000000000087008f, [0, 1, 2, 3, 7, 16, 17, 18, 23, 121, 123, 127, 146, 147, 151, 251, 255, 511]),
  (0x0, []),
  (0x0, []),
  (0x8a000000000500010000000000000000000000000000000000000000000000000a00000000040001000000000005000102000000000100010000000000010001, [0, 16, 64, 80, 121, 128, 144, 146, 192, 210, 249, 251, 448, 464, 466, 505, 507, 511]),
  (0x8a000000008f008f0000000000000000000000000000000000000000000000008a000000008c008b00000000008f00878a0000000087008f000000000087008f, [0, 1, 2, 3, 7, 16, 17, 18, 23, 64, 65, 66, 67, 71, 80, 81, 82, 87, 121, 123, 127, 128, 129, 130, 135, 144, 145, 146, 147, 151, 192, 193, 195, 199, 210, 211, 215, 249, 251, 255, 448, 449, 450, 451, 455, 464, 465, 466, 467, 471, 505, 507, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000000000000000000200000000000000000000010000000000000000000000000000000000000000002000000000000000000000100000001, [0, 32, 121, 292, 381, 511]),
  (0x80000000000000000000000000000000a000000000000000000000b00000000000000000000000000000000000000000a20000000000000000000093000000b3, [0, 1, 4, 5, 7, 32, 33, 36, 39, 121, 125, 127, 292, 293, 295, 381, 383, 511]),
  (0x0, []),
  (0x0, []),
  (0xa2000011000000010000000000000000220000100000000100000011000000010000000000000000000000000000000002000001000000010000000100000001, [0, 32, 64, 96, 121, 256, 288, 292, 320, 356, 377, 381, 448, 480, 484, 505, 509, 511]),
  (0xa20000b3000000b30000000000000000a20000b0000000a3000000b30000009300000000000000000000000000000000a2000093000000b300000093000000b3, [0, 1, 4, 5, 7, 32, 33, 36, 39, 64, 65, 68, 69, 71, 96, 97, 100, 103, 121, 125, 127, 256, 257, 260, 263, 288, 289, 292, 293, 295, 320, 321, 325, 327, 356, 357, 359, 377, 381, 383, 448, 449, 452, 453, 455, 480, 481, 484, 485, 487, 505, 509, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000040000000000000200000000000000000100010000000000800000000000000000400000004000002000000000000000001000100010001, [0, 16, 32, 48, 121, 146, 178, 251, 292, 308, 381, 438, 511]),
  (0x800000000000000000c0000000000000a00000000000000000f000f000000000880000000000000000cc000000cc0000aa0000000000000000d7009f00b700ff, [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 20, 21, 23, 32, 33, 34, 35, 36, 39, 48, 49, 50, 52, 54, 55, 121, 123, 125, 127, 146, 147, 150, 151, 178, 179, 182, 183, 251, 255, 292, 293, 294, 295, 308, 309, 310, 311, 381, 383, 438, 439, 511]),
  (0x0, []),
  (0x0, []),
  (0xaa550011000500010055001000040001221000100001000100110011000100010a04000100040001000500010005000102010001000100010001000100010001, [0, 16, 32, 48, 64, 80, 96, 112, 121, 128, 144, 146, 160, 176, 178, 192, 210, 224, 242, 249, 251, 256, 272, 288, 292, 304, 308, 320, 336, 356, 372, 377, 381, 384, 402, 420, 432, 434, 436, 438, 448, 464, 466, 480, 484, 496, 498, 500, 502, 505, 507, 509, 511]),
  (0xaaff00ff00ff00ff00ff00f000cc00c3aaf000f000a700af00f700ff0097009faacc009b00cc00bb00df009700ff00b7aad7009f00b700ff00d7009f00b700ff, [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 20, 21, 23, 32, 33, 34, 35, 36, 39, 48, 49, 50, 52, 54, 55, 64, 65, 66, 67, 68, 69, 70, 71, 80, 81, 82, 84, 85, 87, 96, 97, 98, 99, 100, 103, 112, 113, 114, 116, 118, 119, 121, 123, 125, 127, 128, 129, 130, 132, 133, 135, 144, 145, 146, 147, 148, 149, 150, 151, 160, 161, 162, 164, 167, 176, 177, 178, 179, 180, 182, 183, 192, 193, 195, 196, 197, 199, 210, 211, 214, 215, 224, 225, 227, 228, 231, 242, 243, 246, 247, 249, 251, 253, 255, 256, 257, 258, 259, 260, 263, 272, 273, 274, 276, 279, 288, 289, 290, 291, 292, 293, 294, 295, 304, 305, 306, 308, 309, 310, 311, 320, 321, 322, 323, 325, 327, 336, 337, 338, 341, 343, 356, 357, 358, 359, 372, 373, 374, 375, 377, 379, 381, 383, 384, 385, 390, 391, 402, 403, 406, 407, 420, 421, 422, 423, 432, 433, 434, 435, 436, 437, 438, 439, 448, 449, 450, 451, 452, 453, 454, 455, 464, 465, 466, 467, 468, 469, 470, 471, 480, 481, 482, 483, 484, 485, 486, 487, 496, 497, 498, 499, 500, 501, 502, 503, 505, 507, 509, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_0 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_1 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_2 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_3 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_4 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_5 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_6 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_7 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_8 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_9 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_10 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_11 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_12 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_13 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_14 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v6_15 : verifyBlock 121 cap6 (Finset.univ \ maskSupport 10) 15 = true := by decide +kernel

private theorem checked6 : verify 121 cap6 (Finset.univ \ maskSupport 10) = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v6_0
  · exact v6_1
  · exact v6_2
  · exact v6_3
  · exact v6_4
  · exact v6_5
  · exact v6_6
  · exact v6_7
  · exact v6_8
  · exact v6_9
  · exact v6_10
  · exact v6_11
  · exact v6_12
  · exact v6_13
  · exact v6_14
  · exact v6_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded6 : (229 : Word) ∉ table (Finset.univ \ maskSupport 10) 121 :=
  reject_checked checked6 (by decide +kernel)

set_option maxRecDepth 15000 in
private def cap7 : Array Row := #[
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000001, [0, 146, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084000000000000000000000000000000000085, [0, 2, 7, 146, 151, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000040000000004000000000000000000000100000000010001, [0, 16, 56, 146, 186, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000840000000084000000000000000000008500000000850085, [0, 2, 7, 16, 18, 23, 56, 58, 63, 146, 151, 186, 191, 511]),
  (0x80000000000400010000000000000000000000000000000000000000000000000000000000000000000000000004000100000000000000000000000000000001, [0, 128, 146, 448, 466, 511]),
  (0x80000000008400850000000000000000000000000000000000000000000000000000000000000000000000000084008500000000000000000000000000000085, [0, 2, 7, 128, 130, 135, 146, 151, 448, 450, 455, 466, 471, 511]),
  (0x85000000000500010000000000000000000000000000000000000000000000000000000000000000050000000005000100000000000000000100000000010001, [0, 16, 56, 128, 144, 146, 184, 186, 448, 464, 466, 504, 506, 511]),
  (0x85000000008500850000000000000000000000000000000000000000000000000000000000000000850000000085008500000000000000008500000000850085, [0, 2, 7, 16, 18, 23, 56, 58, 63, 128, 130, 135, 144, 146, 151, 184, 186, 191, 448, 450, 455, 464, 466, 471, 504, 506, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000008000000000000000004000000000000000002000000000000000001, [0, 73, 146, 219, 511]),
  (0x8000000000000000000000000000000000000000000000000000000000000000000000008800000000000000008c00000000000000008a00000000000000008f, [0, 1, 2, 3, 7, 73, 75, 79, 146, 147, 151, 219, 223, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000800000008000000040000000404000002000000020002000100000001010101, [0, 8, 16, 24, 56, 73, 89, 121, 146, 154, 186, 219, 251, 511]),
  (0x800000000000000000000000000000000000000000000000000000000000000088000000880000008c0000008c8c00008a0000008a008a008f0000008d8f878f, [0, 1, 2, 3, 7, 8, 9, 10, 15, 16, 17, 18, 19, 23, 24, 26, 27, 31, 56, 57, 58, 59, 63, 73, 75, 79, 89, 91, 95, 121, 123, 127, 146, 147, 151, 154, 155, 159, 186, 187, 191, 219, 223, 251, 255, 511]),
  (0x80000000080402010000000000000000000000000000000000000000000000000000000008040201000000000004000100000000000002010000000000000001, [0, 64, 73, 128, 146, 192, 201, 210, 219, 448, 457, 466, 475, 511]),
  (0x80000000888c8a8f00000000000000000000000000000000000000000000000000000000888c8a8d00000000008c008f0000000000008a87000000000000008f, [0, 1, 2, 3, 7, 64, 65, 66, 71, 73, 75, 79, 128, 129, 130, 131, 135, 146, 147, 151, 192, 194, 195, 199, 201, 203, 207, 210, 211, 215, 219, 223, 448, 449, 450, 451, 455, 457, 459, 463, 466, 467, 471, 475, 479, 511]),
  (0x8f0000000f0503010000000000000000000000000000000000000000000000000f0000000f050201050000000505010103000000020103010100000001010101, [0, 8, 16, 24, 56, 64, 72, 73, 80, 89, 120, 121, 128, 136, 144, 146, 152, 154, 184, 186, 192, 201, 208, 210, 216, 217, 218, 219, 248, 249, 250, 251, 448, 456, 457, 464, 466, 472, 473, 474, 475, 504, 505, 506, 507, 511]),
  (0x8f0000008f8f8f8f0000000000000000000000000000000000000000000000008f0000008f8d8a8d8f0000008d8f878f8f0000008a878f878f0000008d8f878f, [0, 1, 2, 3, 7, 8, 9, 10, 15, 16, 17, 18, 19, 23, 24, 26, 27, 31, 56, 57, 58, 59, 63, 64, 65, 66, 71, 72, 73, 74, 75, 79, 80, 81, 82, 87, 89, 91, 95, 120, 121, 122, 123, 127, 128, 129, 130, 131, 135, 136, 137, 138, 143, 144, 145, 146, 147, 151, 152, 154, 155, 159, 184, 185, 186, 187, 191, 192, 194, 195, 199, 201, 203, 207, 208, 210, 211, 215, 216, 217, 218, 219, 223, 248, 249, 250, 251, 255, 448, 449, 450, 451, 455, 456, 457, 458, 459, 463, 464, 465, 466, 467, 471, 472, 473, 474, 475, 479, 504, 505, 506, 507, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000040000000000000000000000000000000000010000000000000000000000000000000000004000000000000000000000000000000000001, [0, 146, 292, 438, 511]),
  (0x800000000000000000c00000000000000000000000000000000000d00000000000000000000000000000000000c40000000000000000000000000000000000d5, [0, 2, 4, 6, 7, 146, 150, 151, 292, 294, 295, 438, 439, 511]),
  (0x80000000000000004040000000000000000000000000000010100010000000000000000000000000040400000004000000000000000000000101000100010001, [0, 16, 32, 48, 56, 146, 178, 186, 292, 308, 316, 438, 446, 511]),
  (0x8000000000000000c0c00000000000000000000000000000d0d000d0000000000000000000000000c4c4000000c400000000000000000000d5c5009500d500d5, [0, 2, 4, 6, 7, 16, 18, 20, 22, 23, 32, 34, 36, 39, 48, 50, 54, 55, 56, 58, 60, 62, 63, 146, 150, 151, 178, 182, 183, 186, 190, 191, 292, 294, 295, 308, 310, 311, 316, 318, 319, 438, 439, 446, 447, 511]),
  (0x80400010000400010040001000040001000000000000000000000010000000010000000000000000000000000004000100000000000000000000000000000001, [0, 128, 146, 256, 292, 384, 402, 420, 438, 448, 466, 484, 502, 511]),
  (0x80c000d000c400d500c000d000c400c50000000000000000000000d00000009500000000000000000000000000c400d5000000000000000000000000000000d5, [0, 2, 4, 6, 7, 128, 130, 132, 134, 135, 146, 150, 151, 256, 258, 260, 263, 292, 294, 295, 384, 386, 390, 391, 402, 406, 407, 420, 422, 423, 438, 439, 448, 450, 452, 454, 455, 466, 470, 471, 484, 486, 487, 502, 503, 511]),
  (0xd5550011000500015555001000050001000000000000000011100011000100010000000000000000050500010005000100000000000000000101000100010001, [0, 16, 32, 48, 56, 128, 144, 146, 160, 176, 178, 184, 186, 256, 272, 288, 292, 308, 312, 316, 384, 400, 402, 420, 432, 434, 436, 438, 440, 442, 444, 446, 448, 464, 466, 480, 484, 496, 498, 500, 502, 504, 506, 508, 510, 511]),
  (0xd5d500d500d500d5d5d500d000c500c50000000000000000d5d000d5009500950000000000000000d5c5009500d500d50000000000000000d5c5009500d500d5, [0, 2, 4, 6, 7, 16, 18, 20, 22, 23, 32, 34, 36, 39, 48, 50, 54, 55, 56, 58, 60, 62, 63, 128, 130, 132, 134, 135, 144, 146, 148, 150, 151, 160, 162, 164, 167, 176, 178, 182, 183, 184, 186, 188, 190, 191, 256, 258, 260, 263, 272, 274, 276, 279, 288, 290, 292, 294, 295, 308, 310, 311, 312, 314, 316, 318, 319, 384, 386, 390, 391, 400, 402, 406, 407, 420, 422, 423, 432, 434, 436, 438, 439, 440, 442, 444, 446, 447, 448, 450, 452, 454, 455, 464, 466, 468, 470, 471, 480, 482, 484, 486, 487, 496, 498, 500, 502, 503, 504, 506, 508, 510, 511]),
  (0x80000000000000000040000000000000000020000000000000000010000000000000000008000000000000000004000000000000000002000000000000000001, [0, 73, 146, 219, 292, 365, 438, 511]),
  (0x800000000000000000c00000000000000000a00000000000000000f00000000000000000880000000000000000cc0000000000000000aa0000000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 73, 75, 77, 79, 146, 147, 150, 151, 219, 223, 292, 293, 294, 295, 365, 367, 438, 439, 511]),
  (0x80000000000000004040000000000000200020000000000010101010000000000800000008000000040400000404000002000200020002000101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 73, 89, 105, 121, 146, 154, 178, 186, 219, 251, 292, 300, 308, 316, 365, 381, 438, 446, 511]),
  (0x8000000000000000c0c0000000000000a000a00000000000f0f0f0f0000000008800000088000000cccc0000cccc0000aa00aa00aa00aa00ffcfa59fddffd7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 39, 40, 42, 45, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 73, 75, 77, 79, 89, 91, 93, 95, 105, 107, 109, 111, 121, 123, 125, 127, 146, 147, 150, 151, 154, 155, 158, 159, 178, 179, 182, 183, 186, 187, 190, 191, 219, 223, 251, 255, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 316, 317, 318, 319, 365, 367, 381, 383, 438, 439, 446, 447, 511]),
  (0x80402010080402010040001000040001000020100000020100000010000000010000000008040201000000000004000100000000000002010000000000000001, [0, 64, 73, 128, 146, 192, 201, 210, 219, 256, 292, 320, 329, 356, 365, 384, 402, 420, 438, 448, 457, 466, 475, 484, 493, 502, 511]),
  (0x80c0a0f088ccaaff00c000f000cc00cf0000a0f00000aaa5000000f00000009f0000000088ccaadd0000000000cc00ff000000000000aad700000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 64, 65, 66, 68, 70, 71, 73, 75, 77, 79, 128, 129, 130, 131, 132, 133, 134, 135, 146, 147, 150, 151, 192, 194, 195, 196, 198, 199, 201, 203, 205, 207, 210, 211, 214, 215, 219, 223, 256, 257, 258, 259, 260, 263, 292, 293, 294, 295, 320, 322, 325, 327, 329, 331, 333, 335, 356, 357, 358, 359, 365, 367, 384, 385, 386, 387, 390, 391, 402, 403, 406, 407, 420, 421, 422, 423, 438, 439, 448, 449, 450, 451, 452, 453, 454, 455, 457, 459, 461, 463, 466, 467, 470, 471, 475, 479, 484, 485, 486, 487, 493, 495, 502, 503, 511]),
  (0xff5533110f0503015555101005050101331033100201020111101011010101010f0502010f050201050501010505010103010201020103010101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 73, 80, 89, 96, 105, 112, 120, 121, 128, 136, 144, 146, 152, 154, 160, 168, 176, 178, 184, 186, 192, 201, 208, 210, 216, 217, 218, 219, 224, 233, 240, 242, 248, 249, 250, 251, 256, 264, 272, 280, 288, 292, 300, 308, 312, 316, 320, 329, 336, 345, 356, 360, 361, 364, 365, 372, 376, 377, 380, 381, 384, 392, 400, 402, 408, 410, 420, 428, 432, 434, 436, 438, 440, 442, 444, 446, 448, 456, 457, 464, 466, 472, 473, 474, 475, 480, 484, 488, 489, 492, 493, 496, 498, 500, 502, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0xfffffffffffffffffffff0f0cdcfc7cffff0fff0aaa5aaa5fff0f0ff9d9f979fffcdaa9dffddaaddffcfa59fddffd7ffffc7aa97aad7ffd7ffcfa59fddffd7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 39, 40, 42, 45, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 89, 91, 93, 95, 96, 97, 98, 100, 103, 105, 107, 109, 111, 112, 113, 114, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 161, 162, 163, 164, 167, 168, 170, 173, 175, 176, 177, 178, 179, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 194, 195, 196, 198, 199, 201, 203, 205, 207, 208, 210, 211, 212, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 226, 227, 228, 231, 233, 235, 237, 239, 240, 242, 243, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 263, 264, 265, 266, 268, 271, 272, 273, 274, 275, 276, 279, 280, 282, 283, 284, 287, 288, 289, 290, 291, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 322, 325, 327, 329, 331, 333, 335, 336, 338, 341, 343, 345, 347, 349, 351, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 390, 391, 392, 393, 394, 398, 399, 400, 401, 402, 403, 406, 407, 408, 410, 411, 414, 415, 420, 421, 422, 423, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_0 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_1 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_2 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_3 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_4 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_5 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_6 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_7 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_8 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_9 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_10 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_11 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_12 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_13 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_14 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v7_15 : verifyBlock 146 cap7 (Finset.univ \ maskSupport 16) 15 = true := by decide +kernel

private theorem checked7 : verify 146 cap7 (Finset.univ \ maskSupport 16) = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v7_0
  · exact v7_1
  · exact v7_2
  · exact v7_3
  · exact v7_4
  · exact v7_5
  · exact v7_6
  · exact v7_7
  · exact v7_8
  · exact v7_9
  · exact v7_10
  · exact v7_11
  · exact v7_12
  · exact v7_13
  · exact v7_14
  · exact v7_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded7 : (229 : Word) ∉ table (Finset.univ \ maskSupport 16) 146 :=
  reject_checked checked7 (by decide +kernel)

set_option maxRecDepth 15000 in
private def cap8 : Array Row := #[
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000001, [0, 151, 511]),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000800000000080000000000000000000000100000000010001, [0, 16, 56, 151, 191, 511]),
  (0x0, []),
  (0x80000000008000010000000000000000000000000000000000000000000000000000000000000000000000000080000100000000000000000000000000000001, [0, 128, 151, 448, 471, 511]),
  (0x0, []),
  (0x81000000008100010000000000000000000000000000000000000000000000000000000000000000810000000081000100000000000000000100000000010001, [0, 16, 56, 128, 144, 151, 184, 191, 448, 464, 471, 504, 511]),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000080000000000000000080000000000000000002000000000000000003, [0, 1, 73, 151, 223, 511]),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000008000000080000000800000008080000002000000020002000300000001030303, [0, 1, 8, 9, 16, 17, 24, 56, 57, 73, 89, 121, 151, 159, 191, 223, 255, 511]),
  (0x0, []),
  (0x80000000808002030000000000000000000000000000000000000000000000000000000080800201000000000080000300000000000002030000000000000003, [0, 1, 64, 65, 73, 128, 129, 151, 192, 201, 215, 223, 448, 449, 457, 471, 479, 511]),
  (0x0, []),
  (0x83000000838303030000000000000000000000000000000000000000000000008300000083810201830000008183030303000000020303030300000001030303, [0, 1, 8, 9, 16, 17, 24, 56, 57, 64, 65, 72, 73, 80, 81, 89, 120, 121, 128, 129, 136, 137, 144, 145, 151, 152, 159, 184, 185, 191, 192, 201, 208, 215, 216, 217, 223, 248, 249, 255, 448, 449, 456, 457, 464, 465, 471, 472, 473, 479, 504, 505, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000080000000000000000000000000000000000010000000000000000000000000000000000080000000000000000000000000000000000011, [0, 4, 151, 292, 439, 511]),
  (0x0, []),
  (0x80000000000000008080000000000000000000000000000010100010000000000000000000000000808000000080000000000000000000001101001100110011, [0, 4, 16, 20, 32, 36, 48, 56, 60, 151, 183, 191, 292, 308, 316, 439, 447, 511]),
  (0x0, []),
  (0x80800010008000110080001000800001000000000000000000000010000000110000000000000000000000000080001100000000000000000000000000000011, [0, 4, 128, 132, 151, 256, 260, 292, 384, 407, 420, 439, 448, 452, 471, 484, 503, 511]),
  (0x0, []),
  (0x91910011009100119191001000810001000000000000000011100011001100110000000000000000918100110091001100000000000000001101001100110011, [0, 4, 16, 20, 32, 36, 48, 56, 60, 128, 132, 144, 148, 151, 160, 164, 176, 183, 184, 188, 191, 256, 260, 272, 276, 288, 292, 308, 312, 316, 384, 400, 407, 420, 432, 436, 439, 440, 444, 447, 448, 452, 464, 468, 471, 480, 484, 496, 500, 503, 504, 508, 511]),
  (0x0, []),
  (0x80000000000000000080000000000000000020000000000000000030000000000000000080000000000000000080000000000000000022000000000000000033, [0, 1, 4, 5, 73, 77, 151, 223, 292, 293, 365, 439, 511]),
  (0x0, []),
  (0x80000000000000008080000000000000200020000000000030303030000000008000000080000000808000008080000022002200220022003303213311333333, [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 28, 32, 33, 36, 37, 40, 45, 48, 49, 56, 57, 60, 61, 73, 77, 89, 93, 105, 109, 121, 125, 151, 159, 183, 191, 223, 255, 292, 293, 300, 301, 308, 309, 316, 317, 365, 381, 439, 447, 511]),
  (0x0, []),
  (0x80802030808022330080003000800003000020300000222100000030000000330000000080802211000000000080003300000000000022330000000000000033, [0, 1, 4, 5, 64, 65, 68, 69, 73, 77, 128, 129, 132, 133, 151, 192, 196, 201, 205, 215, 223, 256, 257, 260, 261, 292, 293, 320, 325, 329, 333, 356, 357, 365, 384, 385, 407, 420, 421, 439, 448, 449, 452, 453, 457, 461, 471, 479, 484, 485, 493, 503, 511]),
  (0x0, []),
  (0xb3b33333b3b33333b3b330308183030333303330222122213330303311333333b3812211b3912211b383213391b3333333032233223333333303213311333333, [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 28, 32, 33, 36, 37, 40, 45, 48, 49, 56, 57, 60, 61, 64, 65, 68, 69, 72, 73, 76, 77, 80, 81, 84, 85, 89, 93, 96, 97, 100, 101, 105, 109, 112, 113, 120, 121, 124, 125, 128, 129, 132, 133, 136, 137, 140, 141, 144, 145, 148, 149, 151, 152, 156, 159, 160, 161, 164, 165, 168, 173, 176, 177, 183, 184, 185, 188, 189, 191, 192, 196, 201, 205, 208, 212, 215, 216, 217, 220, 221, 223, 224, 228, 233, 237, 240, 247, 248, 249, 252, 253, 255, 256, 257, 260, 261, 264, 265, 268, 269, 272, 273, 276, 277, 280, 284, 288, 289, 292, 293, 300, 301, 308, 309, 312, 313, 316, 317, 320, 325, 329, 333, 336, 341, 345, 349, 356, 357, 360, 361, 364, 365, 372, 373, 376, 377, 380, 381, 384, 385, 392, 393, 400, 401, 407, 408, 415, 420, 421, 428, 429, 432, 433, 436, 437, 439, 440, 441, 444, 445, 447, 448, 449, 452, 453, 456, 457, 460, 461, 464, 465, 468, 469, 471, 472, 473, 476, 477, 479, 480, 481, 484, 485, 488, 489, 492, 493, 496, 497, 500, 501, 503, 504, 505, 508, 509, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_0 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_1 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_2 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_3 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_4 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_5 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_6 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_7 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_8 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_9 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_10 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_11 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_12 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_13 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_14 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v8_15 : verifyBlock 151 cap8 (Finset.univ \ maskSupport 17) 15 = true := by decide +kernel

private theorem checked8 : verify 151 cap8 (Finset.univ \ maskSupport 17) = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v8_0
  · exact v8_1
  · exact v8_2
  · exact v8_3
  · exact v8_4
  · exact v8_5
  · exact v8_6
  · exact v8_7
  · exact v8_8
  · exact v8_9
  · exact v8_10
  · exact v8_11
  · exact v8_12
  · exact v8_13
  · exact v8_14
  · exact v8_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded8 : (229 : Word) ∉ table (Finset.univ \ maskSupport 17) 151 :=
  reject_checked checked8 (by decide +kernel)

set_option maxRecDepth 15000 in
private def cap9 : Array Row := #[
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000001, [0, 186, 511]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000840000000000000000000000000000000000000000000085, [0, 2, 7, 186, 191, 511]),
  (0x0, []),
  (0x0, []),
  (0x84000000000000010000000000000000000000000000000000000000000000000000000000000000040000000000000100000000000000000000000000000001, [0, 128, 186, 448, 506, 511]),
  (0x84000000000000850000000000000000000000000000000000000000000000000000000000000000840000000000008500000000000000000000000000000085, [0, 2, 7, 128, 130, 135, 186, 191, 448, 450, 455, 506, 511]),
  (0x0, []),
  (0x0, []),
  (0x80000000000000000000000000000000000000000000000000000000000000000800000000000000040000000000000000000000000002000000000000000101, [0, 8, 73, 186, 251, 511]),
  (0x800000000000000000000000000000000000000000000000000000000000000088000000000000008c000000000000000000000000008a00000000000000878f, [0, 1, 2, 3, 7, 8, 9, 10, 15, 73, 75, 79, 186, 187, 191, 251, 255, 511]),
  (0x0, []),
  (0x0, []),
  (0x8c000000000003010000000000000000000000000000000000000000000000000c00000000000201040000000000010100000000000003010000000000000101, [0, 8, 64, 72, 73, 128, 136, 186, 192, 201, 250, 251, 448, 456, 457, 506, 507, 511]),
  (0x8c00000000008f8f0000000000000000000000000000000000000000000000008c00000000008a8d8c0000000000878f0000000000008f87000000000000878f, [0, 1, 2, 3, 7, 8, 9, 10, 15, 64, 65, 66, 71, 72, 73, 74, 75, 79, 128, 129, 130, 131, 135, 136, 137, 138, 143, 186, 187, 191, 192, 194, 195, 199, 201, 203, 207, 250, 251, 255, 448, 449, 450, 451, 455, 456, 457, 458, 459, 463, 506, 507, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000000000004000000000000000000000000000000000000010000000000000000000000000040000000000000000000000000000000000000100000001, [0, 32, 186, 292, 446, 511]),
  (0x8000000000000000c0000000000000000000000000000000000000d0000000000000000000000000c400000000000000000000000000000000000095000000d5, [0, 2, 4, 6, 7, 32, 34, 36, 39, 186, 190, 191, 292, 294, 295, 446, 447, 511]),
  (0x0, []),
  (0x0, []),
  (0xc4000011000000014400001000000001000000000000000000000011000000010000000000000000040000010000000100000000000000000000000100000001, [0, 32, 128, 160, 186, 256, 288, 292, 384, 420, 442, 446, 448, 480, 484, 506, 510, 511]),
  (0xc40000d5000000d5c40000d0000000c50000000000000000000000d5000000950000000000000000c4000095000000d5000000000000000000000095000000d5, [0, 2, 4, 6, 7, 32, 34, 36, 39, 128, 130, 132, 134, 135, 160, 162, 164, 167, 186, 190, 191, 256, 258, 260, 263, 288, 290, 292, 294, 295, 384, 386, 390, 391, 420, 422, 423, 442, 446, 447, 448, 450, 452, 454, 455, 480, 482, 484, 486, 487, 506, 510, 511]),
  (0x0, []),
  (0x0, []),
  (0x80000000000000004000000000000000000020000000000000001010000000000800000000000000040000000000000000000200000002000000010100000101, [0, 8, 32, 40, 73, 105, 186, 251, 292, 300, 365, 446, 511]),
  (0x8000000000000000c0000000000000000000a000000000000000f0f0000000008800000000000000cc000000000000000000aa000000aa000000b79f0000d7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 32, 33, 34, 35, 36, 39, 40, 41, 42, 44, 45, 47, 73, 75, 77, 79, 105, 107, 109, 111, 186, 187, 190, 191, 251, 255, 292, 293, 294, 295, 300, 301, 302, 303, 365, 367, 446, 447, 511]),
  (0x0, []),
  (0x0, []),
  (0xcc003311000003014400101000000101000033100000020100001111000001010c00020100000201040001010000010100000301000003010000010100000101, [0, 8, 32, 40, 64, 72, 73, 96, 104, 105, 128, 136, 160, 168, 186, 192, 201, 224, 233, 250, 251, 256, 264, 288, 292, 296, 300, 320, 329, 356, 360, 361, 364, 365, 384, 392, 420, 428, 442, 446, 448, 456, 457, 480, 484, 488, 489, 492, 493, 506, 507, 510, 511]),
  (0xcc00ffff0000ffffcc00f0f00000c7cf0000fff00000aaa50000f7ff0000979fcc00aa9d0000aaddcc00b79f0000d7ff0000bf970000ffd70000b79f0000d7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 32, 33, 34, 35, 36, 39, 40, 41, 42, 44, 45, 47, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 96, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 142, 143, 160, 161, 162, 163, 164, 167, 168, 169, 170, 172, 173, 175, 186, 187, 190, 191, 192, 194, 195, 196, 198, 199, 201, 203, 205, 207, 224, 226, 227, 228, 231, 233, 235, 237, 239, 250, 251, 254, 255, 256, 257, 258, 259, 260, 263, 264, 265, 266, 268, 271, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 300, 301, 302, 303, 320, 322, 325, 327, 329, 331, 333, 335, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 384, 385, 386, 387, 390, 391, 392, 393, 394, 398, 399, 420, 421, 422, 423, 428, 429, 430, 431, 442, 443, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 506, 507, 510, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_0 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_1 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_2 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_3 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_4 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_5 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_6 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_7 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_8 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_9 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_10 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_11 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_12 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_13 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_14 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v9_15 : verifyBlock 186 cap9 (Finset.univ \ maskSupport 18) 15 = true := by decide +kernel

private theorem checked9 : verify 186 cap9 (Finset.univ \ maskSupport 18) = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v9_0
  · exact v9_1
  · exact v9_2
  · exact v9_3
  · exact v9_4
  · exact v9_5
  · exact v9_6
  · exact v9_7
  · exact v9_8
  · exact v9_9
  · exact v9_10
  · exact v9_11
  · exact v9_12
  · exact v9_13
  · exact v9_14
  · exact v9_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded9 : (229 : Word) ∉ table (Finset.univ \ maskSupport 18) 186 :=
  reject_checked checked9 (by decide +kernel)

set_option maxRecDepth 15000 in
private def cap10 : Array Row := #[
  (0x80000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000001, [0, 292, 511]),
  (0x80000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000091, [0, 4, 7, 292, 295, 511]),
  (0x80000000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000100000100000001, [0, 32, 56, 292, 316, 511]),
  (0x80000000000000000000000000000000000000000000000090000090000000000000000000000000000000000000000000000000000000009100009100000091, [0, 4, 7, 32, 36, 39, 56, 60, 63, 292, 295, 316, 319, 511]),
  (0x80000010000000010000000000000000000000000000000000000010000000010000000000000000000000000000000000000000000000000000000000000001, [0, 256, 292, 448, 484, 511]),
  (0x80000090000000910000000000000000000000000000000000000090000000910000000000000000000000000000000000000000000000000000000000000091, [0, 4, 7, 256, 260, 263, 292, 295, 448, 452, 455, 484, 487, 511]),
  (0x91000011000000010000000000000000000000000000000011000011000000010000000000000000000000000000000000000000000000000100000100000001, [0, 32, 56, 256, 288, 292, 312, 316, 448, 480, 484, 504, 508, 511]),
  (0x91000091000000910000000000000000000000000000000091000091000000910000000000000000000000000000000000000000000000009100009100000091, [0, 4, 7, 32, 36, 39, 56, 60, 63, 256, 260, 263, 288, 292, 295, 312, 316, 319, 448, 452, 455, 480, 484, 487, 504, 508, 511]),
  (0x80000000000000000000000000000000000020000000000000000010000000000000000000000000000000000000000000000000000002000000000000000001, [0, 73, 292, 365, 511]),
  (0x800000000000000000000000000000000000a00000000000000000b00000000000000000000000000000000000000000000000000000a20000000000000000b3, [0, 1, 4, 5, 7, 73, 77, 79, 292, 293, 295, 365, 367, 511]),
  (0x80000000000000000000000000000000200020000000000010001010000000000000000000000000000000000000000002000200000002000100010100000101, [0, 8, 32, 40, 56, 73, 105, 121, 292, 300, 316, 365, 381, 511]),
  (0x80000000000000000000000000000000a000a00000000000b000b0b00000000000000000000000000000000000000000a200a2000000a200b300b1b3000093b3, [0, 1, 4, 5, 7, 8, 9, 12, 15, 32, 33, 36, 37, 39, 40, 44, 45, 47, 56, 57, 60, 61, 63, 73, 77, 79, 105, 109, 111, 121, 125, 127, 292, 293, 295, 300, 301, 303, 316, 317, 319, 365, 367, 381, 383, 511]),
  (0x80002010000002010000000000000000000020100000020100000010000000010000000000000000000000000000000000000000000002010000000000000001, [0, 64, 73, 256, 292, 320, 329, 356, 365, 448, 457, 484, 493, 511]),
  (0x8000a0b00000a2b300000000000000000000a0b00000a2b1000000b0000000b300000000000000000000000000000000000000000000a29300000000000000b3, [0, 1, 4, 5, 7, 64, 65, 68, 71, 73, 77, 79, 256, 257, 260, 261, 263, 292, 293, 295, 320, 324, 325, 327, 329, 333, 335, 356, 357, 359, 365, 367, 448, 449, 452, 453, 455, 457, 461, 463, 484, 485, 487, 493, 495, 511]),
  (0xb3003311000003010000000000000000330033110000020111001111000001010000000000000000000000000000000003000201000003010100010100000101, [0, 8, 32, 40, 56, 64, 72, 73, 96, 105, 120, 121, 256, 264, 288, 292, 296, 300, 312, 316, 320, 329, 352, 356, 360, 361, 364, 365, 376, 377, 380, 381, 448, 456, 457, 480, 484, 488, 489, 492, 493, 504, 505, 508, 509, 511]),
  (0xb300b3b30000b3b30000000000000000b300b3b10000a2b1b300b1b3000093b300000000000000000000000000000000b300a2930000b393b300b1b3000093b3, [0, 1, 4, 5, 7, 8, 9, 12, 15, 32, 33, 36, 37, 39, 40, 44, 45, 47, 56, 57, 60, 61, 63, 64, 65, 68, 71, 72, 73, 76, 77, 79, 96, 97, 100, 103, 105, 109, 111, 120, 121, 124, 125, 127, 256, 257, 260, 261, 263, 264, 265, 268, 271, 288, 289, 292, 293, 295, 296, 300, 301, 303, 312, 313, 316, 317, 319, 320, 324, 325, 327, 329, 333, 335, 352, 356, 357, 359, 360, 361, 364, 365, 367, 376, 377, 380, 381, 383, 448, 449, 452, 453, 455, 456, 457, 460, 461, 463, 480, 481, 484, 485, 487, 488, 489, 492, 493, 495, 504, 505, 508, 509, 511]),
  (0x80000000000000000040000000000000000000000000000000000010000000000000000000000000000000000004000000000000000000000000000000000001, [0, 146, 292, 438, 511]),
  (0x800000000000000000c00000000000000000000000000000000000d00000000000000000000000000000000000c40000000000000000000000000000000000d5, [0, 2, 4, 6, 7, 146, 150, 151, 292, 294, 295, 438, 439, 511]),
  (0x80000000000000004040000000000000000000000000000010100010000000000000000000000000040400000004000000000000000000000101000100010001, [0, 16, 32, 48, 56, 146, 178, 186, 292, 308, 316, 438, 446, 511]),
  (0x8000000000000000c0c00000000000000000000000000000d0d000d0000000000000000000000000c4c4000000c400000000000000000000d5d100d5009500d5, [0, 2, 4, 6, 7, 16, 18, 20, 23, 32, 34, 36, 38, 39, 48, 52, 54, 55, 56, 58, 60, 62, 63, 146, 150, 151, 178, 182, 183, 186, 190, 191, 292, 294, 295, 308, 310, 311, 316, 318, 319, 438, 439, 446, 447, 511]),
  (0x80400010000400010040001000040001000000000000000000000010000000010000000000000000000000000004000100000000000000000000000000000001, [0, 128, 146, 256, 292, 384, 402, 420, 438, 448, 466, 484, 502, 511]),
  (0x80c000d000c400d500c000d000c400d10000000000000000000000d0000000d500000000000000000000000000c40095000000000000000000000000000000d5, [0, 2, 4, 6, 7, 128, 130, 132, 135, 146, 150, 151, 256, 258, 260, 262, 263, 292, 294, 295, 384, 388, 390, 391, 402, 406, 407, 420, 422, 423, 438, 439, 448, 450, 452, 454, 455, 466, 470, 471, 484, 486, 487, 502, 503, 511]),
  (0xd5550011000500015555001100040001000000000000000011110011000100010000000000000000050400010005000100000000000000000101000100010001, [0, 16, 32, 48, 56, 128, 144, 146, 160, 178, 184, 186, 256, 272, 288, 292, 304, 308, 312, 316, 384, 402, 416, 420, 432, 434, 436, 438, 440, 442, 444, 446, 448, 464, 466, 480, 484, 496, 498, 500, 502, 504, 506, 508, 510, 511]),
  (0xd5d500d500d500d5d5d500d100c400d10000000000000000d5d100d5009500d50000000000000000d5c4009500d500950000000000000000d5d100d5009500d5, [0, 2, 4, 6, 7, 16, 18, 20, 23, 32, 34, 36, 38, 39, 48, 52, 54, 55, 56, 58, 60, 62, 63, 128, 130, 132, 135, 144, 146, 148, 150, 151, 160, 162, 164, 167, 178, 182, 183, 184, 186, 188, 190, 191, 256, 258, 260, 262, 263, 272, 274, 276, 279, 288, 290, 292, 294, 295, 304, 308, 310, 311, 312, 314, 316, 318, 319, 384, 388, 390, 391, 402, 406, 407, 416, 420, 422, 423, 432, 434, 436, 438, 439, 440, 442, 444, 446, 447, 448, 450, 452, 454, 455, 464, 466, 468, 470, 471, 480, 482, 484, 486, 487, 496, 498, 500, 502, 503, 504, 506, 508, 510, 511]),
  (0x80000000000000000040000000000000000020000000000000000010000000000000000008000000000000000004000000000000000002000000000000000001, [0, 73, 146, 219, 292, 365, 438, 511]),
  (0x800000000000000000c00000000000000000a00000000000000000f00000000000000000880000000000000000cc0000000000000000aa0000000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 73, 75, 77, 79, 146, 147, 150, 151, 219, 223, 292, 293, 294, 295, 365, 367, 438, 439, 511]),
  (0x80000000000000004040000000000000200020000000000010101010000000000800000008000000040400000404000002000200020002000101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 73, 89, 105, 121, 146, 154, 178, 186, 219, 251, 292, 300, 308, 316, 365, 381, 438, 446, 511]),
  (0x8000000000000000c0c0000000000000a000a00000000000f0f0f0f0000000008800000088000000cccc0000cccc0000aa00aa00aa00aa00fff3f5ff99b7d7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 73, 75, 77, 79, 89, 91, 93, 95, 105, 107, 109, 111, 121, 123, 125, 127, 146, 147, 150, 151, 154, 155, 158, 159, 178, 179, 182, 183, 186, 187, 190, 191, 219, 223, 251, 255, 292, 293, 294, 295, 300, 301, 302, 303, 308, 309, 310, 311, 316, 317, 318, 319, 365, 367, 381, 383, 438, 439, 446, 447, 511]),
  (0x80402010080402010040001000040001000020100000020100000010000000010000000008040201000000000004000100000000000002010000000000000001, [0, 64, 73, 128, 146, 192, 201, 210, 219, 256, 292, 320, 329, 356, 365, 384, 402, 420, 438, 448, 457, 466, 475, 484, 493, 502, 511]),
  (0x80c0a0f088ccaaff00c000f000cc00f30000a0f00000aaf5000000f0000000ff0000000088ccaa990000000000cc00b7000000000000aad700000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 64, 65, 66, 68, 70, 71, 73, 75, 77, 79, 128, 129, 130, 132, 133, 135, 146, 147, 150, 151, 192, 195, 196, 199, 201, 203, 205, 207, 210, 211, 214, 215, 219, 223, 256, 257, 258, 259, 260, 261, 262, 263, 292, 293, 294, 295, 320, 322, 324, 325, 326, 327, 329, 331, 333, 335, 356, 357, 358, 359, 365, 367, 384, 385, 388, 389, 390, 391, 402, 403, 406, 407, 420, 421, 422, 423, 438, 439, 448, 449, 450, 451, 452, 453, 454, 455, 457, 459, 461, 463, 466, 467, 470, 471, 475, 479, 484, 485, 486, 487, 493, 495, 502, 503, 511]),
  (0xff5533110f0503015555111104040101331133110201020111111111010101010f0402010f040201050401010405010103010201020103010101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 73, 80, 89, 96, 105, 112, 120, 121, 128, 136, 144, 146, 154, 160, 168, 178, 184, 186, 192, 201, 210, 216, 217, 218, 219, 224, 233, 242, 248, 249, 250, 251, 256, 264, 272, 280, 288, 292, 296, 300, 304, 308, 312, 316, 320, 329, 336, 345, 352, 356, 360, 361, 364, 365, 368, 372, 376, 377, 380, 381, 384, 392, 402, 410, 416, 420, 424, 428, 432, 434, 436, 438, 440, 442, 444, 446, 448, 456, 457, 464, 466, 472, 473, 474, 475, 480, 484, 488, 489, 492, 493, 496, 498, 500, 502, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0xfffffffffffffffffffff1f3ccccd3f3fff1fff5aab5aaf5fff3f5ff99b7d7ffffccaa99ffccaa99ffccb5b7ccff97b7ffd3aad7aa97ffd7fff3f5ff99b7d7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 87, 89, 91, 93, 95, 96, 97, 98, 100, 102, 103, 105, 107, 109, 111, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 138, 140, 143, 144, 145, 146, 147, 148, 149, 150, 151, 154, 155, 158, 159, 160, 161, 162, 164, 165, 167, 168, 170, 172, 173, 175, 178, 179, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 195, 196, 199, 201, 203, 205, 207, 210, 211, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 227, 228, 231, 233, 235, 237, 239, 242, 243, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 268, 270, 271, 272, 273, 274, 276, 277, 279, 280, 283, 284, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 298, 300, 301, 302, 303, 304, 305, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 322, 324, 325, 326, 327, 329, 331, 333, 335, 336, 338, 340, 341, 343, 345, 347, 349, 351, 352, 354, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 388, 389, 390, 391, 392, 393, 396, 398, 399, 402, 403, 406, 407, 410, 411, 414, 415, 416, 417, 420, 421, 422, 423, 424, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_0 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_1 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_2 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_3 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_4 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_5 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_6 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_7 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_8 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_9 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_10 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_11 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_12 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_13 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_14 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v10_15 : verifyBlock 292 cap10 (Finset.univ \ maskSupport 32) 15 = true := by decide +kernel

private theorem checked10 : verify 292 cap10 (Finset.univ \ maskSupport 32) = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v10_0
  · exact v10_1
  · exact v10_2
  · exact v10_3
  · exact v10_4
  · exact v10_5
  · exact v10_6
  · exact v10_7
  · exact v10_8
  · exact v10_9
  · exact v10_10
  · exact v10_11
  · exact v10_12
  · exact v10_13
  · exact v10_14
  · exact v10_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded10 : (229 : Word) ∉ table (Finset.univ \ maskSupport 32) 292 :=
  reject_checked checked10 (by decide +kernel)

set_option maxRecDepth 15000 in
private def cap11 : Array Row := #[
  (0x80000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, [0, 484, 511]),
  (0x80000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091, [0, 4, 7, 484, 487, 511]),
  (0x90000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000100000001, [0, 32, 56, 484, 508, 511]),
  (0x90000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009100009100000091, [0, 4, 7, 32, 36, 39, 56, 60, 63, 484, 487, 508, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002010000000000000001, [0, 64, 73, 484, 493, 511]),
  (0x8000a0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a29300000000000000b3, [0, 1, 4, 5, 7, 64, 65, 68, 71, 73, 77, 79, 484, 485, 487, 493, 495, 511]),
  (0xb0003010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000201000003010100010100000101, [0, 8, 32, 40, 56, 64, 72, 73, 96, 105, 120, 121, 484, 492, 493, 508, 509, 511]),
  (0xb000b0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b300a2930000b393b300b1b3000093b3, [0, 1, 4, 5, 7, 8, 9, 12, 15, 32, 33, 36, 37, 39, 40, 44, 45, 47, 56, 57, 60, 61, 63, 64, 65, 68, 71, 72, 73, 76, 77, 79, 96, 97, 100, 103, 105, 109, 111, 120, 121, 124, 125, 127, 484, 485, 487, 492, 493, 495, 508, 509, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80400010000000000000000000000000000000000000000000000000000000000000000000000000000000000004000100000000000000000000000000000001, [0, 128, 146, 484, 502, 511]),
  (0x80c000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000c40095000000000000000000000000000000d5, [0, 2, 4, 6, 7, 128, 130, 132, 135, 146, 150, 151, 484, 486, 487, 502, 503, 511]),
  (0xd0500010000000000000000000000000000000000000000000000000000000000000000000000000050400010005000100000000000000000101000100010001, [0, 16, 32, 48, 56, 128, 144, 146, 160, 178, 184, 186, 484, 500, 502, 508, 510, 511]),
  (0xd0d000d0000000000000000000000000000000000000000000000000000000000000000000000000d5c4009500d500950000000000000000d5d100d5009500d5, [0, 2, 4, 6, 7, 16, 18, 20, 23, 32, 34, 36, 38, 39, 48, 52, 54, 55, 56, 58, 60, 62, 63, 128, 130, 132, 135, 144, 146, 148, 150, 151, 160, 162, 164, 167, 178, 182, 183, 184, 186, 188, 190, 191, 484, 486, 487, 500, 502, 503, 508, 510, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80402010000000000000000000000000000000000000000000000000000000000000000008040201000000000004000100000000000002010000000000000001, [0, 64, 73, 128, 146, 192, 201, 210, 219, 484, 493, 502, 511]),
  (0x80c0a0f0000000000000000000000000000000000000000000000000000000000000000088ccaa9f0000000000cc00b7000000000000aad700000000000000ff, [0, 1, 2, 3, 4, 5, 6, 7, 64, 65, 66, 68, 70, 71, 73, 75, 77, 79, 128, 129, 130, 132, 133, 135, 146, 147, 150, 151, 192, 193, 194, 195, 196, 199, 201, 203, 205, 207, 210, 211, 214, 215, 219, 223, 484, 485, 486, 487, 493, 495, 502, 503, 511]),
  (0xf0503010000000000000000000000000000000000000000000000000000000000f0402010f050301050401010405010103010201020103010101010101010101, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 73, 80, 89, 96, 105, 112, 120, 121, 128, 136, 144, 146, 154, 160, 168, 178, 184, 186, 192, 200, 201, 208, 210, 216, 217, 218, 219, 224, 233, 242, 248, 249, 250, 251, 484, 492, 493, 500, 502, 508, 509, 510, 511]),
  (0xf0f0f0f000000000000000000000000000000000000000000000000000000000ffccaa9fffdfbf9fffccb5b7ccff97b7ffd3aad7aa97ffd7fff3f5ff99b7d7ff, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 87, 89, 91, 93, 95, 96, 97, 98, 100, 102, 103, 105, 107, 109, 111, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 138, 140, 143, 144, 145, 146, 147, 148, 149, 150, 151, 154, 155, 158, 159, 160, 161, 162, 164, 165, 167, 168, 170, 172, 173, 175, 178, 179, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 199, 200, 201, 202, 203, 204, 205, 207, 208, 209, 210, 211, 212, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 231, 233, 235, 237, 239, 242, 243, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 484, 485, 486, 487, 492, 493, 494, 495, 500, 501, 502, 503, 508, 509, 510, 511]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_0 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_1 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_2 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_3 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_4 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_5 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_6 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_7 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_8 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_9 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_10 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_11 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_12 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_13 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_14 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem v11_15 : verifyBlock 484 cap11 (Finset.univ \ maskSupport 36) 15 = true := by decide +kernel

private theorem checked11 : verify 484 cap11 (Finset.univ \ maskSupport 36) = true := by
  apply verify_of_blocks
  intro i hi
  interval_cases i
  · exact v11_0
  · exact v11_1
  · exact v11_2
  · exact v11_3
  · exact v11_4
  · exact v11_5
  · exact v11_6
  · exact v11_7
  · exact v11_8
  · exact v11_9
  · exact v11_10
  · exact v11_11
  · exact v11_12
  · exact v11_13
  · exact v11_14
  · exact v11_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded11 : (229 : Word) ∉ table (Finset.univ \ maskSupport 36) 484 :=
  reject_checked checked11 (by decide +kernel)

theorem plain_excluded : (229 : Word) ∉ table Finset.univ 0 := excluded0

def checkedPairs : List (Nat × Nat) :=
  [(0, 0), (0, 511), (1, 7), (2, 56), (4, 448), (8, 73), (10, 121), (16, 146), (17, 151), (18, 186), (32, 292), (36, 484)]

private theorem maskSupport_zero : maskSupport 0 = ∅ := by
  ext i
  simp [maskSupport]

theorem excluded_case (p : Nat × Nat) (hp : p ∈ checkedPairs) :
    (229 : Word) ∉ table (Finset.univ \ maskSupport p.1) (BitVec.ofNat 9 p.2) := by
  simp only [checkedPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [maskSupport_zero, Finset.sdiff_empty]
    exact excluded0
  · rw [maskSupport_zero, Finset.sdiff_empty]
    exact excluded1
  · exact excluded2
  · exact excluded3
  · exact excluded4
  · exact excluded5
  · exact excluded6
  · exact excluded7
  · exact excluded8
  · exact excluded9
  · exact excluded10
  · exact excluded11

end PnpResearch.L54243SmallDP
