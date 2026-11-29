import PG3MaximalTests

/-!
# Local restrictions of the order-three plane's degenerate incidence tests

The negative promise tests precisely the maximal independent inputs with
at most two points, at most two lines, or three collinear points. Every
independent input supported on at most four point stars has such an
extension. Thus a monotone function satisfying the tests is exact there.
For the specified support on five stars, only eight independent inputs
escape the promise. Each can be selected independently by adding its
six-variable term to the incidence function.

A separate argument applies to two taps with cross-pair certificates.
If both taps accept an input, the union of their two certificates is
covered by a degenerate negative test unless it contains an incidence.
-/

namespace PnpResearch.PG3Maximal

/-- The lines incident to one point. -/
def pencil (p : Label) : Finset Label :=
  Finset.univ.filter (incident p)

/-- The lines used by the point stars in `S`. -/
def starLines (S : Finset Label) : Finset Label :=
  S.biUnion pencil

theorem mem_pencil {p l : Label} : l ∈ pencil p ↔ incident p l := by
  simp [pencil]

theorem pencil_card (p : Label) : (pencil p).card = 4 := by
  have all : ∀ p : Label, (pencil p).card = 4 := by decide +kernel
  exact all p

theorem connecting_line (p q : Label) : ∃ l, incident p l ∧ incident q l := by
  have all : ∀ p q : Label, ∃ l, incident p l ∧ incident q l := by decide +kernel
  exact all p q

/-- A noncollinear point set blocks at least two lines in every pencil. -/
theorem thin_pencil_of_noncollinear (c : Label) (P L : Finset Label)
    (noncollinear : ¬ ∃ l, ∀ p ∈ P, incident p l)
    (lines : L ⊆ pencil c) (independent : L ⊆ avoidingLines P) : L.card ≤ 2 := by
  classical
  have nonempty : P.Nonempty := by
    by_contra none
    exact noncollinear ⟨0, fun p hp => (none ⟨p, hp⟩).elim⟩
  obtain ⟨p, hp⟩ := nonempty
  obtain ⟨a, ca, pa⟩ := connecting_line c p
  have other : ∃ q ∈ P, ¬ incident q a := by
    by_contra! every
    exact noncollinear ⟨a, every⟩
  obtain ⟨q, hq, qa⟩ := other
  obtain ⟨b, cb, qb⟩ := connecting_line c q
  have diff : a ≠ b := by
    intro eq
    subst b
    exact qa qb
  have sub : L ⊆ ((pencil c).erase a).erase b := by
    intro l hl
    have avoid := mem_avoidingLines.mp (independent hl)
    exact Finset.mem_erase.mpr ⟨fun eq => avoid q hq (eq.symm ▸ qb),
      Finset.mem_erase.mpr ⟨fun eq => avoid p hp (eq.symm ▸ pa), lines hl⟩⟩
  have aMem : a ∈ pencil c := mem_pencil.mpr ca
  have bMem : b ∈ (pencil c).erase a := Finset.mem_erase.mpr ⟨diff.symm, mem_pencil.mpr cb⟩
  have aCard := Finset.card_erase_of_mem aMem
  have bCard := Finset.card_erase_of_mem bMem
  have cCard := pencil_card c
  have le := Finset.card_le_card sub
  omega

theorem thin_in_four_stars (S P L : Finset Label) (bound : S.card ≤ 4)
    (points : P ⊆ S) (lines : L ⊆ starLines S) (independent : L ⊆ avoidingLines P) :
    P.card ≤ 2 ∨ (P.card = 3 ∧ ∃ l, ∀ p ∈ P, incident p l) ∨ L.card ≤ 2 := by
  classical
  by_cases fewPoints : P.card ≤ 2
  · exact Or.inl fewPoints
  by_cases collinearTriple : P.card = 3 ∧ ∃ l, ∀ p ∈ P, incident p l
  · exact Or.inr (Or.inl collinearTriple)
  refine Or.inr (Or.inr ?_)
  by_contra! manyLines
  have source {l : Label} (hl : l ∈ L) : ∃ c ∈ S \ P, l ∈ pencil c := by
    obtain ⟨c, hc, edge⟩ := Finset.mem_biUnion.mp (lines hl)
    have avoid := mem_avoidingLines.mp (independent hl)
    exact ⟨c, Finset.mem_sdiff.mpr ⟨hc, fun hit => avoid c hit (mem_pencil.mp edge)⟩, edge⟩
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
  obtain ⟨c, hc, _⟩ := source hl
  have remaining := Finset.card_sdiff_of_subset points
  have remainingPos : 0 < (S \ P).card := Finset.card_pos.mpr ⟨c, hc⟩
  have pCard : P.card = 3 := by omega
  have remainingOne : (S \ P).card ≤ 1 := by omega
  have noncollinear : ¬ ∃ l, ∀ p ∈ P, incident p l := fun h => collinearTriple ⟨pCard, h⟩
  have inPencil : L ⊆ pencil c := by
    intro l hl
    obtain ⟨d, hd, edge⟩ := source hl
    have same := (Finset.card_le_one.mp remainingOne) d hd c hc
    simpa only [same] using edge
  exact (not_le_of_gt manyLines) (thin_pencil_of_noncollinear c P L noncollinear inPencil independent)

def fiveStarCenters : Finset Label := {0, 1, 2, 3, 4}
def fiveStarPoints : Finset Label := {0, 1, 2}
def fiveStarLines : Finset Label := {3, 7, 8}

theorem fiveStar_exception :
    fiveStarCenters.card = 5 ∧ fiveStarPoints.card = 3 ∧ fiveStarLines.card = 3 ∧
      fiveStarPoints ⊆ fiveStarCenters ∧ fiveStarLines ⊆ starLines fiveStarCenters ∧
      fiveStarLines ⊆ avoidingLines fiveStarPoints ∧
      (¬ ∃ l, ∀ p ∈ fiveStarPoints, incident p l) ∧
      (¬ ∃ p, ∀ l ∈ fiveStarLines, incident p l) := by
  decide +kernel

theorem fiveStar_no_degenerate_dominates (T : Finset Label) (shape : degenerate T)
    (points : fiveStarPoints ⊆ T) (lines : fiveStarLines ⊆ avoidingLines T) : False := by
  obtain ⟨_, _, _, _, _, _, noncollinear, nonconcurrent⟩ := fiveStar_exception
  rcases shape with ⟨l, collinear⟩ | ⟨p, concurrent⟩
  · exact noncollinear ⟨l, fun p hp => collinear p (points hp)⟩
  · exact nonconcurrent ⟨p, fun l hl => concurrent l (lines hl)⟩

theorem fiveStar_no_desk_degenerate_dominates (T : Finset Label)
    (shape : T.card ≤ 2 ∨ (avoidingLines T).card ≤ 2 ∨
      (T.card = 3 ∧ ∃ l, ∀ p ∈ T, incident p l))
    (points : fiveStarPoints ⊆ T) (lines : fiveStarLines ⊆ avoidingLines T) : False := by
  obtain ⟨_, pCard, lCard, _, _, _, noncollinear, _⟩ := fiveStar_exception
  rcases shape with fewPoints | fewLines | ⟨_, l, collinear⟩
  · have le := Finset.card_le_card points
    omega
  · have le := Finset.card_le_card lines
    omega
  · exact noncollinear ⟨l, fun p hp => collinear p (points hp)⟩

end PnpResearch.PG3Maximal

namespace PnpResearch.PG3Maximal

/-- The three degenerate cases in the order-three plane card. -/
def CardThin (S : Finset Label) : Prop :=
  S.card ≤ 2 ∨ (avoidingLines S).card ≤ 2 ∨
    (S.card = 3 ∧ ∃ l : Label, ∀ p ∈ S, incident p l)

private theorem of_card_le_two {F : Finset Label → Prop} (empty : F ∅)
    (pair : ∀ a b : Label, F {a, b}) {S : Finset Label} (small : S.card ≤ 2) : F S := by
  have casesCard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases casesCard with zero | one | two
  · have same := Finset.card_eq_zero.mp zero
    rwa [same]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp one
    simpa using pair a a
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp two
    exact pair a b

private theorem point_pair_closed : ∀ a b : Label, closed {a, b} := by
  unfold closed
  decide +kernel

private theorem line_pair_closed : ∀ a b : Label,
    avoidingLines (avoidingPoints {a, b}) = {a, b} := by
  decide +kernel

theorem closed_card_le_two {P : Finset Label} (small : P.card ≤ 2) : closed P :=
  of_card_le_two (show closed ∅ by unfold closed; decide +kernel) point_pair_closed small

theorem avoidingLines_avoidingPoints_card_le_two {L : Finset Label} (small : L.card ≤ 2) :
    avoidingLines (avoidingPoints L) = L :=
  of_card_le_two (F := fun L => avoidingLines (avoidingPoints L) = L)
    (by decide +kernel) line_pair_closed small

private def incidentPoints (l : Label) : Finset Label :=
  Finset.univ.filter (fun p => incident p l)

private theorem incidentPoints_card : ∀ l : Label, (incidentPoints l).card = 4 := by
  decide +kernel

private theorem erase_line_closed : ∀ l p : Label, p ∈ incidentPoints l →
    closed ((incidentPoints l).erase p) := by
  unfold closed
  decide +kernel

theorem closed_collinear_three {P : Finset Label} (card : P.card = 3)
    (collinear : ∃ l : Label, ∀ p ∈ P, incident p l) : closed P := by
  obtain ⟨l, onLine⟩ := collinear
  have contained : P ⊆ incidentPoints l := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, onLine p hp⟩
  have fewer : P.card < (incidentPoints l).card := by
    norm_num [card, incidentPoints_card]
  obtain ⟨p, hp, omitted⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
  have same : P = (incidentPoints l).erase p := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      exact Finset.mem_erase.mpr ⟨fun eq => omitted (eq ▸ hq), contained hq⟩
    · norm_num [Finset.card_erase_of_mem hp, incidentPoints_card, card]
  rw [same]
  exact erase_line_closed l p hp

theorem avoidingLines_card_eq_natCard (P : Finset Label) :
    (avoidingLines P).card = Nat.card {l : Label // ∀ p ∈ P, ¬incident p l} := by
  let e : ↥(avoidingLines P) ≃ {l : Label // ∀ p ∈ P, ¬incident p l} :=
    Equiv.subtypeEquivRight (fun _ => mem_avoidingLines)
  rw [← Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

/-- A thin independent point-line rectangle extends to one of the card's
degenerate maximal negatives. -/
theorem thin_negative_extension (P L : Finset Label) (independent : L ⊆ avoidingLines P)
    (thin : P.card ≤ 2 ∨ (P.card = 3 ∧ ∃ l : Label, ∀ p ∈ P, incident p l) ∨ L.card ≤ 2) :
    ∃ Q : Finset Label, closed Q ∧ CardThin Q ∧ P ⊆ Q ∧ L ⊆ avoidingLines Q := by
  rcases thin with small | ⟨three, collinear⟩ | small
  · exact ⟨P, closed_card_le_two small, Or.inl small, Finset.Subset.rfl, independent⟩
  · exact ⟨P, closed_collinear_three three collinear, Or.inr (Or.inr ⟨three, collinear⟩),
      Finset.Subset.rfl, independent⟩
  · let Q := avoidingPoints L
    have lines : avoidingLines Q = L := avoidingLines_avoidingPoints_card_le_two small
    have maximal : closed Q := by
      unfold closed
      rw [lines]
    have lineSize : (avoidingLines Q).card ≤ 2 := lines.symm ▸ small
    have points : P ⊆ Q := by
      intro p hp
      exact mem_avoidingPoints.mpr fun l hl => mem_avoidingLines.mp (independent hl) p hp
    exact ⟨Q, maximal, Or.inr (Or.inl lineSize), points,
      by simpa only [lines] using (Finset.Subset.rfl : L ⊆ L)⟩

end PnpResearch.PG3Maximal

namespace PnpResearch.PG3Maximal

abbrev PreservesTrue (f : Assignment → Bool) : Prop :=
  ∀ x y : Assignment, (∀ i, x i = true → y i = true) → f x = true → f y = true

theorem assignment_below {P Q L M : Finset Label} (points : P ⊆ Q) (lines : L ⊆ M) :
    ∀ i, assignment P L i = true → assignment Q M i = true := by
  intro i
  refine Fin.addCases (m := 13) (n := 13)
    (motive := fun j => assignment P L j = true → assignment Q M j = true) ?_ ?_ i
  · intro p on
    exact (assignment_point_true Q M p).mpr (points ((assignment_point_true P L p).mp on))
  · intro l on
    exact (assignment_line_true Q M l).mpr (lines ((assignment_line_true P L l).mp on))

theorem independent_of_false {P L : Finset Label}
    (negative : edgeFunction (assignment P L) = false) : L ⊆ avoidingLines P := by
  intro l selected
  apply mem_avoidingLines.mpr
  intro p present edge
  exact (decide_eq_false_iff_not.mp negative) ⟨p, l, edge,
    (assignment_point_true P L p).mpr present, (assignment_line_true P L l).mpr selected⟩

theorem accept_edge_of_tests (f : Assignment → Bool) (mono : PreservesTrue f)
    (positive : ∀ p l : Label, incident p l → f (assignment {p} {l}) = true)
    {P L : Finset Label} (edge : edgeFunction (assignment P L) = true) :
    f (assignment P L) = true := by
  obtain ⟨p, l, il, hp, hl⟩ := of_decide_eq_true edge
  exact mono _ _ (assignment_below
    (Finset.singleton_subset_iff.mpr ((assignment_point_true P L p).mp hp))
    (Finset.singleton_subset_iff.mpr ((assignment_line_true P L l).mp hl))) (positive p l il)

theorem reject_thin_negative (f : Assignment → Bool) (mono : PreservesTrue f)
    (negative : ∀ Q, closed Q → CardThin Q → f (assignment Q (avoidingLines Q)) = false)
    (P L : Finset Label) (independent : L ⊆ avoidingLines P)
    (thin : P.card ≤ 2 ∨ (P.card = 3 ∧ ∃ l, ∀ p ∈ P, incident p l) ∨ L.card ≤ 2) :
    f (assignment P L) = false := by
  obtain ⟨Q, closedQ, shape, points, lines⟩ := thin_negative_extension P L independent thin
  by_contra accepts
  have trueInput : f (assignment P L) = true := Bool.eq_true_of_not_eq_false accepts
  have trueExtension := mono _ _ (assignment_below points lines) trueInput
  rw [negative Q closedQ shape] at trueExtension
  exact Bool.false_ne_true trueExtension

/-- A monotone circuit passing the degenerate-only promise is already exact
on the inputs supported on at most four point stars. -/
theorem four_star_restriction (f : Assignment → Bool) (mono : PreservesTrue f)
    (positive : ∀ p l : Label, incident p l → f (assignment {p} {l}) = true)
    (negative : ∀ Q, closed Q → CardThin Q → f (assignment Q (avoidingLines Q)) = false)
    (S P L : Finset Label) (bound : S.card ≤ 4) (points : P ⊆ S) (lines : L ⊆ starLines S) :
    f (assignment P L) = edgeFunction (assignment P L) := by
  cases status : edgeFunction (assignment P L) with
  | true => exact accept_edge_of_tests f mono positive status
  | false =>
    have independent := independent_of_false status
    exact reject_thin_negative f mono negative P L independent
      (thin_in_four_stars S P L bound points lines independent)

/-- An OR of cross bicliques has a single accepted cross pair under every
accepted input. The certificate property is independent of representation. -/
def CrossPairCertificates (f : Assignment → Bool) : Prop :=
  ∀ P L : Finset Label, f (assignment P L) = true →
    ∃ p ∈ P, ∃ l ∈ L, f (assignment {p} {l}) = true

private theorem and_preserves_true {f g : Assignment → Bool} (fm : PreservesTrue f)
    (gm : PreservesTrue g) : PreservesTrue (fun x => f x && g x) := by
  intro x y below hit
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp hit
  exact Bool.and_eq_true_iff.mpr ⟨fm _ _ below a, gm _ _ below b⟩

/-- The union of two accepted cross-pair certificates, one from each tap,
contains an incidence. The two certificates may come from different inputs. -/
theorem opposing_pair_certificates_force_edge (f g : Assignment → Bool)
    (fm : PreservesTrue f) (gm : PreservesTrue g)
    (negative : ∀ Q, closed Q → CardThin Q →
      (f (assignment Q (avoidingLines Q)) && g (assignment Q (avoidingLines Q))) = false)
    (p q l k : Label) (first : f (assignment {p} {l}) = true)
    (second : g (assignment {q} {k}) = true) :
    ∃ r ∈ ({p, q} : Finset Label), ∃ s ∈ ({l, k} : Finset Label), incident r s := by
  let P : Finset Label := {p, q}
  let L : Finset Label := {l, k}
  by_contra noEdge
  have independent : L ⊆ avoidingLines P :=
    fun s hs => mem_avoidingLines.mpr fun r hr il => noEdge ⟨r, hr, s, hs, il⟩
  have small : P.card ≤ 2 := (Finset.card_insert_le p {q}).trans (by simp)
  have rejected := reject_thin_negative (fun x => f x && g x) (and_preserves_true fm gm)
    negative P L independent (Or.inl small)
  have firstOnP : f (assignment P L) = true := fm _ _
    (assignment_below (Finset.singleton_subset_iff.mpr (by simp [P]))
      (Finset.singleton_subset_iff.mpr (by simp [L]))) first
  have secondOnP : g (assignment P L) = true := gm _ _
    (assignment_below (Finset.singleton_subset_iff.mpr (by simp [P]))
      (Finset.singleton_subset_iff.mpr (by simp [L]))) second
  have accepted : (f (assignment P L) && g (assignment P L)) = true :=
    Bool.and_eq_true_iff.mpr ⟨firstOnP, secondOnP⟩
  exact Bool.false_ne_true (rejected.symm.trans accepted)

theorem crossing_of_extra_pairs (f g : Assignment → Bool)
    (fm : PreservesTrue f) (gm : PreservesTrue g)
    (negative : ∀ Q, closed Q → CardThin Q →
      (f (assignment Q (avoidingLines Q)) && g (assignment Q (avoidingLines Q))) = false)
    (p q l k : Label) (first : f (assignment {p} {l}) = true)
    (second : g (assignment {q} {k}) = true) (notFirst : ¬ incident p l)
    (notSecond : ¬ incident q k) : incident p k ∨ incident q l := by
  obtain ⟨r, hr, s, hs, il⟩ := opposing_pair_certificates_force_edge f g fm gm negative p q l k first second
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · exact (notFirst il).elim
  · exact Or.inl il
  · exact Or.inr il
  · exact (notSecond il).elim

/-- Two ORs of cross bicliques cannot exploit the omitted negative tests.
The same conclusion holds for any pair of monotone taps with cross-pair
certificates. -/
theorem and_cross_pair_tests_exact (f g : Assignment → Bool)
    (fm : PreservesTrue f) (gm : PreservesTrue g)
    (fc : CrossPairCertificates f) (gc : CrossPairCertificates g)
    (positive : ∀ p l : Label, incident p l →
      (f (assignment {p} {l}) && g (assignment {p} {l})) = true)
    (negative : ∀ Q, closed Q → CardThin Q →
      (f (assignment Q (avoidingLines Q)) && g (assignment Q (avoidingLines Q))) = false) :
    ∀ x : Assignment, (f x && g x) = edgeFunction x := by
  let both : Assignment → Bool := fun x => f x && g x
  apply (computes_iff_tests both (and_preserves_true fm gm)).2
  refine ⟨positive, ?_⟩
  intro P _
  let L := avoidingLines P
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨fa, ga⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨p, hp, l, hl, first⟩ := fc P L fa
  obtain ⟨q, hq, k, hk, second⟩ := gc P L ga
  let Q : Finset Label := {p, q}
  let M : Finset Label := {l, k}
  have points : Q ⊆ P := by
    intro r hr
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact hq
  have lines : M ⊆ L := by
    intro r hr
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hl
    · exact hk
  obtain ⟨r, hr, s, hs, il⟩ := opposing_pair_certificates_force_edge f g fm gm negative p q l k first second
  exact mem_avoidingLines.mp (lines hs) r (points hr) il

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tapValue (C : Circuit) (wire : ℕ) (x : Assignment) : Bool :=
  (C.wires (List.ofFn x)).getD wire false

theorem tap_preserves_true (C : Circuit) (mono : Monotone2 C) (wire : ℕ) :
    PreservesTrue (tapValue C wire) := by
  intro x y below hit
  refine LineDegTest.W_mono C.gates (fun g hg => (mono g hg).1) _ _ (by simp) ?_ wire hit
  intro i present
  have index : i < 26 := by simpa using LineDegTest.getD_false_lt present
  rw [List.getD_eq_getElem _ _ (by simpa using index)] at present ⊢
  simp only [List.getElem_ofFn] at present ⊢
  exact below ⟨i, index⟩ present

/-- The two-wire conjunction used by the Desk card is exact on every
restriction supported on at most four point stars. -/
theorem two_taps_exact_on_four_stars (C : Circuit) (mono : Monotone2 C) (u v : ℕ)
    (positive : ∀ p l : Label, incident p l →
      (tapValue C u (assignment {p} {l}) && tapValue C v (assignment {p} {l})) = true)
    (negative : ∀ Q, closed Q → CardThin Q →
      (tapValue C u (assignment Q (avoidingLines Q)) &&
       tapValue C v (assignment Q (avoidingLines Q))) = false)
    (S P L : Finset Label) (bound : S.card ≤ 4) (points : P ⊆ S) (lines : L ⊆ starLines S) :
    (tapValue C u (assignment P L) && tapValue C v (assignment P L)) =
      edgeFunction (assignment P L) :=
  four_star_restriction _ (and_preserves_true (tap_preserves_true C mono u)
    (tap_preserves_true C mono v)) positive negative S P L bound points lines

end PnpResearch.PG3Maximal

namespace PnpResearch.PG3Maximal

theorem covered_by_cardThin_iff (P L : Finset Label) (independent : L ⊆ avoidingLines P) :
    (∃ Q, closed Q ∧ CardThin Q ∧ P ⊆ Q ∧ L ⊆ avoidingLines Q) ↔
      P.card ≤ 2 ∨ (P.card = 3 ∧ ∃ l : Label, ∀ p ∈ P, incident p l) ∨ L.card ≤ 2 := by
  constructor
  · rintro ⟨Q, _, thin, points, lines⟩
    rcases thin with small | small | ⟨three, l, collinear⟩
    · exact Or.inl ((Finset.card_le_card points).trans small)
    · exact Or.inr (Or.inr ((Finset.card_le_card lines).trans small))
    · by_cases small : P.card ≤ 2
      · exact Or.inl small
      · have card := Finset.card_le_card points
        exact Or.inr (Or.inl ⟨by omega, l, fun p hp => collinear p (points hp)⟩)
  · exact thin_negative_extension P L independent

/-- Independent supports of the chosen five-star restriction that have no
degenerate maximal negative extension. -/
def uncoveredFiveStarCases : Finset (Finset Label × Finset Label) :=
  (fiveStarCenters.powerset.filter (fun P =>
    3 ≤ P.card ∧ ¬ (P.card = 3 ∧ ∃ l : Label, ∀ p ∈ P, incident p l))).biUnion fun P =>
    ((starLines fiveStarCenters ∩ avoidingLines P).powerset.filter (fun L => 3 ≤ L.card)).image
      (fun L => (P, L))

private theorem mem_uncoveredFiveStarCases_raw (P L : Finset Label) :
    (P, L) ∈ uncoveredFiveStarCases ↔
      P ⊆ fiveStarCenters ∧ L ⊆ starLines fiveStarCenters ∧ L ⊆ avoidingLines P ∧
      3 ≤ P.card ∧ ¬ (P.card = 3 ∧ ∃ l : Label, ∀ p ∈ P, incident p l) ∧ 3 ≤ L.card := by
  simp only [uncoveredFiveStarCases, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    Finset.mem_image]
  constructor
  · rintro ⟨P', ⟨points, cp, ncol⟩, L', ⟨lines, cl⟩, same⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨points, fun l hl => (Finset.mem_inter.mp (lines hl)).1,
      fun l hl => (Finset.mem_inter.mp (lines hl)).2, cp, ncol, cl⟩
  · rintro ⟨points, lines, independent, cp, ncol, cl⟩
    exact ⟨P, ⟨points, cp, ncol⟩, L, ⟨fun l hl => Finset.mem_inter.mpr
      ⟨lines hl, independent hl⟩, cl⟩, rfl⟩

theorem mem_uncoveredFiveStarCases_iff (P L : Finset Label) :
    (P, L) ∈ uncoveredFiveStarCases ↔
      P ⊆ fiveStarCenters ∧ L ⊆ starLines fiveStarCenters ∧ L ⊆ avoidingLines P ∧
        ¬ ∃ Q, closed Q ∧ CardThin Q ∧ P ⊆ Q ∧ L ⊆ avoidingLines Q := by
  rw [mem_uncoveredFiveStarCases_raw]
  constructor
  · rintro ⟨points, lines, independent, cp, ncol, cl⟩
    refine ⟨points, lines, independent, fun extension => ?_⟩
    rcases (covered_by_cardThin_iff P L independent).mp extension with small | collinear | small
    · omega
    · exact ncol collinear
    · omega
  · rintro ⟨points, lines, independent, noExtension⟩
    have notThin := fun thin => noExtension ((covered_by_cardThin_iff P L independent).mpr thin)
    have manyPoints : ¬ P.card ≤ 2 := fun small => notThin (Or.inl small)
    have manyLines : ¬ L.card ≤ 2 := fun small => notThin (Or.inr (Or.inr small))
    exact ⟨points, lines, independent, by omega, fun col => notThin (Or.inr (Or.inl col)), by omega⟩

theorem uncoveredFiveStarCases_card : uncoveredFiveStarCases.card = 8 := by
  decide +kernel

theorem uncoveredFiveStarCases_sizes (t : Finset Label × Finset Label)
    (ht : t ∈ uncoveredFiveStarCases) : t.1.card = 3 ∧ t.2.card = 3 := by
  have all : uncoveredFiveStarCases.filter (fun t => t.1.card = 3 ∧ t.2.card = 3) =
      uncoveredFiveStarCases := by
    decide +kernel
  have member : t ∈ uncoveredFiveStarCases.filter (fun t => t.1.card = 3 ∧ t.2.card = 3) :=
    all.symm ▸ ht
  exact (Finset.mem_filter.mp member).2

end PnpResearch.PG3Maximal

namespace PnpResearch.PG3Maximal

/-- Every local response other than the eight uncovered cases is forced. -/
theorem five_star_exact_off_optional (f : Assignment → Bool) (mono : PreservesTrue f)
    (positive : ∀ p l : Label, incident p l → f (assignment {p} {l}) = true)
    (negative : ∀ Q, closed Q → CardThin Q → f (assignment Q (avoidingLines Q)) = false)
    (P L : Finset Label) (points : P ⊆ fiveStarCenters) (lines : L ⊆ starLines fiveStarCenters)
    (mandatory : (P, L) ∉ uncoveredFiveStarCases) :
    f (assignment P L) = edgeFunction (assignment P L) := by
  cases status : edgeFunction (assignment P L) with
  | true => exact accept_edge_of_tests f mono positive status
  | false =>
    have independent := independent_of_false status
    have covered : ∃ Q, closed Q ∧ CardThin Q ∧ P ⊆ Q ∧ L ⊆ avoidingLines Q := by
      by_contra uncovered
      exact mandatory ((mem_uncoveredFiveStarCases_iff P L).mpr
        ⟨points, lines, independent, uncovered⟩)
    exact reject_thin_negative f mono negative P L independent
      ((covered_by_cardThin_iff P L independent).mp covered)

private theorem subsets_of_below {P Q L M : Finset Label}
    (below : ∀ i, assignment P L i = true → assignment Q M i = true) : P ⊆ Q ∧ L ⊆ M := by
  refine ⟨fun p hp => ?_, fun l hl => ?_⟩
  · exact (assignment_point_true Q M p).mp (below _ ((assignment_point_true P L p).mpr hp))
  · exact (assignment_line_true Q M l).mp (below _ ((assignment_line_true P L l).mpr hl))

/-- The eight cases are independently optional for monotone functions.
Selecting a case adds its six-variable conjunction to the incidence function. -/
theorem five_star_optional_values (chosen : Finset (Finset Label × Finset Label))
    (valid : chosen ⊆ uncoveredFiveStarCases) :
    ∃ f : Assignment → Bool, PreservesTrue f ∧
      (∀ p l : Label, incident p l → f (assignment {p} {l}) = true) ∧
      (∀ Q, closed Q → CardThin Q → f (assignment Q (avoidingLines Q)) = false) ∧
      ∀ P L : Finset Label, (P, L) ∈ uncoveredFiveStarCases →
        f (assignment P L) = decide ((P, L) ∈ chosen) := by
  let contains (x : Assignment) := ∃ t ∈ chosen, ∀ i, assignment t.1 t.2 i = true → x i = true
  classical
  let f (x : Assignment) : Bool := edgeFunction x || decide (contains x)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x y below hit
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp hit with edge | selected
    · obtain ⟨p, l, il, hp, hl⟩ := of_decide_eq_true edge
      exact Or.inl (decide_eq_true ⟨p, l, il, below _ hp, below _ hl⟩)
    · obtain ⟨t, ct, ht⟩ := of_decide_eq_true selected
      exact Or.inr (decide_eq_true ⟨t, ct, fun i on => below i (ht i on)⟩)
  · intro p l il
    exact Bool.or_eq_true_iff.mpr (Or.inl (edgeFunction_pair_eq_true il))
  · intro Q closedQ thinQ
    apply Bool.eq_false_iff.mpr
    intro hit
    rcases Bool.or_eq_true_iff.mp hit with edge | selected
    · rw [edgeFunction_assignment_eq_false (Finset.Subset.rfl : avoidingLines Q ⊆ avoidingLines Q)] at edge
      exact Bool.false_ne_true edge
    · obtain ⟨⟨P, L⟩, ht, below⟩ := of_decide_eq_true selected
      obtain ⟨points, lines⟩ := subsets_of_below below
      exact ((mem_uncoveredFiveStarCases_iff P L).mp (valid ht)).2.2.2
        ⟨Q, closedQ, thinQ, points, lines⟩
  · intro P L optional
    change (edgeFunction (assignment P L) || decide (contains (assignment P L))) = _
    rw [edgeFunction_assignment_eq_false ((mem_uncoveredFiveStarCases_iff P L).mp optional).2.2.1]
    simp only [Bool.false_or]
    by_cases selected : (P, L) ∈ chosen
    · have contained : contains (assignment P L) := ⟨(P, L), selected, fun _ on => on⟩
      simp only [selected, contained, decide_true]
    · simp only [selected, decide_false]
      apply decide_eq_false_iff_not.mpr
      rintro ⟨⟨P', L'⟩, member, below⟩
      obtain ⟨ps, ls⟩ := subsets_of_below below
      obtain ⟨p3, l3⟩ := uncoveredFiveStarCases_sizes (P, L) optional
      obtain ⟨p3', l3'⟩ := uncoveredFiveStarCases_sizes (P', L') (valid member)
      have pointsEq : P' = P := Finset.eq_of_subset_of_card_le ps
        (by simpa only [p3, p3'] using (le_rfl : (3 : ℕ) ≤ 3))
      have linesEq : L' = L := Finset.eq_of_subset_of_card_le ls
        (by simpa only [l3, l3'] using (le_rfl : (3 : ℕ) ≤ 3))
      rw [pointsEq, linesEq] at member
      exact selected member

theorem uncoveredFiveStarPatterns_card : uncoveredFiveStarCases.powerset.card = 256 := by
  rw [Finset.card_powerset, uncoveredFiveStarCases_card]
  decide +kernel

end PnpResearch.PG3Maximal
