import ThinExtensions
import StarThinGeometry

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
