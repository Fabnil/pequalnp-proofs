import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

namespace PEqualNP.ResolutionCover.RationalSimulation

/-- Each support needs at most `q+1` tags of size `q`. Every repair witnessed
by that support contains one of its tags, leaving `e-q` elements to choose. -/
theorem repair_subset_count {α I : Type*} [DecidableEq α] [Fintype I]
    (U : Finset α) (q e : ℕ) (H : I → Finset α) (inside : ∀ i, H i ⊆ U)
    (witness : ∀ R ⊆ U, R.card = e → ∃ i,
      q ≤ (H i ∩ R).card ∧ (H i \ R).card ≤ 1) :
    U.card.choose e ≤ Fintype.card I * (q+1) * (U.card-q).choose (e-q) := by
  classical
  have existsTest (i : I) : ∃ A ⊆ H i, A.card = min (H i).card (q+1) :=
    Finset.exists_subset_card_eq (min_le_left _ _)
  choose A subA cardA using existsTest
  let tags (i : I) := (A i).powersetCard q
  let extensions (Q : Finset α) := ((U \ Q).powersetCard (e-q)).image (fun V => Q ∪ V)
  let families (i : I) := (tags i).biUnion extensions
  let counted := (Finset.univ : Finset I).biUnion families
  have smallTags (i : I) : (tags i).card ≤ q+1 := calc
    _ = (A i).card.choose q := Finset.card_powersetCard q (A i)
    _ ≤ (q+1).choose q := Nat.choose_le_choose q (by rw [cardA]; exact min_le_right _ _)
    _ = _ := Nat.choose_succ_self_right q
  have sizeExtension (i : I) (Q : Finset α) (mem : Q ∈ tags i) :
      (extensions Q).card ≤ (U.card-q).choose (e-q) := by
    obtain ⟨Qsub, Qsize⟩ := Finset.mem_powersetCard.mp mem
    have inU := Qsub.trans ((subA i).trans (inside i))
    calc
      _ ≤ ((U \ Q).powersetCard (e-q)).card := Finset.card_image_le
      _ = _ := by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset inU, Qsize]
  have sizeFamily (i : I) : (families i).card ≤ (q+1) * (U.card-q).choose (e-q) := calc
    _ ≤ (tags i).card * (U.card-q).choose (e-q) :=
      Finset.card_biUnion_le_card_mul _ _ _ (sizeExtension i)
    _ ≤ _ := Nat.mul_le_mul_right _ (smallTags i)
  have covered : U.powersetCard e ⊆ counted := by
    intro R mem
    obtain ⟨subR, cardR⟩ := Finset.mem_powersetCard.mp mem
    obtain ⟨i, enough, misses⟩ := witness R subR cardR
    have meets : q ≤ (A i ∩ R).card := by
      by_cases small : (H i).card ≤ q+1
      · have same : A i = H i := Finset.eq_of_subset_of_card_le (subA i) (by rw [cardA, min_eq_left small])
        simpa only [same] using enough
      · have missedByTest : (A i \ R).card ≤ 1 := by
          apply le_trans (Finset.card_le_card (t := H i \ R) ?_) misses
          intro x hx
          obtain ⟨inTest, notRepair⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨subA i inTest, notRepair⟩
        have partition := Finset.card_inter_add_card_sdiff (A i) R
        have fullTest : q+1 ≤ (H i).card := by omega
        rw [cardA, min_eq_right fullTest] at partition
        omega
    obtain ⟨Q, intoBoth, Qsize⟩ := Finset.exists_subset_card_eq meets
    have Qtag : Q ∈ tags i := Finset.mem_powersetCard.mpr
      ⟨intoBoth.trans Finset.inter_subset_left, Qsize⟩
    have QR : Q ⊆ R := intoBoth.trans Finset.inter_subset_right
    have rest : R \ Q ∈ (U \ Q).powersetCard (e-q) := by
      refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_sdiff_of_subset QR, cardR, Qsize]⟩
      intro x hx
      obtain ⟨inRepair, offTag⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨subR inRepair, offTag⟩
    have inExtension : R ∈ extensions Q := Finset.mem_image.mpr
      ⟨R \ Q, rest, Finset.union_sdiff_of_subset QR⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨Q, Qtag, inExtension⟩⟩
  calc
    U.card.choose e = (U.powersetCard e).card := (Finset.card_powersetCard _ _).symm
    _ ≤ counted.card := Finset.card_le_card covered
    _ ≤ (Finset.univ : Finset I).card * ((q+1) * (U.card-q).choose (e-q)) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => sizeFamily i)
    _ = _ := by rw [Finset.card_univ, mul_assoc]

end PEqualNP.ResolutionCover.RationalSimulation
