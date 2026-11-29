import CliqueColorRobustMatching

namespace PEqualNP.SparsePartite

open PEqualNP.MonotoneMatching (Edge Selected)
open PEqualNP.ResolutionCover
open MonotoneReal (binary bitValue)
open scoped BigOperators

variable {k m c : ℕ} {U : Type}

/-- A coloring witnesses a negative instance when every monochromatic
cross-part pair has an absent marked edge. -/
def ColorObstruction (pairs : TestPairs k m U) (c : ℕ) (x : U → Bool) : Prop :=
  ∃ color : Vertex k m → Fin c,
    ∀ (i j : Fin k) (a b : Fin m), i < j → color (i,a) = color (j,b) →
      ∃ e : U, pairs e = ((i,a),(j,b)) ∧ x e = false

def lostTests [Fintype U] (pairs : TestPairs k m U) (x : U → Bool) (choose : Fin k → Fin m) : Finset U :=
  Finset.univ.filter fun e => fill pairs choose (signal e) = true ∧ x e = false

@[simp] theorem mem_lostTests [Fintype U] {pairs : TestPairs k m U} {x : U → Bool}
    {choose : Fin k → Fin m} {e : U} :
    e ∈ lostTests pairs x choose ↔ fill pairs choose (signal e) = true ∧ x e = false := by
  simp [lostTests]

theorem sum_lostTests [Fintype U] (pairs : TestPairs k m U) (x : U → Bool) (choose : Fin k → Fin m) :
    (∑ e, if fill pairs choose (signal e) then (1 - binary x e) else 0) =
      ((lostTests pairs x choose).card : ℝ) := by
  calc
    _ = ∑ _ ∈ lostTests pairs x choose, (1 : ℝ) := by
      rw [lostTests, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      cases chosen : fill pairs choose (signal e) <;> cases bit : x e <;> simp_all [binary, bitValue]
    _ = _ := by simp

theorem feasible_lostTests_zero [Fintype U] (pairs : TestPairs k m U) (x : U → Bool)
    (yes : Feasible pairs x) : ∃ choose, (lostTests pairs x choose).card = 0 := by
  obtain ⟨choose, uses⟩ := yes
  refine ⟨choose, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)⟩
  intro e member
  obtain ⟨chosen, absent⟩ := mem_lostTests.mp member
  have both : (pairs e).1.2 = choose (pairs e).1.1 ∧ (pairs e).2.2 = choose (pairs e).2.1 := by
    simpa [fill, signal] using chosen
  have present := uses e both.1 both.2
  simp [present] at absent

private def monochromaticPairs (color : Fin k → Fin c) : Finset (Edge k) :=
  Finset.univ.filter fun e => color e.val.1 = color e.val.2

private theorem monochromaticPairs_count (color : Fin k → Fin c) (cPos : 0 < c) :
    CliqueValue.colorDeficit k c ≤ ((monochromaticPairs color).card : ℝ) := by
  let graph : Edge k → Bool := fun e => decide (color e.val.1 ≠ color e.val.2)
  let all : Fin k → Bool := fun _ => true
  let n := Fin.last k
  have size : (Selected all).card = n.val := by simp [Selected, all, n]
  have proper : CliqueValue.Colored c graph := ⟨color, fun _ hit => of_decide_eq_true hit⟩
  have missing : CliqueValue.missingEdges graph all = monochromaticPairs color := by
    ext e
    simp [CliqueValue.missingEdges, all, graph, monochromaticPairs]
  have count := CliqueValue.score_deficit_eq_missing graph all
  rw [size, missing] at count
  have gap := CliqueValue.color_gap graph all proper size cPos
  rw [count] at gap
  exact gap

/-- Distinct monochromatic pairs of selected parts force distinct lost marked inputs. -/
theorem color_lostTests_lower [Fintype U] (pairs : TestPairs k m U) (x : U → Bool)
    (choose : Fin k → Fin m) (colored : ColorObstruction pairs c x) (cPos : 0 < c) :
    CliqueValue.colorDeficit k c ≤ ((lostTests pairs x choose).card : ℝ) := by
  classical
  obtain ⟨color, obstruction⟩ := colored
  let χ := fun i => color (i,choose i)
  let S := monochromaticPairs χ
  have witness (p : ↥S) : ∃ e : U,
      pairs e = ((p.val.val.1,choose p.val.val.1),(p.val.val.2,choose p.val.val.2)) ∧
      e ∈ lostTests pairs x choose := by
    have same : χ p.val.val.1 = χ p.val.val.2 := by
      exact (Finset.mem_filter.mp p.property).2
    obtain ⟨e, endpoints, bit⟩ := obstruction p.val.val.1 p.val.val.2
      (choose p.val.val.1) (choose p.val.val.2) p.val.property same
    exact ⟨e, endpoints, mem_lostTests.mpr ⟨by simp [fill, signal, endpoints], bit⟩⟩
  choose read correct using witness
  let image : ↥S → ↥(lostTests pairs x choose) := fun p => ⟨read p, (correct p).2⟩
  have injective : Function.Injective image := by
    intro p q eq
    have reads : read p = read q := congrArg Subtype.val eq
    have endpoints := (correct p).1.symm.trans ((congrArg pairs reads).trans (correct q).1)
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg (fun edge => edge.1.1) endpoints) (congrArg (fun edge => edge.2.1) endpoints)
  have count : S.card ≤ (lostTests pairs x choose).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective image injective
  exact (monochromaticPairs_count χ cPos).trans (by exact_mod_cast count)

end PEqualNP.SparsePartite
