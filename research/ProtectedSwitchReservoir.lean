import ClosedSwitchReservoir
import DensePaddingGreedy
import ProtectedPaddingCovers

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF boardEmbedding matchingCopies copyRows copyRows_apply
  card_matchingCopies card_matchingCopies_shore noShort_matchingCopies satisfies_matchingCopies_iff)

private def taggedLabel (i : Fin 3) : ℕ ↪ ℕ :=
  ⟨Nat.pair i.val, fun _ _ equal => (Nat.pair_eq_pair.mp equal).2⟩

private def taggedRow (i : Fin 3) : Triple ↪ Triple :=
  ⟨fun t j => taggedLabel i (t j), fun _ _ equal =>
    funext fun j => (taggedLabel i).injective (congrFun equal j)⟩

private def taggedBank (B : Finset Triple) (i : Fin 3) : Finset Triple := B.map (taggedRow i)

private theorem taggedBanks_separated (B : Finset Triple) {i j : Fin 3} (distinct : i ≠ j) :
    SeparatedLabels (taggedBank B i) (taggedBank B j) := by
  intro t ht u hu k equal
  obtain ⟨t₀, _, rfl⟩ := Finset.mem_map.mp ht
  obtain ⟨u₀, _, rfl⟩ := Finset.mem_map.mp hu
  change Nat.pair i.val (t₀ k) = Nat.pair j.val (u₀ k) at equal
  exact distinct (Fin.ext (Nat.pair_eq_pair.mp equal).1)

private theorem card_taggedBank_shore (B : Finset Triple) (i j : Fin 3) :
    ((taggedBank B i).image (fun t => t j)).card = (B.image (fun t => t j)).card := by
  have same : (taggedBank B i).image (fun t => t j) =
      (B.image (fun t => t j)).map (taggedLabel i) := by
    ext a
    simp only [taggedBank, Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t j, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨taggedRow i t, ⟨t, ht, rfl⟩, rfl⟩
  rw [same, Finset.card_map]

private theorem union_taggedBanks (B : Finset Triple) :
    Finset.univ.biUnion (taggedBank B) = matchingCopies 3 B := by
  classical
  have rowValue (p : Fin 3 × ↥B) : (copyRows 3 B p).val = taggedRow p.1 p.2.val := by
    funext j
    exact copyRows_apply _ _ _ _
  ext t
  constructor
  · intro ht
    obtain ⟨i, _, hit⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨u, hu, equal⟩ := Finset.mem_map.mp hit
    have member := (copyRows 3 B (i, ⟨u, hu⟩)).property
    rw [rowValue, equal] at member
    exact member
  · intro ht
    let p := (copyRows 3 B).symm ⟨t, ht⟩
    have value : taggedRow p.1 p.2.val = t := (rowValue p).symm.trans
      (congrArg Subtype.val ((copyRows 3 B).apply_symm_apply ⟨t, ht⟩))
    exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, Finset.mem_map.mpr
      ⟨p.2.val, p.2.property, value⟩⟩

private theorem exists_repeated_mode_rows {B : Finset Triple} {s : ℕ} (k : ℕ)
    (single : (Fin 1 × Bool × Fin s) ≃ ↥B)
    (singleCover : ∀ flags, Satisfies flags (perfectCNF B) ↔
      ∃ z : Fin 1 → Bool, ∀ p, flags (single p) = (p.2.1 == z p.1)) :
    ∃ row : ((Fin 3 × Fin k) × Bool × Fin s) ≃ ↥(matchingCopies 3 (matchingCopies k B)),
      ∀ flags, Satisfies flags (perfectCNF (matchingCopies 3 (matchingCopies k B))) ↔
        ∃ z : Fin 3 × Fin k → Bool, ∀ p, flags (row p) = (p.2.1 == z p.1) := by
  let oneLayer : (Bool × Fin s) ≃ (Fin 1 × Bool × Fin s) :=
    ⟨fun p => (0, p), Prod.snd, fun _ => rfl,
      fun p => Prod.ext (Subsingleton.elim _ _) rfl⟩
  let base := oneLayer.trans single
  have baseCover (flags : ↥B → Bool) : Satisfies flags (perfectCNF B) ↔
      ∃ z : Bool, ∀ p, flags (base p) = (p.1 == z) := by
    rw [singleCover]
    constructor
    · rintro ⟨z, fit⟩
      exact ⟨z 0, fun p => fit (0, p)⟩
    · rintro ⟨z, fit⟩
      refine ⟨fun _ => z, ?_⟩
      rintro ⟨i, p⟩
      have equal : i = 0 := Subsingleton.elim _ _
      subst i
      exact fit p
  let bank := ((Equiv.refl (Fin k)).prodCongr base).trans (copyRows k B)
  let row := (Equiv.prodAssoc (Fin 3) (Fin k) (Bool × Fin s)).trans
    (((Equiv.refl (Fin 3)).prodCongr bank).trans (copyRows 3 _))
  refine ⟨row, fun flags => ?_⟩
  simp only [satisfies_matchingCopies_iff]
  constructor
  · intro valid
    have each (i : Fin 3) (j : Fin k) := (baseCover _).mp (valid i j)
    choose z agreement using each
    exact ⟨fun p => z p.1 p.2, fun p => agreement p.1.1 p.1.2 p.2⟩
  · rintro ⟨z, agreement⟩ i j
    apply (baseCover _).mpr
    exact ⟨z (i, j), fun p => agreement ((i, j), p)⟩

/-- All augmentation rows are forced off, and each original switch still has
its own independent mode. There are `copies` switches in each bank. -/
structure ProtectedSwitchReservoir (m r : ℕ) where
  s : ℕ
  copies : ℕ
  core : Finset Triple
  board : Finset Triple
  extension : FixedCoverExtension core board
  row : ((Fin 3 × Fin copies) × Bool × Fin s) ≃ ↥core
  sPos : 0 < s
  sCap : s ≤ 8*4^r
  copiesPos : 0 < copies
  capacity : 6*m+6*12^r < copies*s
  capacityCap : copies*s ≤ 6*m+6*12^r+8*4^r
  card_core : core.card = 6*copies*s
  card_board : board.card = 6*copies*s+m
  shores : ∀ i : Fin 3, (board.image (fun t => t i)).card = 3*copies*s
  girth : NoShort (2*r) board
  degree : ∀ i j, (degreeFiber board i j).card ≤ 3
  spare : HasSpareComponents board
  off : ∀ t, extension.fixed t = false
  cover_modes : ∀ flags, Satisfies flags (perfectCNF core) ↔
    ∃ z : Fin 3 × Fin copies → Bool, ∀ p, flags (row p) = (p.2.1 == z p.1)

namespace ProtectedSwitchReservoir

theorem card_board_le {m r : ℕ} (R : ProtectedSwitchReservoir m r) :
    R.board.card ≤ 37*m+84*12^r := by
  have power : (4 : ℕ)^r ≤ 12^r := Nat.pow_le_pow_left (by decide) _
  have cap := R.capacityCap
  rw [R.card_board, Nat.mul_assoc]
  omega

theorem covers_iff {m r : ℕ} (R : ProtectedSwitchReservoir m r) (flags : ↥R.board → Bool) :
    Satisfies flags (perfectCNF R.board) ↔
      (∃ z : Fin 3 × Fin R.copies → Bool, ∀ p,
        flags (boardEmbedding R.extension.included (R.row p)) = (p.2.1 == z p.1)) ∧
      ∀ t : ↥R.board, t.val ∉ R.core → flags t = false := by
  rw [R.extension.covers_iff, R.cover_modes]
  simp only [Function.comp_apply, R.off]

end ProtectedSwitchReservoir

/-- Use three separated label banks to add a prescribed number of rows
without introducing any new covers. -/
theorem exists_protected_switch_reservoir (m r : ℕ) (rPos : 0 < r) :
    Nonempty (ProtectedSwitchReservoir m r) := by
  classical
  obtain ⟨s, B, single, sPos, sBound, size, long, _, cover⟩ :=
    BalancedDag.exists_two_mode_switch_copies (2*r) 1 (by omega)
  have sCap : s ≤ 8*4^r := by
    simpa only [pow_mul, show (2 : ℕ)^2 = 4 by decide] using sBound
  let target := 6*m+6*12^r
  let copies := target/s+1
  have room : target < copies*s := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ target sPos
  have cap : copies*s ≤ target+8*4^r := by
    dsimp [copies]
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) sCap
  let U := matchingCopies copies B
  let R := taggedBank U
  let A := Finset.univ.biUnion R
  have union : A = matchingCopies 3 U := union_taggedBanks U
  have sizeA : A.card = 6*copies*s := by
    rw [union, card_matchingCopies]
    dsimp [U]
    rw [card_matchingCopies, size]
    ring
  have longA : NoShort (2*r) A := by
    rw [union]
    exact noShort_matchingCopies 3 (noShort_matchingCopies copies long)
  obtain ⟨row, modes⟩ : ∃ row : ((Fin 3 × Fin copies) × Bool × Fin s) ≃ ↥A,
      ∀ flags, Satisfies flags (perfectCNF A) ↔
        ∃ z : Fin 3 × Fin copies → Bool, ∀ p, flags (row p) = (p.2.1 == z p.1) := by
    rw [union]
    exact exists_repeated_mode_rows copies single cover
  let flags (t : ↥A) := (row.symm t).2.1 == false
  have good : Satisfies flags (perfectCNF A) := (modes _).mpr
    ⟨fun _ => false, fun p => by simp [flags]⟩
  have other : Satisfies (fun t => !flags t) (perfectCNF A) := (modes _).mpr
    ⟨fun _ => true, fun p => by
      change (!((row.symm (row p)).2.1 == false)) = (p.2.1 == true)
      rw [Equiv.symm_apply_apply]
      cases p.2.1 <;> rfl⟩
  obtain ⟨degreeA, shoreSize⟩ := degree_and_shores_of_opposite_covers flags good other
  have shoresA (i : Fin 3) : (A.image (fun t => t i)).card = 3*copies*s := by
    have identity := shoreSize i
    rw [sizeA, Nat.mul_assoc 6] at identity
    rw [Nat.mul_assoc 3]
    omega
  have shoresU (i : Fin 3) : (U.image (fun t => t i)).card = copies*s := by
    have identity := shoresA i
    rw [union, card_matchingCopies_shore, Nat.mul_assoc 3] at identity
    omega
  have shoresR (i j : Fin 3) : ((R i).image (fun t => t j)).card = copies*s :=
    (card_taggedBank_shore U i j).trans (shoresU j)
  let pool (i : Fin 3) := (R i).image (fun t => t i)
  have sub (i : Fin 3) : pool i ⊆ A.image (fun t => t i) := by
    apply Finset.image_subset_image
    exact fun t hit => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hit⟩
  have poolRoom (i : Fin 3) : 6*m+6*12^r < (pool i).card := by
    rw [show (pool i).card = copies*s from shoresR i i]
    exact room
  obtain ⟨D, _, layout, sizeD, longD, same, _, _, spare, added⟩ :=
    exists_sparse_padding_augmentation_on rPos degreeA longA pool sub poolRoom good
  let extension : FixedCoverExtension A D := protectedPaddingExtension R layout.subset
    (fun i j => taggedBanks_separated U) (fun i j => (shoresR i j).trans (shoresR i i).symm) added
  refine ⟨{
    s := s
    copies := copies
    core := A
    board := D
    extension := extension
    row := row
    sPos := sPos
    sCap := sCap
    copiesPos := Nat.succ_pos _
    capacity := room
    capacityCap := cap
    card_core := sizeA
    card_board := sizeD.trans (by rw [sizeA])
    shores := fun i => ?_
    girth := longD
    degree := layout.degree
    spare := spare
    off := fun _ => rfl
    cover_modes := modes }⟩
  rw [same i]
  exact shoresA i

end PEqualNP.ResolutionCover.ConnectedGap
