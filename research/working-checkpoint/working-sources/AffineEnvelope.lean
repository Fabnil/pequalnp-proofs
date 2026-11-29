import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

open scoped BigOperators

namespace PEqualNP.AffineEnvelope

variable {α : Type*}

/-- The pairwise upper bound on masses with the indicated multiplicative costs. -/
def Admissible (ρ : α → α → ℝ) (q : α → ℝ) : Prop :=
  ∀ x y, q x ≤ ρ x y * q y

/-- The largest candidate mass at each point consistent with the prescribed masses on `B`. -/
noncomputable def envelope (ρ : α → α → ℝ) (B : Finset α) (hB : B.Nonempty)
    (p : α → ℝ) (x : α) : ℝ :=
  B.inf' hB (fun b => ρ x b * p b)

variable {ρ : α → α → ℝ} {B : Finset α} (hB : B.Nonempty) {p : α → ℝ}

theorem envelope_onBad (diagonal : ∀ x, ρ x x = 1)
    (compatible : ∀ x ∈ B, ∀ y ∈ B, p x ≤ ρ x y * p y) {x : α} (hx : x ∈ B) :
    envelope ρ B hB p x = p x := by
  apply le_antisymm
  · have h : envelope ρ B hB p x ≤ ρ x x * p x := Finset.inf'_le _ hx
    rwa [diagonal, one_mul] at h
  · exact Finset.le_inf' hB _ (compatible x hx)

theorem envelope_pos (costPositive : ∀ x y, 0 < ρ x y)
    (massPositive : ∀ b ∈ B, 0 < p b) (x : α) :
    0 < envelope ρ B hB p x := by
  obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_inf' hB (fun b => ρ x b * p b)
  change envelope ρ B hB p x = _ at he
  rw [he]
  exact mul_pos (costPositive x b) (massPositive b hb)

theorem envelope_admissible
    (triangle : ∀ x y z, ρ x z ≤ ρ x y * ρ y z)
    (massNonnegative : ∀ b ∈ B, 0 ≤ p b) :
    Admissible ρ (envelope ρ B hB p) := by
  intro x y
  obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_inf' hB (fun b => ρ y b * p b)
  change envelope ρ B hB p y = _ at he
  rw [he]
  calc
    envelope ρ B hB p x ≤ ρ x b * p b := Finset.inf'_le _ hb
    _ ≤ (ρ x y * ρ y b) * p b :=
      mul_le_mul_of_nonneg_right (triangle x y b) (massNonnegative b hb)
    _ = ρ x y * (ρ y b * p b) := mul_assoc _ _ _

theorem le_scaled_envelope {q : α → ℝ} {c : ℝ} (hq : Admissible ρ q)
    (shape : ∀ b ∈ B, q b = c * p b) (x : α) :
    q x ≤ c * envelope ρ B hB p x := by
  obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_inf' hB (fun b => ρ x b * p b)
  change envelope ρ B hB p x = _ at he
  rw [he]
  calc
    q x ≤ ρ x b * q b := hq x b
    _ = c * (ρ x b * p b) := by rw [shape b hb, mul_left_comm]

theorem le_envelope {q : α → ℝ} (hq : Admissible ρ q)
    (extension : ∀ b ∈ B, q b = p b) (x : α) :
    q x ≤ envelope ρ B hB p x := by
  simpa only [one_mul] using le_scaled_envelope hB (c := 1) hq
    (fun b hb => by simpa only [one_mul] using extension b hb) x

variable [Fintype α]

/-- Normalization retains the shape of the prescribed masses on the bad set. -/
noncomputable def normalizedEnvelope (ρ : α → α → ℝ) (B : Finset α)
    (hB : B.Nonempty) (p : α → ℝ) (x : α) : ℝ :=
  envelope ρ B hB p x / ∑ y, envelope ρ B hB p y

private theorem total_pos (costPositive : ∀ x y, 0 < ρ x y)
    (massPositive : ∀ b ∈ B, 0 < p b) :
    0 < ∑ x, envelope ρ B hB p x := by
  have nonempty := hB
  obtain ⟨b, _⟩ := nonempty
  exact Finset.sum_pos' (fun x _ => (envelope_pos hB costPositive massPositive x).le)
    ⟨b, Finset.mem_univ _, envelope_pos hB costPositive massPositive b⟩

/-- The normalized envelope attains the smallest bad-set mass among the admissible
probability laws with the prescribed relative masses on the bad set. -/
theorem normalized_optimal
    (costPositive : ∀ x y, 0 < ρ x y)
    (diagonal : ∀ x, ρ x x = 1)
    (triangle : ∀ x y z, ρ x z ≤ ρ x y * ρ y z)
    (massPositive : ∀ b ∈ B, 0 < p b)
    (compatible : ∀ x ∈ B, ∀ y ∈ B, p x ≤ ρ x y * p y) :
    let T := ∑ y, envelope ρ B hB p y
    let Q := normalizedEnvelope ρ B hB p
    (∀ x, 0 < Q x) ∧ (∑ x, Q x) = 1 ∧ Admissible ρ Q ∧
      (∀ b ∈ B, Q b = p b / T) ∧
      (∑ b ∈ B, Q b) = (∑ b ∈ B, p b) / T ∧
      ∀ q : α → ℝ, Admissible ρ q → (∑ x, q x) = 1 →
        (∃ c : ℝ, 0 < c ∧ ∀ b ∈ B, q b = c * p b) →
        (∑ b ∈ B, Q b) ≤ ∑ b ∈ B, q b := by
  let T := ∑ y, envelope ρ B hB p y
  let Q := normalizedEnvelope ρ B hB p
  have hT : 0 < T := total_pos hB costPositive massPositive
  have onBad (b : α) (hb : b ∈ B) : Q b = p b / T := by
    change envelope ρ B hB p b / T = _
    rw [envelope_onBad hB diagonal compatible hb]
  refine ⟨?_, ?_, ?_, onBad, ?_, ?_⟩
  · intro x
    exact div_pos (envelope_pos hB costPositive massPositive x) hT
  · change (∑ x, envelope ρ B hB p x / T) = 1
    rw [← Finset.sum_div]
    exact div_self hT.ne'
  · intro x y
    change envelope ρ B hB p x / T ≤ ρ x y * (envelope ρ B hB p y / T)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (envelope_admissible hB triangle (fun b hb => (massPositive b hb).le) x y) hT.le
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl onBad
  · rintro q hq hqTotal ⟨c, _, hshape⟩
    have hscale : 1 ≤ c * T := by
      rw [← hqTotal]
      change (∑ x, q x) ≤ c * ∑ x, envelope ρ B hB p x
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun x _ => le_scaled_envelope hB hq hshape x)
    have hsmall : 1 / T ≤ c := (div_le_iff₀ hT).mpr (by simpa only [mul_comm] using hscale)
    apply Finset.sum_le_sum
    intro b hb
    change Q b ≤ q b
    rw [onBad b hb, hshape b hb]
    calc
      p b / T = (1 / T) * p b := by rw [div_eq_mul_inv, one_div, mul_comm]
      _ ≤ c * p b := mul_le_mul_of_nonneg_right hsmall (massPositive b hb).le


/-- A normalized shape specifies only the coordinates in `B`. -/
def NormalizedShape (ρ : α → α → ℝ) (B : Finset α) (p : α → ℝ) : Prop :=
  (∑ b ∈ B, p b) = 1 ∧ (∀ b ∈ B, 0 ≤ p b) ∧
    ∀ x ∈ B, ∀ y ∈ B, p x ≤ ρ x y * p y

omit [Fintype α] in
theorem NormalizedShape.positive (hp : NormalizedShape ρ B p) {b : α} (hb : b ∈ B) :
    0 < p b := by
  by_contra h
  have hz : p b = 0 := le_antisymm (le_of_not_gt h) (hp.2.1 b hb)
  have allZero (x : α) (hx : x ∈ B) : p x = 0 :=
    le_antisymm (by simpa only [hz, mul_zero] using hp.2.2 x hx b hb) (hp.2.1 x hx)
  have hsum : (∑ x ∈ B, p x) = 0 := Finset.sum_eq_zero allZero
  exact zero_ne_one (hsum.symm.trans hp.1)

private def probabilityLaws (ρ : α → α → ℝ) : Set (α → ℝ) :=
  {q | NormalizedShape ρ Finset.univ q}

private theorem probabilityLaws_compact (ρ : α → α → ℝ) :
    IsCompact (probabilityLaws ρ) := by
  have hset : probabilityLaws ρ =
      {q : α → ℝ | (∑ x, q x) = 1} ∩
      ((⋂ x : α, {q : α → ℝ | 0 ≤ q x}) ∩
        ⋂ x : α, ⋂ y : α, {q : α → ℝ | q x ≤ ρ x y * q y}) := by
    ext q
    simp [probabilityLaws, NormalizedShape]
  have hsum : IsClosed {q : α → ℝ | (∑ x, q x) = 1} :=
    isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
  have hnonneg : IsClosed (⋂ x : α, {q : α → ℝ | 0 ≤ q x}) :=
    isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  have hratios : IsClosed (⋂ x : α, ⋂ y : α, {q : α → ℝ | q x ≤ ρ x y * q y}) :=
    isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le (continuous_apply x) (continuous_const.mul (continuous_apply y))
  have hclosed : IsClosed (probabilityLaws ρ) := by
    rw [hset]
    exact hsum.inter (hnonneg.inter hratios)
  have hcube : IsCompact (Set.pi Set.univ (fun _ : α => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hcube.of_isClosed_subset hclosed ?_
  intro q hq
  change NormalizedShape ρ Finset.univ q at hq
  intro x _
  refine ⟨hq.2.1 x (Finset.mem_univ x), ?_⟩
  calc
    q x ≤ ∑ y, q y :=
      Finset.single_le_sum hq.2.1 (Finset.mem_univ x)
    _ = 1 := hq.1

private theorem probabilityLaws_nonempty (hB : B.Nonempty) (one_le : ∀ x y, 1 ≤ ρ x y) :
    (probabilityLaws ρ).Nonempty := by
  have hn : 0 < (Fintype.card α : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hB.choose⟩)
  let q : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹
  refine ⟨q, ?_⟩
  change NormalizedShape ρ Finset.univ q
  refine ⟨?_, fun _ _ => inv_nonneg.mpr hn.le, ?_⟩
  · simp [q, Finset.sum_const, nsmul_eq_mul, hn.ne']
  · intro x _ y _
    simpa only [q, one_mul] using
      mul_le_mul_of_nonneg_right (one_le x y) (inv_nonneg.mpr hn.le)

/-- A compatible shape maximizing the envelope's total mass yields an admissible
probability law attaining the global minimum of the bad-set mass. -/
theorem global_optimal
    (one_le : ∀ x y, 1 ≤ ρ x y)
    (diagonal : ∀ x, ρ x x = 1)
    (triangle : ∀ x y z, ρ x z ≤ ρ x y * ρ y z) :
    ∃ p : α → ℝ, NormalizedShape ρ B p ∧
      (∀ p' : α → ℝ, NormalizedShape ρ B p' →
        (∑ x, envelope ρ B hB p' x) ≤ ∑ x, envelope ρ B hB p x) ∧
      let T := ∑ x, envelope ρ B hB p x
      let Q := normalizedEnvelope ρ B hB p
      (∀ x, 0 < Q x) ∧ (∑ x, Q x) = 1 ∧ Admissible ρ Q ∧
        (∑ b ∈ B, Q b) = 1 / T ∧
        ∀ q : α → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x) = 1 → Admissible ρ q →
          1 / T ≤ ∑ b ∈ B, q b := by
  have costPositive (x y : α) : 0 < ρ x y := zero_lt_one.trans_le (one_le x y)
  have hcontinuous : Continuous (fun q : α → ℝ => ∑ b ∈ B, q b) :=
    continuous_finsetSum _ fun b _ => continuous_apply b
  obtain ⟨q₀, hq₀, hmin⟩ := (probabilityLaws_compact ρ).exists_isMinOn
    (probabilityLaws_nonempty hB one_le) hcontinuous.continuousOn
  have law : NormalizedShape ρ Finset.univ q₀ := hq₀
  have positive (x : α) : 0 < q₀ x := law.positive (Finset.mem_univ x)
  have adm : Admissible ρ q₀ := fun x y => law.2.2 x (Finset.mem_univ x) y (Finset.mem_univ y)
  let c := ∑ b ∈ B, q₀ b
  have hc : 0 < c :=
    Finset.sum_pos' (fun x _ => (positive x).le) ⟨hB.choose, hB.choose_spec, positive _⟩
  let p := fun x => q₀ x / c
  have shape : NormalizedShape ρ B p := by
    refine ⟨?_, fun b _ => (div_pos (positive b) hc).le, ?_⟩
    · change (∑ b ∈ B, q₀ b / c) = 1
      rw [← Finset.sum_div]
      exact div_self hc.ne'
    · intro x _ y _
      change q₀ x / c ≤ ρ x y * (q₀ y / c)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (adm x y) hc.le
  let T := ∑ x, envelope ρ B hB p x
  let Q := normalizedEnvelope ρ B hB p
  have hT : 0 < T := total_pos hB costPositive (fun _ hb => shape.positive hb)
  obtain ⟨Qpos, Qtotal, Qadm, _, Qmass, Qmin⟩ :=
    normalized_optimal hB costPositive diagonal triangle (fun _ hb => shape.positive hb) shape.2.2
  have Qbad : (∑ b ∈ B, Q b) = 1 / T := by
    change (∑ b ∈ B, Q b) = (∑ b ∈ B, p b) / T at Qmass
    rw [shape.1] at Qmass
    exact Qmass
  have proportional (b : α) (_ : b ∈ B) : q₀ b = c * p b := by
    change q₀ b = c * (q₀ b / c)
    rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  have belowMin : (∑ b ∈ B, Q b) ≤ c :=
    Qmin q₀ adm law.1 ⟨c, hc, proportional⟩
  have global (q : α → ℝ) (nonnegative : ∀ x, 0 ≤ q x)
      (total : (∑ x, q x) = 1) (ratios : Admissible ρ q) :
      1 / T ≤ ∑ b ∈ B, q b := by
    rw [← Qbad]
    apply belowMin.trans
    exact isMinOn_iff.mp hmin q (show q ∈ probabilityLaws ρ from
      ⟨total, fun x _ => nonnegative x, fun x _ y _ => ratios x y⟩)
  refine ⟨p, shape, ?_, Qpos, Qtotal, Qadm, Qbad, global⟩
  intro p' shape'
  obtain ⟨Qpos', Qtotal', Qadm', _, Qbad', _⟩ :=
    normalized_optimal hB costPositive diagonal triangle
      (fun _ hb => shape'.positive hb) shape'.2.2
  have bound := global (normalizedEnvelope ρ B hB p') (fun x => (Qpos' x).le) Qtotal' Qadm'
  rw [Qbad', shape'.1] at bound
  exact le_of_one_div_le_one_div hT bound

end PEqualNP.AffineEnvelope
