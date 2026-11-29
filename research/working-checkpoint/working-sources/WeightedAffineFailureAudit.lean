import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

-- The binary translation identities are adapted from the local development of L-pcx-406.
namespace ClauseSearchAffineMass

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def unit (v : V) : V → ZMod 2 := fun u => if u = v then (1 : ZMod 2) else 0

lemma z2 (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert a h; decide

lemma add_self' {W : Type} (x : W → ZMod 2) : x + x = 0 := by
  funext v
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x v = a
  revert a; decide

lemma eq_sum_unit (w : V → ZMod 2) : w = ∑ v ∈ univ.filter (fun v : V => w v ≠ 0), unit v := by
  funext u
  simp only [Finset.sum_apply, unit, Finset.sum_ite_eq, mem_filter, mem_univ, true_and]
  by_cases h : w u = 0
  · simp [h]
  · simp [z2 _ h]

lemma translate {M : Type} [AddCommMonoid M] (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (y s xs : _) (hxs : H xs = s) (f : (V → ZMod 2) → M) :
    ∑ x ∈ univ.filter (fun x => H x = y), f (x + xs) = ∑ x ∈ univ.filter (fun x => H x + y = s), f x := by
  apply Finset.sum_nbij' (fun x => x + xs) (fun x => x + xs)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [map_add, hx, hxs, add_right_comm, add_self', zero_add]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have : H x = s + y := by rw [← hx, add_assoc, add_self', add_zero]
    rw [map_add, this, hxs, add_right_comm, add_self', zero_add]
  · intro x _; simp only [add_assoc, add_self', add_zero]
  · intro x _; simp only [add_assoc, add_self', add_zero]
  · intro x _; rfl

end ClauseSearchAffineMass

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


namespace ClauseSearchAffineMass

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def moveWeight (R : V → ℝ) (w : V → ZMod 2) : ℝ :=
  ∏ v, if w v ≠ 0 then R v else 1

omit [DecidableEq V] in
theorem moveWeight_one_le (R : V → ℝ) (hR : ∀ v, 1 ≤ R v) (w : V → ZMod 2) :
    1 ≤ moveWeight R w := by
  apply Finset.one_le_prod₀
  intro v _
  by_cases h : w v = 0 <;> simp [h, hR]

omit [DecidableEq V] in
@[simp] theorem moveWeight_zero (R : V → ℝ) : moveWeight R 0 = 1 := by
  simp [moveWeight]

@[simp] theorem moveWeight_unit (R : V → ℝ) (v : V) : moveWeight R (unit v) = R v := by
  classical
  rw [moveWeight, ← Finset.prod_filter]
  have support : univ.filter (fun j => unit v j ≠ 0) = {v} := by
    ext j
    simp [unit]
  simp [support]

omit [DecidableEq V] in
theorem moveWeight_add (R : V → ℝ) (hR : ∀ v, 1 ≤ R v) (a b : V → ZMod 2) :
    moveWeight R (a + b) ≤ moveWeight R a * moveWeight R b := by
  simp only [moveWeight, ← Finset.prod_mul_distrib, Pi.add_apply]
  apply Finset.prod_le_prod₀
  · intro v _
    split <;> linarith [hR v]
  · intro v _
    by_cases ha : a v = 0
    · simp [ha]
    by_cases hb : b v = 0
    · simp [hb]
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    have cancelled : a v + b v = 0 := by simp only [z2 _ ha, z2 _ hb, two]
    simpa [ha, hb, cancelled] using
      mul_le_mul (hR v) (hR v) zero_le_one (by linarith [hR v])

omit [Fintype V] in
private theorem weightedChain (R : V → ℝ) (hR : ∀ v, 1 ≤ R v)
    (μ : (V → ZMod 2) → ℝ) (smooth : ∀ x v, μ x ≤ R v * μ (x + unit v))
    (S : Finset V) (z : V → ZMod 2) :
    μ z ≤ (∏ v ∈ S, R v) * μ (z + ∑ v ∈ S, unit v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert v S hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    calc
      μ z ≤ (∏ j ∈ S, R j) * μ (z + ∑ j ∈ S, unit j) := ih
      _ ≤ (∏ j ∈ S, R j) * (R v * μ (z + (∑ j ∈ S, unit j) + unit v)) :=
        mul_le_mul_of_nonneg_left (smooth _ _) (Finset.prod_nonneg fun j _ => by linarith [hR j])
      _ = R v * (∏ j ∈ S, R j) * μ (z + (unit v + ∑ j ∈ S, unit j)) := by
        rw [add_assoc, add_comm (∑ j ∈ S, unit j) (unit v), ← mul_assoc,
          mul_comm (∏ j ∈ S, R j) (R v)]

theorem translateSmooth (R : V → ℝ) (hR : ∀ v, 1 ≤ R v)
    (μ : (V → ZMod 2) → ℝ) (smooth : ∀ x v, μ x ≤ R v * μ (x + unit v))
    (z w : V → ZMod 2) : μ z ≤ moveWeight R w * μ (z + w) := by
  rw [moveWeight, ← Finset.prod_filter]
  have bound := weightedChain R hR μ smooth (univ.filter fun v => w v ≠ 0) z
  rwa [← eq_sum_unit w] at bound

abbrev SyndromeMap (V : Type) (r : ℕ) := (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)

def syndromeFiber (H : SyndromeMap V r) (s : Fin r → ZMod 2) :
    Finset (V → ZMod 2) :=
  univ.filter fun w => H w = s

theorem mem_syndromeFiber (H : SyndromeMap V r) (s : Fin r → ZMod 2) (w : V → ZMod 2) :
    w ∈ syndromeFiber H s ↔ H w = s := by simp [syndromeFiber]

theorem syndromeFiber_nonempty (H : SyndromeMap V r) (surj : Function.Surjective H)
    (s : Fin r → ZMod 2) : (syndromeFiber H s).Nonempty := by
  obtain ⟨w, hw⟩ := surj s
  exact ⟨w, (mem_syndromeFiber H s w).mpr hw⟩

noncomputable def syndromeWeight (R : V → ℝ) (H : SyndromeMap V r)
    (surj : Function.Surjective H) (s : Fin r → ZMod 2) : ℝ :=
  (syndromeFiber H s).inf' (syndromeFiber_nonempty H surj s) (moveWeight R)

theorem syndromeWeight_spec (R : V → ℝ) (H : SyndromeMap V r)
    (surj : Function.Surjective H) (s : Fin r → ZMod 2) :
    ∃ w, H w = s ∧ syndromeWeight R H surj s = moveWeight R w := by
  obtain ⟨w, hw, hcost⟩ := Finset.exists_mem_eq_inf' (syndromeFiber_nonempty H surj s) (moveWeight R)
  exact ⟨w, (mem_syndromeFiber H s w).mp hw, hcost⟩

theorem syndromeWeight_le (R : V → ℝ) (H : SyndromeMap V r)
    (surj : Function.Surjective H) (w : V → ZMod 2) :
    syndromeWeight R H surj (H w) ≤ moveWeight R w :=
  Finset.inf'_le (moveWeight R) ((mem_syndromeFiber H (H w) w).mpr rfl)

theorem syndromeWeight_one_le (R : V → ℝ) (hR : ∀ v, 1 ≤ R v)
    (H : SyndromeMap V r) (surj : Function.Surjective H) (s : Fin r → ZMod 2) :
    1 ≤ syndromeWeight R H surj s := by
  obtain ⟨w, _, hw⟩ := syndromeWeight_spec R H surj s
  rw [hw]
  exact moveWeight_one_le R hR _

theorem syndromeWeight_zero (R : V → ℝ) (hR : ∀ v, 1 ≤ R v)
    (H : SyndromeMap V r) (surj : Function.Surjective H) :
    syndromeWeight R H surj 0 = 1 := by
  refine le_antisymm ?_ (syndromeWeight_one_le R hR H surj _)
  simpa using syndromeWeight_le R H surj 0

theorem syndromeWeight_add (R : V → ℝ) (hR : ∀ v, 1 ≤ R v)
    (H : SyndromeMap V r) (surj : Function.Surjective H) (s t : Fin r → ZMod 2) :
    syndromeWeight R H surj (s + t) ≤ syndromeWeight R H surj s * syndromeWeight R H surj t := by
  obtain ⟨a, ha, hca⟩ := syndromeWeight_spec R H surj s
  obtain ⟨b, hb, hcb⟩ := syndromeWeight_spec R H surj t
  have image : H (a + b) = s + t := by rw [map_add, ha, hb]
  rw [hca, hcb, ← image]
  exact (syndromeWeight_le R H surj _).trans (moveWeight_add R hR _ _)

def syndromeMass (H : SyndromeMap V r) (μ : (V → ZMod 2) → ℝ) (s : Fin r → ZMod 2) : ℝ :=
  ∑ w ∈ syndromeFiber H s, μ w

theorem syndromeMass_sum (H : SyndromeMap V r) (μ : (V → ZMod 2) → ℝ)
    (E : Finset (Fin r → ZMod 2)) :
    ∑ s ∈ E, syndromeMass H μ s = ∑ w ∈ univ.filter (fun w => H w ∈ E), μ w := by
  exact Finset.sum_fiberwise_eq_sum_filter _ _ _ _

theorem syndromeMass_smooth (R : V → ℝ) (hR : ∀ v, 1 ≤ R v)
    (H : SyndromeMap V r) (surj : Function.Surjective H)
    (μ : (V → ZMod 2) → ℝ) (smooth : ∀ x v, μ x ≤ R v * μ (x + unit v))
    (s t : Fin r → ZMod 2) :
    syndromeMass H μ s ≤ syndromeWeight R H surj (s + t) * syndromeMass H μ t := by
  obtain ⟨w, hw, hc⟩ := syndromeWeight_spec R H surj (s + t)
  have shift : (∑ x ∈ syndromeFiber H t, μ (x + w)) = syndromeMass H μ s := by
    simpa [syndromeFiber, syndromeMass] using translate H t (s + t) w hw μ
  rw [← shift, hc, syndromeMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  simpa only [add_assoc, add_self', add_zero] using translateSmooth R hR μ smooth (x + w) w

theorem syndromeFiber_card (H : SyndromeMap V r) (surj : Function.Surjective H)
    (s : Fin r → ZMod 2) : (syndromeFiber H s).card = (syndromeFiber H 0).card := by
  obtain ⟨w, hw⟩ := surj s
  simpa [syndromeFiber] using (translate H 0 s w hw (fun _ => (1 : ℕ))).symm

noncomputable def uniformSyndromeLift (H : SyndromeMap V r) (p : (Fin r → ZMod 2) → ℝ)
    (z : V → ZMod 2) : ℝ := p (H z) / (syndromeFiber H 0).card

theorem syndromeMass_lift (H : SyndromeMap V r) (surj : Function.Surjective H)
    (p : (Fin r → ZMod 2) → ℝ) (s : Fin r → ZMod 2) :
    syndromeMass H (uniformSyndromeLift H p) s = p s := by
  have positive : (0 : ℝ) < (syndromeFiber H 0).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (syndromeFiber_nonempty H surj 0))
  calc
    _ = ∑ _ ∈ syndromeFiber H s, p s / (syndromeFiber H 0).card := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [uniformSyndromeLift, (mem_syndromeFiber H s x).mp hx]
    _ = p s := by
      simp only [Finset.sum_const, nsmul_eq_mul, syndromeFiber_card H surj]
      rw [mul_comm, div_mul_cancel₀ _ positive.ne']

theorem uniformSyndromeLift_smooth (R : V → ℝ)
    (H : SyndromeMap V r) (surj : Function.Surjective H)
    (p : (Fin r → ZMod 2) → ℝ) (nonneg : ∀ s, 0 ≤ p s)
    (smooth : ∀ s t, p s ≤ syndromeWeight R H surj (s + t) * p t)
    (z : V → ZMod 2) (v : V) :
    uniformSyndromeLift H p z ≤ R v * uniformSyndromeLift H p (z + unit v) := by
  have positive : (0 : ℝ) < (syndromeFiber H 0).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (syndromeFiber_nonempty H surj 0))
  have diff : H z + H (z + unit v) = H (unit v) := by
    rw [map_add, ← add_assoc, add_self', zero_add]
  have upper : syndromeWeight R H surj (H z + H (z + unit v)) ≤ R v := by
    rw [diff, ← moveWeight_unit R v]
    exact syndromeWeight_le R H surj _
  unfold uniformSyndromeLift
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((smooth _ _).trans
    (mul_le_mul_of_nonneg_right upper (nonneg _))) positive.le

end ClauseSearchAffineMass

namespace ClauseSearchAffineMass

open Finset PEqualNP.AffineEnvelope

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def SmoothLaw (R : V → ℝ) (μ : (V → ZMod 2) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1 ∧ ∀ x v, μ x ≤ R v * μ (x + unit v)

def badMass (H : SyndromeMap V r) (B : Finset (Fin r → ZMod 2)) (μ : (V → ZMod 2) → ℝ) : ℝ :=
  ∑ x ∈ univ.filter (fun x => H x ∈ B), μ x

/-- The exact least failure mass for a union of fibers of one linear map
    under coordinate dependent bounds on neighboring masses. -/
theorem sharpWeightedFailure (R : V → ℝ) (hR : ∀ v, 1 ≤ R v)
    (H : SyndromeMap V r) (surj : Function.Surjective H)
    (B : Finset (Fin r → ZMod 2)) (hB : B.Nonempty) :
    let ρ := fun s t => syndromeWeight R H surj (s + t)
    ∃ p, NormalizedShape ρ B p ∧
      (∀ p', NormalizedShape ρ B p' →
        (∑ x, envelope ρ B hB p' x) ≤ ∑ x, envelope ρ B hB p x) ∧
      let T := ∑ x, envelope ρ B hB p x
      ∃ μ, SmoothLaw R μ ∧ badMass H B μ = 1 / T ∧
        ∀ ν, SmoothLaw R ν → 1 / T ≤ badMass H B ν := by
  let ρ := fun (s t : Fin r → ZMod 2) => syndromeWeight R H surj (s + t)
  have oneLe (s t) : 1 ≤ ρ s t := syndromeWeight_one_le R hR H surj _
  have diagonal (s) : ρ s s = 1 := by
    simp only [ρ, add_self', syndromeWeight_zero R hR H surj]
  have triangle (a b c) : ρ a c ≤ ρ a b * ρ b c := by
    have cancelled : (a + b) + (b + c) = a + c := by
      rw [add_assoc a b (b + c), ← add_assoc b b c, add_self', zero_add]
    simpa only [ρ, cancelled] using syndromeWeight_add R hR H surj (a + b) (b + c)
  obtain ⟨p, shape, maximum, positive, total, admissible, bad, lower⟩ :=
    global_optimal (ρ := ρ) hB oneLe diagonal triangle
  let T := ∑ x, envelope ρ B hB p x
  let Q := normalizedEnvelope ρ B hB p
  let μ := uniformSyndromeLift H Q
  have push (x) : syndromeMass H μ x = Q x := syndromeMass_lift H surj Q x
  have totalSyndrome (ν : (V → ZMod 2) → ℝ) :
      (∑ s, syndromeMass H ν s) = ∑ x, ν x := by
    simpa using syndromeMass_sum H ν univ
  refine ⟨p, shape, maximum, μ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    exact div_nonneg (positive (H x)).le (Nat.cast_nonneg _)
  · rw [← totalSyndrome μ]
    simpa only [push] using total
  · intro x v
    exact uniformSyndromeLift_smooth R H surj Q (fun s => (positive s).le) admissible x v
  · rw [badMass, ← syndromeMass_sum, Finset.sum_congr rfl (fun s _ => push s)]
    exact bad
  · intro ν ⟨nonnegative, sumOne, smooth⟩
    rw [badMass, ← syndromeMass_sum]
    exact lower (syndromeMass H ν)
      (fun _ => Finset.sum_nonneg (fun x _ => nonnegative x))
      ((totalSyndrome ν).trans sumOne) (syndromeMass_smooth R hR H surj ν smooth)

end ClauseSearchAffineMass

#print axioms ClauseSearchAffineMass.sharpWeightedFailure
