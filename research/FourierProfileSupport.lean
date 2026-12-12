import Mathlib

open Finset

namespace FourierProfileSupport

def bit (b : Bool) : ℤ := if b then 1 else 0

def phase (b : Bool) : ℤ := if b then 1 else -1

def toggle {V : Type*} [DecidableEq V] (a : V) (u : V → Bool) (b : V) : Bool :=
  if a = b then !u b else u b

theorem phase_toggle {V : Type*} [Fintype V] [DecidableEq V] (a : V) (u : V → Bool) :
    ∏ b, phase (toggle a u b) = - (∏ b, phase (u b)) := by
  rw [← prod_erase_mul univ _ (mem_univ a), ← prod_erase_mul univ _ (mem_univ a)]
  have h : ∏ b ∈ univ.erase a, phase (toggle a u b)
      = ∏ b ∈ univ.erase a, phase (u b) := by
    apply prod_congr rfl
    intro b hb
    simp [toggle, (ne_of_mem_erase hb).symm]
  rw [h]
  cases hu : u a <;> simp [toggle, phase, hu]

theorem checkerboard_zero {V : Type*} [Fintype V] [DecidableEq V]
    (J : Finset V) (a : V) (ha : a ∉ J) :
    ∑ u : V → Bool, (∏ b, phase (u b)) * (∏ b ∈ J, bit (u b)) = 0 := by
  classical
  let e : Equiv.Perm (V → Bool) :=
    { toFun := toggle a
      invFun := toggle a
      left_inv := by intro u; funext b; by_cases hb : a = b <;> simp [toggle, hb]
      right_inv := by intro u; funext b; by_cases hb : a = b <;> simp [toggle, hb] }
  let g (u : V → Bool) := (∏ b, phase (u b)) * (∏ b ∈ J, bit (u b))
  have neg (u : V → Bool) : g (e u) = -g u := by
    change (∏ b, phase (toggle a u b)) * (∏ b ∈ J, bit (toggle a u b)) = _
    have hm : ∏ b ∈ J, bit (toggle a u b) = ∏ b ∈ J, bit (u b) := by
      apply prod_congr rfl
      intro b hb
      have hab : a ≠ b := by
        intro he
        subst b
        exact ha hb
      simp [toggle, hab]
    rw [phase_toggle, hm, neg_mul]
  have h : (∑ u, g u) = -∑ u, g u := calc
    _ = ∑ u, g (e u) := (Equiv.sum_comp e g).symm
    _ = -∑ u, g u := by simp [neg, sum_neg_distrib]
  change ∑ u, g u = 0
  omega

theorem checkerboard_one {V : Type*} [Fintype V] [DecidableEq V] :
    ∑ u : V → Bool, (∏ b, phase (u b)) * (∏ b, bit (u b)) = 1 := by
  classical
  let u₁ : V → Bool := fun _ => true
  rw [sum_eq_single u₁]
  · simp [u₁, bit, phase]
  · intro u _ hu
    have hn : ∃ x, u x = false := by
      by_contra! h
      apply hu
      funext x
      cases hx : u x
      · exact (h x hx).elim
      · rfl
    obtain ⟨x,hx⟩ := hn
    have hz : (∏ b, bit (u b)) = 0 := prod_eq_zero (mem_univ x) (by simp [bit,hx])
    rw [hz, mul_zero]
  · simp

def polynomial {V : Type*} [Fintype V] [DecidableEq V]
    (a : Finset V → ℤ) (u : V → Bool) : ℤ :=
  ∑ J : Finset V, a J * ∏ b ∈ J, bit (u b)

def cubeJoin {V : Type*} [DecidableEq V] (S : Finset V)
    (u : S → Bool) (w : {v : V // v ∉ S} → Bool) : V → Bool :=
  (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)).symm (u, w)

theorem monomial_join {V : Type*} [DecidableEq V] (S T : Finset V)
    (u : S → Bool) (w : {v : V // v ∉ S} → Bool) :
    (∏ x ∈ T, bit (cubeJoin S u w x)) =
      (∏ x ∈ T.subtype (· ∈ S), bit (u x)) *
        (∏ x ∈ T.subtype (· ∉ S), bit (w x)) := by
  rw [← prod_filter_mul_prod_filter_not T (· ∈ S) (fun x => bit (cubeJoin S u w x))]
  congr 1
  · rw [← prod_subtype_eq_prod_filter]
    apply prod_congr rfl
    intro b hb
    simp [cubeJoin, b.property]
  · rw [← prod_subtype_eq_prod_filter]
    apply prod_congr rfl
    intro b hb
    simp [cubeJoin, b.property]

private theorem existsOnFibre {V : Type*} [Fintype V] [DecidableEq V]
    (a : Finset V → ℤ) (q : ℤ) (S : Finset V)
    (hS : ¬q ∣ a S) (hlead : ∀ T, S ⊂ T → q ∣ a T)
    (w : {v : V // v ∉ S} → Bool) :
    ∃ u : S → Bool, ¬q ∣ polynomial a (cubeJoin S u w) := by
  classical
  by_contra! hzero
  let term (T : Finset V) : ℤ :=
    a T * ((∑ u : S → Bool, (∏ b, phase (u b)) * ∏ b ∈ T.subtype (· ∈ S), bit (u b)) *
      ∏ b ∈ T.subtype (· ∉ S), bit (w b))
  have hsum :
      (∑ u : S → Bool, (∏ b, phase (u b)) * polynomial a (cubeJoin S u w)) =
        ∑ T : Finset V, term T := by
    unfold polynomial term
    simp_rw [mul_sum, monomial_join, mul_left_comm]
    rw [sum_comm]
    simp_rw [← mul_sum, ← mul_assoc, ← sum_mul]
    apply sum_congr rfl
    intro T _
    rw [mul_assoc]
    congr 2
    apply sum_congr rfl
    intro u _
    exact mul_comm _ _
  have hmain : term S = a S := by
    have hin : S.subtype (· ∈ S) = univ := by ext b; simp
    have hout : S.subtype (· ∉ S) = ∅ := by ext b; simp [b.property]
    simp only [term, hin, hout, checkerboard_one, prod_empty, mul_one]
  have hrest (T : Finset V) (hTS : T ≠ S) : q ∣ term T := by
    by_cases hsub : S ⊆ T
    · exact dvd_mul_of_dvd_left (hlead T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hTS.symm⟩)) _
    · obtain ⟨x, hxS, hxT⟩ : ∃ x, x ∈ S ∧ x ∉ T := by
        by_contra! h
        exact hsub h
      have hz : (∑ u : S → Bool, (∏ b, phase (u b)) *
          ∏ b ∈ T.subtype (· ∈ S), bit (u b)) = 0 :=
        checkerboard_zero _ ⟨x, hxS⟩ (by simpa using hxT)
      unfold term
      rw [hz, zero_mul, mul_zero]
      exact dvd_zero q
  have hdiv : q ∣ ∑ T : Finset V, term T := by
    rw [← hsum]
    exact dvd_sum fun u _ => dvd_mul_of_dvd_right (hzero u) _
  rw [← sum_erase_add _ _ (mem_univ S), hmain] at hdiv
  have herase : q ∣ ∑ T ∈ univ.erase S, term T :=
    dvd_sum fun T hT => hrest T (ne_of_mem_erase hT)
  exact hS (by simpa using dvd_sub hdiv herase)

private theorem chooseLeadingCoefficient {V : Type*} [Fintype V] [DecidableEq V]
    (a : Finset V → ℤ) (q : ℤ) (d : ℕ)
    (hdegree : ∀ T : Finset V, d < T.card → q ∣ a T)
    (hnonzero : ∃ T : Finset V, ¬q ∣ a T) :
    ∃ S : Finset V, S.card ≤ d ∧ (¬q ∣ a S) ∧ ∀ T, S ⊂ T → q ∣ a T := by
  classical
  let nz : Finset (Finset V) := univ.filter fun T => ¬q ∣ a T
  obtain ⟨T, hT⟩ := hnonzero
  have hnz : nz.Nonempty := ⟨T, mem_filter.mpr ⟨mem_univ _, hT⟩⟩
  obtain ⟨S, hS, hmax⟩ := nz.exists_max_image card hnz
  have hS' : ¬q ∣ a S := (mem_filter.mp hS).2
  have hsdeg : S.card ≤ d := le_of_not_gt fun h => hS' (hdegree S h)
  refine ⟨S, hsdeg, hS', ?_⟩
  intro T hST
  by_contra hT
  exact (not_le_of_gt (card_lt_card hST)) (hmax T (mem_filter.mpr ⟨mem_univ _, hT⟩))

/-- Every radius-d Hamming ball contains a nonzero evaluation if the modular
polynomial has degree at most d and a nonzero coefficient. -/
theorem nonzeroOnHammingBall {V : Type*} [Fintype V] [DecidableEq V]
    (a : Finset V → ℤ) (q : ℤ) (d : ℕ) (centre : V → Bool)
    (hdegree : ∀ T : Finset V, d < T.card → q ∣ a T)
    (hnonzero : ∃ T : Finset V, ¬q ∣ a T) :
    ∃ u : V → Bool, (univ.filter fun x => u x ≠ centre x).card ≤ d ∧
      ¬q ∣ polynomial a u := by
  classical
  obtain ⟨S, hsdeg, hS, hlead⟩ := chooseLeadingCoefficient a q d hdegree hnonzero
  let w (x : {v : V // v ∉ S}) := centre x.val
  obtain ⟨pick, hp⟩ := existsOnFibre a q S hS hlead w
  refine ⟨cubeJoin S pick w, (card_le_card ?_).trans hsdeg, hp⟩
  intro x hx
  by_contra hn
  exact (mem_filter.mp hx).2 (by simp [cubeJoin, hn, w])

/-- Evaluation on one Hamming ball determines every modular coefficient among
polynomials with modular degree at most d. -/
theorem hammingBallDeterminesCoefficients {V : Type*} [Fintype V] [DecidableEq V]
    (a b : Finset V → ℤ) (q : ℤ) (d : ℕ) (centre : V → Bool)
    (hdegree : ∀ T : Finset V, d < T.card → q ∣ a T - b T)
    (heval : ∀ u : V → Bool, (univ.filter fun x => u x ≠ centre x).card ≤ d →
      q ∣ polynomial a u - polynomial b u) :
    ∀ T : Finset V, q ∣ a T - b T := by
  by_contra! hnonzero
  obtain ⟨u, hdist, hu⟩ := nonzeroOnHammingBall (fun T => a T - b T) q d centre hdegree hnonzero
  apply hu
  simpa only [polynomial, sub_mul, sum_sub_distrib] using heval u hdist

/-- A nonzero modular coefficient of degree at most d yields 2^(|V|-d) nonzero
evaluations, even when the modulus is composite. -/
theorem fullCubeSupport {V : Type*} [Fintype V] [DecidableEq V]
    (a : Finset V → ℤ) (q : ℤ) (d : ℕ)
    (hdegree : ∀ T : Finset V, d < T.card → q ∣ a T)
    (hnonzero : ∃ T : Finset V, ¬q ∣ a T) :
    2 ^ (Fintype.card V - d) ≤
      (univ.filter fun u : V → Bool => ¬q ∣ polynomial a u).card := by
  classical
  obtain ⟨S, hsdeg, hS, hlead⟩ := chooseLeadingCoefficient a q d hdegree hnonzero
  choose pick hp using fun w => existsOnFibre a q S hS hlead w
  let E := univ.filter fun u : V → Bool => ¬q ∣ polynomial a u
  let embed (w : {v : V // v ∉ S} → Bool) : ↥E :=
    ⟨cubeJoin S (pick w) w, mem_filter.mpr ⟨mem_univ _, hp w⟩⟩
  have hinj : Function.Injective embed := by
    intro w w' h
    funext b
    have he := congrArg (fun v : ↥E => v.val b.val) h
    simpa [embed, cubeJoin, b.property] using he
  have h := Fintype.card_le_of_injective embed hinj
  rw [Fintype.card_coe E, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_coe] at h
  exact (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (Nat.sub_le_sub_left hsdeg _)).trans h

end FourierProfileSupport
