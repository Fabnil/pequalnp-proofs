import Mathlib

theorem OG.S78fd8ecb1d9b6ec1f87b24ebf7f6fd33 :
  ∀ {K : Type} [Field K] (ω : K) (m d : ℕ) (c : Finset (Fin m) → K) (S : Finset (Fin m → Bool)), (1 + 1 : K) = 0 → ω ^ 2 + ω + 1 = 0 → (∀ I : Finset (Fin m), d < I.card → c I = 0) → (∀ x ∈ S, (∑ I : Finset (Fin m), c I * (if ∀ i ∈ I, x i = true then (1 : K) else 0)) = ∏ i : Fin m, if x i = true then ω else 1) → ∀ T : Finset (Fin m), m / 2 < T.card → ∃ a : Finset (Fin m) → K, (∀ J : Finset (Fin m), m / 2 + d < J.card → a J = 0) ∧ ∀ x ∈ S, (∏ i ∈ T, (if x i = true then ω else 1)) = ∑ J : Finset (Fin m), a J * (if ∀ i ∈ J, x i = true then (1 : K) else 0) := by
  classical
  intro K _ ω m d c S _ hroot hdegree hvalue T hlarge
  let V := Tᶜ
  let q := ω ^ 2 - 1
  let w (x : Fin m → Bool) (i : Fin m) : K := if x i then ω else 1
  let χ (x : Fin m → Bool) (I : Finset (Fin m)) : K :=
    if ∀ i ∈ I, x i = true then 1 else 0
  let a (J : Finset (Fin m)) : K :=
    ∑ I : Finset (Fin m), ∑ U ∈ V.powerset,
      if J = I ∪ U then c I * q ^ U.card else 0
  have hsmall : V.card ≤ m / 2 := by
    have hc : V.card = m - T.card := by simp [V, Finset.card_compl]
    omega
  refine ⟨a, ?_, ?_⟩
  · intro J hJ
    apply Finset.sum_eq_zero
    intro I _
    apply Finset.sum_eq_zero
    intro U hU
    split_ifs with h
    · have hUcard := Finset.card_le_card (Finset.mem_powerset.mp hU)
      have hUnion := Finset.card_union_le I U
      have hI : d < I.card := by
        rw [h] at hJ
        omega
      simp [hdegree I hI]
    · rfl
  · intro x hx
    have hcube : ω ^ 3 = 1 := by
      linear_combination (ω - 1) * hroot
    have hinv (i : Fin m) : w x i * (w x i)^2 = 1 := by
      by_cases h : x i = true
      · simpa [w, h, pow_succ, mul_comm] using hcube
      · simp [w, h]
    have hcancel : (∏ i, w x i) * (∏ i ∈ V, (w x i)^2) = ∏ i ∈ T, w x i := by
      rw [← Finset.prod_mul_prod_compl T (w x), mul_assoc, ← Finset.prod_mul_distrib]
      simp [hinv]
    have hproduct : (∏ i ∈ V, (w x i)^2) = ∑ U ∈ V.powerset, q ^ U.card * χ x U := by
      calc
        _ = ∏ i ∈ V, ((if x i = true then q else 0) + 1) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases h : x i = true <;> simp [w, q, h]
        _ = ∑ U ∈ V.powerset, ∏ i ∈ U, (if x i = true then q else 0) :=
          Finset.prod_add_one V
        _ = _ := by
          apply Finset.sum_congr rfl
          intro U _
          by_cases h : ∀ i ∈ U, x i = true
          · have hprod : (∏ i ∈ U, (if x i = true then q else 0)) = ∏ _i ∈ U, q := by
              apply Finset.prod_congr rfl
              intro i hi
              rw [ite_eq_left (h i hi)]
            rw [hprod, Finset.prod_const, show χ x U = 1 from ite_eq_left h, mul_one]
          · have hex : ∃ i ∈ U, x i ≠ true := by
              push Not at h
              exact h
            obtain ⟨i, hi, hn⟩ := hex
            rw [Finset.prod_eq_zero hi (show (if x i = true then q else 0) = 0 from ite_eq_right hn)]
            simp [χ, h]
    have hunion (I U : Finset (Fin m)) : χ x (I ∪ U) = χ x I * χ x U := by
      have hm : (∀ i ∈ I ∪ U, x i = true) ↔
          (∀ i ∈ I, x i = true) ∧ (∀ i ∈ U, x i = true) := by
        simp only [Finset.mem_union]
        constructor
        · intro h
          exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
        · rintro ⟨hI, hU⟩ i (hi | hi)
          · exact hI i hi
          · exact hU i hi
      have on (J : Finset (Fin m)) (h : ∀ i ∈ J, x i = true) : χ x J = 1 :=
        ite_eq_left h
      have off (J : Finset (Fin m)) (h : ¬ ∀ i ∈ J, x i = true) : χ x J = 0 :=
        ite_eq_right h
      by_cases hI : ∀ i ∈ I, x i = true
      · by_cases hU : ∀ i ∈ U, x i = true
        · rw [on _ (hm.mpr ⟨hI, hU⟩), on I hI, on U hU, one_mul]
        · rw [off _ (fun h => hU (hm.mp h).2), off U hU, mul_zero]
      · rw [off _ (fun h => hI (hm.mp h).1), off I hI, zero_mul]
    change (∏ i ∈ T, w x i) = ∑ J, a J * χ x J
    calc
      _ = (∑ I, c I * χ x I) * (∑ U ∈ V.powerset, q ^ U.card * χ x U) := by
        rw [← hcancel, hproduct, ← hvalue x hx]
      _ = ∑ I, ∑ U ∈ V.powerset, (c I * q ^ U.card) * χ x (I ∪ U) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro I _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U _
        rw [hunion]
        ring
      _ = ∑ J, a J * χ x J := by
        symm
        simp only [a, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro I _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro U _
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
