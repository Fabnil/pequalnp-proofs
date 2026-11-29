namespace PEqualNP.Outside.L_meta_59565.Peer

def mate (v : Fin 8) : Fin 8 := (![1,0,0,4,3,0,0,0] : Fin 8 → Fin 8) v

def updateOn (x : Fin 8 → Bool) (w : Fin 8) : Fin 8 → Bool :=
  Function.update x w true

set_option maxRecDepth 15000 in
theorem pivot_extension : ∀ v ∈ tight, ∀ x : Fin 8 → Bool,
    target (Function.update x v false) = false → (x 2 && x (mate v)) = false →
    ∃ w : Fin 8,
      target (Function.update (updateOn x w) v false) = false ∧
      target (Function.update (updateOn x w) v true) = true := by
  intro v hv
  fin_cases v
  · decide +kernel
  · decide +kernel
  · simp [tight] at hv
  · decide +kernel
  · decide +kernel
  · simp [tight] at hv
  · simp [tight] at hv
  · simp [tight] at hv

theorem necessary {v : Fin 8} (hv : v ∈ tight) {h : (Fin 8 → Bool) → Bool}
    (mono : ∀ x y : Fin 8 → Bool, (∀ i, x i = true → y i = true) → h x = true → h y = true)
    (noPivot : ∀ x, h x = true → target (Function.update x v false) = target (Function.update x v true))
    {x : Fin 8 → Bool} (hx : h x = true) :
    target (Function.update x v false) = true ∨ (x 2 && x (mate v)) = true := by
  by_contra! denied
  obtain ⟨w,h0,h1⟩ := pivot_extension v hv x
    (Bool.eq_false_of_not_eq_true denied.1) (Bool.eq_false_of_not_eq_true denied.2)
  have on : h (updateOn x w) = true := mono x (updateOn x w) (by
    intro i hi
    by_cases eq : i = w <;> simp [updateOn,eq,hi]) hx
  exact Bool.false_ne_true (h0.symm.trans ((noPivot _ on).trans h1))

end PEqualNP.Outside.L_meta_59565.Peer
