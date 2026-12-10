import Mathlib

namespace PEqualNP.Research.MaximalRankCompatibility

open Set

def upImage (h s : Nat) (f : Nat → Nat) : Set Nat :=
  {y | (∃ x < h - s, f x = y) ∨ (h ≤ y ∧ y < 2 * h)}

private theorem interval_eq_id (n : Nat) (f : Nat → Nat)
    (hmono : MonotoneOn f (Iio n)) (hinj : InjOn f (Iio n))
    (hbound : ∀ x < n, f x < n) (x : Nat) (hx : x < n) : f x = x := by
  let g : Fin n → Fin n := fun a => ⟨f a.val, hbound _ a.isLt⟩
  have hg : StrictMono g := by
    intro a b hab
    have ha : a.val ∈ Iio n := a.isLt
    have hb : b.val ∈ Iio n := b.isLt
    change f a.val < f b.val
    refine lt_of_le_of_ne (hmono ha hb hab.le) ?_
    intro heq
    exact (ne_of_lt hab) (Fin.ext (hinj ha hb heq))
  exact congrArg Fin.val (congrFun hg.eq_id ⟨x, hx⟩)

private def upAt (h s : Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  if x < h - s then f x else x + s

private theorem upAt_below (h s : Nat) (hs : s ≤ h) (f : Nat → Nat)
    (hlow : ∀ x < h - s, f x < h) (x : Nat) (hx : x < h) :
    upAt h s f x ∈ upImage h s f ∧ upAt h s f x < h + s := by
  unfold upAt upImage
  by_cases ht : x < h - s
  · rw [ite_eq_left ht]
    have hl := hlow x ht
    exact ⟨Or.inl ⟨x, ht, rfl⟩, by omega⟩
  · rw [ite_eq_right ht]
    exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩

private theorem upAt_strict (h s : Nat) (hs : s ≤ h) (f : Nat → Nat)
    (hlow : ∀ x < h - s, f x < h) (hf : StrictMonoOn f (Iio (h - s))) :
    StrictMono (upAt h s f) := by
  intro a b hab
  unfold upAt
  by_cases hb : b < h - s
  · have ha : a < h - s := hab.trans hb
    rw [ite_eq_left ha, ite_eq_left hb]
    exact hf ha hb hab
  · rw [ite_eq_right hb]
    by_cases ha : a < h - s
    · rw [ite_eq_left ha]
      have hfa := hlow a ha
      omega
    · rw [ite_eq_right ha]
      omega

private theorem upAt_covers (h s : Nat) (hs : s ≤ h) (f : Nat → Nat)
    (y : Nat) (hy : y ∈ upImage h s f) (ht : y < h + s) :
    ∃ x < h, upAt h s f x = y := by
  rcases hy with ⟨x, hx, heq⟩ | ⟨hylo, _⟩
  · exact ⟨x, by omega, by simpa [upAt, hx] using heq⟩
  · refine ⟨y - s, by omega, ?_⟩
    have hb : ¬y - s < h - s := by omega
    simp [upAt, hb, show s ≤ y by omega]

/-- Opposite crossings preserve the ordinal exactly when the first image's
first half of ordinals is sent to the consecutive dense half. -/
theorem up_down_iff (h s : Nat) (hs : s ≤ h) (f g : Nat → Nat)
    (hlow : ∀ x < h - s, f x < h) (hf : StrictMonoOn f (Iio (h - s)))
    (hg : Monotone g) (hglow : ∀ y < h + s, g y < h)
    (hghigh : ∀ y, h + s ≤ y → y < 2 * h → h ≤ g y)
    (hginj : InjOn g (Ico (h + s) (2 * h))) :
    InjOn g (upImage h s f) ↔
      (∀ x < h - s, g (f x) = x) ∧ (∀ y, h ≤ y → y < h + s → g y = y - s) := by
  constructor
  · intro hinj
    let F := fun x => g (upAt h s f x)
    have hm : Monotone F := hg.comp (upAt_strict h s hs f hlow hf).monotone
    have hFInj : InjOn F (Iio h) := by
      intro x hx y hy heq
      apply (upAt_strict h s hs f hlow hf).injective
      exact hinj (upAt_below h s hs f hlow x hx).1 (upAt_below h s hs f hlow y hy).1 heq
    have hb (x : Nat) (hx : x < h) : F x < h :=
      hglow _ (upAt_below h s hs f hlow x hx).2
    have hF (x : Nat) (hx : x < h) : F x = x :=
      interval_eq_id h F (hm.monotoneOn _) hFInj hb x hx
    constructor
    · intro x hx
      simpa [F, upAt, hx] using hF x (by omega)
    · intro y hy hy'
      have ht : ¬ y - s < h - s := by omega
      simpa [F, upAt, ht, show s ≤ y by omega] using hF (y - s) (by omega)
  · rintro ⟨hfirst, hcross⟩
    have hall (x : Nat) (hx : x < h) : g (upAt h s f x) = x := by
      unfold upAt
      by_cases ht : x < h - s
      · rw [ite_eq_left ht]
        exact hfirst x ht
      · rw [ite_eq_right ht, hcross (x+s) (by omega) (by omega)]
        omega
    intro x hx y hy heq
    have hxmax : x < 2 * h := by
      rcases hx with ⟨x', hx', rfl⟩ | hx'
      · have := hlow x' hx'
        omega
      · exact hx'.2
    have hymax : y < 2 * h := by
      rcases hy with ⟨y', hy', rfl⟩ | hy'
      · have := hlow y' hy'
        omega
      · exact hy'.2
    by_cases hxlo : x < h + s <;> by_cases hylo : y < h + s
    · obtain ⟨i, hi, rfl⟩ := upAt_covers h s hs f x hx hxlo
      obtain ⟨j, hj, rfl⟩ := upAt_covers h s hs f y hy hylo
      rw [hall i hi, hall j hj] at heq
      rw [heq]
    · exact False.elim ((not_le_of_gt (hglow x hxlo)) (heq ▸ hghigh y (by omega) hymax))
    · exact False.elim ((not_le_of_gt (hglow y hylo)) (heq.symm ▸ hghigh x (by omega) hxmax))
    · exact hginj ⟨by omega, hxmax⟩ ⟨by omega, hymax⟩ heq

/-- With two upward crossings, the dense half of the first image is already
full, so the second letter must be identity there. -/
theorem up_up_iff (h s : Nat) (hs : s ≤ h) (f g : Nat → Nat)
    (hlow : ∀ x < h - s, f x < h) (hf : StrictMonoOn f (Iio (h - s)))
    (hg : Monotone g) (hglow : ∀ y < h - s, g y < h)
    (hghigh : ∀ y, h - s ≤ y → y < 2 * h → h ≤ g y ∧ g y < 2 * h)
    (hginj : InjOn g (Iio (h - s))) :
    InjOn g (upImage h s f) ↔
      (∀ x < h - s, f x = x) ∧ (∀ y, h ≤ y → y < 2 * h → g y = y) := by
  constructor
  · intro hinj
    let G := fun y => g (h + y) - h
    have hm : Monotone G := by
      intro a b hab
      exact Nat.sub_le_sub_right (hg (Nat.add_le_add_left hab h)) h
    have hb (y : Nat) (hy : y < h) : G y < h := by
      have ht := (hghigh (h + y) (by omega) (by omega)).2
      dsimp [G]
      omega
    have hGinj : InjOn G (Iio h) := by
      intro a ha b hb' he
      change a < h at ha
      change b < h at hb'
      have ha' := (hghigh (h + a) (by omega) (by omega)).1
      have hb'' := (hghigh (h + b) (by omega) (by omega)).1
      have eq : g (h + a) = g (h + b) := by
        dsimp [G] at he
        omega
      have hea : h + a ∈ upImage h s f := Or.inr ⟨by omega, by omega⟩
      have heb : h + b ∈ upImage h s f := Or.inr ⟨by omega, by omega⟩
      have harg := hinj hea heb eq
      omega
    have hupper (y : Nat) (hyl : h ≤ y) (hyu : y < 2 * h) : g y = y := by
      have he := interval_eq_id h G (hm.monotoneOn _) hGinj hb (y - h) (by omega)
      have hlo := (hghigh y (by omega) hyu).1
      dsimp [G] at he
      rw [show h + (y - h) = y by omega] at he
      omega
    refine ⟨?_, hupper⟩
    have hfbound (x : Nat) (hx : x < h - s) : f x < h - s := by
      by_contra! hn
      have hx' := hlow x hx
      have hhigh := hghigh (f x) hn (by omega)
      have hfix := hupper (g (f x)) hhigh.1 hhigh.2
      have he := hinj (Or.inl ⟨x, hx, rfl⟩) (Or.inr hhigh) hfix.symm
      omega
    intro x hx
    exact interval_eq_id (h - s) f hf.monotoneOn hf.injOn hfbound x hx
  · rintro ⟨hfirst, hupper⟩ x hx y hy heq
    rcases hx with ⟨a, ha, rfl⟩ | hx <;> rcases hy with ⟨b, hb, rfl⟩ | hy
    · simp only [hfirst _ ha, hfirst _ hb] at heq ⊢
      exact hginj ha hb heq
    · rw [hfirst _ ha, hupper _ hy.1 hy.2] at heq
      exact False.elim ((not_le_of_gt (hglow _ ha)) (heq ▸ hy.1))
    · rw [hfirst _ hb, hupper _ hx.1 hx.2] at heq
      exact False.elim ((not_le_of_gt (hglow _ hb)) (heq.symm ▸ hx.1))
    · simpa only [hupper _ hx.1 hx.2, hupper _ hy.1 hy.2] using heq

#print axioms up_down_iff
#print axioms up_up_iff

end PEqualNP.Research.MaximalRankCompatibility
