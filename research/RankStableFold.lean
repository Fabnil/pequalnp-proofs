import Mathlib

namespace PEqualNP.Research.RankStableFold

theorem image_kernel_of_rank_stable_involution {S A : Type*}
    [Fintype A] [DecidableEq A] (shift : S → S) (hShift : Function.Involutive shift)
    (transition : S → A → A)
    (hRank : ∀ s, (Finset.univ.image (transition (shift s) ∘ transition s)).card =
      (Finset.univ.image (transition s)).card) (s : S) :
    Finset.univ.image (transition (shift s) ∘ transition s) =
        Finset.univ.image (transition (shift s)) ∧
      ∀ x y, transition (shift s) (transition s x) = transition (shift s) (transition s y)
        ↔ transition s x = transition s y := by
  have subsetImage (u : S) :
      Finset.univ.image (transition (shift u) ∘ transition u) ⊆
        Finset.univ.image (transition (shift u)) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact Finset.mem_image.mpr ⟨transition u x, Finset.mem_univ _, rfl⟩
  have reverseCard : (Finset.univ.image (transition (shift s))).card ≤
      (Finset.univ.image (transition s)).card := by
    have h := Finset.card_le_card (subsetImage (shift s))
    rw [hRank, hShift] at h
    exact h
  constructor
  · exact Finset.eq_of_subset_of_card_le (subsetImage s) (by simpa only [hRank] using reverseCard)
  · have injective :
        Set.InjOn (transition (shift s)) (Finset.univ.image (transition s) : Finset A) := by
      apply Finset.injOn_of_card_image_eq
      rw [Finset.image_image, hRank]
    intro x y
    exact ⟨fun h => injective (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩) h, congrArg _⟩

theorem monotone_eq_of_image_eq_of_kernel_eq {A B : Type*}
    [LinearOrder A] [LinearOrder B] [Finite A]
    {f g : A → B} (hf : Monotone f) (hg : Monotone g)
    (imageEq : Set.range f = Set.range g)
    (kernelEq : ∀ x y, f x = f y ↔ g x = g y) : f = g := by
  classical
  let forward : Set.range f → Set.range f :=
    fun b => ⟨g b.property.choose, imageEq.ge (Set.mem_range_self _)⟩
  have forward_eval (a : A) : (forward ⟨f a, Set.mem_range_self a⟩).val = g a := by
    exact (kernelEq _ _).mp (Set.mem_range_self (f := f) a).choose_spec
  have strict : StrictMono forward := by
    intro u v h
    obtain ⟨a, ha⟩ := u.property
    obtain ⟨b, hb⟩ := v.property
    have huv : u = ⟨f a, Set.mem_range_self a⟩ := Subtype.ext ha.symm
    have hvv : v = ⟨f b, Set.mem_range_self b⟩ := Subtype.ext hb.symm
    subst u
    subst v
    change f a < f b at h
    change (forward _).val < (forward _).val
    rw [forward_eval, forward_eval]
    exact lt_of_le_of_ne (hg (le_of_lt (hf.reflect_lt h)))
      (fun eq => h.ne ((kernelEq _ _).mpr eq))
  have equal := strict.eq_id
  funext a
  have ha := congrArg Subtype.val (congrFun equal ⟨f a, Set.mem_range_self a⟩)
  rw [forward_eval] at ha
  exact ha.symm

end PEqualNP.Research.RankStableFold

#print axioms PEqualNP.Research.RankStableFold.image_kernel_of_rank_stable_involution
#print axioms PEqualNP.Research.RankStableFold.monotone_eq_of_image_eq_of_kernel_eq
