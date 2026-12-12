import Mathlib

namespace PEqualNP.Research.OrderedThresholdDual

/-- Least source state whose image is at or above the target threshold.
The extra top state guarantees that every threshold has a preimage above it. -/
def inverseThreshold {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (top : f (Fin.last m) = Fin.last n) (y : Fin (n + 1)) : Fin (m + 1) :=
  (Finset.univ.filter fun i => y ≤ f i).min'
    ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [top] using Fin.le_last y⟩⟩

theorem inverseThreshold_gc {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (mono : Monotone f) (top : f (Fin.last m) = Fin.last n) :
    GaloisConnection (inverseThreshold f top) f := by
  intro y x
  constructor
  · intro h
    have mem : inverseThreshold f top y ∈ Finset.univ.filter (fun i => y ≤ f i) :=
      Finset.min'_mem _ _
    exact (Finset.mem_filter.mp mem).2.trans (mono h)
  · intro h
    exact Finset.min'_le (Finset.univ.filter fun i => y ≤ f i) x
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- Reversing the word of threshold maps is the threshold map of the product. -/
theorem inverseThreshold_comp {l m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (g : Fin (l + 1) → Fin (m + 1))
    (hf : Monotone f) (hg : Monotone g)
    (ftop : f (Fin.last m) = Fin.last n) (gtop : g (Fin.last l) = Fin.last m) :
    inverseThreshold (f ∘ g) (show f (g (Fin.last l)) = Fin.last n by rw [gtop, ftop]) =
      inverseThreshold g gtop ∘ inverseThreshold f ftop := by
  funext y
  let ctop : f (g (Fin.last l)) = Fin.last n := by rw [gtop, ftop]
  let a := inverseThreshold (f ∘ g) ctop
  let b := inverseThreshold g gtop ∘ inverseThreshold f ftop
  have ha : GaloisConnection a (f ∘ g) := inverseThreshold_gc _ (hf.comp hg) ctop
  have hb : GaloisConnection b (f ∘ g) := by
    intro y x
    exact (inverseThreshold_gc g hg gtop _ _).trans (inverseThreshold_gc f hf ftop _ _)
  change a y = b y
  exact le_antisymm ((ha y (b y)).mpr (hb.le_u_l _)) ((hb y (a y)).mpr (ha.le_u_l _))

/-- An adjoint pair has equally many images, via the two maps restricted to
those images. For finite chains with an extra sink this preserves defect. -/
theorem card_range_eq_of_gc {α β : Type*} [PartialOrder α] [PartialOrder β]
    {g : β → α} {f : α → β} (h : GaloisConnection g f) :
    Nat.card (Set.range f) = Nat.card (Set.range g) := by
  let e : Set.range f ≃ Set.range g :=
    { toFun := fun y => ⟨g y, Set.mem_range_self y.val⟩
      invFun := fun x => ⟨f x, Set.mem_range_self x.val⟩
      left_inv := by
        rintro ⟨y, x, rfl⟩
        exact Subtype.ext (h.u_l_u_eq_u x)
      right_inv := by
        rintro ⟨x, y, rfl⟩
        exact Subtype.ext (h.l_u_l_eq_l y) }
  exact Nat.card_congr e

/-- For nested subsets of a finite support, a granular volume bound limits
how many different predicates can appear. -/
theorem card_range_le_of_nested_granular {X I : Type*} [Finite X] [LinearOrder I]
    (P : I → Set X) (nested : Monotone P) {a k : ℕ}
    (granular : ∀ i, ∃ c ≤ k, (P i).ncard = a * c) :
    Nat.card (Set.range P) ≤ k + 1 := by
  classical
  have volume (S : Set.range P) : ∃ c ≤ k, S.val.ncard = a * c := by
    obtain ⟨i, hi⟩ := S.property
    simpa only [← hi] using granular i
  let encode (S : Set.range P) : Fin (k + 1) :=
    ⟨Classical.choose (volume S), Nat.lt_succ_of_le (Classical.choose_spec (volume S)).1⟩
  have injective : Function.Injective encode := by
    intro S T same
    have codes : Classical.choose (volume S) = Classical.choose (volume T) :=
      congrArg Fin.val same
    have cards : S.val.ncard = T.val.ncard := by
      rw [(Classical.choose_spec (volume S)).2, (Classical.choose_spec (volume T)).2, codes]
    apply Subtype.ext
    obtain ⟨i, hi⟩ := S.property
    obtain ⟨j, hj⟩ := T.property
    rcases le_total i j with order | order
    · exact Set.eq_of_subset_of_ncard_le (hi ▸ hj ▸ nested order) cards.ge
    · exact (Set.eq_of_subset_of_ncard_le (hi ▸ hj ▸ nested order) cards.le).symm
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective encode injective

end PEqualNP.Research.OrderedThresholdDual

#print axioms PEqualNP.Research.OrderedThresholdDual.inverseThreshold_gc
#print axioms PEqualNP.Research.OrderedThresholdDual.inverseThreshold_comp
#print axioms PEqualNP.Research.OrderedThresholdDual.card_range_eq_of_gc
#print axioms PEqualNP.Research.OrderedThresholdDual.card_range_le_of_nested_granular
