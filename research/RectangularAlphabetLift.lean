import Mathlib

namespace RectangularAlphabetLift

def lift (g d : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < g then
    if d = g then x else if x < d then x + 1 else g + f 0
  else g + f (x - g)

@[simp] theorem lift_core (g d : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    lift g d f (g + x) = g + f x := by simp [lift, show ¬ g + x < g by omega]

theorem lift_mono (g d : ℕ) (f : ℕ → ℕ) (mono : Monotone f) : Monotone (lift g d f) := by
  intro x y ord
  by_cases hx : x < g
  · by_cases hy : y < g
    · simp only [lift, hx, hy, ite_true]
      by_cases same : d = g
      · simpa [same] using ord
      · by_cases xsub : x < d <;> by_cases ysub : y < d <;>
          simp only [same, ite_false, xsub, ysub, ite_true] <;> omega
    · simp only [lift, hx, hy, ite_true, ite_false]
      split
      · omega
      · split
        · omega
        · exact Nat.add_le_add_left (mono (Nat.zero_le _)) _
  · have hy : ¬ y < g := by omega
    simpa only [lift, hx, hy, ite_false] using Nat.add_le_add_left (mono (show x - g ≤ y - g by omega)) g

def boundedImage (n : ℕ) (f : ℕ → ℕ) : Finset ℕ := (Finset.range n).image f

def auxiliaryImage (g d : ℕ) : Finset ℕ :=
  if d = g then Finset.range g else Finset.Icc 1 d

def coreImage (g : ℕ) (f : ℕ → ℕ) : Finset ℕ :=
  (Finset.range (g + 1)).image fun x => g + f x

theorem image_lift (g d : ℕ) (f : ℕ → ℕ) (bound : d ≤ g) :
    boundedImage (g + (g + 1)) (lift g d f) = auxiliaryImage g d ∪ coreImage g f := by
  ext y
  simp only [boundedImage, coreImage, Finset.mem_image, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hg : x < g
    · by_cases he : d = g
      · left
        simp [lift, auxiliaryImage, hg, he]
      · by_cases hd : x < d
        · left
          simp [lift, auxiliaryImage, hg, he, hd]
        · exact Or.inr ⟨0, by omega, by simp [lift, hg, he, hd]⟩
    · refine Or.inr ⟨x - g, by omega, ?_⟩
      simp [lift, hg]
  · rintro (aux | ⟨x, hx, rfl⟩)
    · by_cases he : d = g
      · have hg : y < g := by simpa [auxiliaryImage, he] using aux
        exact ⟨y, by omega, by simp [lift, hg, he]⟩
      · have interval : 1 ≤ y ∧ y ≤ d := by simpa [auxiliaryImage, he] using aux
        have hg : y - 1 < g := by omega
        have hd : y - 1 < d := by omega
        refine ⟨y - 1, by omega, ?_⟩
        simp [lift, hg, he, hd, Nat.sub_add_cancel interval.1]
    · exact ⟨g + x, by omega, lift_core g d f x⟩

theorem lifted_rank (g d : ℕ) (f : ℕ → ℕ) (bound : d ≤ g)
    (rank : (boundedImage (g + 1) f).card + d = g + 1) :
    (boundedImage (g + (g + 1)) (lift g d f)).card = g + 1 := by
  rw [image_lift g d f bound, Finset.card_union_of_disjoint]
  · have ca : (auxiliaryImage g d).card = d := by
      by_cases he : d = g <;> simp [auxiliaryImage, he]
    have cc : (coreImage g f).card = (boundedImage (g + 1) f).card := by
      have image : coreImage g f = (boundedImage (g + 1) f).image (g + ·) := by
        simp [coreImage, boundedImage, Finset.image_image, Function.comp_def]
      rw [image, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    omega
  · apply Finset.disjoint_left.mpr
    intro x ha hc
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hc
    by_cases he : d = g
    · simp [auxiliaryImage, he] at ha
    · simp [auxiliaryImage, he] at ha
      omega

theorem reset_image (g : ℕ) (positive : 0 < g) :
    boundedImage (g + (g + 1)) (lift g 0 id) = coreImage g id := by
  rw [image_lift g 0 id (by omega)]
  simp [auxiliaryImage, show 0 ≠ g by omega]

theorem omits_zero (g d : ℕ) (f : ℕ → ℕ) (positive : 0 < g) (proper : d ≠ g) (x : ℕ) :
    lift g d f x ≠ 0 := by
  by_cases hx : x < g <;> by_cases hd : x < d <;> simp [lift, hx, proper, hd] <;> omega

theorem private_output (g d : ℕ) (f : ℕ → ℕ) (positive : 0 < d) (bound : d ≤ g) :
    ∀ x, lift g d f x = lift g d f 0 → x = 0 := by
  intro x he
  have gPos : 0 < g := by omega
  by_cases same : d = g
  · by_cases hx : x < g <;> simp [lift, gPos, hx, same] at he <;> omega
  · by_cases hx : x < g <;> by_cases hd : x < d <;>
      simp [lift, gPos, positive, same, hx, hd] at he <;> omega

theorem lift_stays_in_range (g d : ℕ) (f : ℕ → ℕ) (bound : d ≤ g)
    (within : ∀ x ≤ g, f x ≤ g) {x : ℕ} (hx : x < g + (g + 1)) :
    lift g d f x < g + (g + 1) := by
  have wf0 := within 0 (Nat.zero_le g)
  have wfX := within (x - g) (by omega)
  by_cases hg : x < g <;> by_cases he : d = g <;> by_cases hd : x < d <;>
    simp [lift, hg, he, hd] <;> omega

theorem incompatible_to_positive_defect (g d e : ℕ) (f k : ℕ → ℕ)
    (dBound : d ≤ g) (eBound : e ≤ g) (nonconstant : d ≠ g) (positive : 0 < e)
    (within : ∀ x ≤ g, f x ≤ g) (targetRank : (boundedImage (g + 1) k).card + e = g + 1) :
    (boundedImage (g + (g + 1)) (lift g e k ∘ lift g d f)).card < g + 1 := by
  refine lt_of_lt_of_eq (Finset.card_lt_card ?_) (lifted_rank g e k eBound targetRank)
  have subset : boundedImage (g + (g + 1)) (lift g e k ∘ lift g d f) ⊆
      boundedImage (g + (g + 1)) (lift g e k) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨lift g d f q, ?_, rfl⟩
    exact Finset.mem_range.mpr (lift_stays_in_range g d f dBound within (Finset.mem_range.mp hq))
  apply Finset.ssubset_iff_subset_ne.mpr ⟨subset, ?_⟩
  intro eq
  have hpos : 0 < g + (g + 1) := by omega
  have mem : lift g e k 0 ∈ boundedImage (g + (g + 1)) (lift g e k) :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hpos, rfl⟩
  rw [← eq] at mem
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp mem
  exact omits_zero g d f (by omega) nonconstant q (private_output g e k positive eBound _ hq)

def run (steps : List (ℕ → ℕ)) (x : ℕ) : ℕ := steps.foldl (fun q step => step q) x

theorem run_lifted_core (g : ℕ) (word : List (ℕ × (ℕ → ℕ))) (x : ℕ) :
    run (word.map fun step => lift g step.1 step.2) (g + x) =
      g + run (word.map Prod.snd) x := by
  induction word generalizing x with
  | nil => rfl
  | cons step word ih =>
    change run (word.map fun item => lift g item.1 item.2) (lift g step.1 step.2 (g + x)) = _
    rw [lift_core, ih]
    rfl

namespace FourState

abbrev State := Fin 4

def eval : Bool → State → State
  | false => ![0, 0, 1, 3]
  | true => ![1, 2, 3, 3]

def rank (f : State → State) : ℕ := (Finset.univ.image f).card

theorem rank_three (letter : Bool) : rank (eval letter) = 3 := by cases letter <;> decide

theorem compatible_bipartite (left right : Bool) :
    rank (eval right ∘ eval left) = 3 ↔ left ≠ right := by
  cases left <;> cases right <;> decide

def run (word : List Bool) (x : State) : State := word.foldl (fun q letter => eval letter q) x

theorem entry_image :
    (Finset.univ : Finset State).image (run [false, true, true, false]) = {1, 3} := by decide

theorem reset_to_top (x : State) :
    run ([false, true, true, false] ++ [true, true, false, false]) x = 3 := by
  fin_cases x <;> decide

end FourState
end RectangularAlphabetLift
