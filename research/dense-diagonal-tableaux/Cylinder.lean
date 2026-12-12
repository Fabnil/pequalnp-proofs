import Mathlib

namespace PEqualNP.DenseTableauDiagonal

/-- The inputs assigned to the machine with index `code`. -/
def cylinder (code : ℕ) (word : List Bool) : Prop :=
  ∃ tail : List Bool, word = List.replicate code true ++ false :: tail

theorem large_on_cylinder {L tester small : List Bool → Prop} {code n : ℕ}
    (sound : ∀ x, tester x → L x)
    (coversSmall : ∀ x, small x → tester x)
    (flip : ∀ x, x.length = n → cylinder code x → (L x ↔ ¬ tester x))
    {word : List Bool} (hlen : word.length = n) (hcyl : cylinder code word) :
    L word ∧ ¬ small word := by
  have hflip := flip word hlen hcyl
  have hfalse : ¬ tester word := fun h => hflip.mp (sound word h) h
  exact ⟨hflip.mpr hfalse, fun h => hfalse (coversSmall word h)⟩

private def pad {n code : ℕ} (room : code + 1 ≤ n)
    (tail : Fin (n - (code + 1)) → Bool) : Fin n → Bool :=
  fun j => (List.replicate code true ++ false :: List.ofFn tail).get ⟨j, by
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_ofFn]
    omega⟩

private theorem ofFn_pad {n code : ℕ} (room : code + 1 ≤ n)
    (tail : Fin (n - (code + 1)) → Bool) :
    List.ofFn (pad room tail) = List.replicate code true ++ false :: List.ofFn tail := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_replicate, List.length_cons]
    omega
  · intro j hj hk
    simp [pad]

private theorem pad_injective {n code : ℕ} (room : code + 1 ≤ n) :
    Function.Injective (pad room) := by
  intro a b h
  have hlist := congrArg List.ofFn h
  rw [ofFn_pad, ofFn_pad] at hlist
  have htail : List.ofFn a = List.ofFn b :=
    (List.cons.inj (List.append_cancel_left hlist)).2
  exact List.ofFn_injective htail

open Classical in
/-- Soundness and a lengthwise diagonal force hard accepting inputs of positive density. -/
theorem hard_accepting_count {L tester small : List Bool → Prop} (code n : ℕ)
    (room : code + 1 ≤ n)
    (sound : ∀ x, tester x → L x)
    (coversSmall : ∀ x, small x → tester x)
    (flip : ∀ x, x.length = n → cylinder code x → (L x ↔ ¬ tester x)) :
    2 ^ (n - (code + 1)) ≤
      ((Finset.univ : Finset (Fin n → Bool)).filter
        (fun bits => L (List.ofFn bits) ∧ ¬ small (List.ofFn bits))).card := by
  classical
  let inside := (Finset.univ : Finset (Fin (n - (code + 1)) → Bool)).image (pad room)
  have hsize : inside.card = 2 ^ (n - (code + 1)) := by
    rw [Finset.card_image_of_injective _ (pad_injective room)]
    simp
  rw [← hsize]
  apply Finset.card_le_card
  intro bits hbits
  obtain ⟨tail, _, rfl⟩ := Finset.mem_image.mp hbits
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, large_on_cylinder sound coversSmall flip (List.length_ofFn) ?_⟩
  exact ⟨List.ofFn tail, ofFn_pad room tail⟩

end PEqualNP.DenseTableauDiagonal
