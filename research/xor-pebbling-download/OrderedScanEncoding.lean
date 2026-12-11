import Mathlib

namespace OrderedScanEncoding

def setBit (q : Fin 4) : Fin 4 := if q.val < 2 then 1 else 3

def clearBit (q : Fin 4) : Fin 4 := if q = 1 then 0 else q

/-- A coordinate that responds locally to both scans agrees on zero and one. -/
theorem coordinate_agrees_at_zero_and_one :
    ∀ (h : Fin 4 → Bool) (afterSet afterClear : Bool → Bool),
      (∀ q, h (setBit q) = afterSet (h q)) →
      (∀ q, h (clearBit q) = afterClear (h q)) →
      h 0 = h 1 := by
  decide

/-- The two scan updates cannot both act independently on the coordinates
of the same injective Boolean state representation. -/
theorem no_common_coordinatewise_encoding {I : Type*} (encode : Fin 4 → I → Bool)
    (injective : Function.Injective encode)
    (afterSet : ∀ i, ∃ f : Bool → Bool, ∀ q, encode (setBit q) i = f (encode q i))
    (afterClear : ∀ i, ∃ f : Bool → Bool, ∀ q, encode (clearBit q) i = f (encode q i)) :
    False := by
  have same : encode 0 = encode 1 := by
    funext i
    obtain ⟨setUpdate, setComputes⟩ := afterSet i
    obtain ⟨clearUpdate, clearComputes⟩ := afterClear i
    exact coordinate_agrees_at_zero_and_one (fun q => encode q i) setUpdate clearUpdate
      setComputes clearComputes
  exact (by decide : (0 : Fin 4) ≠ 1) (injective same)

end OrderedScanEncoding
