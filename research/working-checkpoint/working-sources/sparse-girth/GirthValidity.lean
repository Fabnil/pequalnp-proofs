import GirthFlags

namespace PEqualNP.SparseGirth

open PEqualNP.Outside.L_meta_61145

variable {h s n p : Nat} {E : Fin p → Fin 3 → Fin n}

theorem girth_board_properties (hs : 0 < s) (K : Switch h s) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let B := boardOf (encodeEmb (E := E) hs K)
    B.card = (6*s+1)*p ∧ NoShort h B ∧
    (∀ t ∈ B, ∀ i, t i < n+3*s*p) ∧
    ∀ i j, (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 3 := by
  classical
  let emb := encodeEmb (E := E) hs K
  let M := concreteCover (E := E) hs K
  refine ⟨board_card emb,encoded_noShort hs K,?_,?_⟩
  · intro t ht i
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ht
    exact M.bounded a i
  · intro i j
    unfold boardOf
    rw [map_tagCount]
    have bound := abstract_degrees M hs i j
    by_cases old : j < n <;> simpa [old] using bound

theorem lifted_read (hs : 0 < s) (K : Switch h s) (R : Finset (Fin p))
    (mode : Mode E) :
    readBoard n p (lifted hs K R mode) = R :=
  (read_map (encodeEmb hs K) (fun _ => rfl) (taggedMix K R mode)).trans
    (mix_read K R mode)

theorem lifted_board_valid (hs : 0 < s) (K : Switch h s) {x : Menu n}
    {R : Finset (Fin p)} {mode : Mode E} (route : RouteValid E x R mode) :
    BoardValid (3*s*p) x (lifted hs K R mode) := by
  apply (tagValid_map (encodeEmb hs K) x (taggedMix K R mode)).mpr
  apply valid_of_route (concreteCover hs K) hs _ (mix_part K R mode)
  rw [mix_read]
  exact route


end PEqualNP.SparseGirth
