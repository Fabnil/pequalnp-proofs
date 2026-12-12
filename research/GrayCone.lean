import Mathlib

namespace PEqualNP.Research.GrayCone

def parity : List Bool → Bool
  | [] => false
  | b :: rest => xor b (parity rest)

def gray : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (gray n).map (false :: ·) ++ (gray n).reverse.map (true :: ·)

def pair (outer : List Bool) : List (List Bool) :=
  [outer ++ [parity outer], outer ++ [!parity outer]]

private theorem parity_snoc (w : List Bool) (b : Bool) :
    parity (w ++ [b]) = xor (parity w) b := by
  induction w with
  | nil => cases b <;> rfl
  | cons a w ih =>
    simp only [List.cons_append, parity, ih]
    cases a <;> cases parity w <;> cases b <;> rfl

private theorem pair_false (w : List Bool) :
    pair (false :: w) = (pair w).map (false :: ·) := by
  cases h : parity w <;> simp [pair, parity, h]

private theorem pair_true (w : List Bool) :
    pair (true :: w) = (pair w).reverse.map (true :: ·) := by
  cases h : parity w <;> simp [pair, parity, h]

/-- The least coordinate of the Gray word runs in pairs, reversing with outer parity. -/
theorem gray_pairs (n : ℕ) : gray (n+1) = (gray n).flatMap pair := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      gray (n+2) = (gray (n+1)).map (false :: ·) ++
          (gray (n+1)).reverse.map (true :: ·) := rfl
      _ = ((gray n).flatMap pair).map (false :: ·) ++
          ((gray n).flatMap pair).reverse.map (true :: ·) := by rw [ih]
      _ = (gray (n+1)).flatMap pair := by
        simp only [gray, List.flatMap_append, List.flatMap_map, List.map_flatMap,
          List.reverse_flatMap, Function.comp_apply, pair_false, pair_true]

def evenOdd : ℕ → List Bool
  | 0 => []
  | n+1 => false :: true :: evenOdd n

def admitted : List Bool → List Bool → Bool
  | [], [] => true
  | keep :: ks, bit :: bs => (keep || !bit) && admitted ks bs
  | _, _ => false

def project : List Bool → List Bool → List Bool
  | keep :: ks, bit :: bs =>
      if keep then bit :: project ks bs else project ks bs
  | _, _ => []

/-- Freezing any set of coordinates to zero leaves the reflected Gray order
on the remaining coordinates. -/
theorem gray_freezes (keep : List Bool) :
    ((gray keep.length).filter (admitted keep)).map (project keep) =
      gray (keep.filter id).length := by
  induction keep with
  | nil => rfl
  | cons b rest ih =>
    cases b <;>
      simp [gray, admitted, project, List.filter_append, List.filter_map,
        List.map_append, List.map_map, List.filter_reverse, List.map_reverse,
        Function.comp_def, ih]
    have prepend (b : Bool) :
        ((gray rest.length).filter (admitted rest)).map (fun w => b :: project rest w) =
          (gray (rest.filter id).length).map (b :: ·) := by
      rw [← ih, List.map_map]
      rfl
    rw [prepend false, prepend true]

private theorem filter_pairs (p : List Bool → Bool) (outer : List (List Bool)) :
    (((outer.flatMap pair).filter fun face => p face.dropLast).map parity) =
      evenOdd ((outer.filter p).length) := by
  induction outer with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, ih]
    cases h : p w <;> cases k : parity w <;>
      simp [pair, parity_snoc, h, k, evenOdd]

/-- A cone predicate can keep or discard either whole pair using only higher coordinates. -/
theorem gray_cone_parities (p : List Bool → Bool) (n : ℕ) :
    (((gray (n+1)).filter fun face => p face.dropLast).map parity) =
      evenOdd (((gray n).filter p).length) := by
  rw [gray_pairs, filter_pairs]

end PEqualNP.Research.GrayCone

#print axioms PEqualNP.Research.GrayCone.gray_pairs
#print axioms PEqualNP.Research.GrayCone.gray_freezes
#print axioms PEqualNP.Research.GrayCone.gray_cone_parities
