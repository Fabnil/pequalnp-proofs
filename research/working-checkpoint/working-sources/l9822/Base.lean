import PEqualNP.Defs
import PEqualNP.Outside.L_meta_10788
import PEqualNP.Outside.L_meta_10832

namespace PEqualNP.Outside.L_meta_9822

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_10788.L11022RestrictSupport
open CircuitHelpers CircuitHelpers.Readers CircuitHelpers.PermInputs

def target (x : Fin 10 → Bool) : Bool :=
  (x 1 && x 2) || (x 3 && x 4) || (x 0 && x 4) || (x 0 && x 5) ||
  (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 8) || (x 4 && x 9) ||
  (x 5 && x 7) || (x 7 && x 9) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 8)

def pinned (v : Fin 10) (b : Bool) (x : Fin 10 → Bool) : Bool :=
  target (Function.update x v b)

def pairInputs : Finset (Fin 10) := {1, 2}

def donor (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 4) || (x 1 && x 5) || (x 0 && x 6) || (x 1 && x 6) ||
  (x 2 && x 6) || (x 0 && x 7) || (x 3 && x 7) || (x 5 && x 7) ||
  (x 1 && x 8) || (x 3 && x 8) || (x 4 && x 8)

private def order1 : Fin 10 → Fin 9 := ![4, 0, 2, 3, 8, 0, 5, 6, 7, 1]
private def order2 : Fin 10 → Fin 9 := ![3, 2, 0, 4, 8, 7, 6, 5, 0, 1]

set_option maxRecDepth 26000 in
private theorem pin1_eq : (fun x : Fin 9 → Bool => pinned 1 false (x ∘ order1)) = donor := by
  funext x
  revert x
  decide +kernel

set_option maxRecDepth 26000 in
private theorem pin2_eq : (fun x : Fin 9 → Bool => pinned 2 false (x ∘ order2)) = donor := by
  funext x
  revert x
  decide +kernel

theorem zero_lower (p : Fin 10) (hp : p ∈ pairInputs) {s : ℕ}
    (fit : HasCircuitSize 10 (pinned p false) s) : 15 ≤ s := by
  rcases (show p = 1 ∨ p = 2 by simpa [pairInputs] using hp) with rfl | rfl
  · have h := relabel_size order1 _ s fit
    rw [pin1_eq] at h
    exact PEqualNP.Outside.L_meta_10832 s h
  · have h := relabel_size order2 _ s fit
    rw [pin2_eq] at h
    exact PEqualNP.Outside.L_meta_10832 s h

private def neighbors : Fin 10 → Fin 10 := ![4, 2, 1, 4, 3, 0, 1, 2, 3, 4]

set_option maxRecDepth 13000 in
theorem essential (p : Fin 10) : Dep target p := by
  refine ⟨fun j => decide (j = neighbors p), ?_⟩
  revert p
  decide +kernel

theorem nonconstant_cofactor (p : Fin 10) (b : Bool) :
    ∃ x y : Fin 10 → Bool, pinned p b x ≠ pinned p b y := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  revert p b
  decide +kernel

theorem no_three {gs : List Gate}
    (size : gs.length ≤ 17) (p : Fin 10) (hp : p ∈ pairInputs) :
    ¬ Drop target p false 3 gs.length := by
  rintro ⟨k, saved, fit⟩
  have bound := zero_lower p hp fit
  omega

theorem lower_sixteen {s : ℕ} (fit : HasCircuitSize 10 target s) : 16 ≤ s := by
  obtain ⟨gs, out, least, size⟩ := exists_least 10 target s (dep_nc (essential 1)) fit
  obtain ⟨p, read⟩ := least.dep_read 1 (essential 1) (nonconstant_cofactor 1)
  have saves := least.save 1 false (nonconstant_cofactor 1 false) {p} (by
    intro q hq
    obtain rfl : q = p := Finset.mem_singleton.mp hq
    exact rc_input false read)
  obtain ⟨k, saved, smaller⟩ := saves
  have bound := zero_lower 1 (by decide) smaller
  simp at saved
  omega

theorem sole_or_at_sixteen {gs : List Gate} {out : ℕ} (least : Least 10 target gs out)
    (size : gs.length ≤ 16) (p : Fin 10) (hp : p ∈ pairInputs) :
    ∃ j g a, gs[j]? = some g ∧ g.op = .or ∧ a ≠ p.val ∧
      (g.inputs = [p.val, a] ∨ g.inputs = [a, p.val]) ∧
      ∀ r, Reads gs r p → r = j := by
  have cannot : ¬ Drop target p false 2 gs.length := by
    rintro ⟨k, saved, cut⟩
    have bound := zero_lower p hp cut
    omega
  have nc := nonconstant_cofactor p false
  obtain ⟨j, g, atJ, raw⟩ := least.dep_read p (essential p) (nonconstant_cofactor p)
  have read : Reads gs j p := ⟨g, atJ, raw⟩
  have unique (r : ℕ) (hr : Reads gs r p) : r = j := by
    by_contra ne
    exact cannot (least.save2 p false nc r j ne (rc_input false hr) (rc_input false read))
  have gateOr : g.op = .or := by
    by_contra notOr
    have annihilate : g.op = .not ∨ false = fixBit g := by
      rcases least.hcl j g atJ with ⟨op, _⟩ | ⟨op, _⟩
      · exact Or.inl op
      · rcases op with op | op
        · exact Or.inr (by simp [op, fixBit])
        · exact (notOr op).elim
    have con := isC_reader least.hcl p j g atJ raw false annihilate
    obtain ⟨k, later, _, pays⟩ := least.next p false nc j (reads_len read) con
    exact cannot (least.save2 p false nc j k (ne_of_lt later) (rc_input false read) pays)
  rcases gate_cases gs least.hcl j g atJ p.val raw with neg | ⟨a, ports, formula⟩
  · rw [gateOr] at neg
    cases neg.1
  · refine ⟨j, g, a, atJ, gateOr, ?_, ports, unique⟩
    intro eq
    apply least.no_alias (dep_nc (essential p)) j (reads_len read) p.val (by have := p.isLt; omega)
    intro x
    rcases formula with andGate | orGate
    · rw [gateOr] at andGate
      cases andGate.1
    · simpa [eq] using orGate.2 x

end PEqualNP.Outside.L_meta_9822
