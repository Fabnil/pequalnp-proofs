import Mathlib
import PEqualNP.Defs.ProofComplexity

namespace PairedPhasePromises

open PEqualNP.ProofComplexity

inductive Port where
  | source | target | first | second
  deriving DecidableEq

def gate (active : Bool) : Set (Clause Port) :=
  { {(Port.source, false), (Port.first, true)},
    {(Port.second, active), (Port.target, true)} }

def gateAssignment (source target x y : Bool) : Port → Bool
  | .source => source
  | .target => target
  | .first => x
  | .second => y

private theorem sat_gate_iff (active source target x y : Bool) :
    Satisfies (gateAssignment source target x y) (gate active) ↔
      (source = false ∨ x = true) ∧ (y = active ∨ target = true) := by
  simp [Satisfies, gate, ClauseSat, gateAssignment, or_and_right, exists_or, or_imp, forall_and]

/-- A private switch implements one implication at its activating parity. -/
theorem activated_edge (active parity source target : Bool) :
    (∃ x y : Bool, (x ^^ y) = parity ∧
      Satisfies (gateAssignment source target x y) (gate active)) ↔
      (parity = active → source = false ∨ target = true) := by
  simp only [sat_gate_iff]
  cases active <;> cases parity <;> cases source <;> cases target <;> decide

/-- Agreement on a partial specification of a Boolean tuple. -/
def Agrees {ι : Type*} (word tuple : ι → Bool) (positions : Finset ι) : Prop :=
  ∀ i ∈ positions, word i = tuple i

private theorem agrees_erase_extend {ι : Type*} [DecidableEq ι]
    {word tuple : ι → Bool} {positions : Finset ι} {i : ι}
    (h : Agrees word tuple (positions.erase i)) (hi : word i = tuple i) :
    Agrees word tuple positions := by
  intro j hj
  by_cases hij : j = i
  · simpa [hij] using hi
  · exact h j (Finset.mem_erase.mpr ⟨hij, hj⟩)

private theorem bool_ne_eq_not (a b : Bool) (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- Pinning coordinates of a non-box relation exposes two mutually exclusive
activating coordinate values, each obtained in a legal tuple. -/
theorem nonbox_has_exclusive_activations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (relation : Set (ι → Bool)) (tuple : ι → Bool) (hne : relation.Nonempty)
    (houtside : tuple ∉ relation)
    (hcoords : ∀ i, ∃ word ∈ relation, word i = tuple i) :
    ∃ i j : ι, ∃ pins : Finset ι,
      i ≠ j ∧ i ∉ pins ∧ j ∉ pins ∧
      (∃ word ∈ relation, Agrees word tuple pins ∧ word i = tuple i ∧ word j = !(tuple j)) ∧
      (∃ word ∈ relation, Agrees word tuple pins ∧ word i = !(tuple i) ∧ word j = tuple j) ∧
      ¬ (∃ word ∈ relation, Agrees word tuple pins ∧ word i = tuple i ∧ word j = tuple j) := by
  classical
  let bad : Set (Finset ι) := {s | ¬ ∃ word ∈ relation, Agrees word tuple s}
  have hbad : bad.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    rintro ⟨word, hword, h⟩
    have eq : word = tuple := funext fun i => h i (Finset.mem_univ i)
    exact houtside (eq ▸ hword)
  obtain ⟨s, hs, hminimum⟩ :=
    Set.exists_min_image bad Finset.card (Set.toFinite bad) hbad
  have hproper (u : Finset ι) (hu : u ⊂ s) :
      ∃ word ∈ relation, Agrees word tuple u := by
    by_contra habsent
    exact (Nat.not_lt_of_ge (hminimum u habsent)) (Finset.card_lt_card hu)
  obtain ⟨i, hi⟩ : s.Nonempty := by
    by_contra hempty
    obtain ⟨word, hword⟩ := hne
    exact hs ⟨word, hword, fun i hi => False.elim (hempty ⟨i, hi⟩)⟩
  obtain ⟨j, hj⟩ : (s.erase i).Nonempty := by
    by_contra hempty
    obtain ⟨word, hword, hmatch⟩ := hcoords i
    apply hs
    refine ⟨word, hword, agrees_erase_extend (fun k hk => ?_) hmatch⟩
    exact False.elim (hempty ⟨k, hk⟩)
  have hji := (Finset.mem_erase.mp hj).1
  have hjs := (Finset.mem_erase.mp hj).2
  let pins := (s.erase i).erase j
  have hextend {word : ι → Bool} (h : Agrees word tuple pins)
      (hwi : word i = tuple i) (hwj : word j = tuple j) : Agrees word tuple s :=
    agrees_erase_extend (agrees_erase_extend h hwj) hwi
  refine ⟨i, j, pins, hji.symm, by simp [pins], by simp [pins], ?_, ?_, ?_⟩
  · obtain ⟨word, hword, hagrees⟩ := hproper (s.erase j) (Finset.erase_ssubset hjs)
    have hwi := hagrees i (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
    have hpin : Agrees word tuple pins := by
      intro k hk
      exact hagrees k (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1,
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)⟩)
    exact ⟨word, hword, hpin, hwi, bool_ne_eq_not _ _ (fun h => hs ⟨word, hword, hextend hpin hwi h⟩)⟩
  · obtain ⟨word, hword, hagrees⟩ := hproper (s.erase i) (Finset.erase_ssubset hi)
    have hwj := hagrees j hj
    have hpin : Agrees word tuple pins := fun k hk => hagrees k (Finset.mem_of_mem_erase hk)
    exact ⟨word, hword, hpin, bool_ne_eq_not _ _ (fun h => hs ⟨word, hword, hextend hpin h hwj⟩), hwj⟩
  · rintro ⟨word, hword, hpin, hwi, hwj⟩
    exact hs ⟨word, hword, hextend hpin hwi hwj⟩

end PairedPhasePromises

#print axioms PairedPhasePromises.activated_edge
#print axioms PairedPhasePromises.nonbox_has_exclusive_activations
