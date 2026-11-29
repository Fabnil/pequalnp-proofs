import CliqueFormula
import FiniteRows

namespace PEqualNP.MonotoneMatching

open PEqualNP.Outside.L_meta_61145 (Triple Menu Switch NoShort BoardValid switch_exists)
open PEqualNP.SparseGirth (bitTriple)
open PEqualNP.SparseTriples (Satisfies)
open PEqualNP.SparseDegree (width count menu)
open CliqueFormula (Var encode lengths formula)

variable {n h s : Nat}

abbrev Vars (n : Nat) := Fin (Fintype.card (Var n))

private def fixedInput (n : Nat) : Vars n → Bool := fun _ => false

noncomputable def cliqueMenu (n : Nat) (k : Fin (n+1)) :
    Menu (width (Fintype.card (Var n)) (lengths n k)) :=
  menu (len := lengths n k) (fixedInput n)

noncomputable def clauseAnnex (n s : Nat) (k : Fin (n+1)) : Nat :=
  3*s*count ∅ (formula n k)

noncomputable def cliqueBoard (hs : 0 < s) (K : Switch h s) (n : Nat)
    (k : Fin (n+1)) : Finset Triple :=
  trimBoard hs K ∅ (formula n k) (fixedInput n)

noncomputable def edgeIndex (n : Nat) (e : Edge n) : Vars n :=
  encode n (CliqueFormula.used e)

noncomputable def edgeMark (n : Nat) (k : Fin (n+1)) (e : Edge n) : Triple :=
  bitTriple ∅ (formula n k) (edgeIndex n e)

theorem edgeMark_mem (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) (e : Edge n) :
    edgeMark n k e ∈ cliqueBoard hs K n k :=
  bitTriple_trimmed hs K ∅ (formula n k) (fixedInput n) (edgeIndex n e)

theorem edgeMark_injective (n : Nat) (k : Fin (n+1)) :
    Function.Injective (edgeMark n k) := by
  intro a b eq
  have i := bitTriple_injective ∅ (formula n k) eq
  have e := (encode n).injective i
  simpa [CliqueFormula.used] using e

abbrev Compatible (k : Fin (n+1)) (Z : Edge n → Bool) :=
  {Y : Vars n → Bool // Satisfies ∅ (formula n k) (fixedInput n) Y ∧
    ∀ e : Edge n, Y (edgeIndex n e) = true → Z e = true}

theorem compatible_selects {k : Fin (n+1)} {Z : Edge n → Bool} (Y : Compatible k Z) :
    IsClique k Z ((Y.val ∘ encode n) ∘ CliqueFormula.selected) := by
  have sat := (CliqueFormula.sat_iff k (fixedInput n) Y.val).mp Y.property.1
  refine ⟨CliqueFormula.holds_size sat,fun e left right => ?_⟩
  have used := ((CliqueFormula.holds_clauses k _).mp sat).2.2 e
  have yes : Y.val (edgeIndex n e) = true := used.trans (Bool.and_eq_true_iff.mpr ⟨left,right⟩)
  exact Y.property.2 e yes

noncomputable def compatible_equiv_clique (k : Fin (n+1)) (Z : Edge n → Bool) :
    Compatible k Z ≃ {S // IsClique k Z S} := by
  classical
  let decode (Y : Compatible k Z) : {S // IsClique k Z S} :=
    ⟨(Y.val ∘ encode n) ∘ CliqueFormula.selected,compatible_selects Y⟩
  refine Equiv.ofBijective decode ⟨?_,?_⟩
  · intro Y T eq
    have same := congrArg Subtype.val eq
    change (Y.val ∘ encode n) ∘ CliqueFormula.selected =
      (T.val ∘ encode n) ∘ CliqueFormula.selected at same
    have ys := (CliqueFormula.sat_iff k (fixedInput n) Y.val).mp Y.property.1
    have ts := (CliqueFormula.sat_iff k (fixedInput n) T.val).mp T.property.1
    have codes : Y.val ∘ encode n = T.val ∘ encode n :=
      (CliqueFormula.holds_unique ys).symm.trans
        ((congrArg CliqueFormula.fill same).trans (CliqueFormula.holds_unique ts))
    apply Subtype.ext
    funext i
    simpa using congrFun codes ((encode n).symm i)
  · intro S
    let Y : Vars n → Bool := CliqueFormula.fill S.val ∘ (encode n).symm
    have code : Y ∘ encode n = CliqueFormula.fill S.val := by
      funext a
      simp [Y]
    have sat : Satisfies ∅ (formula n k) (fixedInput n) Y := by
      apply (CliqueFormula.sat_iff k (fixedInput n) Y).mpr
      rw [code]
      exact CliqueFormula.fill_holds S.val S.property.1
    have permit (e : Edge n) (uses : Y (edgeIndex n e) = true) : Z e = true := by
      change (Y ∘ encode n) (CliqueFormula.used e) = true at uses
      rw [code] at uses
      have both := Bool.and_eq_true_iff.mp (show S.val e.val.1 && S.val e.val.2 = true from uses)
      exact S.property.2 e both.1 both.2
    refine ⟨⟨Y,sat,permit⟩,Subtype.ext (funext fun i => ?_)⟩
    change (Y ∘ encode n) (CliqueFormula.selected i) = S.val i
    rw [code]
    rfl

/-- Each surviving perfect matching reads a different k-clique, and every k-clique has one lift. -/
noncomputable def clique_covers_equiv (hs : 0 < s) (K : Switch h s)
    (k : Fin (n+1)) (Z : Edge n → Bool) :
    {W // W ⊆ restrictBoard (cliqueBoard hs K n k) (edgeMark n k) Z ∧
      BoardValid (clauseAnnex n s k) (cliqueMenu n k) W} ≃ {S // IsClique k Z S} :=
  (restricted_equiv hs K ∅ (formula n k) (fixedInput n) (edgeIndex n) Z).trans
    (compatible_equiv_clique k Z)

noncomputable def enumerateEdges (n : Nat) : Fin (Fintype.card (Edge n)) ≃ Edge n :=
  (Fintype.equivFin _).symm

noncomputable def cliqueProjection (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) :
    Fin (cliqueBoard hs K n k).card → Bool ⊕ Fin (Fintype.card (Edge n)) :=
  rowProjection (cliqueBoard hs K n k) (edgeMark n k) (enumerateEdges n)

def CliqueInput (k : Fin (n+1)) (X : Fin (Fintype.card (Edge n)) → Bool) : Prop :=
  ∃ S, IsClique k (fun e => X ((enumerateEdges n).symm e)) S

def MatchingInput (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (Z : Fin (cliqueBoard hs K n k).card → Bool) : Prop :=
  ∃ W, W ⊆ enabledRows (cliqueBoard hs K n k) Z ∧
    BoardValid (clauseAnnex n s k) (cliqueMenu n k) W

theorem matching_input_mono (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    {Z Z' : Fin (cliqueBoard hs K n k).card → Bool}
    (mono : ∀ i, Z i = true → Z' i = true) :
    MatchingInput hs K k Z → MatchingInput hs K k Z' := by
  rintro ⟨W,sub,valid⟩
  refine ⟨W,fun t ht => ?_,valid⟩
  obtain ⟨i,atRow,enabled⟩ := mem_enabledRows.mp (sub ht)
  exact mem_enabledRows.mpr ⟨i,atRow,mono i enabled⟩

theorem clique_projected_covers (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (X : Fin (Fintype.card (Edge n)) → Bool) :
    MatchingInput hs K k (project (cliqueProjection hs K k) X) ↔ CliqueInput k X := by
  classical
  unfold MatchingInput cliqueProjection CliqueInput
  rw [enabledRows_project _ _ _ (edgeMark_injective n k) X]
  let e := clique_covers_equiv hs K k (fun e => X ((enumerateEdges n).symm e))
  exact ⟨fun ⟨W,allowed⟩ => ⟨(e ⟨W,allowed⟩).val,(e ⟨W,allowed⟩).property⟩,
    fun ⟨S,isClique⟩ => ⟨(e.symm ⟨S,isClique⟩).val,(e.symm ⟨S,isClique⟩).property⟩⟩

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

def MonotoneDecides {p : Nat} (g : Nat) (f : (Fin p → Bool) → Prop) : Prop :=
  ∃ C : Circuit, Admissible p g C ∧ Monotone2 C ∧ ∀ X, C.eval (input X) = true ↔ f X

/-- A monotone circuit for the fixed-board matching function yields one for CLIQUE at the same cost. -/
theorem clique_gate_transfer (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) (g : Nat)
    (matchCircuit : MonotoneDecides g (MatchingInput hs K k)) :
    MonotoneDecides g (CliqueInput k) := by
  obtain ⟨C,fit,mono,sound⟩ := matchCircuit
  obtain ⟨D,fitD,monoD,agree⟩ := monotone_projection (cliqueProjection hs K k) fit mono
  refine ⟨D,fitD,monoD,fun X => ?_⟩
  rw [agree]
  exact (sound _).trans (clique_projected_covers hs K k X)

theorem clique_board_geometry (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (cliqueBoard hs K n k).card ≤ 120*(6*s+1)*(n+1)^2 ∧
    NoShort h (cliqueBoard hs K n k) ∧
    ∀ i j, ((cliqueBoard hs K n k).filter (fun t => t i=j)).card ≤ 3 := by
  classical
  obtain ⟨size,cycles,degree⟩ := trimmed_geometry hs K ∅ (formula n k) (fixedInput n)
  refine ⟨?_,cycles,degree⟩
  calc
    _ ≤ 6*(6*s+1)*(20*(n+1)^2) := size.trans (Nat.mul_le_mul_left _ (CliqueFormula.slots_le n k))
    _ = 120*(6*s+1)*(n+1)^2 := by ring

/-- CLIQUE projects to degree-three fixed-board perfect matching of logarithmic incidence girth. -/
theorem clique_matching_logarithmic_girth (k : Fin (n+1)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let N := max 4 (n+1)
    ∃ (s : Nat) (hs : 0 < s) (K : Switch (Nat.log2 N) s),
      let B := cliqueBoard hs K n k
      B.card ≤ 5880*N^3 ∧ NoShort (Nat.log2 N) B ∧
      (∀ i j, (B.filter (fun t => t i=j)).card ≤ 3) ∧
      (∀ X, MatchingInput hs K k (project (cliqueProjection hs K k) X) ↔ CliqueInput k X) ∧
      ∀ g, MonotoneDecides g (MatchingInput hs K k) → MonotoneDecides g (CliqueInput k) := by
  classical
  let N := max 4 (n+1)
  have big : 4 ≤ N := le_max_left _ _
  have pos : N ≠ 0 := by omega
  have log : 2 ≤ Nat.log2 N := (Nat.le_log2 pos).mpr big
  obtain ⟨s,hs,cap,⟨K⟩⟩ := switch_exists (Nat.log2 N) log
  obtain ⟨size,long,deg⟩ := clique_board_geometry hs K k
  have sN : s ≤ 8*N := cap.trans (Nat.mul_le_mul_left _ (Nat.log2_self_le pos))
  have coeff : 120*(6*s+1) ≤ 5880*N := by omega
  have nN : n+1 ≤ N := le_max_right _ _
  have square : (n+1)^2 ≤ N^2 := by
    simp only [pow_two]
    exact Nat.mul_le_mul nN nN
  have growth : 120*(6*s+1)*(n+1)^2 ≤ 5880*N^3 := by
    calc
      _ ≤ (5880*N)*(N^2) := Nat.mul_le_mul coeff square
      _ = _ := by ring
  exact ⟨s,hs,K,size.trans growth,long,deg,clique_projected_covers hs K k,clique_gate_transfer hs K k⟩

end PEqualNP.MonotoneMatching
