import ReplicatedCorrelationCNF
import HalfCorrelationBoards

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open ConnectedGap (BoardConnected exists_half_connected_extension)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF boardEmbedding)
open ReplicatedCorrelation (formula formula_wide formula_budget formula_satisfiable outputIndex
  outputIndex_injective formula_output_projection)

private theorem read_replica_comp_image {U V W : Type} (f : V → U) (g : W → V)
    (P : Set (U → ℝ)) :
    readCoordinates (f ∘ g) '' P = readCoordinates g '' (readCoordinates f '' P) := by
  rw [Set.image_image]
  rfl

/-- Every correlation coordinate has `R` distinct taps on one connected
board whose perfect covers use exactly half its triples. -/
theorem replicated_half_log_girth (n R : ℕ) (nPos : 0<n) (rPos : 0<R) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : (Pair n × Fin R) → ↥B),
      n+n*n*R ≤ B.card ∧ B.card ≤ 2543452160*n^4*R^2 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3≤q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card≤3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧
      readCoordinates tap '' matchingPolytope B = convexHull ℝ
        (Set.range (fun x : Fin n → Bool => fun p : Pair n × Fin R => correlationVertex x p.1)) := by
  let d := n*n*R
  let h := 17+d.log2
  let M : ℕ := 2^d.log2
  have nLeSquare : n≤n*n := by
    simpa only [mul_one] using Nat.mul_le_mul_left n (show 1≤n by omega)
  have nLeD : n≤d := nLeSquare.trans (by
    simpa only [d,mul_one] using Nat.mul_le_mul_left (n*n) (show 1≤R by omega))
  have dPos : 0<d := nPos.trans_le nLeD
  have vPos : 0<n+n*n*R := nPos.trans_le (Nat.le_add_right _ _)
  obtain ⟨B,q,read,lower,upper,long,qPos,banks,degree,spare,surplus,injective,projects⟩ :=
    surplus_cnf_polytope_projection (formula n R) h (by dsimp [h]; omega) vPos
      (formula_wide n R) (formula_satisfiable n R)
  obtain ⟨D,q',extension,lowerD,upperD,connected,girth,qThree,half,banksD,degreeD⟩ :=
    exists_half_connected_extension B (show 2*q+1 ≤ B.card by omega) qPos banks spare degree long
  have rough : D.card≤1764*2^h*(n+10*d)+1 := calc
    _ ≤ 6*B.card+1 := upperD
    _ ≤ 6*(294*2^h*(n+10*n*n*R))+1 := Nat.add_le_add_right
      (Nat.mul_le_mul_left 6 (upper.trans (Nat.mul_le_mul_left _ (formula_budget n R)))) 1
    _ = _ := by dsimp [d]; ring
  have rows : D.card≤19405*2^h*d := by
    have unit : 1≤(2:ℕ)^h*d := Nat.succ_le_of_lt (by positivity)
    calc
      _ ≤ 1764*2^h*(n+10*d)+1 := rough
      _ ≤ 1764*2^h*(d+10*d)+1 := Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right nLeD _)) _
      _ = 19404*2^h*d+1 := by ring
      _ ≤ 19404*2^h*d+2^h*d := Nat.add_le_add_left unit _
      _ = _ := by ring
  have hPower : 2^h = 131072*M := by
    dsimp [h,M]
    rw [pow_add]
    norm_num
  have twoM : d<2*M := by
    have next : d<2^(d.log2+1) := Nat.lt_log2_self
    simpa [M,pow_succ,Nat.mul_comm] using next
  have goodPower : 19405*d ≤ 2^h := calc
    _ ≤ 19405*(2*M) := Nat.mul_le_mul_left _ twoM.le
    _ = 38810*M := by ring
    _ ≤ 131072*M := Nat.mul_le_mul_right _ (by decide)
    _ = _ := hPower.symm
  have sizePower : D.card ≤ 2^(2*h) := calc
    _ ≤ 19405*2^h*d := rows
    _ = 2^h*(19405*d) := by ring
    _ ≤ 2^h*2^h := Nat.mul_le_mul_left _ goodPower
    _ = 2^(2*h) := by rw [←pow_add,show h+h=2*h by omega]
  have depth : D.card.log2<2*h+1 := (Nat.log2_lt (by omega : D.card≠0)).2
    (sizePower.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have girthD : NoShort (D.card.log2/2) D := by
    intro l small
    exact girth l (by omega)
  have powerCap : 2^h ≤ 131072*d := by
    rw [hPower]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le dPos.ne')
  have poly : D.card≤2543452160*n^4*R^2 := calc
    _ ≤ 19405*2^h*d := rows
    _ ≤ 19405*(131072*d)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powerCap)
    _ = _ := by dsimp [d]; ring
  let tap := boardEmbedding extension.included ∘ (read ∘ @outputIndex n R)
  have inj : Function.Injective tap := (boardEmbedding extension.included).injective.comp
    (injective.comp (outputIndex_injective n R))
  have projection : readCoordinates tap '' matchingPolytope D = convexHull ℝ
      (Set.range (fun x : Fin n → Bool => fun p : Pair n × Fin R => correlationVertex x p.1)) := by
    dsimp only [tap]
    rw [read_replica_comp_image,fixedCoverExtension_read_projection extension,
      read_replica_comp_image,projects]
    exact formula_output_projection n R
  have possible : Satisfiable (perfectCNF D) := by
    let x : Pair n × Fin R → ℝ := fun p => correlationVertex (fun _ => false) p.1
    have mem : x ∈ convexHull ℝ
        (Set.range (fun y : Fin n → Bool => fun p : Pair n × Fin R => correlationVertex y p.1)) :=
      subset_convexHull ℝ _ ⟨fun _ => false,rfl⟩
    rw [←projection] at mem
    obtain ⟨y,hy,_⟩ := mem
    have nonempty : (matchingPolytope D).Nonempty := ⟨y,hy⟩
    unfold matchingPolytope satPolytope at nonempty
    have points := convexHull_nonempty_iff.mp nonempty
    unfold satPoints at points
    rw [Set.image_nonempty] at points
    exact points
  exact ⟨D,q',tap,lower.trans lowerD,poly,connected,girthD,qThree,half,banksD,degreeD,possible,inj,projection⟩

end PEqualNP.ResolutionCover.Polytope
