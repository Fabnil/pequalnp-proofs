import BinaryReplicaCoordinates
import OutsideCubeAmplification

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

/-- An upper bound that uses only the oracle's values on the calibrated
region forces a live monotone value query to stay inside that region at
the upper corner. Its binary arguments then agree at all midpoint probes. -/
theorem robust_cap_forces_equal_binary_midpoint_queries {V U : Type} {s : ℕ}
    (C : Circuit U s) (shape : SharedMinusUnit C)
    (Q : (V → ℝ) → (U → ℝ)) (mono : ∀ i, Monotone (fun w => Q w i))
    (midConvex : ∀ i w, Q (halfWeight w) i ≤ (Q (fun _ => 1) i + Q w i)/2)
    (post : ℝ → ℝ) (postMono : Monotone post) {K : ℝ} (live : ∃ u, K < post u)
    (robust : ∀ t (D : Circuit U t), SharedMinusUnit D →
      (∀ w, (∀ i, w i ≤ 2) → eval D w D.output = eval C w C.output) →
      post (eval D (Q (fun _ => 2)) D.output) ≤ K)
    (w v : V → ℝ) (wBox : ∀ j, 1 ≤ w j ∧ w j ≤ 2) (vBox : ∀ j, 1 ≤ v j ∧ v j ≤ 2)
    (wBit : ∀ i, Q (halfWeight w) i = 1 ∨ Q (halfWeight w) i = 2)
    (vBit : ∀ i, Q (halfWeight v) i = 1 ∨ Q (halfWeight v) i = 2) :
    Q (halfWeight w) = Q (halfWeight v) := by
  have upper (i : U) : Q (fun _ => 2) i ≤ 2 := by
    by_contra! outside
    obtain ⟨u, beyond⟩ := live
    obtain ⟨_,t,D,_,good,same,large⟩ := outside_cube_value_unbounded C shape i
      (Q (fun _ => 2)) outside u
    have allowed := robust t D good (fun z inside => same z (inside i))
    exact (not_lt_of_ge allowed) (beyond.trans_le (postMono large.le))
  funext i
  exact query_eq_at_binary_midpoints_of_top_lt_three (fun x => Q x i) (mono i) (midConvex i)
    w v wBox vBox ((upper i).trans_lt (by norm_num)) (wBit i) (vBit i)

end PEqualNP.ResolutionCover.ScaledMaxPlus
