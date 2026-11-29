import PEqualNP.Defs.HeptadCover
import Mathlib.Algebra.Group.Fin.Basic

namespace PnpResearch.PG3MixedTriples

open PEqualNP.HeptadCover

private def shift (d : Fin 13) : Fin 13 ↪ Fin 13 :=
  ⟨fun p => p + d, fun _ _ h => add_right_cancel h⟩

private theorem incident_shift (p l d : Fin 13) :
    p + d ∈ singerLines3 (l + d) ↔ p ∈ singerLines3 l := by
  have repr (a b : Fin 13) : (a.val + 13 - b.val) % 13 = (a - b).val := by
    rw [Fin.val_sub]
    have hb := b.isLt
    exact congrArg (fun n : ℕ => n % 13) (by omega)
  simp only [singerLines3, Finset.mem_filter, Finset.mem_univ, true_and, repr,
    add_sub_add_right_eq_sub]

private theorem incident_sub (p l d : Fin 13) :
    p - d ∈ singerLines3 (l - d) ↔ p ∈ singerLines3 l := by
  simpa only [sub_add_cancel] using (incident_shift (p - d) (l - d) d).symm

private theorem line_shift (l d : Fin 13) :
    (singerLines3 l).map (shift d) = singerLines3 (l + d) := by
  ext p
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (incident_shift a l d).2 ha
  · intro hp
    refine ⟨p - d, (incident_shift (p - d) l d).1 ?_, sub_add_cancel p d⟩
    simpa only [sub_add_cancel] using hp

private theorem quadrangle_shift (d : Fin 13) {Q : Finset (Fin 13)}
    (hQ : IsQuadrangle singerLines3 Q) : IsQuadrangle singerLines3 (Q.map (shift d)) := by
  refine ⟨by simpa only [Finset.card_map] using hQ.1, ?_⟩
  intro l
  have eq : singerLines3 l = (singerLines3 (l - d)).map (shift d) := by
    rw [line_shift, sub_add_cancel]
  rw [eq, ← Finset.map_inter, Finset.card_map]
  exact hQ.2 (l - d)

private theorem point_shift (d : Fin 13) {Q : Finset (Fin 13)} {p : Fin 13} (hp : p ∈ Q) :
    p + d ∈ Q.map (shift d) :=
  Finset.mem_map_of_mem (shift d) hp

private theorem miss_shift (d : Fin 13) {Q : Finset (Fin 13)} {l : Fin 13}
    (hl : l ∈ missLines singerLines3 Q) : l + d ∈ missLines singerLines3 (Q.map (shift d)) := by
  simp only [missLines, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  rw [← line_shift, Finset.disjoint_map]
  exact hl

private def pointPairSeeds : Finset (Finset (Fin 13)) :=
  {{2,4,5,6}, {2,7,8,11}, {4,7,10,12}, {5,6,11,12}, {2,5,8,10},
   {4,6,7,8}, {2,4,11,12}, {5,6,7,10}, {8,10,11,12}}

private def linePairSeeds : Finset (Finset (Fin 13)) :=
  {{0,1,2,5}, {0,1,4,6}, {0,1,8,10}, {0,2,3,4}, {0,3,5,6},
   {0,3,8,11}, {0,3,10,12}, {0,7,9,11}, {0,1,2,7}, {0,2,4,9},
   {0,4,8,10}, {0,5,11,12}, {0,6,7,12}, {0,2,5,9}, {0,4,9,10}}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem points_line_zero : ∀ p q : Fin 13, p ≠ q →
    p ∉ singerLines3 0 → q ∉ singerLines3 0 → ∃ Q ∈ pointPairSeeds,
      IsQuadrangle singerLines3 Q ∧ p ∈ Q ∧ q ∈ Q ∧ 0 ∈ missLines singerLines3 Q := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem point_zero_lines : ∀ l m : Fin 13, l ≠ m →
    0 ∉ singerLines3 l → 0 ∉ singerLines3 m → ∃ Q ∈ linePairSeeds,
      IsQuadrangle singerLines3 Q ∧ 0 ∈ Q ∧ l ∈ missLines singerLines3 Q ∧
        m ∈ missLines singerLines3 Q := by
  decide +kernel

/-- A nonincident line and two distinct points are active together in a quadrangle test. -/
theorem points_line (p q l : Fin 13) (hne : p ≠ q)
    (hp : p ∉ singerLines3 l) (hq : q ∉ singerLines3 l) :
    ∃ Q, IsQuadrangle singerLines3 Q ∧ p ∈ Q ∧ q ∈ Q ∧ l ∈ missLines singerLines3 Q := by
  obtain ⟨Q, _, hQ, hpQ, hqQ, hlQ⟩ := points_line_zero (p - l) (q - l)
    (fun eq => hne (by simpa only [sub_add_cancel] using congrArg (fun x => x + l) eq))
    (by simpa only [sub_self] using (not_congr (incident_sub p l l)).2 hp)
    (by simpa only [sub_self] using (not_congr (incident_sub q l l)).2 hq)
  refine ⟨Q.map (shift l), quadrangle_shift l hQ, ?_, ?_, ?_⟩
  · simpa only [sub_add_cancel] using point_shift l hpQ
  · simpa only [sub_add_cancel] using point_shift l hqQ
  · simpa only [zero_add] using miss_shift l hlQ

/-- A point and two distinct nonincident lines are active together in a quadrangle test. -/
theorem point_lines (p l m : Fin 13) (hne : l ≠ m)
    (hl : p ∉ singerLines3 l) (hm : p ∉ singerLines3 m) :
    ∃ Q, IsQuadrangle singerLines3 Q ∧ p ∈ Q ∧ l ∈ missLines singerLines3 Q ∧
      m ∈ missLines singerLines3 Q := by
  obtain ⟨Q, _, hQ, hpQ, hlQ, hmQ⟩ := point_zero_lines (l - p) (m - p)
    (fun eq => hne (by simpa only [sub_add_cancel] using congrArg (fun x => x + p) eq))
    (by simpa only [sub_self] using (not_congr (incident_sub p l p)).2 hl)
    (by simpa only [sub_self] using (not_congr (incident_sub p m p)).2 hm)
  refine ⟨Q.map (shift p), quadrangle_shift p hQ, ?_, ?_, ?_⟩
  · simpa only [zero_add] using point_shift p hpQ
  · simpa only [sub_add_cancel] using miss_shift p hlQ
  · simpa only [sub_add_cancel] using miss_shift p hmQ

end PnpResearch.PG3MixedTriples

#print axioms PnpResearch.PG3MixedTriples.points_line
#print axioms PnpResearch.PG3MixedTriples.point_lines
