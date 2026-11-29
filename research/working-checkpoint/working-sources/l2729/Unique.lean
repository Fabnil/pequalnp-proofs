namespace PEqualNP.Outside.L_lib_2729.Unique

open Base

private theorem start_ne_arc {l r u : Nat} {G : Finset (Edge l r u)}
    (b c : Bool) (e f : ↥G) : start b e ≠ arc c f := by
  cases b
  · simpa [start] using lift_ne_arc false c e.val.1 f
  · simpa [start] using lift_ne_arc true c e.val.2 f

private theorem finish_ne_arc {l r u : Nat} {G : Finset (Edge l r u)}
    (b c : Bool) (e f : ↥G) : finish b e ≠ arc c f := by
  cases b
  · simpa [finish] using lift_ne_arc false c e.val.2 f
  · simpa [finish] using lift_ne_arc true c e.val.1 f

theorem arc_next {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G)
    {w : World G} (h : Adj (arc b e) w) : w = finish b e := by
  rcases h with ⟨c, f, first, _⟩ | ⟨c, f, first, last⟩
  · exact (start_ne_arc c b f e first.symm).elim
  · obtain ⟨rfl, rfl⟩ := arc_eq first
    exact last

theorem arc_prev {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G)
    {v : World G} (h : Adj v (arc b e)) : v = start b e := by
  rcases h with ⟨c, f, first, last⟩ | ⟨c, f, _, last⟩
  · obtain ⟨rfl, rfl⟩ := arc_eq last
    exact first
  · exact (finish_ne_arc c b f e last.symm).elim

theorem arrives_arc {l r u : Nat} {G : Finset (Edge l r u)}
    {S : Finset (Fin l)} {T : Finset (Fin r)} {H : Finset (Hid G)}
    {π : Equiv.Perm (World G)} (good : Det.Good (Use S T H) Adj π)
    (b : Bool) (e : ↥G) (active : Use S T H (arc b e)) : π (start b e) = arc b e := by
  have hActive : Use S T H (π.symm (arc b e)) :=
    (Det.preserves good _).mp (by simpa only [Equiv.apply_symm_apply] using active)
  have edge : Adj (π.symm (arc b e)) (arc b e) := by
    simpa only [Equiv.apply_symm_apply] using (good (π.symm (arc b e))).1 hActive
  rw [← arc_prev b e edge, Equiv.apply_symm_apply]

theorem good_unique {l r u : Nat} {G : Finset (Edge l r u)} (S : Finset (Fin l))
    (T : Finset (Fin r)) (H : Finset (Hid G)) :
    ∀ π σ, Det.Good (Use S T H) Adj π → Det.Good (Use S T H) Adj σ → π = σ := by
  classical
  intro π σ hp hs
  apply Equiv.ext
  intro v
  by_cases active : Use S T H v
  · rcases (hp v).1 active with ⟨b, e, first, last⟩ | ⟨b, e, first, last⟩
    · subst v
      have outActive : Use S T H (arc b e) := last ▸ (Det.preserves hp _).mpr active
      exact last.trans (arrives_arc hs b e outActive).symm
    · subst v
      exact last.trans (arc_next b e ((hs (arc b e)).1 active)).symm
  · exact ((hp v).2 active).trans ((hs v).2 active).symm

end PEqualNP.Outside.L_lib_2729.Unique
