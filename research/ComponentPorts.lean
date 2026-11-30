import BoardConnectivity

namespace PEqualNP.ResolutionCover.ConnectedGap

open PerfectCover (Triple incident)

/-- The components of the incidence graph represented by their row classes. -/
private def componentSetoid (B : Finset Triple) : Setoid ↥B where
  r x y := RowReach B x.val y.val
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl, rowReach_symm, fun a b => a.trans b⟩

theorem component_ports_exists (B : Finset Triple) (spare : HasSpareComponents B) :
    ∃ (c : ℕ) (port : Fin c → Label),
      c≤B.card ∧ (∀ i, incident B (port i)) ∧ Function.Injective port ∧
      (∀ i, (degreeFiber B (port i).1 (port i).2).card≤2) ∧
      PortsSeparated B port ∧ PortsCover B port := by
  classical
  let Q := Quotient (componentSetoid B)
  let classOf : ↥B → Q := Quotient.mk _
  have surjective : Function.Surjective classOf := Quotient.mk_surjective
  let : Finite Q := Finite.of_surjective classOf surjective
  let : Fintype Q := Fintype.ofFinite Q
  let c := Fintype.card Q
  let number : Q ≃ Fin c := Fintype.equivFin Q
  let rep (i : Fin c) : ↥B := Quotient.out (number.symm i)
  have named (i : Fin c) : classOf (rep i) = number.symm i := Quotient.out_eq _
  have choices (i : Fin c) : ∃ (t : ↥B) (j : Fin 3),
      RowReach B (rep i).val t.val ∧ (degreeFiber B j (t.val j)).card≤2 := by
    obtain ⟨t, ht, join, j, small⟩ := spare _ (rep i).property
    exact ⟨⟨t,ht⟩,j,join,small⟩
  choose marked bank near slack using choices
  let port (i : Fin c) : Label := (bank i,(marked i).val (bank i))
  have label_class (i : Fin c) (t : Triple) (mem : t∈B)
      (hit : t (port i).1 = (port i).2) : classOf ⟨t,mem⟩ = number.symm i := by
    calc
      _ = classOf (marked i) := Quotient.sound (rowReach_of_shared mem (marked i).property hit)
      _ = classOf (rep i) := Quotient.sound (rowReach_symm (near i))
      _ = _ := named i
  have separated : PortsSeparated B port := by
    intro i j different x hx y hy first second path
    apply different
    apply number.symm.injective
    exact (label_class i x hx first).symm.trans
      ((Quotient.sound path : classOf ⟨x,hx⟩ = classOf ⟨y,hy⟩).trans (label_class j y hy second))
  refine ⟨c, port, ?_, ?_, ?_, slack, separated, ?_⟩
  · simpa only [c, Fintype.card_coe] using Fintype.card_le_of_surjective classOf surjective
  · exact fun i => ⟨_,(marked i).property,rfl⟩
  · intro i j eq
    by_contra different
    have also : (marked i).val (port j).1 = (port j).2 := by rw [← eq]
    exact separated i j different _ (marked i).property _ (marked i).property rfl also
      Relation.ReflTransGen.refl
  · intro x hx
    let i := number (classOf ⟨x,hx⟩)
    have same : classOf ⟨x,hx⟩ = classOf (rep i) := by rw [named]; simp [i]
    have path : RowReach B x (rep i).val := Quotient.exact same
    exact ⟨i, _, (marked i).property, rfl, path.trans (near i)⟩

end PEqualNP.ResolutionCover.ConnectedGap
