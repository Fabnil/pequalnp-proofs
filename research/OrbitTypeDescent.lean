import Mathlib

namespace PEqualNP.Research.OrbitTypeDescent

variable {ι : Type*} [DecidableEq ι]

/-- All unions of nonempty subfamilies of the listed direction types. -/
def unionClosure (types : Finset (Finset ι)) : Finset (Finset ι) :=
  (types.powerset.filter Finset.Nonempty).image fun choices => choices.biUnion id

theorem mem_unionClosure {types : Finset (Finset ι)} {t : Finset ι} :
    t ∈ unionClosure types ↔
      ∃ choices ⊆ types, choices.Nonempty ∧ choices.biUnion id = t := by
  simp only [unionClosure, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, and_assoc]

theorem subset_unionClosure (types : Finset (Finset ι)) : types ⊆ unionClosure types := by
  intro t ht
  exact mem_unionClosure.mpr ⟨{t}, by simpa using ht, Finset.singleton_nonempty _, by simp⟩

/-- Each primitive label in a union needs only one witnessing type. -/
theorem exists_small_subfamily (choices : Finset (Finset ι)) :
    ∃ small ⊆ choices, small.card ≤ (choices.biUnion id).card ∧
      small.biUnion id = choices.biUnion id := by
  classical
  have witness (i : ↥(choices.biUnion id)) : ∃ t ∈ choices, (i : ι) ∈ t :=
    Finset.mem_biUnion.mp i.property
  choose pick inChoices covers using witness
  let small := (choices.biUnion id).attach.image pick
  have subset : small ⊆ choices := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact inChoices i
  refine ⟨small, subset, ?_, Finset.Subset.antisymm ?_ ?_⟩
  · exact Finset.card_image_le.trans_eq Finset.card_attach
  · intro i hi
    obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨t, subset ht, hit⟩
  · intro i hi
    let index : ↥(choices.biUnion id) := ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨pick index,
      Finset.mem_image.mpr ⟨index, Finset.mem_attach _ _, rfl⟩, covers index⟩

/-- Combining already generated types cannot generate a type outside the
original union closure. -/
theorem unionClosure_subset_of_subset_closure {old new : Finset (Finset ι)}
    (generated : new ⊆ unionClosure old) : unionClosure new ⊆ unionClosure old := by
  classical
  intro t ht
  obtain ⟨choices, sub, ⟨first, hfirst⟩, rfl⟩ := mem_unionClosure.mp ht
  have witness (u : ↥choices) := mem_unionClosure.mp (generated (sub u.property))
  choose pick inside pickedNonempty eq using witness
  let all : Finset (Finset ι) := choices.attach.biUnion pick
  have allSub : all ⊆ old := by
    intro u hu
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
    exact inside v hv
  have allNonempty : all.Nonempty := by
    let i : ↥choices := ⟨first, hfirst⟩
    obtain ⟨u, hu⟩ := pickedNonempty i
    exact ⟨u, Finset.mem_biUnion.mpr ⟨i, Finset.mem_attach _ _, hu⟩⟩
  refine mem_unionClosure.mpr ⟨all, allSub, allNonempty, ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨u, hu, hiu⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨v, _, huv⟩ := Finset.mem_biUnion.mp hu
    have h : i ∈ (pick v).biUnion id := Finset.mem_biUnion.mpr ⟨u, huv, hiu⟩
    rw [eq v] at h
    exact Finset.mem_biUnion.mpr ⟨v, v.property, h⟩
  · intro hi
    obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.mp hi
    let index : ↥choices := ⟨v, hv⟩
    have h : i ∈ (pick index).biUnion id := by rw [eq index]; exact hiv
    obtain ⟨u, hpu, hiu⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨u,
      Finset.mem_biUnion.mpr ⟨index, Finset.mem_attach _ _, hpu⟩, hiu⟩

private theorem card_lt_of_missing {old new : Finset (Finset ι)} {t : Finset ι}
    (generated : new ⊆ unionClosure old) (present : t ∈ old)
    (missing : t ∉ unionClosure new) : (unionClosure new).card < (unionClosure old).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨unionClosure_subset_of_subset_closure generated, ?_⟩
  intro equal
  exact missing (equal ▸ subset_unionClosure old present)

/-- The residual drops a type from the closure if it loses every constituent
type below that type. -/
theorem residual_descends {old new : Finset (Finset ι)} {absorbed : Finset ι}
    (sub : new ⊆ old) (present : absorbed ∈ old)
    (removed : ∀ t ∈ new, ¬ t ⊆ absorbed) :
    (unionClosure new).card < (unionClosure old).card := by
  apply card_lt_of_missing (fun _ h => subset_unionClosure old (sub h)) present
  intro generated
  obtain ⟨choices, inside, ⟨t, ht⟩, eq⟩ := mem_unionClosure.mp generated
  apply removed t (inside ht)
  intro i hi
  rw [← eq]
  exact Finset.mem_biUnion.mpr ⟨t, ht, hi⟩

section Dimension

variable {F H : Type*} [Field F] [AddCommGroup H] [Module F H] [FiniteDimensional F H]

private theorem finrank_inf_le_loss {α : Type*} [DecidableEq α]
    (indices : Finset α) (directions : α → Submodule F H) (loss : ℕ)
    (bound : ∀ a ∈ indices, Module.finrank F H ≤ Module.finrank F (directions a) + loss) :
    Module.finrank F H ≤ Module.finrank F (indices.inf directions : Submodule F H) +
      indices.card * loss := by
  induction indices using Finset.induction_on with
  | empty =>
    have h : (∅ : Finset α).inf directions = ⊤ := Finset.inf_empty
    have rankEq := (congrArg (fun p : Submodule F H => Module.finrank F p) h).trans (finrank_top F H)
    simpa only [Finset.card_empty, zero_mul, add_zero] using rankEq.ge
  | @insert a rest fresh ih =>
    rw [Finset.inf_insert, Finset.card_insert_of_notMem fresh, Nat.add_mul, one_mul]
    have firstRank := bound a (Finset.mem_insert_self _ _)
    have restRank := ih (fun b hb => bound b (Finset.mem_insert_of_mem hb))
    have rankEq := Submodule.finrank_sup_add_finrank_inf_eq (directions a) (rest.inf directions)
    have rankBound := (directions a ⊔ rest.inf directions).finrank_le
    omega

omit [FiniteDimensional F H] in
private theorem inf_biUnion (choices : Finset (Finset ι)) (dirs : ι → Submodule F H) :
    (choices.biUnion id).inf dirs = choices.inf (fun t => t.inf dirs) := by
  ext v
  simp only [Submodule.mem_finsetInf, Finset.mem_biUnion, id_eq]
  exact ⟨fun hv t ht i hi => hv i ⟨t, ht, hi⟩, fun hv i ⟨t, ht, hi⟩ => hv t ht i hi⟩

/-- Low losses for the generating types imply a loss bound for their entire
union closure, paying once per primitive label. -/
theorem rank_bound_in_unionClosure [Fintype ι] (dirs : ι → Submodule F H)
    (types : Finset (Finset ι)) (loss : ℕ)
    (bounds : ∀ t ∈ types, Module.finrank F H ≤ Module.finrank F (t.inf dirs : Submodule F H) + loss)
    {t : Finset ι} (inClosure : t ∈ unionClosure types) :
    Module.finrank F H ≤ Module.finrank F (t.inf dirs : Submodule F H) + Fintype.card ι * loss := by
  obtain ⟨choices, sub, _, eq⟩ := mem_unionClosure.mp inClosure
  obtain ⟨small, smallSub, smallCard, smallEq⟩ := exists_small_subfamily choices
  have smallBound : small.card ≤ Fintype.card ι := by
    calc
      _ ≤ (choices.biUnion id).card := smallCard
      _ ≤ (Finset.univ : Finset ι).card := Finset.card_le_card (Finset.subset_univ _)
      _ = _ := Finset.card_univ
  have h := finrank_inf_le_loss small (fun t => t.inf dirs) loss
    (fun a ha => bounds a (sub (smallSub ha)))
  rw [← inf_biUnion, smallEq, eq] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right loss smallBound) _)

/-- Erosion lowers the closure budget when a former type is light and all
retained types have low loss on the probe direction. -/
theorem erosion_descends [Fintype ι] (dirs : ι → Submodule F H)
    {old new : Finset (Finset ι)} {light : Finset ι} (loss : ℕ)
    (generated : new ⊆ unionClosure old) (present : light ∈ old)
    (lightRank : Module.finrank F (light.inf dirs : Submodule F H) +
      Fintype.card ι * loss < Module.finrank F H)
    (bounds : ∀ t ∈ new, Module.finrank F H ≤ Module.finrank F (t.inf dirs : Submodule F H) + loss) :
    (unionClosure new).card < (unionClosure old).card := by
  apply card_lt_of_missing generated present
  intro h
  exact lightRank.not_ge (rank_bound_in_unionClosure dirs new loss bounds h)

/-- A Mathlib-only statement of strict descent, with the finite union family
written out in the type. -/
theorem card_unions_lt_of_rank_bound [Fintype ι] (dirs : ι → Submodule F H)
    (old new : Finset (Finset ι)) (light : Finset ι) (loss : ℕ)
    (present : light ∈ old)
    (lightRank : Module.finrank F (light.inf dirs : Submodule F H) +
      Fintype.card ι * loss < Module.finrank F H)
    (bounds : ∀ t ∈ new, Module.finrank F H ≤ Module.finrank F (t.inf dirs : Submodule F H) + loss) :
    let unions := fun types : Finset (Finset ι) =>
      (types.powerset.filter Finset.Nonempty).image (fun choices => choices.biUnion id)
    new ⊆ unions old → (unions new).card < (unions old).card := by
  intro unions generated
  exact erosion_descends dirs loss generated present lightRank bounds

end Dimension

end PEqualNP.Research.OrbitTypeDescent

#print axioms PEqualNP.Research.OrbitTypeDescent.exists_small_subfamily
#print axioms PEqualNP.Research.OrbitTypeDescent.rank_bound_in_unionClosure
#print axioms PEqualNP.Research.OrbitTypeDescent.erosion_descends
#print axioms PEqualNP.Research.OrbitTypeDescent.residual_descends
#print axioms PEqualNP.Research.OrbitTypeDescent.card_unions_lt_of_rank_bound
