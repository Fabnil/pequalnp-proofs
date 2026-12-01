import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.AffineLimitRank

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A limit agrees with some member of the set on each small set of probes.
The agreeing member may depend on the chosen set of probes. -/
def IsLimit (probe : I → V → K) (X : Set V) (k : ℕ) (x : V) : Prop :=
  ∀ ports : Finset I, ports.card ≤ k → ∃ y ∈ X, ∀ i ∈ ports, probe i y = probe i x

def portSpan (form : I → Module.Dual K V) (ports : Finset I) :
    Submodule K (Module.Dual K V) :=
  Submodule.span K (form '' (ports : Set I))

/-- A clause of low rank is tested by a small subset of its own ports. -/
theorem exists_spanning_ports (form : I → Module.Dual K V) (ports : Finset I) :
    ∃ selected : Finset I, selected ⊆ ports ∧
      selected.card ≤ Module.finrank K (portSpan form ports) ∧
      portSpan form selected = portSpan form ports := by
  classical
  obtain ⟨basis, inside, size, span_eq, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (form '' (ports : Set I))
  have represented (b : ↥basis) : ∃ i ∈ ports, form i = (b : Module.Dual K V) :=
    inside b.property
  choose index orig eval using represented
  let selected := basis.attach.image index
  have images : form '' (selected : Set I) = (basis : Set (Module.Dual K V)) := by
    ext f
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
      exact (eval b).symm ▸ b.property
    · intro hf
      refine ⟨index ⟨f, hf⟩, Finset.mem_image.mpr ⟨⟨f, hf⟩, by simp, rfl⟩, eval _⟩
  refine ⟨selected, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
    exact orig b
  · calc
      selected.card ≤ basis.attach.card := Finset.card_image_le
      _ = basis.card := Finset.card_attach
      _ = _ := size
  · exact (congrArg (Submodule.span K) images).trans span_eq

/-- A rejecting affine cell of rank at most the limit width cannot contain a
limit of a set disjoint from that cell. Repeated and dependent probes are allowed. -/
theorem avoids_low_rank_cell (form : I → Module.Dual K V) (offset value : I → K)
    (X : Set V) (ports : Finset I) {k : ℕ} {x : V}
    (rankBound : Module.finrank K (portSpan form ports) ≤ k)
    (isLimit : IsLimit (fun i z => form i z + offset i) X k x)
    (disjoint : ∀ y ∈ X, ¬ (∀ i ∈ ports, form i y + offset i = value i)) :
    ¬ (∀ i ∈ ports, form i x + offset i = value i) := by
  intro inCell
  obtain ⟨selected, _, size, span_eq⟩ := exists_spanning_ports form ports
  obtain ⟨y, hy, agrees⟩ := isLimit selected (size.trans rankBound)
  let evaluation := Module.Dual.eval K V (y - x)
  have vanishes : portSpan form selected ≤ LinearMap.ker evaluation := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have eq := add_right_cancel (agrees i hi)
    change form i (y - x) = 0
    rw [map_sub, eq, sub_self]
  rw [span_eq] at vanishes
  apply disjoint y hy
  intro i hi
  have zero : form i (y - x) = 0 :=
    LinearMap.mem_ker.mp (vanishes (Submodule.subset_span ⟨i, hi, rfl⟩))
  have eq : form i y = form i x := sub_eq_zero.mp ((map_sub (form i) y x).symm.trans zero)
  rw [eq, inCell i hi]

section BinaryFiber

variable {U W : Type*} [AddCommGroup U] [Module (ZMod 2) U]
  [AddCommGroup W] [Module (ZMod 2) W]

private def sameFiberEquivKer (tests : U →ₗ[ZMod 2] W) (x : U) :
    {z : U // tests z = tests x} ≃ tests.ker where
  toFun z := ⟨z.1 - x, by rw [LinearMap.mem_ker, map_sub, z.property, sub_self]⟩
  invFun k := ⟨k.1 + x, by simp [map_add, LinearMap.mem_ker.mp k.property]⟩
  left_inv z := by ext; simp
  right_inv k := by ext; simp

/-- One consistent fiber times the number of distinct answer vectors
has the cardinality of the full binary input space. -/
theorem binary_fiber_card_mul_rank [Fintype U] [FiniteDimensional (ZMod 2) U]
    (tests : U →ₗ[ZMod 2] W) (x : U) :
    Nat.card {z : U // tests z = tests x} * 2 ^ Module.finrank (ZMod 2) tests.range =
      Fintype.card U := by
  classical
  let _ : Fintype tests.ker := Fintype.ofFinite _
  rw [Nat.card_congr (sameFiberEquivKer tests x), Nat.card_eq_fintype_card]
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := tests.ker),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := U), ZMod.card, ← pow_add]
  rw [add_comm, LinearMap.finrank_range_add_finrank_ker]

end BinaryFiber

end PEqualNP.ResolutionCover.SliceComparator.AffineLimitRank
