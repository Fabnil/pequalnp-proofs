namespace PEqualNP.Outside.L_meta_61144.Board

open Labels
open Classical

noncomputable section

def P {s : Nat} : Finset Triple :=
  Finset.univ.image (left (s := s))

def Q {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) : Finset Triple :=
  Finset.univ.image (right e)

def B {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) : Finset Triple :=
  P (s := s) ∪ Q e

theorem overall {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) :
    (B e).card = 2 * s ∧ (P (s := s)).card = s ∧ (Q e).card = s ∧
      Disjoint (P (s := s)) (Q e) ∧ P (s := s) ∪ Q e = B e := by
  have hinj := encode_injective e ed
  have hp : (P (s := s)).card = s := by
    have hinjP : Function.Injective (left (s := s)) := by
      intro x y h
      exact Sum.inl.inj (hinj (show encode e (.inl x) = encode e (.inl y) from h))
    simp only [P, Finset.card_image_of_injective _ hinjP, Finset.card_univ, Fintype.card_fin]
  have hq : (Q e).card = s := by
    have hinjQ : Function.Injective (right e) := by
      intro x y h
      exact Sum.inr.inj (hinj (show encode e (.inr x) = encode e (.inr y) from h))
    simp only [Q, Finset.card_image_of_injective _ hinjQ, Finset.card_univ, Fintype.card_fin]
  have hd : Disjoint (P (s := s)) (Q e) := by
    rw [Finset.disjoint_left]
    intro t hP hQ
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hQ
    have he : encode e (.inl x) = encode e (.inr y) := hy.symm
    cases hinj he
  refine ⟨?_, hp, hq, hd, rfl⟩
  rw [B, Finset.card_union_of_disjoint hd, hp, hq]
  omega

theorem range {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (t : Triple) (ht : t ∈ B e) (i : Fin 3) : inside s i (t i) := by
  rcases Finset.mem_union.mp ht with hP | hQ
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
    exact label_inside false i x
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hQ
    exact label_inside true i ((e i).symm y)

private theorem countImage {s : Nat} (f : Fin s → Triple) (i : Fin 3) (j : Nat)
    (hi : Function.Injective (fun x => f x i)) :
    ((Finset.univ.image f).filter (fun t => t i = j)).card =
      (if ∃ x : Fin s, f x i = j then 1 else 0) := by
  by_cases h : ∃ x : Fin s, f x i = j
  · obtain ⟨x, hx⟩ := h
    have he : ((Finset.univ.image f).filter (fun t => t i = j)) = {f x} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨y, rfl⟩, hy⟩
        exact congrArg f (hi (hy.trans hx.symm))
      · rintro rfl
        exact ⟨⟨x, rfl⟩, hx⟩
    rw [he, Finset.card_singleton, ite_eq_left ⟨x, hx⟩]
  · have he : ((Finset.univ.image f).filter (fun t => t i = j)) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨x, rfl⟩, hx⟩
      exact h ⟨x, hx⟩
    rw [he, Finset.card_empty, ite_eq_right h]

theorem left_degree {s : Nat} (hs : 0 < s) (i : Fin 3) (j : Nat) (hj : inside s i j) :
    ((P (s := s)).filter (fun t => t i = j)).card = (if ¬port i j ∨ j = 0 then 1 else 0) := by
  have hinj : Function.Injective (fun x : Fin s => left x i) := by
    intro x y h
    exact Fin.ext (label_injective false i h)
  simpa only [P, left, label_exists hs false i j hj, Bool.toNat_false]
    using countImage (left (s := s)) i j hinj

theorem right_degree {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (i : Fin 3) (j : Nat) (hj : inside s i j) :
    ((Q e).filter (fun t => t i = j)).card = (if ¬port i j ∨ j = 1 then 1 else 0) := by
  have hinj : Function.Injective (fun y : Fin s => right e y i) := by
    intro y z h
    exact (e i).symm.injective (Fin.ext (label_injective true i h))
  have hpre : (∃ y : Fin s, right e y i = j) ↔ ∃ x : Fin s, label true i x.val = j := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(e i).symm y, hy⟩
    · rintro ⟨x, hx⟩
      exact ⟨e i x, by simpa only [right, Equiv.symm_apply_apply] using hx⟩
  simpa only [Q, hpre, label_exists hs true i j hj, Bool.toNat_true]
    using countImage (right e) i j hinj

theorem degree {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x))
    (i : Fin 3) (j : Nat) (hj : inside s i j) :
    ((B e).filter (fun t => t i = j)).card = (if port i j then 1 else 2) := by
  have hd := (overall e ed).2.2.2.1.mono
    (Finset.filter_subset (fun (t : Triple) => t i = j) (P (s := s)))
    (Finset.filter_subset (fun (t : Triple) => t i = j) (Q e))
  rw [B, Finset.filter_union, Finset.card_union_of_disjoint hd,
    left_degree hs i j hj, right_degree hs e i j hj]
  by_cases h : port i j
  · have hsmall : j < 2 := h.2
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl <;> simp [h]
  · simp [h]

theorem port_counts {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (j : Fin 2) :
    ((P (s := s)).filter (fun t => t 0 = j.val)).card = (if j.val = 0 then 1 else 0) ∧
      ((Q e).filter (fun t => t 0 = j.val)).card = (if j.val = 1 then 1 else 0) := by
  have hp : port 0 j.val := ⟨rfl, j.isLt⟩
  have hj : inside s 0 j.val := by
    have hsmall := j.isLt
    change j.val < s + 1
    omega
  constructor
  · simpa [hp] using left_degree hs 0 j.val hj
  · simpa [hp] using right_degree hs e 0 j.val hj

theorem exact_counts {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let port := fun (i : Fin 3) (j : Nat) => i = 0 ∧ j < 2
    let inside := fun (i : Fin 3) (j : Nat) => if i = 0 then j < s+1 else j < s
    (B e).card = 2 * s ∧ (P (s := s)).card = s ∧ (Q e).card = s ∧
    Disjoint (P (s := s)) (Q e) ∧ P (s := s) ∪ Q e = B e ∧
    (∀ t ∈ B e, ∀ i, inside i (t i)) ∧
    (∀ i j, inside i j → ((B e).filter (fun t => t i = j)).card = if port i j then 1 else 2) ∧
    (∀ j : Fin 2, ((P (s:=s)).filter (fun t => t 0 = j.val)).card = (if j.val = 0 then 1 else 0) ∧
      ((Q e).filter (fun t => t 0 = j.val)).card = (if j.val = 1 then 1 else 0)) := by
  dsimp only
  obtain ⟨hb, hP, hQ, hd, _⟩ := overall e ed
  refine ⟨hb, hP, hQ, hd, ?_, ?_, ?_, ?_⟩
  · ext t
    simp [B]
  · intro t ht i
    have h := range e t ht i
    by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using h
  · intro i j hj
    have hj' : Labels.inside s i j := by
      by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using hj
    convert degree hs e ed i j hj' using 1 <;> (try simp only [Labels.port]) <;> congr
  · intro j
    obtain ⟨hp, hq⟩ := port_counts hs e j
    constructor
    · convert hp using 1 <;> congr
    · convert hq using 1 <;> congr

end

end PEqualNP.Outside.L_meta_61144.Board
