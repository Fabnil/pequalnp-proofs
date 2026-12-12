import Mathlib

open Finset

namespace PacketLatticeSaturation

variable {T J A : Type*} [Fintype J] [DecidableEq J] [AddCommGroup A]

def blockPacket (q : ℤ) (selector : T → J → A) (t : T) (j : J) : J → A :=
  fun i => if i = j then q • selector t j else 0

def packetSpan (q : ℤ) (selector : T → J → A) : Submodule ℤ (J → A) :=
  Submodule.span ℤ (Set.range fun tj : T × J => blockPacket q selector tj.1 tj.2)

/-- Including all the selector columns makes the packet size kill the
quotient, without any determinant of an independent minor. -/
theorem scaled_column_mem (q : ℤ) (selector : T → J → A)
    (t : T) (phase : J → ℤ) :
    q • (fun j => phase j • selector t j) ∈ packetSpan q selector := by
  classical
  have expand : q • (fun j => phase j • selector t j) =
      ∑ j, phase j • blockPacket q selector t j := by
    funext i
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [blockPacket, smul_comm q (phase i)]
    · intro j _ hij
      simp [blockPacket, Ne.symm hij]
    · simp
  rw [expand]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem _ _
  exact Submodule.subset_span ⟨(t, j), rfl⟩

theorem scaled_physical_span_mem {X : Type*} (q : ℤ)
    (selector : T → J → A) (typ : X → T) (phase : X → J → ℤ)
    {d : J → A} (hd : d ∈ Submodule.span ℤ
      (Set.range fun x : X => fun j => phase x j • selector (typ x) j)) :
    q • d ∈ packetSpan q selector := by
  induction hd using Submodule.span_induction with
  | mem col hmem =>
    obtain ⟨x, rfl⟩ := hmem
    exact scaled_column_mem q selector (typ x) (phase x)
  | zero => simp
  | add a b ha hb iha ihb =>
    simpa [smul_add] using Submodule.add_mem (packetSpan q selector) iha ihb
  | smul a x hx ih =>
    simpa [smul_comm q a x] using Submodule.smul_mem (packetSpan q selector) a ih

end PacketLatticeSaturation
