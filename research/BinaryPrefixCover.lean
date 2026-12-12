import Mathlib

namespace PEqualNP.Research

theorem exists_binary_prefix_cover (key : List Bool) :
    ∃ prefixes : List (List Bool), prefixes.length = key.count true ∧
      ∀ address : List Bool, address.length = key.length →
        (List.Lex (fun a b => a = false ∧ b = true) address key ↔
          ∃ p ∈ prefixes, p <+: address) := by
  induction key with
  | nil =>
      refine ⟨[], rfl, ?_⟩
      intro address h
      have ha : address = [] := List.length_eq_zero_iff.mp h
      subst address
      simp
  | cons bit tail ih =>
      obtain ⟨prefixes, hcount, hcover⟩ := ih
      cases bit
      · refine ⟨prefixes.map (List.cons false), ?_, ?_⟩
        · simpa using hcount
        · intro address h
          cases address with
          | nil => simp at h
          | cons head rest =>
              have hlen : rest.length = tail.length := by simpa using h
              cases head <;>
                simp [List.cons_lex_cons_iff, hcover rest hlen, List.mem_map]
      · refine ⟨[false] :: prefixes.map (List.cons true), ?_, ?_⟩
        · simpa [Nat.succ_eq_add_one, Nat.add_comm] using congrArg Nat.succ hcount
        · intro address h
          cases address with
          | nil => simp at h
          | cons head rest =>
              have hlen : rest.length = tail.length := by simpa using h
              cases head <;>
                simp [List.cons_lex_cons_iff, hcover rest hlen, List.mem_map]

end PEqualNP.Research

#print axioms PEqualNP.Research.exists_binary_prefix_cover
