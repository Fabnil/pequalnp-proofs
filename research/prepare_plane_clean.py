"""Extract the verified counting argument for the full plane on singleton and pair inputs."""

from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "pequalnp-proofs/lean/PEqualNP/Outside/L_meta_2615.lean"
OUTPUT = ROOT / ".pnp-local/tmp/PlaneCleanCount.lean"


def replace(source: str, old: str, new: str) -> str:
    if old not in source:
        raise ValueError(f"The checked source no longer contains {old!r}")
    return source.replace(old, new)


def prepare(source: str) -> str:
    prefix, tail = source.split("lemma equality_bundle", 1)
    count = tail.split("  have hUsub := used_sub hC\n", 1)[1].split("  have hM_eq_card", 1)[0]
    prefix = replace(prefix, "import Mathlib\n", "import Mathlib.Tactic.FinCases\n")
    prefix = replace(prefix, "namespace PEqualNP.Outside.L_meta_2615",
                     "-- Counting lemmas from L_meta_2615 at upstream 661aa6ad1563cdaa2ecce4b9124db0eeaaa33885.\n"
                     "namespace PEqualNP.Outside.L_meta_2615")
    prefix = replace(prefix,
        "  (∀ x : Fin 26 → Bool, val C x C.output = true ↔ F x) ∧\n"
        "  (∀ j : ℕ, (gateAt C j).op = GateOp.and → ∀ x : Fin 26 → Bool,\n"
        "    val C x (26 + j) = true → val C x C.output = true)",
        "  (∀ u v : Fin 26, val C (pair u v) C.output = true ↔ F (pair u v)) ∧\n"
        "  (∀ j : ℕ, (gateAt C j).op = GateOp.and → ∀ u v : Fin 26,\n"
        "    val C (pair u v) (26 + j) = true → val C (pair u v) C.output = true)\n\n"
        "lemma pair_self_eq_one (u : Fin 26) : pair u u = one u := by\n"
        "  funext v; simp [pair, one]\n\n"
        "lemma correct_one {C : Circuit} (hC : CleanHyp C) (u : Fin 26) :\n"
        "    val C (one u) C.output = true ↔ F (one u) := by\n"
        "  simpa only [pair_self_eq_one] using hC.2.2.2.1 u u")
    prefix = replace(prefix, "hC.2.2.2.1 (one v)", "correct_one hC v")
    prefix = replace(prefix,
        "    have hF : F (fun _ => true) := ⟨0, 0, Or.inl (by simp), rfl, rfl⟩\n"
        "    have hv := (hC.2.2.2.1 (fun _ => true)).mpr hF",
        "    have hF : F (pair 0 13) := ⟨0, 0, Or.inl (by simp), by decide, by decide⟩\n"
        "    have hv := (hC.2.2.2.1 0 13).mpr hF")
    prefix = replace(prefix,
        "  have hout := hC.2.2.2.2 j ((isAnd_iff _).mp hand) (one v) hv",
        "  have hx : val C (pair v v) (26 + j) = true := by simpa only [pair_self_eq_one] using hv\n"
        "  have hout : val C (one v) C.output = true := by\n"
        "    simpa only [pair_self_eq_one] using hC.2.2.2.2 j ((isAnd_iff _).mp hand) v v hx")
    prefix = replace(prefix, "hC.2.2.2.2 j ((isAnd_iff _).mp hand) (pair u v)",
                     "hC.2.2.2.2 j ((isAnd_iff _).mp hand) u v")
    prefix = replace(prefix, "hC.2.2.2.1 (pair u v)", "hC.2.2.2.1 u v")
    prefix = replace(prefix,
        "    rw [outIdx_add hC, hC.2.2.2.1 x, F_pair_iff, adjB_cast_nat, incB_eq_true]",
        "    change val C (pair u v) (26 + outIdx C) = true\n"
        "    rw [outIdx_add hC, hC.2.2.2.1 u v, F_pair_iff, adjB_cast_nat, incB_eq_true]")
    return (prefix + "lemma cleanLower64 {C : Circuit} (hC : CleanHyp C) : 64 ≤ C.size := by\n"
            "  have hUsub := used_sub hC\n" + count + "  change 64 ≤ C.gates.length\n  omega\n\n"
            "end PEqualNP.Outside.L_meta_2615\n")


if __name__ == "__main__":
    OUTPUT.write_text(prepare(SOURCE.read_text(encoding="utf-8")), encoding="utf-8")
