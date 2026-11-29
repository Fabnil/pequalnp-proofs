"""Skip an operation when all operand-retention choices are pruned."""

import sys
from pathlib import Path


def skip_ops(source):
    start = source.index("\ndef dagCheckChildrenF ")
    end = source.index("\ntheorem makeTokenF_eq ", start)
    checker = source[start:end]
    pair_cache = "forceW (gate op) (fun z =>" in checker
    call = "forceW (gate op)" if pair_cache else "forceW (binOpF mask op x y)"
    closings = 12 if pair_cache else 9
    checker = checker.replace("              " + call + " (fun z =>",
        "              Bool.rec (" + call + " (fun z =>", 1)
    checker = checker.replace("                  true (Nat.beq z 0" + ")" * closings,
        "                  true (Nat.beq z 0))) true (sigOpPrune n fuel code op"
        + ")" * (closings - 1), 1)
    assert checker != source[start:end] and checker.count("sigOpPrune n fuel code op") == 1
    code = (Path(__file__).resolve().parent / "SkipOp48488.inc").read_text()
    source = source[:start] + code + checker + source[end:]
    check_proof = source.index("\ntheorem dagCheckChildrenF_eq ")
    prefix, proof = source[:check_proof], source[check_proof:]
    original = ("        apply congrArg (treeBlock 0 4); funext op" if pair_cache
        else "        simp only [binOpF_eq]")
    proof = proof.replace(original, original + """
        let x := ws.getD a 0
        let y := ws.getD b 0
        let z := binOp mask op x y
        let code := sigDagCode mask (sigDagPos mask goal ws) (sigDagNeg mask goal ws) ws.length a b
        let valid : Nat → Bool := fun keep =>
          let keepA := Nat.beq (Nat.land keep 1) 1
          let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
          forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x
            (dropValF (Bool.rec true false keepB) y ws))) fun ws' =>
            let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
            let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
            sigDagLocalF mask goal (bounds tok) ch (ref tok ch)
        have retired := sigOpPrune_gate ws.length fuel code op valid (Nat.beq z 0) (ws.contains z)
        dsimp only [valid, code, z, x, y] at retired
        rw [retired]""", 1)
    return prefix + proof


if __name__ == "__main__":
    src, dest = map(Path, sys.argv[1:])
    source = skip_ops(src.read_text())
    dest.write_text(source)
    print(len(source.encode()))
