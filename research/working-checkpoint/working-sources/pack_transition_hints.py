"""Pack per-state decision trees for choosing a certified projection."""

import json
from pathlib import Path


def parse_program(program, pos=0):
    op = program[pos]
    if op < 64:
        return op, pos + 1
    assert 64 <= op < 76
    right_at = pos + 2 + program[pos + 1]
    left, left_end = parse_program(program, pos + 2)
    assert left_end == right_at
    right, end = parse_program(program, right_at)
    return (op - 64, left, right), end


def pack_tree(tree):
    if isinstance(tree, int):
        return tree << 1, 7, 1
    bit, left, right = tree
    a, a_size, left_leaves = pack_tree(left)
    b, b_size, right_leaves = pack_tree(right)
    assert 1 <= left_leaves < 64
    header = 1 | (bit << 1) | (left_leaves << 5)
    return header | (a << 11) | (b << (11 + a_size)), 11 + a_size + b_size, left_leaves + right_leaves


def unpack_tree(word, at=0):
    data = word >> at
    if not data & 1:
        return (data >> 1) & 63, at + 7
    tested_bit = (data >> 1) & 15
    left_leaves = (data >> 5) & 63
    left, left_end = unpack_tree(word, at + 11)
    assert left_end == at + 18 * left_leaves
    right, ending = unpack_tree(word, left_end)
    return (tested_bit, left, right), ending


def render_data(filename, name, count):
    data = json.loads(Path(filename).read_text())
    programs = data["programs"] if isinstance(data, dict) else data
    assert len(programs) == count
    words = []
    tree_leaves = 0
    for program in programs:
        tree, end = parse_program(program)
        assert end == len(program)
        word, length, leaves = pack_tree(tree)
        assert unpack_tree(word) == (tree, length)
        words.append((word, length))
        tree_leaves += leaves
    pages = []
    for start in range(0, len(words), 32):
        page = words[start:start + 32]
        offsets = [0]
        body = 0
        for word, length in page:
            body |= word << offsets[-1]
            offsets.append(offsets[-1] + length)
        width = max(1, offsets[-1].bit_length())
        fields = sum(i << (width * j) for j, i in enumerate(offsets))
        for (word, length), lo, hi in zip(page, offsets, offsets[1:]):
            assert hi - lo == length and (body >> lo) & ((1 << length) - 1) == word
        pages.append(f"({hex(fields)}, {width}, {hex(body)})")
    print(f"Packed {len(words):,} trees with {tree_leaves:,} leaves")
    return f"def {name} : List (Nat × Nat × Nat) := [\n  " + ",\n  ".join(pages) + "]\n"


LEAN_HELPERS = """
def hintWordAt (pages : List (Nat × Nat × Nat)) (i : Nat) : Nat :=
  let page := pages.getD (Nat.shiftRight i 5) (0, 1, 0)
  let j := Nat.land i 31
  let first := unpackF page.1 page.2.1 j
  let last := unpackF page.1 page.2.1 (Nat.add j 1)
  Nat.land (Nat.shiftRight page.2.2 first) (Nat.sub (Nat.shiftLeft 1 (Nat.sub last first)) 1)

def hintCut (word token : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 63)
    (fun _ next at' =>
      let info := Nat.shiftRight word at'
      Bool.rec
        (let bit := Nat.land (Nat.shiftRight info 1) 15
         let leftLeaves := Nat.land (Nat.shiftRight info 5) 63
         next (Bool.rec (Nat.add at' 11) (Nat.add at' (Nat.mul leftLeaves 18)) (Nat.testBit token bit)))
        (Nat.land (Nat.shiftRight info 1) 63) (Nat.beq (Nat.land info 1) 0)) 13) 0

def hintedBounds (bounds : List (Nat × List Nat × Nat × Nat)) (word token : Nat) :
    List (Nat × List Nat × Nat × Nat) :=
  match bounds[hintCut word token]? with
  | none => []
  | some b => [b]

theorem hintedBounds_mem {bounds : List (Nat × List Nat × Nat × Nat)}
    {word token : Nat} {b : Nat × List Nat × Nat × Nat}
    (hb : b ∈ hintedBounds bounds word token) : b ∈ bounds := by
  unfold hintedBounds at hb
  split at hb
  · simp at hb
  · rename_i a h
    have eq : b = a := List.mem_singleton.mp hb
    subst b
    exact List.mem_of_getElem? h
"""
