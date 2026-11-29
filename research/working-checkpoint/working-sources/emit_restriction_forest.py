#!/usr/bin/env python3
"""Generate the concrete kernel checks for a saved restriction forest."""

import argparse
import json
from pathlib import Path
import sys

import cofactor_reuse
import ref_checker


FULL_MASK = (1 << 64) - 1
INPUTS = [int(x, 16) for x in (
    "aaaaaaaaaaaaaaaa", "cccccccccccccccc", "f0f0f0f0f0f0f0f0",
    "ff00ff00ff00ff00", "ffff0000ffff0000", "ffffffff00000000",
)]


def canonical(mask, value):
    value &= mask
    return min(value, value ^ mask)


def stock(mask):
    return sorted({canonical(mask, word) for word in INPUTS} - {0})


def width(values):
    return max(1, max(values, default=0).bit_length())


def pack(fields, bits):
    assert all(0 <= x < (1 << bits) for x in fields)
    data = bytearray((len(fields) * bits + 7) // 8)
    for i, x in enumerate(fields):
        byte, offset = divmod(i * bits, 8)
        for j, b in enumerate((x << offset).to_bytes((bits + offset + 7) // 8, "little")):
            data[byte + j] |= b
    return hex(int.from_bytes(data, "little"))


def pack_pages(fields, bits, page_bits):
    length = 1 << page_bits
    pages = [pack(fields[i:i + length], bits) for i in range(0, len(fields), length)]
    return "unpackPaged [\n    " + ",\n    ".join(pages) + f"] {bits} {page_bits}"


def pack_variable_pages(fields, page_bits):
    length = 1 << page_bits
    pages = []
    for i in range(0, len(fields), length):
        piece = fields[i:i + length]
        bits = width(piece)
        data = pack(piece, bits)
        numeric = int(data, 16)
        assert all((numeric >> (j * bits)) & ((1 << bits) - 1) == w for j, w in enumerate(piece))
        pages.append(f"({bits}, {data})")
    return "unpackPagedWidths [\n    " + ",\n    ".join(pages) + f"] {page_bits}"


def packed_functions(nodes, n_inputs, root_links=None, sym_bits=0, compact_pages=False):
    count = len(nodes)
    if not nodes:
        return "fun _ => (0, 0)", "fun _ _ => none"
    t_bits = width([n["token"] for n in nodes])
    p_bits = width([n["parent"] for n in nodes])
    keys = [n["parent"] << t_bits | n["token"] for n in nodes]
    roots = root_links if root_links is not None else [(n["token"], i) for i, n in enumerate(nodes) if n["parent"] == 0]
    assert all(edge[0] < 1 << n_inputs for edge in roots)
    rows = [roots] + [n["links"] for n in nodes]
    assert all(n["parent"] <= i for i, n in enumerate(nodes))

    offsets = []
    entries = []
    for row in rows:
        assert len({edge[0] for edge in row}) == len(row)
        assert all(0 <= edge[1] < count for edge in row)
        offsets.append((len(entries), len(row)))
        if sym_bits:
            assert all(0 <= sym < (1 << sym_bits) for _, _, sym in row)
            entries.extend(sorted((token, dest << sym_bits | sym) for token, dest, sym in row))
        else:
            entries.extend(sorted(row))
    len_bits = width([len(row) for row in rows])
    index = [offset << len_bits | size for offset, size in offsets]
    index_bits = width(index)
    dest_bits = width([dest for _, dest in entries])
    tok_bits = width([t for t, _ in entries])
    encoded = [d << tok_bits | t for t, d in entries]
    steps = 1 + max(len(row) for row in rows).bit_length()
    if sym_bits or (compact_pages and count > 128):
        if compact_pages:
            relative = [(i + 1 - n["parent"] if n["parent"] else 0) << t_bits | n["token"]
                        for i, n in enumerate(nodes)]
            forest = f"unpackForestRelative ({pack_variable_pages(relative, 6)}) {t_bits}"
        else:
            forest = f"unpackForestPaged ({pack_pages(keys, p_bits + t_bits, 6)}) {t_bits}"
        links = (f"unpackLinksPaged ({pack_pages(index, index_bits, 6)})\n"
                 f"  ({pack_pages(encoded, dest_bits + tok_bits, 7)}) {len_bits} {tok_bits} {steps}")
        return forest, links
    forest = f"unpackForestF {pack(keys, p_bits + t_bits)} {p_bits} {t_bits}"
    links = (
        f"unpackLinksF {pack(index, index_bits)} {pack(encoded, dest_bits + tok_bits)} "
        f"{index_bits} {len_bits} {tok_bits} {dest_bits} {steps}"
    )
    return forest, links


def lean_list(values):
    return "[" + ", ".join(map(hex, values)) + "]"


def join_blocks(names, indent):
    if len(names) == 1:
        return f"blockSpec {names[0]}"
    m = len(names) // 2
    pad = " " * indent
    return ("joinBlockSpecs\n" + pad + "(" + join_blocks(names[:m], indent + 2) + ")\n" +
            pad + "(" + join_blocks(names[m:], indent + 2) + ")")


BLOCK_LEMMAS = """
theorem blockSpec {f : Nat → Bool} {lo hi : Nat} (h : treeBlockF lo hi f = true) :
    ∀ i, lo ≤ i → i < hi → f i = true := fun _ hlo hhi => treeBlockF_at h hlo hhi

theorem joinBlockSpecs {f : Nat → Bool} {lo mid hi : Nat}
    (first : ∀ i, lo ≤ i → i < mid → f i = true)
    (last : ∀ i, mid ≤ i → i < hi → f i = true) :
    ∀ i, lo ≤ i → i < hi → f i = true := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact first i hlo h
  · exact last i (by omega) hhi
"""


def render(data, stem, block_size, dependencies=None, compact_pages=False, actions=None, action_field=False,
           prefer_bounds=False, tokenwise=False, transition_hints=None):
    """Assume the supplied bounds, or cite earlier checked proofs in their order."""
    mask = data.get("mask", FULL_MASK)
    table, fuel = data["table"], data["fuel"]
    nodes, bounds = data["nodes"], data["bounds"]
    wires = stock(mask)
    count = len(nodes)
    symmetries = data.get("symmetries", [])
    sym_bits = width(list(range(len(symmetries)))) if symmetries else 0
    forest, links = packed_functions(nodes, len(wires), data.get("roots"), sym_bits, compact_pages)
    name, st, goal, known = [f"{stem}_{s}" for s in ("mask", "stock", "goal", "bounds")]
    found = [f"({hex(b['mask'])}, {lean_list(stock(b['mask']))}, {b['cost']}, "
             f"{hex(canonical(b['mask'], table))})" for b in bounds]
    if symmetries:
        root_ref = f"({stem}_ref 0)"
        select = "profileBounds" if prefer_bounds else "chooseBounds"
        check = f"checkNodeViaF {name} {goal}"
        tail = f"{stem}_trace {stem}_ref i"
        if transition_hints:
            check = (f"fun i => forceW (hintWordAt {stem}_hint_pages i) (fun code =>\n"
                     f"  {check} (hintedBounds {known} code) {tail})")
        elif tokenwise:
            check = f"fun i => {check} ({stem}_boundsFor i) {tail}"
        else:
            check = f"fun i => {check} ({select} {known} ({stem}_profile i)) {tail}"
    else:
        root_ref = f"(dagRefF {count} {stem}_trace {stem}_links 0)"
        check = f"dagCheckNodeF {name} {goal} {known} {count} {stem}_trace {stem}_links"
    lines = [
        f"def {name} : Nat := {hex(mask)}",
        f"def {st} : List Nat := {lean_list(wires)}",
        f"def {goal} : Nat := {hex(canonical(mask, table))}",
        f"def {known} : List (Nat × List Nat × Nat × Nat) := [" + ", ".join(found) + "]",
        f"theorem {stem}_sub : ∀ b ∈ {known}, {name} &&& b.1 = b.1 := by",
        f"  have hall : {known}.all (fun b => Nat.beq (Nat.land {name} b.1) b.1) = true := by decide +kernel",
        "  intro b hb",
        "  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp hall b hb)",
        f"theorem {stem}_goals : ∀ b ∈ {known}, canon b.1 {goal} = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by",
        f"  have hall : {known}.all (fun b => Nat.beq (canonF b.1 {goal}) b.2.2.2 && !Nat.beq b.2.2.2 0) = true := by decide +kernel",
        "  intro b hb",
        "  have h := List.all_eq_true.mp hall b hb",
        "  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, canonF_eq] at h",
        "  exact ⟨h.1, ne_of_beq_false h.2⟩",
        f"def {stem}_forest : Nat → Nat × Nat := {forest}",
        f"def {stem}_links : Nat → Nat → Option Nat := {links}",
        f"def {stem}_trace := dagTraceF {name} {st} {fuel} {stem}_forest",
    ]
    if symmetries:
        lines += render_symmetries(stem, symmetries, actions, action_field)
        if transition_hints:
            from pack_transition_hints import render_data

            lines.append(render_data(transition_hints, f"{stem}_hint_pages", count))
            lines += [f"def {stem}_boundsFor (i tok : Nat) :=",
                      f"  hintedBounds {known} (hintWordAt {stem}_hint_pages i) tok"]
        else:
            profile = []
            for row in nodes:
                closers = set(row["closing_bounds"])
                assert all(0 <= bit < len(bounds) for bit in closers)
                bits = sum(1 << bit for bit in closers)
                if prefer_bounds:
                    preference = row.get("bound_preference", 255)
                    assert 0 <= preference < 256
                    bits = bits << 8 | preference
                profile.append(bits)
            profile_read = pack_variable_pages(profile, 6) if compact_pages else pack_pages(profile, width(profile), 6)
            lines.append(f"def {stem}_profile : Nat → Nat := {profile_read}")
            if tokenwise:
                lines.append(f"def {stem}_boundsFor (i _ : Nat) := {select} {known} ({stem}_profile i)")
        lines += [
            f"def {stem}_ref := symDagRef {name} {goal} {count} {sym_bits} {stem}_syms {stem}_trace {stem}_links",
        ]
    lines += [
        f"def {stem}_check : Nat → Bool := {check}",
        "set_option maxHeartbeats 0 in",
        f"theorem {stem}_roots : dagCheckRootsF {name} {goal} {known}",
        f"    {root_ref} {st} {fuel} = true := by decide +kernel",
    ]
    blocks = []
    for lo in range(0, count, block_size):
        hi = min(count, lo + block_size)
        block = f"{stem}_b{lo}"
        blocks.append(block)
        lines += [
            "set_option maxHeartbeats 0 in",
            f"theorem {block} : treeBlockF {lo} {hi} {stem}_check = true := by decide +kernel",
        ]

    lines += [f"theorem {stem}_nodes : ∀ i, 0 ≤ i → i < {count} → {stem}_check i = true :=",
              "  " + (join_blocks(blocks, 4) if blocks else "fun i _ hi => absurd hi (Nat.not_lt_zero i)")]

    assumption = "hknown"
    if dependencies is not None:
        lines += render_known(stem, dependencies)
        assumption = f"{stem}_known"
    binder = f" (hknown : KnownBin {known})" if dependencies is None else ""
    lines += [f"theorem {stem}_lower{binder} : LowerBin {name} {st} {goal} {fuel + 1} :="]
    if symmetries:
        selector = f"boundsFor := {stem}_boundsFor" if tokenwise else f"profile := {stem}_profile"
        lines += [
            f"  lowerDagRefF ({selector}) (by decide +kernel) (by decide +kernel)",
            f"    (by decide +kernel) (by decide +kernel) {assumption} {stem}_sub {stem}_goals",
        ]
        if transition_hints:
            lines.append("    (fun _ _ _ hb => hintedBounds_mem hb)")
        elif tokenwise:
            lines.append(f"    (fun i _ _ hb => {select}_mem ({stem}_profile i) hb)")
        lines += [
            f"    (symDagRef_sound (by decide +kernel) {stem}_syms {stem}_trace {stem}_links)",
            f"    {stem}_roots" if transition_hints else f"    {stem}_roots {stem}_nodes",
        ]
        if transition_hints:
            lines += ["    (by intro i hlo hhi",
                      f"        simpa only [{stem}_check, forceW_eq, {stem}_boundsFor] using {stem}_nodes i hlo hhi)"]
    else:
        lines += [
            f"  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
            f"    {assumption} {stem}_sub {stem}_goals {stem}_roots {stem}_nodes",
        ]
    return "\n".join(lines) + "\n"


def render_known(stem, dependencies):
    return [
        f"theorem {stem}_known : KnownBin {stem}_bounds :=",
        *(f"  knownCons {dep} (" for dep in dependencies),
        "  knownNil" + ")" * len(dependencies),
    ]


KNOWN_LEMMAS = """
theorem knownNil : KnownBin [] := by
  intro b hb
  exact (List.not_mem_nil hb).elim

theorem knownCons {b : Nat × List Nat × Nat × Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hb : LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1) (hs : KnownBin bounds) : KnownBin (b :: bounds) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hm
  · exact hb
  · exact hs a hm
"""


RELABEL_HELPERS = """
def decodeRows (code : Nat) (i : Fin 64) : Fin 64 :=
  ⟨Nat.mod (Nat.shiftRight code (Nat.mul i.val 6)) 64, Nat.mod_lt _ (by decide)⟩
"""


def render_symmetries(stem, permutations, actions=None, action_field=False):
    lines, names = [], []
    assert permutations[0] == list(range(64))
    for i, perm in enumerate(permutations):
        inv = sorted(range(64), key=perm.__getitem__)
        name = f"{stem}_sym{i}"
        names.append(name)
        lines += [
            "set_option maxHeartbeats 0 in",
            f"def {name} : Equiv.Perm (Fin 64) where",
            f"  toFun := decodeRows {pack(perm, 6)}",
            f"  invFun := decodeRows {pack(inv, 6)}",
            "  left_inv := by unfold Function.LeftInverse; decide +kernel",
            "  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel",
        ]
    if actions:
        lines.append("\n" + actions)
    lines += ["set_option maxHeartbeats 0 in",
              f"def {stem}_syms : List (TableSymmetry {stem}_mask {stem}_goal) := ["]
    if actions:
        entries = [f"  ⟨(⟨{name}, by decide +kernel⟩, certifiedFastCanon {i}),\n"
                   f"    fun w => certifiedFastCanon_eq (⟨{i}, by decide⟩ : Fin 8) w⟩" for i, name in enumerate(names)]
    elif action_field:
        entries = [f"  ⟨(⟨{name}, by decide +kernel⟩, rowCanon {name} {stem}_mask), fun _ => rfl⟩" for name in names]
    else:
        entries = [f"  ⟨{name}, by decide +kernel⟩" for name in names]
    lines.append(",\n".join(entries) + "]")
    return lines


def render_transfer(data, stem, representative, rows):
    mask = data["mask"]
    goal = canonical(mask, data["table"])
    cost = data["fuel"] + 1
    return f"""
def {stem}_mask : Nat := {hex(mask)}
def {stem}_stock : List Nat := {lean_list(stock(mask))}
def {stem}_goal : Nat := {hex(goal)}
def {stem}_rows : Fin 64 → Fin 64 := decodeRows {pack(rows, 6)}
set_option maxHeartbeats 0 in
theorem {stem}_lower : LowerBin {stem}_mask {stem}_stock {stem}_goal {cost} := by
  apply lowerBin_of_rowPull {stem}_rows (stock' := {representative}_stock)
  · have hall : {stem}_stock.all (fun w => availBF {representative}_stock
        (rowCanon {stem}_rows {stem}_mask w)) = true := by decide +kernel
    intro w hw
    apply availB_spec.mp
    rw [← availBF_eq]
    exact List.all_eq_true.mp hall w hw
  · have hm : rowPull {stem}_rows {stem}_mask = {representative}_mask := by decide +kernel
    have hg : rowCanon {stem}_rows {stem}_mask {stem}_goal = {representative}_goal := by decide +kernel
    rw [hm, hg]
    exact {representative}_lower
"""


def inner_namespace(source):
    text = source.read_text()
    start = text.index("namespace PEqualNP.Outside.")
    body = text[text.index("\n", start) + 1:]
    body, _, end = body.rpartition("\nend PEqualNP.Outside.")
    assert end, source
    return body


def render_exact(namespace, upper_source, data):
    assert data["id"] == "L-meta-48488" and data["table"] == 18368186892755183744 and data["fuel"] == 12
    return inner_namespace(upper_source) + f"""
theorem binaryLowerRoot : LowerBin fullMask rootStock (canon fullMask 18368186892755183744) 13 := by
  intro vs hbuild hhit
  have hstock : ∀ w ∈ rootStock, w ∈ cert_stock := by
    have hall : rootStock.all (fun i => cert_stock.contains i) = true := by decide +kernel
    intro w hw
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hall w hw)
  have hbuild' := builds_weaken hstock hbuild
  have hhit' : Avail (vs ++ cert_stock) (canon fullMask 18368186892755183744) :=
    avail_weaken (fun w hw => by
      rcases List.mem_append.mp hw with hv | hs
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ (hstock w hs)) hhit
  exact binaryLower vs hbuild' hhit'

end {namespace}

theorem {namespace} :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => Nat.testBit (4276676776 * 2 ^ 32 + 4272466048)
        (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676776 * 2 ^ 32 + 4272466048)
        (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact {namespace}.table2_from_lowerBin 18368186892755183744 14
    {namespace}.binaryLowerRoot {namespace}.witness.gates {namespace}.witness.output
    {namespace}.witness_size {namespace}.witness_mono {namespace}.witness_eval
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("forest", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--block-size", type=int, default=8)
    parser.add_argument("--subforests", type=Path)
    parser.add_argument("--sub-block-size", type=int, default=16)
    parser.add_argument("--narrow", action="store_true")
    parser.add_argument("--relabel", type=Path)
    parser.add_argument("--live-relabel", type=Path)
    parser.add_argument("--upper", type=Path)
    parser.add_argument("--compact-pages", action="store_true")
    parser.add_argument("--row-actions", type=Path)
    parser.add_argument("--row-actions-certificate", type=Path)
    parser.add_argument("--strict-bounds", action="store_true")
    parser.add_argument("--prefer-bounds", action="store_true")
    parser.add_argument("--transition-hints", type=Path)
    args = parser.parse_args()
    data = json.loads(args.forest.read_text())
    assert data["status"] == "exhausted"
    prefix = args.checker.read_text().split("\ndef m_0 : Nat :=", 1)[0]
    if args.narrow:
        prefix = prefix.replace("import PEqualNP.Defs\n", "import Mathlib.Data.Fintype.Pi\nimport PEqualNP.Defs.MetaComplexityLgpMono\n", 1)
    namespace = "PEqualNP.Outside." + data["id"].replace("-", "_")
    prefix = prefix.replace("PEqualNP.Outside.L_meta_46868", namespace)
    note = "-- The general checker is from barelyanything's pull request 54457."
    if args.transition_hints:
        assert data.get("symmetries") and not (args.strict_bounds or args.prefer_bounds)
        sys.path.insert(0, str(Path(__file__).resolve().parent / "memo-46868-agent"))
        from token_bounds_checker import tokenwise_core, tokenwise_ref
        from pack_transition_hints import LEAN_HELPERS

        core = tokenwise_core(prefix) + LEAN_HELPERS
        reference = tokenwise_ref(prefix, prefer_bounds=False)
    else:
        core = prefix
        reference = ref_checker.from_checker(prefix, args.strict_bounds, args.prefer_bounds) if data.get("symmetries") else ""
    output = core + "\n" + note + "\n" + BLOCK_LEMMAS
    if args.relabel:
        output += "\n" + inner_namespace(args.relabel) + "\n" + RELABEL_HELPERS
    if data.get("symmetries"):
        assert args.relabel and args.live_relabel
        output += reference + "\n" + inner_namespace(args.live_relabel)
        if args.row_actions:
            output += "\n" + inner_namespace(args.row_actions) + "\n" + ref_checker.fast_references()
        else:
            output += "\n" + ref_checker.SYMMETRIC_REFS
    actions = inner_namespace(args.row_actions_certificate) if args.row_actions_certificate else None
    assert bool(args.row_actions) == bool(actions)
    output += "\n" + render(data, "cert", args.block_size, compact_pages=args.compact_pages,
                            actions=actions, action_field=bool(args.row_actions), prefer_bounds=args.prefer_bounds,
                            tokenwise=bool(args.transition_hints), transition_hints=args.transition_hints)
    if args.subforests:
        output += KNOWN_LEMMAS
        proved = {}
        subforests = json.loads(args.subforests.read_text())
        if args.relabel:
            ordered = cofactor_reuse.select(data, subforests, stock)
        else:
            ordered = {(d["mask"], d["fuel"] + 1): (d, None, None) for d in subforests}
        direct_rows = 0
        for i, (key, (subforest, representative, rows)) in enumerate(ordered.items()):
            assert subforest["status"] == "exhausted"
            assert subforest["table"] == data["table"]
            stem = f"r{i}"
            if representative:
                output += render_transfer(subforest, stem, proved[representative], rows)
            else:
                deps = [f"{proved[b['mask'], b['cost']]}_lower" for b in subforest["bounds"]]
                output += "\n" + render(subforest, stem, args.sub_block_size, dependencies=deps,
                                        compact_pages=args.compact_pages, action_field=bool(args.row_actions),
                                        prefer_bounds=args.prefer_bounds, tokenwise=bool(args.transition_hints))
                direct_rows += len(subforest["nodes"])
            proved[key] = stem
        output += "\n" + "\n".join(render_known("cert", [f"{proved[b['mask'], b['cost']]}_lower" for b in data["bounds"]]))
        output += (f"\n\ntheorem binaryLower : LowerBin cert_mask cert_stock cert_goal {data['fuel'] + 1} :=\n"
                   "  cert_lower cert_known\n")
        print(f"Checking {direct_rows:,} restriction rows and {sum(rep is not None for _, rep, _ in ordered.values())} transfers")
    if args.upper:
        assert args.subforests
        output += "\n" + render_exact(namespace, args.upper, data)
    else:
        output += "\nend " + namespace + "\n"
    args.output.write_text(output)


if __name__ == "__main__":
    main()
