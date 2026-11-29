"""Conservatively prune named declarations from the 46868 OneNot engine.

This works on the engine's source format, where top-level commands begin in
column zero. It does not use Lean's elaborator or the current build cache.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re


IDENTIFIER = r"[^\W\d][\w']*"
DECLARATION = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?P<kind>abbrev|def|lemma|theorem|opaque|class|inductive|structure|instance)\b"
    rf"(?:\s+(?P<name>{IDENTIFIER}(?:\.{IDENTIFIER})*))?"
)
ATTRIBUTE = re.compile(r"^(?:@\[[^\]\n]*\]\s*)+")
WRAPPER = re.compile(r"^(?:set_option|open|include|omit)\b.*\bin\s*$")
CONTEXT = re.compile(
    r"^(?:(?:noncomputable|local|scoped)\s+)*"
    r"(?:import|namespace|section|end|open|variable|include|omit|set_option|attribute|"
    r"export|universe|universes|notation|infix|infixl|infixr|prefix|postfix)\b"
)
GLOBAL_SEARCH = re.compile(r"(?<!\w)(?:exact\?|apply\?|rw\?|library_search|solve_by_elim|aesop)(?!\w)")
TOKENS = re.compile(IDENTIFIER)
API_GENERATORS = {"class", "inductive", "structure", "instance"}


@dataclass(frozen=True)
class Command:
    text: str
    name: str | None = None
    keep: bool = True


def parse_commands(source: str) -> list[Command]:
    starts = [match.start() for match in re.finditer(r"(?m)^\S", source)]
    if not starts:
        raise ValueError("No top-level commands")

    commands = [Command(source[:starts[0]])]
    prefixes = []
    attributed = False
    for start, stop in zip(starts, starts[1:] + [len(source)]):
        text = source[start:stop]
        header = text.splitlines()[0]
        attr = ATTRIBUTE.match(header)
        if attr:
            attributed = True
            header = header[attr.end():]
            if not header:
                prefixes.append(text)
                continue
        if WRAPPER.fullmatch(header):
            prefixes.append(text)
            continue

        prior_prefixes = prefixes
        prefixes = []
        chunk = "".join(prior_prefixes) + text
        decl = DECLARATION.match(header)
        if decl:
            kind, name = decl.group("kind", "name")
            if name is None and kind != "instance":
                raise ValueError(f"Unsupported declaration name at offset {start}: {header}")
            commands.append(Command(chunk, name, attributed or kind in API_GENERATORS))
        elif not prior_prefixes and not attributed and (CONTEXT.match(header) or header.startswith("--")):
            commands.append(Command(chunk))
        else:
            raise ValueError(f"Unsupported command at offset {start}: {header}")
        attributed = False

    if prefixes:
        raise ValueError("Unattached local command wrapper")
    return commands


def prune(source: str, roots: set[str]) -> tuple[str, list[str]]:
    if GLOBAL_SEARCH.search(source):
        raise ValueError("Found a proof-search tactic that may use declarations without mentioning their names")
    commands = parse_commands(source)
    named = {command.name: i for i, command in enumerate(commands) if command.name is not None}
    if len(named) != sum(command.name is not None for command in commands):
        raise ValueError("Duplicate declaration names require explicit namespace resolution")
    if missing := roots.difference(named):
        raise ValueError(f"Missing roots: {', '.join(sorted(missing))}")

    by_suffix = defaultdict(list)
    for name, i in named.items():
        by_suffix[name.rsplit(".", 1)[-1]].append(i)

    keep = {i for i, command in enumerate(commands) if command.keep}
    keep.update(named[root] for root in roots)
    todo = list(keep)
    while todo:
        i = todo.pop()
        # Match unqualified names and every component of dotted references.
        # This deliberately also matches local binders and local hypotheses.
        for token in set(TOKENS.findall(commands[i].text)):
            for j in by_suffix.get(token, ()):
                if j not in keep:
                    keep.add(j)
                    todo.append(j)

    output = "".join(command.text for i, command in enumerate(commands) if i in keep)
    omitted = [command.name for i, command in enumerate(commands) if i not in keep and command.name]
    return output, omitted


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--keep", action="append", default=[], help="Additional declarations to preserve")
    args = parser.parse_args()
    if args.source.resolve() == args.output.resolve():
        parser.error("The output must be a separate file")

    source = args.source.read_bytes()
    roots = {"iroot", "bridge", *args.keep}
    try:
        output, omitted = prune(source.decode("utf-8"), roots)
        encoded = output.encode("utf-8")
        second_pass, further = prune(output, roots)
        if further or second_pass != output:
            raise ValueError("The pruning pass did not reach a fixed point")
    except ValueError as error:
        parser.error(str(error))

    args.output.write_bytes(encoded)
    print(f"{len(source):,} → {len(encoded):,} bytes, saved {len(source) - len(encoded):,}")
    print("Removed " + ", ".join(omitted))
    print(f"Source SHA-256 {sha256(source).hexdigest()}")


if __name__ == "__main__":
    main()
