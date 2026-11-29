"""Specialize the signed search in the accepted L-meta-10638 proof to ten rows."""
from pathlib import Path

root = Path('pequalnp-proofs/lean/PEqualNP/Outside/L_meta_10638.lean')
stage = Path('.pnp-local/tmp/l61133')
original = root.read_text()
header, base = original.split('\nsection K4Base\n', 1)
block, _ = base.split('\nend K4Base\n', 1)
compiled = original.split('\nsection Compile128\n', 1)[1].split('\nend Compile128\n', 1)[0]
rows = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12]
singles = [1, 2, 4, 8]
pairs = [3, 5, 6, 9, 10, 12]
ordered = [row for row in singles for _ in pairs] + pairs * len(singles)


def mask(value_rows, i):
    return sum(((row >> i) & 1) << bit for bit, row in enumerate(value_rows))


def masks(value_rows):
    width = len(value_rows)
    return ', '.join(f'0x{mask(value_rows, i):x}#{width}' for i in range(4))


start, rest = block.split('def checkK4Proj', 1)
row_words = '\n'.join(f'def k4{chr(97 + i)} : WP 24 := 0x{mask(ordered, i):x}#48' for i in range(4))
exact = sum(1 << bit for bit, row in enumerate(rows) if row in pairs)
start = f'''
def k4_10_vars : List (BitVec 10) := [{masks(rows)}]
def k4v10 (i : Fin 4) : BitVec 10 := k4_10_vars.getD i.val 0
def k4_tt10 : BitVec 10 := 0x{exact:x}#10

{row_words}
def k4inputs : List (WP 24) := [k4a, k4b, k4c, k4d]

def k4Base48 : Array ℕ := #[{', '.join(map(str, ordered))}]

def rowNumbers : List ℕ := {rows}

def permBits4 (p0 p1 p2 p3 y : ℕ) : ℕ :=
  (if y.testBit 0 then 1 <<< p0 else 0) |||
  (if y.testBit 1 then 1 <<< p1 else 0) |||
  (if y.testBit 2 then 1 <<< p2 else 0) |||
  (if y.testBit 3 then 1 <<< p3 else 0)

def k4RowMap (i j : Fin 4) (k : Fin 48) : Fin 10 :=
  let rem := (List.finRange 4).filter (fun q => q != i && q != j)
  let row := permBits4 i.val j.val (rem.getD 0 0).val (rem.getD 1 0).val (k4Base48[k.val]!)
  ⟨rowNumbers.idxOf row % 10, Nat.mod_lt _ (by decide)⟩

def k4Proj (i j : Fin 4) : BitVec 10 → WP 24 := selectRows (k4RowMap i j)

'''
rest = ('def checkK4Proj' + rest).replace('goalP 30','goalP 24').replace('WP 30','WP 24').replace('searchP 30', 'searchP 24').replace('k4_16','k4_10').replace('k4v16','k4v10').replace('k4_tt16','k4_tt10').replace('k4_no6_16','k4_no6_10').replace('BitVec 16','BitVec 10')
compiled = compiled.replace('W128', 'W10').replace('bit128', 'bit10').replace('read_bit128', 'read_bit10').replace('128','10')
namespace = 'PEqualNP.Outside.L_meta_61133.SignedSearch'
header = header.replace('PEqualNP.Outside.L_meta_10638', namespace)
header = header.replace('import PEqualNP.Defs\n', 'import PEqualNP.Defs\n\n-- The signed search and its soundness are adapted from L-meta-10638.\n', 1)
source = header + '\nsection K4Base\n' + start + rest + '\nend K4Base\n' + '\nsection Compile\n' + compiled + '\nend Compile\n' + f'\nend {namespace}\n'
(stage / 'SignedSearch.lean').write_text(source)
print('pair mask:', hex(exact), 'raw masks:', masks(rows), 'bytes:', len(source.encode()))
