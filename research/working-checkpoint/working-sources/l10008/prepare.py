from pathlib import Path

dest = Path('.pnp-local/tmp/l10008')
old = Path('research/RectangleReadPairs.lean').read_text()
donor = Path('pequalnp-proofs/lean/PEqualNP/Outside/L_meta_10006.lean').read_text()

def between(src, begin, end):
    return src[src.index(begin):src.index(end)]

prefix = between(old, 'namespace RectangleReadPairs', 'open scoped BigOperators')
slots = between(old, 'def slotsContaining', 'structure LowReadAssignment')
geom = between(old, 'theorem orderFiveRowGeometry', '/-- For the parameters')
table = between(old, 'def rows : List', 'set_option maxRecDepth 14000 in')
prefix += slots + geom + table + 'end RectangleReadPairs\n'
(dest/'Source.lean').write_text(prefix)

area = between(donor, 'namespace Area\n', '\n-- Reflection in the span')
reflection = between(donor, '-- Reflection in the span', 'theorem at_least_fifteen')
reflection = reflection.replace(':= by decide +kernel\nset_option maxRecDepth 20000 in', ':= by\n  intro i\n  fin_cases i <;> decide\nset_option maxRecDepth 20000 in')
reflection = reflection.replace(
    'then 25 else 0 := by decide +kernel\ntheorem count_table',
    'then 25 else 0 := by\n  intro j\n  fin_cases j <;> decide\ntheorem count_table')
(dest/'Area.lean').write_text(
    '-- Area estimates from the accepted L-meta-10006 (PR #23889), including work based on L-meta-10002.\n'
    'namespace RectangleJointDonor\n\n'+area+'\n'+reflection+'\nend RectangleJointDonor\n')

bridges = '''namespace RectangleReadPairs
theorem rowCount : ∀ p : Fin 31, (Finset.univ.filter fun l => incident p l).card = 6 :=
  RectangleJointDonor.Area.matrix_row_degree
theorem columnCount : ∀ l : Fin 31, (Finset.univ.filter fun p => incident p l).card = 6 :=
  RectangleJointDonor.Area.matrix_col_degree
theorem commonLineCount : ∀ p q : Fin 31, p ≠ q →
    (Finset.univ.filter fun l => incident p l ∧ incident q l).card = 1 :=
  RectangleJointDonor.Area.matrix_row_join
theorem commonPointCount : ∀ l m : Fin 31, l ≠ m →
    (Finset.univ.filter fun p => incident p l ∧ incident p m).card = 1 :=
  RectangleJointDonor.Area.matrix_col_join
end RectangleReadPairs
'''
list_cover = between(old, 'theorem listCover', 'theorem sixRowsAndColumns')
(dest/'ExactGeometry.lean').write_text(bridges+'\nnamespace RectangleReadPairs\n'+list_cover+'\nend RectangleReadPairs\n')
