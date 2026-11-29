from promised_base import assemble_exact, directory, omit


append = omit((directory / 'L1783Append.inc').read_text(),
              'theorem Program.appendFirstLinesOr_eval', 'theorem Program.appendFirstLinesOr_exists')
card = (directory / 'L1783Card.inc').read_text().split('\ndef selectedLineAnd', 1)[0]
helpers = f'\nnamespace Refute2003\n\n{append}\nend Refute2003\n\n{card}'
proof = (directory / 'L1783Root.inc').read_text()
assemble_exact(1783, helpers, proof, 'solveFirstLinesClaim')
