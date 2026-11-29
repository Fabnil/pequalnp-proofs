from pathlib import Path


directory = Path(__file__).resolve().parent
old_namespace = 'PEqualNP.Outside.L_meta_9003'


def omit(text, start, end):
    begin = text.index(start)
    finish = text.index(end, begin + len(start))
    return text[:begin] + text[finish:]


def promised_base(owner):
    source = directory / 'L_meta_9003.before-readfix.lean'
    if not source.exists():
        source = directory / 'L_meta_9003.lean'
    base, delimiter, _ = source.read_text().partition('\ndef Claim : Prop :=')
    assert delimiter and base.count(f'namespace {old_namespace}') == 1
    base = omit(base, '/-- Append exactly `t` OR gates', 'theorem Extends.readRef')
    base = omit(base, 'theorem or_padding_budget', 'end\nend Refute2003.OuterConcrete')
    return base.replace(old_namespace, owner)


def assemble_exact(number, helpers, proof, solver):
    name = f'L_meta_{number}'
    owner = f'PEqualNP.Outside.{name}'
    statement = (directory / f'guard-check-{number}/statement.txt').read_text().strip()
    assert statement.startswith(('¬ (∀', '¬ (have'))
    base = promised_base(owner) + helpers
    base += f'\n\ndef Claim : Prop :=\n  {statement}\n\n'
    base += proof
    base += f'\nend {owner}\n\ntheorem {owner} :\n  {statement} :=\n  {owner}.{solver}\n'
    (directory / f'{name}.lean').write_text(base)
    (directory / f'L{number}ExactAudit.lean').write_text(base + f'\n#print axioms {owner}\n')
