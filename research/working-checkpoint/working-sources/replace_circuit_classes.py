"""Replace the circuit engine's three custom classes with ordinary records."""

import re
import textwrap


_OPS_CLASS = """class Ops (M : Type → Type) (W : Type) [Monad M] where
  const : Bool → W
  land : W → W → M W
  lor : W → W → M W
"""

_OPS_RECORD = """structure Ops (M : Type → Type) (W : Type) [Monad M] where
  constant : Bool → W
  andGate : W → W → M W
  orGate : W → W → M W

abbrev Ops.const {M : Type → Type} {W : Type} [Monad M] [Inhabited (Ops M W)] : Bool → W :=
  (default : Ops M W).constant

abbrev Ops.land {M : Type → Type} {W : Type} [Monad M] [Inhabited (Ops M W)] : W → W → M W :=
  (default : Ops M W).andGate

abbrev Ops.lor {M : Type → Type} {W : Type} [Monad M] [Inhabited (Ops M W)] : W → W → M W :=
  (default : Ops M W).orGate
"""

_BUDGET_CLASS = """class Budget (M : Type → Type) [Monad M] where
  within : {A : Type} → M A → Nat → Prop
  weaken {A : Type} {p : M A} {k l : Nat} : within p k → k ≤ l → within p l
  ret {A : Type} (a : A) : within (pure a) 0
  seq {A B : Type} {p : M A} {f : A → M B} {k l : Nat} :
    within p k → (∀ a, within (f a) l) → within (p >>= f) (k+l)
"""

_BUDGET_RECORD = """structure Budget (M : Type → Type) [Monad M] where
  withinCost : {A : Type} → M A → Nat → Prop
  weakenCost {A : Type} {p : M A} {k l : Nat} : withinCost p k → k ≤ l → withinCost p l
  returnCost {A : Type} (a : A) : withinCost (pure a) 0
  bindCost {A B : Type} {p : M A} {f : A → M B} {k l : Nat} :
    withinCost p k → (∀ a, withinCost (f a) l) → withinCost (p >>= f) (k+l)

abbrev Budget.within {M : Type → Type} [Monad M] [Inhabited (Budget M)]
    {A : Type} (p : M A) (k : Nat) : Prop :=
  (default : Budget M).withinCost p k

theorem Budget.weaken {M : Type → Type} [Monad M] [Inhabited (Budget M)]
    {A : Type} {p : M A} {k l : Nat} : Budget.within p k → k ≤ l → Budget.within p l :=
  (default : Budget M).weakenCost

theorem Budget.ret {M : Type → Type} [Monad M] [Inhabited (Budget M)] {A : Type} (a : A) :
    Budget.within (pure a : M A) 0 :=
  (default : Budget M).returnCost a

theorem Budget.seq {M : Type → Type} [Monad M] [Inhabited (Budget M)]
    {A B : Type} {p : M A} {f : A → M B} {k l : Nat} :
    Budget.within p k → (∀ a, Budget.within (f a) l) → Budget.within (p >>= f) (k+l) :=
  (default : Budget M).bindCost
"""

_UNIT_CLASS = """class UnitGateBudget (M : Type → Type) (W : Type) [Monad M] [Ops M W] [Budget M] : Prop where
  land (a b : W) : Budget.within (Ops.land a b : M W) 1
  lor (a b : W) : Budget.within (Ops.lor a b : M W) 1
"""

_UNIT_RECORD = """structure UnitGateBudget (M : Type → Type) (W : Type) [Monad M]
    [Inhabited (Ops M W)] [Inhabited (Budget M)] : Prop where
  andCost (a b : W) : Budget.within (Ops.land a b : M W) 1
  orCost (a b : W) : Budget.within (Ops.lor a b : M W) 1

theorem UnitGateBudget.land {M : Type → Type} {W : Type} [Monad M]
    [Inhabited (Ops M W)] [Inhabited (Budget M)] [Fact (UnitGateBudget M W)] (a b : W) :
    Budget.within (Ops.land a b : M W) 1 :=
  (Fact.out : UnitGateBudget M W).andCost a b

theorem UnitGateBudget.lor {M : Type → Type} {W : Type} [Monad M]
    [Inhabited (Ops M W)] [Inhabited (Budget M)] [Fact (UnitGateBudget M W)] (a b : W) :
    Budget.within (Ops.lor a b : M W) 1 :=
  (Fact.out : UnitGateBudget M W).orCost a b
"""


def _replace_once(text: str, old: str, new: str, label: str) -> str:
    if text.count(old) != 1:
        raise ValueError(f"Expected exactly one original {label} block")
    return text.replace(old, new, 1)


def _wrap_physical_instance(
    text: str, name: str, target: str, wrapper: str, projection: str, fields: dict[str, str]
) -> str:
    head = f"instance {name} (n : Nat) : {target} where\n"
    pattern = re.compile(r"^" + re.escape(head) + r"(?P<body>(?:[ \t][^\n]*\n)+)", re.M)
    matches = list(pattern.finditer(text))
    if len(matches) != 1:
        raise ValueError(f"Expected exactly one original {name} instance")
    match = matches[0]
    body = match.group("body")
    for old, new in fields.items():
        body, changes = re.subn(rf"^  {old}(?=[ \t])", f"  {new}", body, flags=re.M)
        if changes != 1:
            raise ValueError(f"Expected one field {old} in {name}")
    replacement = (
        f"instance {name} (n : Nat) : {wrapper} ({target}) where\n"
        f"  {projection} := {{\n{textwrap.indent(body, '  ')}  }}\n"
    )
    return text[: match.start()] + replacement + text[match.end() :]


def replace_circuit_classes(text: str) -> str:
    """Translate a source snapshot of the circuit engine without writing to disk."""
    text = _replace_once(text, _OPS_CLASS, _OPS_RECORD, "Ops")
    text = _replace_once(text, _BUDGET_CLASS, _BUDGET_RECORD, "Budget")
    text = _replace_once(text, _UNIT_CLASS, _UNIT_RECORD, "UnitGateBudget")
    for name, wrapper in (("Ops", "Inhabited"), ("Budget", "Inhabited"), ("UnitGateBudget", "Fact")):
        for qualifier in ("", "BundleBuild."):
            for monad in ("M", "(StateM S)"):
                carrier = "" if name == "Budget" else " W"
                term = f"{qualifier}{name} {monad}{carrier}"
                text = text.replace(f"[{term}]", f"[{wrapper} ({term})]")

    text = _wrap_physical_instance(
        text, "physicalOps", "BundleBuild.Ops (Code n) Signal", "Inhabited", "default",
        {"const": "constant", "land": "andGate", "lor": "orGate"},
    )
    text = _wrap_physical_instance(
        text, "physicalBudget", "BundleBuild.Budget (Code n)", "Inhabited", "default",
        {"within": "withinCost", "weaken": "weakenCost", "ret": "returnCost", "seq": "bindCost"},
    )
    text = _wrap_physical_instance(
        text, "physicalUnitBudget", "BundleBuild.UnitGateBudget (Code n) Signal", "Fact", "out",
        {"land": "andCost", "lor": "orCost"},
    )
    legacy = re.search(
        r"\bclass\s+(Ops|Budget|UnitGateBudget)\b|"
        r"\[\s*(?:[\w.']+\s*:\s*)?(?:[\w.']+\.)?(Ops|Budget|UnitGateBudget)\b",
        text,
    )
    if legacy:
        raise ValueError(f"Untranslated circuit class occurrence {legacy.group(0)!r}")
    return text
