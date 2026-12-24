#!/usr/bin/env python3
"""Read-only textual audit. Does not import the generator or run Lean."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "source"
NS = "NeutralNineBoundaryClock.NineteenLiteral"
PREFIX = "P196." + NS


def digest(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


records = []
for path in sorted(SOURCE.glob("Case*.lean.txt")):
    match_name = re.fullmatch(r"Case([0-9]{2})\.lean\.txt", path.name)
    assert match_name is not None, path.name
    text = path.read_text()
    matches = re.findall(
        r"theorem (case([0-9]{2})_follows_228_eq_false)\s*:\s*"
        r"∀ t : Fin ([0-9]+),\s*originalFollows ([0-9]+) t\.val "
        r"\(([0-9]+) :: List\.replicate ([0-9]+) ([0-9]+)\) = false := by\s*"
        r"decide \+kernel", text,
    )
    assert len(matches) == 1, path.name
    name, label, phases, horizon, coefficient, count, digit = matches[0]
    assert label == match_name.group(1)
    assert int(label) == int(coefficient)
    assert (int(phases), int(horizon), int(count), int(digit)) == (76, 228, 19, 9)
    assert re.findall(r"^import (\S+)$", text, re.M) == [PREFIX + ".Domain"]
    assert re.findall(r"^theorem (\S+)", text, re.M) == [name]
    assert not re.search(r"\b(sorry|admit|sorryAx|native_decide)\b", text)
    records.append({"file": path.name, "coefficient": int(coefficient), "phases": int(phases),
                    "horizon": int(horizon), "endpoint": NS + "." + name, "sha256": digest(path)})

assert [r["coefficient"] for r in records] == list(range(19))
certificate = (SOURCE / "Certificate.lean.txt").read_text()
imports = re.findall(r"^import (\S+)$", certificate, re.M)
assert imports == [f"{PREFIX}.Case{x:02d}" for x in range(19)]
calls = re.findall(r"^  · exact case([0-9]{2})_follows_228_eq_false ⟨t,ht⟩$", certificate, re.M)
assert [int(x) for x in calls] == list(range(19))
case_line = next(line for line in certificate.splitlines() if "have hcases :" in line)
assert [int(x) for x in re.findall(r"x = ([0-9]+)", case_line)] == list(range(19))
assert "decide +kernel" not in certificate

original = (HERE / "monolithic-failed/Certificate.lean.txt").read_text()
statements = {}
for name in ["survivors_eq_nil", "follows_228_eq_false"]:
    pattern = rf"(?ms)^theorem {name}\b.*?(?=:=)"
    old = re.search(pattern, original)
    new = re.search(pattern, certificate)
    assert old is not None and new is not None
    assert old.group() == new.group(), name
    statements[name] = "BYTE_IDENTICAL_STATEMENT"
assert digest(SOURCE / "Exclusion.lean.txt") == "7ffee9ad6049624ee925d6cad80b20e027a4c2ec1572c2bed1e9a51f8487e926"

registry = json.loads((HERE / "registry-fragment.json").read_text())
assert len(registry) == 1
entry = registry["NeutralNineNineteenLiteralCertificate"]
assert len(entry["modules"]) == len(set(entry["modules"])) == 21
assert set(entry["roots"]) == set(entry["modules"])
assert len(entry["endpoints"]) == len(set(entry["endpoints"])) == 24
assert set(entry["endpoint_modules"]) == set(entry["endpoints"])
for endpoint, module in entry["endpoint_modules"].items():
    assert module in entry["modules"]
    file = SOURCE / (module.rsplit(".", 1)[1] + ".lean.txt")
    declaration = endpoint[len(NS) + 1:]
    assert re.search(rf"(?m)^theorem {re.escape(declaration)}\b", file.read_text())

result = {
    "status": "TEXTUAL_PARTITION_AND_INTERFACE_PASS_NO_LEAN",
    "native_invocations": 0,
    "trajectory_evaluations": 0,
    "case_count": len(records),
    "total_starts": 19 * 76,
    "coefficient_values": [r["coefficient"] for r in records],
    "case_records": records,
    "public_statements": statements,
    "exclusion_status": "BYTE_IDENTICAL",
    "assembly_has_no_finite_decision": True,
    "module_count": 21,
    "endpoint_count": 24,
    "limitation": "Textual audit only; no elaboration, kernel replay, or axiom verification.",
}
(HERE / "textual-input-audit.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({k: v for k, v in result.items() if k != "case_records"}, indent=2))
