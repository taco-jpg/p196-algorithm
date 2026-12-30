#!/usr/bin/env python3
"""Build a source-only closing-carry packet and project already-saved endpoints.

This utility reads bytes and saved witness rows. It does not import a query,
evaluate any transition recurrence, invoke Lean, or inspect original objects.
"""
import hashlib
import json
import re
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
PRIOR = BASE / "semantic_terminal79_preparation"
SUBJECT = "P196.W20ScalarT240.Terminal79ClosingCarry"
SOURCE_PATH = "source/Terminal79ClosingCarry.lean.txt"
checks = []


def pin_bytes(data):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
    }


def pin(path):
    return pin_bytes(path.read_bytes())


def check(label, value):
    if not value:
        raise AssertionError(label)
    checks.append({"check": label, "pass": True})


def save(name, value):
    path = HERE / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def declaration(text, name, module, filename):
    pat = re.compile(r"(?m)^(private )?(theorem|def|structure) " + re.escape(name) + r"(?=\s|:)")
    matches = list(pat.finditer(text))
    check("unique full declaration " + module + "." + name, len(matches) == 1)
    start = matches[0].start()
    tail = text[matches[0].end():]
    boundary = re.search(r"(?m)^(?:/--|#print|end |(?:private )?(?:theorem|def|structure) )", tail)
    end = matches[0].end() + (boundary.start() if boundary else len(tail))
    full = text[start:end].rstrip() + "\n"
    end = start + len(full)
    check("source interval " + name, text[start:end] == full)
    check("ordinary assignment delimiter " + name, ":=" in full)
    typ, body = full.split(":=", 1)
    return {
        "name": name, "module": module, "kind": matches[0].group(2),
        "private": bool(matches[0].group(1)), "source_file": filename,
        "source": pin(HERE / filename),
        "start_byte": len(text[:start].encode()), "end_byte": len(text[:end].encode()),
        "full": full, "type": typ, "delimiter": ":=", "body": body,
        "full_pin": pin_bytes(full.encode()), "type_pin": pin_bytes(typ.encode()),
        "body_pin": pin_bytes(body.encode()),
    }


prior_pins = json.loads((PRIOR / "REFERENCE_PINS.json").read_text())
for name in ["Spec.lean.txt", "ExceptionalPrefix.lean.txt", "HeadDomains.lean.txt",
             "OuterHead.lean.txt", "PrefixPhysical.lean.txt", "ActualPrefixLateForward.lean.txt"]:
    source = PRIOR / "reference" / name
    check("retained complete reference " + name, pin(source) == prior_pins[name])
    shutil.copyfile(source, HERE / "reference" / name)
for name, blob in [
    ("CyclicPrefixPhysical.lean.txt", "db62f44256787ee22fb3002ae82037253fa8c908"),
    ("Row239Downstream.lean.txt", "557fa87e4f1cfffc47422be04472dc4c52dcf1e0"),
    ("Row239Application.lean.txt", "b8efc9afaf6f777e116a2715816f98e1da7abfba"),
    ("Row239JointCertificate.lean.txt", "6f9e39f237ca71432853aefba85eacc2570cf252"),
    ("AGENTS.md", "bd0ce474163f7af4d4e9cbe860df49f4405a1616"),
]:
    check("exact remotely read reference " + name, pin(HERE / "reference" / name)["git_blob"] == blob)

text = (HERE / SOURCE_PATH).read_text()
own_names = ["closing_ports", "caps_phase79_heads_and_carry",
             "caps_phase79_inward_eq_one", "caps_phase79_actual_prefix_edge"]
own = [declaration(text, n, SUBJECT, SOURCE_PATH) for n in own_names]
check("four complete own declarations", len(own) == 4)
prints = re.findall(r"(?m)^#print axioms (\S+)$", text)
check("three exact public prints", prints == own_names[1:])
check("source remains excluded text", SOURCE_PATH.endswith(".lean.txt"))
check("no prohibited proof form", re.search(r"\b(sorry|admit|axiom|native_decide)\b", text) is None)
check("no unqualified highCarry", "highCarry" not in text)
check("true modular successor retained", text.count("((b+79+1)%240)") >= 6)
check("only intended direct imports", re.findall(r"(?m)^import (\S+)$", text) ==
      ["P196.W20ScalarT240.HeadDomains", "P196.W20ScalarT240.PrefixPhysical"])
check("actual physical supplier reused", "have hp := edge_partial_prefix" in text)
check("caps head supplier reused", "have hd := caps_head_data" in text)
check("actual head domains reused", text.count("caps_head_domain width rows hc") == 2)
check("no late-adapter extension", "caps_window_partial_edge78" not in text)
check("no new standalone local-edge census", "partialEdgeB (b+79) [8] [17]" not in text)

prior_api = json.loads((PRIOR / "COMPLETE_API.json").read_text())
names = {"leftRows", "leftRow", "scalar", "clock", "advance", "cut", "norm",
         "leftLow", "leftHigh", "leftHighDigit", "scalarCarry", "scalarDigit",
         "rawWindow", "edgeB", "capsB", "partialRaw", "partialEdgeB", "headDomain",
         "caps_head_domain", "headDigit", "HeadData", "caps_head_data", "edge_partial_prefix"}
called = []
for record in prior_api["called"]:
    if record["name"] not in names:
        continue
    raw = (PRIOR / record["source_file"]).read_bytes()
    full = raw[record["start_byte"]:record["end_byte"]]
    check("whole called interval " + record["name"], full.decode() == record["full"])
    check("called full identity " + record["name"], pin_bytes(full) == record["full_pin"])
    check("called source identity " + record["name"], pin_bytes(raw) == record["source"])
    called.append(record)
check("all 23 retained called records", {r["name"] for r in called} == names and len(called) == 23)
called.append(declaration((HERE / "reference/OuterHead.lean.txt").read_text(),
                          "headHigh", "P196.W20ScalarT240.OuterHead", "reference/OuterHead.lean.txt"))
save("COMPLETE_API.json", {
    "schema": "p196-terminal79-closing-carry-complete-api-v1",
    "status": "SOURCE_ONLY_NOT_INVOKED",
    "own": own, "called": called,
    "standard_library_names": ["List.mem_singleton", "List.all_eq_true", "List.mem_range.mpr",
                               "Nat.mod_lt", "Nat.add_zero", "Nat.sub_zero", "Eq.symm", "Eq.trans"],
    "structure_fields": ["HeadData.nonmoving", "HeadData.carry_le", "HeadData.width_pos"],
    "query_invocations": 0, "Lean_invocations": 0,
})

old_graph = json.loads((PRIOR / "IMPORTS_AND_QUALIFICATIONS.json").read_text())
imports = old_graph["imports"]
selected = set()


def visit(module):
    if module == "Std" or module in selected:
        return
    check("retained import module " + module, module in imports)
    selected.add(module)
    for dep in imports[module]:
        visit(dep)


for module in ["P196.W20ScalarT240.HeadDomains", "P196.W20ScalarT240.PrefixPhysical"]:
    visit(module)
records = [r for r in old_graph["original_records"] if r["module"] in selected]
check("eleven exact original records", len(records) == len(selected) == 11)
check("original record uniqueness", len({r["module"] for r in records}) == 11)
order = [m for m in old_graph["build_order"] if m in selected] + [SUBJECT]
new_imports = {m: imports[m] for m in order[:-1]}
new_imports[SUBJECT] = ["P196.W20ScalarT240.HeadDomains", "P196.W20ScalarT240.PrefixPhysical"]
for i, m in enumerate(order):
    check("topological order " + m, all(d == "Std" or d in order[:i] for d in new_imports[m]))
save("IMPORTS_AND_QUALIFICATIONS.json", {
    "schema": "p196-terminal79-closing-carry-imports-v1",
    "status": "ONE_NEW_SOURCE_ELEVEN_EXISTING_ORIGINALS_NOT_INVOKED",
    "subject": {"module": SUBJECT, "source_path": SOURCE_PATH, "source": pin(HERE / SOURCE_PATH),
                "prior_status": "NOT_INVOKED", "status": "NOT_INVOKED",
                "prints": ["W20ScalarT240.Terminal79ClosingCarry." + n for n in prints]},
    "build_order": order, "imports": new_imports, "original_records": records,
    "original_basis": old_graph["source_basis"], "retained_descriptor": pin(PRIOR / "IMPORTS_AND_QUALIFICATIONS.json"),
    "counts": {"sources": 1, "originals": 11, "nodes": 12, "prints": 3},
    "qualification": "Existing original metadata retained exactly; no original object, payload, or compiler action. The new source does not depend on pending LateForward or the finite phase79 census.",
})

result_path = BASE / "semantic_terminal79_execution/RESULT_DATA.json"
result_pin = pin(result_path)
check("exact saved census result", result_pin == {
    "git_blob": "87fdda6fbeb1a099f25bee6136ca2c890f34ff43", "bytes": 7344206,
    "sha256": "7f31bd720f86573144895b7e17979d79910b9e44a3e483fa8b08eaa2ce468d62"})
data = json.loads(result_path.read_text())
last = data["layers"][-1]
check("exact terminal stage", last["phase"] == 79)
check("single saved physical terminal row", last["rows"] == [[8]] and last["live"] == [True])
check("exact saved live witnesses", len(data["witnesses"]) == 45)
projections = []
for i, witness in enumerate(data["witnesses"]):
    path = witness["path"]
    check("saved witness endpoint " + str(i), path[-1]["phase"] == 79 and path[-1]["prefix"] == [8])
    check("saved witness last inlet " + str(i), path[-2]["phase"] == 78 and path[-2]["inward"] == 0)
    check("outgoing79 not already claimed " + str(i), path[-1].get("inward") is None)
    projections.append({"witness_index": i, "phase65_prefix": path[0]["prefix"], "saved_last_five": path[-5:]})
check("45 distinct saved starting prefixes", len({tuple(p["phase65_prefix"]) for p in projections}) == 45)
save("SAVED_ENDPOINT_PROJECTION.json", {
    "schema": "p196-terminal79-closing-carry-saved-endpoints-v1", "source": result_pin,
    "basis_peer": "0c345584e7e24d25673ca7ea0c68c071ef3ac0c2",
    "basis_index": "84873fa95d08ab2a8d274e1cf522e116f1391d43",
    "count": 45, "terminal_rows": last["rows"], "records": projections,
    "qualified_conclusion": "All saved positive witnesses share the one-cell phase79 endpoint [8]. The new actual-carry conclusion is H79(1)=1. This projection establishes no complete-cap witness and performs no successor search.",
    "new_query_or_transition_calls": 0,
})

app = (HERE / "reference/Row239Application.lean.txt").read_text()
joint = (HERE / "reference/Row239JointCertificate.lean.txt").read_text()
cyclic = (HERE / "reference/CyclicPrefixPhysical.lean.txt").read_text()
check("old closing certificate fixes width23", "def width : Nat := 23" in joint)
check("old closing certificate fixes row239", "def sourceRow : Nat := 239" in joint)
check("old closing certificate fixes target0", "def targetRow : Nat := 0" in joint)
check("old actual application keeps DomainsFit", app.count("(hm : DomainsFit rows)") == 3)
check("existing cyclic theorem keeps modular successor", "movingCount n ((t+1)%240)" in cyclic)
check("existing cyclic theorem keeps positive retained depth", "(hr : movingCount n t<d)" in cyclic)

save("AUTHOR_COMPARISON.json", {
    "schema": "p196-terminal79-closing-carry-author-static-comparison-v1",
    "status": "PASS_STATIC_SOURCE_AND_SAVED_ENDPOINT_PROJECTION_ONLY",
    "checks": checks, "count": len(checks), "source": pin(HERE / SOURCE_PATH),
    "own_declarations": 4, "public_endpoints": 3, "complete_called_records": len(called),
    "saved_witnesses": 45, "original_import_records": 11,
    "independent_peer": "PENDING", "Lean_status": "NOT_INVOKED", "new_query_calls": 0,
})
save("SOURCE_STATUS.json", {
    "schema": "p196-terminal79-closing-carry-status-v1", "source": pin(HERE / SOURCE_PATH),
    "source_only": True, "Lean_status": "NOT_INVOKED", "independent_peer": "PENDING",
    "new_query_calls": 0, "transition_model_calls": 0, "original_object_or_artifact_actions": 0,
    "existing_module_changes": 0, "publications": "Immutable text blobs only; no active Lean path, registry, ref, controller, or native cohort change.",
})
print(json.dumps({"checks": len(checks), "source": pin(HERE / SOURCE_PATH), "own": 4,
                  "called": len(called), "originals": 11, "prints": 3, "Lean": "NOT_INVOKED"}))
