#!/usr/bin/env python3
"""Read exact source bytes and prepare the uninvoked incoming-column packet.

No scalar enumeration, recurrence, query, Lean, original payload, or compiler
is called. Arithmetic correctness is supplied by the written Lean proofs.
"""
import hashlib
import json
import re
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
PRIOR = BASE / "semantic_terminal79_preparation"
checks = []


def pin_bytes(data):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
            "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def pin(path):
    return pin_bytes(path.read_bytes())


def check(label, ok):
    if not ok:
        raise AssertionError(label)
    checks.append({"check": label, "pass": True})


def save(name, value):
    (HERE / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def declaration(filename, module, name):
    raw = (HERE / filename).read_bytes()
    text = raw.decode()
    hits = list(re.finditer(r"(?m)^(private )?(theorem|def) " + re.escape(name) + r"(?=\s|:)", text))
    check("unique declaration " + module + "." + name, len(hits) == 1)
    hit = hits[0]
    tail = text[hit.end():]
    stop = re.search(r"(?m)^(?:/--|#print|end |(?:private )?(?:theorem|def|structure) )", tail)
    end = hit.end() + (stop.start() if stop else len(tail))
    full = text[hit.start():end].rstrip() + "\n"
    end = hit.start() + len(full)
    if hit.group(2) == "theorem":
        delimiter = re.search(r" := by\b", full)
        check("explicit full theorem proof delimiter " + name, delimiter is not None)
        split = delimiter.start() + 1
        typ, separator, body = full[:split], ":=", full[split + 2:]
    elif name == "norm":
        split = full.index("\n")
        typ, separator, body = full[:split], "\n", full[split + 1:]
        check("norm full equation signature", typ == "def norm : List Nat → Nat → List Nat × Nat")
        check("norm complete equation body", body.startswith("  | [], c =>") and "let r := norm xs" in body)
    else:
        split = full.index(":=")
        typ, separator, body = full[:split], ":=", full[split + 2:]
    start_byte = len(text[:hit.start()].encode())
    end_byte = len(text[:end].encode())
    check("complete source byte interval " + name, raw[start_byte:end_byte].decode() == full)
    check("complete type/body assembly " + name, typ + separator + body == full)
    return {"name": name, "module": module, "kind": hit.group(2), "private": bool(hit.group(1)),
            "source_file": filename, "source": pin_bytes(raw), "start_byte": start_byte,
            "end_byte": end_byte, "full": full, "type": typ, "delimiter": separator, "body": body,
            "full_pin": pin_bytes(full.encode()), "type_pin": pin_bytes(typ.encode()),
            "body_pin": pin_bytes(body.encode())}


expected = {
    "JointPhysical": "436c24b761df9842ae6ac4484adfcc4eb3599bd6",
    "JointChargeSupport": "7bafb506e47ca0f77d4d607e1698c1f8d020d607",
    "IncomingTwoColumnArithmetic": "fc62dd9d1193453f4311249b62f03ebe32123223",
    "IncomingTwoColumnActual": "0a3d2235fa56652fe8a2a02fc94c1c1f03c0de51",
    "OriginalRow": "043d0976c3d888aa4919da64c8444567d6dc2c0e",
    "Basic": "2d43342cffddf18bf521b161f4df628fc3cf7b53",
    "Paths": "92f5e8e89ea28083acd4c5579e6594597504f454",
    "Tail": "97668da27ed54afada5cd9f98cce6cf5fdbc9d4f",
}
for name, blob in expected.items():
    check("exact retained complete source " + name, pin(HERE / "reference" / (name + ".lean.txt"))["git_blob"] == blob)
for name in ["Spec", "PersistentThirdColumnSupport"]:
    prior = BASE / "frontier_terminal65_source_review/reference" / (name + ".lean.txt")
    check("exact retained local reference " + name,
          (HERE / "reference" / (name + ".lean.txt")).read_bytes() == prior.read_bytes())
shutil.copyfile(BASE / "frontier_phase79_closing_carry/reference/AGENTS.md", HERE / "reference/AGENTS.md")
check("exact repository instructions", pin(HERE / "reference/AGENTS.md")["git_blob"] == "bd0ce474163f7af4d4e9cbe860df49f4405a1616")

names = {
    "ClockZeroIncomingColumnImage": ["admissible", "admissibleB", "sourceWitness", "inwardWitness",
        "image_necessary", "witnesses_correct", "bounded_image_iff", "admissibleB_eq_true_iff", "admissible_port_cases"],
    "ClockZeroIncomingColumnActual": ["edge_incoming_column_data", "caps_phase21_fourth_extra_image",
        "caps_phase21_fourth_extra_admissibleB", "caps_phase21_fourth_ports_from_third"],
}
own = []
subjects = []
for stem, ns in names.items():
    filename = "source/" + stem + ".lean.txt"
    module = "P196.W20ScalarT240." + stem
    text = (HERE / filename).read_text()
    own.extend(declaration(filename, module, name) for name in ns)
    prints = re.findall(r"(?m)^#print axioms (\S+)$", text)
    check("complete public print coverage " + stem, prints == [n for n in ns if n not in {"admissible", "admissibleB", "sourceWitness", "inwardWitness"}])
    check("no prohibited proof forms " + stem, re.search(r"\b(?:sorry|admit|axiom|native_decide|run_tac|eval)\b", text) is None)
    check("no Mathlib " + stem, "Mathlib" not in text)
    imports = re.findall(r"(?m)^import (\S+)$", text)
    subjects.append({"module": module, "source_file": filename, "source": pin(HERE / filename),
                     "imports": imports, "status": "NOT_INVOKED", "prior_status": "NOT_INVOKED",
                     "prints": ["W20ScalarT240." + stem + "." + p for p in prints]})
image_text = (HERE / subjects[0]["source_file"]).read_text()
actual_text = (HERE / subjects[1]["source_file"]).read_text()
check("Std-only image module", subjects[0]["imports"] == ["Std"])
check("minimal actual imports", subjects[1]["imports"] == [subjects[0]["module"], "P196.W20ScalarT240.JointPhysical"])
check("physical namespace explicitly open", "open JointChargeSupport N228OddCellJoin ClockZeroIncomingColumnImage" in actual_text)
check("accepted cell supplier reused once", actual_text.count("have cell := edge_original_cell") == 1)
check("two exact normalization relations reused", actual_text.count("(normalization_mem_iff _ _ _ _).mp") == 2)
check("sum relation reused once", actual_text.count("(sum_mem_iff _ _ _).mp") == 1)
check("no private carry lemma exposure", "high_carry_step" not in actual_text and "low_carry_step" not in actual_text)
check("explicit width16 in both public phase21 wrappers", actual_text.count("(hw16 : 16≤width)") == 2)
check("same actual source ports15/16", all(s in actual_text for s in ["let u := Q.getD 15 0", "let eta := highCarry (b+21) Q 16", "let l := lowCarry (b+21) Q 15", "let h := highCarry (b+21) Q 15", "let w := R.getD 15 0"]))
check("both actual carry equations retained", "(u+eta)/10=h ∧ (u+l)/10=lowCarry" in actual_text)
check("complete physical bases", actual_text.count("(hb : b=0 ∨ b=80 ∨ b=160)") == 3)
check("old third-column explicit depth15 coupling", "(hw15 : 15≤width)" in actual_text and
      "(R.getD 14 0+lowCarry (b+21) Q 14)%2" in actual_text and
      "(Q.getD 14 0+lowCarry (b+21) Q 14)/10" in actual_text)
check("no future or incoming-list premise", all(s not in actual_text for s in ["h27", "h36", "future", "preimage", "take 10"]))
check("canonical witness is only arithmetic", "sourceWitness" not in actual_text and "inwardWitness" not in actual_text)
check("constructive iff retains one shared source and inward carry", "∃ u eta : Nat, u≤18 ∧ eta≤1 ∧ (u+eta)/10=h ∧" in image_text)
check("equal-port19 unequal-port18 statements", all(s in image_text for s in ["admissible 0 0 w ↔ w≤18", "admissible 0 1 w ↔ w≤17", "admissible 1 0 w ↔ 1≤w ∧ w≤18", "admissible 1 1 w ↔ w≤18"]))
check("only exceptional scalar closed decision", image_text.count("decide +kernel") == 1)

called_spec = ["clock", "norm", "edgeB", "capsB"]
called = [declaration("reference/Spec.lean.txt", "P196.W20ScalarT240.Spec", n) for n in called_spec]
called += [declaration("reference/JointPhysical.lean.txt", "P196.W20ScalarT240.JointPhysical", n)
           for n in ["lowCarry", "highCarry", "lowDigit", "highDigit", "edge_original_cell"]]
called += [declaration("reference/OriginalRow.lean.txt", "P196.N228OddRowSupport.OriginalRow", "OriginalCell")]
called += [declaration("reference/Basic.lean.txt", "P196.N228OddCellJoin.Basic", n)
           for n in ["normalizationRows", "sumRows", "normalization_mem_iff", "sum_mem_iff"]]
inspected = [declaration("reference/IncomingTwoColumnArithmetic.lean.txt", "P196.W20ScalarT240.Terminal21IncomingTwoColumnArithmetic", "incoming_two_column_correlations")]
inspected += [declaration("reference/IncomingTwoColumnActual.lean.txt", "P196.W20ScalarT240.Terminal21IncomingTwoColumnActual", n)
              for n in ["incoming_twelfth_output_formula", "caps_phase21_two_column_correlations", "caps_phase21_two_column_endpoint_exclusions"]]
inspected += [declaration("reference/PersistentThirdColumnSupport.lean.txt", "P196.W20ScalarT240.PersistentThirdColumnSupport", n)
              for n in ["twoOutputs", "threeOutputs", "three_projection", "projected_inward_le_one", "caps_three_extra_prefix"]]
save("COMPLETE_API.json", {"schema": "p196-clock-zero-incoming-column-complete-api-v1",
    "status": "SOURCE_ONLY_NOT_INVOKED", "own": own, "called": called,
    "inspected_reuse_only_not_imported": inspected,
    "standard_library_names": ["List.all_eq_true", "List.mem_range.mpr", "Bool.and_eq_true", "decide_eq_true_eq", "Eq.symm"],
    "actual_primitive_namespace": "W20ScalarT240.JointChargeSupport",
    "new_subjects": subjects, "Lean_invocations": 0, "query_or_scalar_enumeration_calls": 0})

old = json.loads((PRIOR / "IMPORTS_AND_QUALIFICATIONS.json").read_text())
selected = set()


def visit(m):
    if m == "Std" or m in selected:
        return
    check("original dependency known " + m, m in old["imports"])
    selected.add(m)
    for d in old["imports"][m]:
        visit(d)


visit("P196.W20ScalarT240.JointPhysical")
records = [r for r in old["original_records"] if r["module"] in selected]
check("six complete original metadata rows", len(records) == len(selected) == 6)
check("six original identities unique", len({r["module"] for r in records}) == 6)
original_files = {"P196.W20ScalarT240.Spec": "Spec", "P196.W20ScalarT240.Tail": "Tail",
    "P196.N228OddCellJoin.Basic": "Basic", "P196.N228OddRowSupport.Paths": "Paths",
    "P196.N228OddRowSupport.OriginalRow": "OriginalRow", "P196.W20ScalarT240.JointPhysical": "JointPhysical"}
for r in records:
    f = "reference/" + original_files[r["module"]] + ".lean.txt"
    check("whole original source matches retained authentication " + r["module"], pin(HERE / f)["sha256"] == r["source_sha256"])
    check("whole original imports match retained graph " + r["module"], re.findall(r"(?m)^import (\S+)$", (HERE / f).read_text()) == old["imports"][r["module"]])
order = [m for m in old["build_order"] if m in selected] + [s["module"] for s in subjects]
imports = {m: old["imports"][m] for m in order[:-2]}
imports.update({s["module"]: s["imports"] for s in subjects})
for i, m in enumerate(order):
    check("topological order " + m, all(d == "Std" or d in order[:i] for d in imports[m]))
save("IMPORTS_AND_QUALIFICATIONS.json", {"schema": "p196-clock-zero-incoming-column-imports-v1",
    "status": "TWO_NEW_SOURCES_SIX_EXISTING_ORIGINALS_NOT_INVOKED", "subjects": subjects,
    "build_order": order, "imports": imports, "external": ["Std"], "original_records": records,
    "original_source_files": original_files, "original_basis": old["source_basis"],
    "retained_descriptor": pin(PRIOR / "IMPORTS_AND_QUALIFICATIONS.json"),
    "counts": {"sources": 2, "originals": 6, "nodes": 8, "prints": 9},
    "qualification": "All six complete accepted original metadata records are unchanged. No original object or artifact was opened. No pending incoming source is imported; fc62, 0a3d and 6f23 are inspection/reuse context only."})
save("SOURCE_STATUS.json", {"schema": "p196-clock-zero-incoming-column-status-v1", "sources": subjects,
    "source_only": True, "independent_peer": "PENDING", "Lean_status": "NOT_INVOKED",
    "query_calls": 0, "scalar_enumeration_calls": 0, "transition_model_calls": 0,
    "original_object_or_artifact_actions": 0, "existing_module_changes": 0,
    "scope": "Constructive arithmetic image and necessary SAME-actual-cell binding. Width16 explicit. No complete-cap sufficiency, root exclusion, or fourth-column query."})
save("AUTHOR_COMPARISON.json", {"schema": "p196-clock-zero-incoming-column-author-comparison-v1",
    "status": "PASS_STATIC_SOURCE_API_AND_METADATA_ONLY", "checks": checks, "count": len(checks),
    "own_declarations": len(own), "called_declarations": len(called), "inspected_declarations": len(inspected),
    "subjects": subjects, "originals": 6, "prints": 9, "Lean_invocations": 0,
    "independent_peer": "PENDING", "scalar_or_transition_enumeration_calls": 0})
print(json.dumps({"checks": len(checks), "sources": [s["source"] for s in subjects], "own": len(own),
                  "called": len(called), "inspected": len(inspected), "originals": 6, "prints": 9,
                  "Lean": "NOT_INVOKED", "api": pin(HERE / "COMPLETE_API.json")}))
