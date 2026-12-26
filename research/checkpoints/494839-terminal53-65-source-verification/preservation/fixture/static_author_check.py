#!/usr/bin/env python3
"""Static fixture/source comparison; does not import either source or invoke tests."""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
def pin(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
def read(name):
    return (ROOT / name).read_text()
def block(text, node):
    return "".join(text.splitlines(keepends=True)[node.lineno-1:node.end_lineno])
checks = []
def check(name, condition, evidence=None):
    checks.append({"name": name, "pass": bool(condition), "evidence": evidence})
    if not condition:
        raise AssertionError(name)
sources = {name: read(name) for name in
    ("tests.py.txt", "controller.py.txt", "baseline_tests.py.txt", "regression_reference.py.txt")}
trees = {name: ast.parse(text, filename=name) for name, text in sources.items()}
for name, tree in trees.items():
    check("AST-only parse " + name, isinstance(tree, ast.Module), pin(sources[name]))
contract = json.loads(read("METADATA_CONTRACT.json"))
inverse = json.loads(read("WHOLE_SOURCE_INVERSE.json"))
for name, expected in (
    ("tests.py.txt", inverse["current"]), ("controller.py.txt", inverse["controller"]),
    ("baseline_tests.py.txt", inverse["baseline"]),
    ("regression_reference.py.txt", inverse["regression_reference"])):
    check("complete byte identity " + name, pin(sources[name]) == expected)
check("exact metadata contract", pin(read("METADATA_CONTRACT.json")) == inverse["contract"])
forward = sources["baseline_tests.py.txt"]
for edit in inverse["operations"]:
    check("unique forward region " + edit["label"], forward.count(edit["old"]) == 1)
    check("region old pin " + edit["label"], pin(edit["old"]) == edit["old_pin"])
    check("region new pin " + edit["label"], pin(edit["new"]) == edit["new_pin"])
    forward = forward.replace(edit["old"], edit["new"])
check("whole forward exact", forward == sources["tests.py.txt"])
reverse = forward
for edit in reversed(inverse["operations"]):
    check("unique inverse region " + edit["label"], reverse.count(edit["new"]) == 1)
    reverse = reverse.replace(edit["new"], edit["old"])
check("whole inverse exact", reverse == sources["baseline_tests.py.txt"])

def methods(name):
    cls = next(n for n in trees[name].body if isinstance(n, ast.ClassDef) and n.name == "ControllerTests")
    return {n.name: n for n in cls.body if isinstance(n, ast.FunctionDef)}
old, current, ref = (methods(name) for name in
    ("baseline_tests.py.txt", "tests.py.txt", "regression_reference.py.txt"))
current_tests = {int(name.split("_")[1]): name for name in current if name.startswith("test_")}
check("exact 35 case identities", set(current_tests) == set(range(1, 36)))
changed = {10, 11, 18, 21, 22, 32, 34, 35}
blocks = []
for old_name, old_node in old.items():
    number = int(old_name.split("_")[1]) if old_name.startswith("test_") else None
    current_name = current_tests[number] if number is not None else old_name
    old_full, new_full = block(sources["baseline_tests.py.txt"], old_node), block(sources["tests.py.txt"], current[current_name])
    same = old_full == new_full
    check("complete fixture block " + current_name, same == (number not in changed))
    blocks.append({"name": current_name, "case": number, "baseline_name": old_name,
                   "unchanged": same, "baseline_full": old_full, "current_full": new_full,
                   "baseline_pin": pin(old_full), "current_pin": pin(new_full)})
for name in ("test_18_process_nonzero_is_preserved", "test_22_axiom_rejections"):
    check("exact reviewed regression " + name,
          block(sources["tests.py.txt"], current[name]) ==
          block(sources["regression_reference.py.txt"], ref[name]))
old_main = next(n for n in trees["baseline_tests.py.txt"].body if isinstance(n, ast.FunctionDef) and n.name == "main")
new_main = next(n for n in trees["tests.py.txt"].body if isinstance(n, ast.FunctionDef) and n.name == "main")
check("complete report main unchanged", block(sources["baseline_tests.py.txt"], old_main) == block(sources["tests.py.txt"], new_main))
blocks.append({"name": "main", "unchanged": True, "full": block(sources["tests.py.txt"], new_main)})
literal = {}
for node in trees["controller.py.txt"].body:
    if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
        try:
            literal[node.targets[0].id] = ast.literal_eval(node.value)
        except (ValueError, TypeError):
            pass
check("65 exact subject pins", literal["SUBJECTS"] == tuple(
    (s["module"], s["source"]["git_blob"]) for s in contract["ordered_subjects"]))
check("empty historical selector", literal["SELECTED_OFFICIAL_MODULES"] == ())
check("historical authentication basis", literal["OFFICIAL_AUTHENTICATION_BASIS"] == contract["official_success_authentication_basis"])
check("UNKNOWN full history contract", literal["PRIOR_NATIVE103_UNKNOWN"] == contract["prior_native103_unknown"])
check("exact named prefix", literal["GATE"] == contract["owned_prefix"])
check("exact branch", literal["BRANCH"] == contract["branch"])
check("exact workflow", literal["WORKFLOW"] == contract["workflow"])
check("35 required cases", contract["required_synthetic_cases"] == 35)
print_total, shared_total = 0, 0
for subject in contract["ordered_subjects"]:
    check("subject prior status " + subject["module"],
          subject["prior_status"] == ("UNKNOWN" if subject["module"].endswith(".ActualPrefixLateForward") else "NOT_INVOKED"))
    for command in subject["axiom_commands"]:
        check("fully qualified command " + command, command.startswith("W20ScalarT240."))
        print_total += 1
        shared_total += not command.startswith(subject["module"].removeprefix("P196.") + ".")
check("323 exact print names", print_total == 323)
check("321 shared-namespace names", shared_total == 321)
last = contract["ordered_subjects"][-1]
check("physical actual filename", last["module"] == "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual")
check("physical actual namespace", all(x.startswith("W20ScalarT240.Terminal53PersistentThreeColumnLateCut.") for x in last["axiom_commands"]))
cdefs = {n.name: n for n in trees["controller.py.txt"].body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
main = cdefs["main"]
audit_blocks = [n for n in ast.walk(main) if isinstance(n, ast.Try) and n.body
    and isinstance(n.body[0], ast.Assign) and isinstance(n.body[0].value, ast.Call)
    and isinstance(n.body[0].value.func, ast.Name) and n.body[0].value.func.id == "audit_axioms"]
check("unique actual audit/install block", len(audit_blocks) == 1)
audit = audit_blocks[0]
normal = [ast.unparse(n) for n in audit.body]
check("chmod precedes passed insertion",
      next(i for i,s in enumerate(normal) if s.startswith("object_path.chmod(")) <
      next(i for i,s in enumerate(normal) if s.startswith("passed.add(")))
handler = audit.handlers[0]
check("actual handler catches BaseException", ast.unparse(handler.type) == "BaseException")
check("interrupt guard precedes rejection", isinstance(handler.body[0], ast.If) and
      any(isinstance(n, ast.Raise) for n in ast.walk(handler.body[0])))
check("actual rejection discards passed module", ast.unparse(handler.body[1]) == "passed.discard(module)")
called = sorted({n.func.attr for n in ast.walk(trees["tests.py.txt"])
                 if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                 and isinstance(n.func.value, ast.Name) and n.func.value.id == "C"})
for name in called:
    check("complete called API present " + name, name in cdefs)
check("fixture never calls controller main", "main" not in called)
check("no stale protocol", "P196_THIRTEEN103_" not in sources["tests.py.txt"])
check("no invalid empty selector indexing", "C.SELECTED_OFFICIAL_MODULES[0]" not in block(sources["tests.py.txt"], current[current_tests[34]]))
check("unchanged 31 historical authenticator", block(sources["tests.py.txt"], current[current_tests[31]]) == block(sources["baseline_tests.py.txt"], old[current_tests[31]]))
check("unchanged 33 historical authenticator", block(sources["tests.py.txt"], current[current_tests[33]]) == block(sources["baseline_tests.py.txt"], old[current_tests[33]]))
api = {"schema": "p196-native65-fixture35-complete-called-api-v1",
       "controller": pin(sources["controller.py.txt"]),
       "called": [{"name": name, "full": block(sources["controller.py.txt"], cdefs[name]),
                   "pin": pin(block(sources["controller.py.txt"], cdefs[name]))} for name in called],
       "main_audit_install_block": block(sources["controller.py.txt"], audit),
       "complete_main": block(sources["controller.py.txt"], main)}
comparison = {"schema": "p196-native65-fixture35-static-author-comparison-v1",
    "status": "STATIC_SOURCE_AND_API_CHECKS_PASS_FIXTURES_NOT_INVOKED",
    "source": pin(sources["tests.py.txt"]), "controller": pin(sources["controller.py.txt"]),
    "checks": checks, "check_count": len(checks), "complete_blocks": blocks,
    "cases": 35, "unchanged_cases": 27, "unchanged_helpers": 7, "whole_inverse_regions": 9,
    "fixture_invocations": 0, "controller_invocations": 0, "source_imports_executed": 0,
    "native_invocations": 0, "original_payload_reads": 0, "model_calls": 0,
    "restoration_binding": "PENDING_SEPARATE_METADATA_FREEZE; current exact controller contract checked"}
for name, value in (("COMPLETE_CALLED_API.json", api), ("AUTHOR_COMPARISON.json", comparison)):
    (ROOT/name).write_text(json.dumps(value, indent=2, ensure_ascii=False)+"\n")
print(json.dumps({"status":comparison["status"],"checks":len(checks),"cases":35,
                  "unchanged_cases":27,"unchanged_helpers":7,"complete_called_apis":len(called)}))
