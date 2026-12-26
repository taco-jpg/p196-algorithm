#!/usr/bin/env python3
"""Construct text-only remaining17 controls; never import or execute generated controls."""
from pathlib import Path
import ast
import hashlib
import json

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "frozen18_r2_controller/READY_PACKET.json"
BASE_SHA = "49e3ad1ca33cb310ff346c0681b7ace47016e8da5b73e2581f1699944abffac6"
INCOMING = "P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh"
SCOPE_TEXT = (
    "Seventeen remaining reviewed modules in exact original topological order, with "
    "twenty-three complete imported types and fifty-one new proof stages. Reuse "
    "thirty-six exact accepted original modules with zero old compilation or replay. "
    "IncomingEleventh is copied from original batch index zero with its complete "
    "eighteen-module/twenty-six-type/thirty-five-import failed batch context retained. "
    "Its original three-stage acceptance is never executed again. Every new partial "
    "outcome retains exact accepted-prefix hashes; no later target bypasses a failed predecessor."
)


def pin(text):
    raw = text.encode()
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


class Edits:
    def __init__(self, path, text):
        self.path, self.original, self.text, self.steps = path, text, text, []

    def replace(self, before, after, purpose, count=1):
        actual = self.text.count(before)
        assert actual == count, (self.path, purpose, actual, count)
        self.text = self.text.replace(before, after)
        self.steps.append({"purpose": purpose, "before": before, "after": after,
                           "occurrences": count})

    def assignment(self, name, value, purpose):
        tree = ast.parse(self.text)
        node = next(n for n in tree.body if isinstance(n, ast.Assign)
                    and any(isinstance(t, ast.Name) and t.id == name for t in n.targets))
        old = ast.get_source_segment(self.text, node.value)
        # Restrict this replacement to the full assignment, even if the list occurs elsewhere.
        old_line = ast.get_source_segment(self.text, node)
        new_line = old_line.replace(old, repr(value), 1)
        self.replace(old_line, new_line, purpose)

    def finish(self):
        reverse = self.text
        for row in reversed(self.steps):
            assert reverse.count(row["after"]) == row["occurrences"], (self.path, row["purpose"])
            reverse = reverse.replace(row["after"], row["before"])
        assert reverse == self.original, self.path
        if self.path.endswith(".py"):
            ast.parse(self.text)
        return self.text, {"path": self.path, "baseline": pin(self.original),
                           "result": pin(self.text), "steps": self.steps,
                           "exact_inverse": True}


def ast_assign(text, name):
    node = next(n for n in ast.parse(text).body if isinstance(n, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == name for t in n.targets))
    return ast.literal_eval(node.value)


def build(final_rows=None):
    raw = BASE.read_bytes()
    assert len(raw) == 24763359 and hashlib.sha256(raw).hexdigest() == BASE_SHA
    baseline = json.loads(raw)
    files = baseline["files"]
    old_spec = json.loads(files["input.json"])
    plan = json.loads((HERE / "BASELINE_RESTORATION_PLAN.json").read_text())
    old_rows = old_spec["modules"]
    assert old_rows[0]["module"] == INCOMING
    rows = final_rows if final_rows is not None else old_rows[1:]
    assert [r["module"] for r in rows] == plan["remaining_module_order"]
    assert [len(r["endpoints"]) for r in rows] == plan["remaining_endpoint_counts"]
    assert len(rows) == 17 and sum(len(r["endpoints"]) for r in rows) == 23
    for old, row in zip(old_rows[1:], rows):
        assert all(old[k] == row[k] for k in
                   ["module", "endpoints", "type_examples", "audit_header", "audit_layout", "imports"])
        assert old["audit"]["sha256"] == row["audit"]["sha256"]
    modules = [r["module"] for r in rows]
    counts = [len(r["endpoints"]) for r in rows]
    adapter = (HERE / "adapters/restore_incoming_eleventh_batch_acceptance.py.txt").read_text()
    ast.parse(adapter)
    results, recipes = {}, []

    e = Edits("prepare_packet.py", files["prepare_packet.py"])
    e.assignment("MODULES", modules, "Only the remaining seventeen sources are new targets")
    e.assignment("ADDED_BATCH", ast_assign(e.text, "ADDED_BATCH") + [INCOMING],
                 "The accepted original IncomingEleventh becomes a copied old target")
    e.replace('require(len(endpoints) == len(set(endpoints)) == 26, "Twenty-six distinct endpoints required")',
              'require(len(endpoints) == len(set(endpoints)) == 23, "Twenty-three distinct endpoints required")',
              "Exact new full-type count")
    e.replace('require([len(r["endpoints"]) for r in spec["modules"]] == ' + repr([len(r["endpoints"]) for r in old_rows]),
              'require([len(r["endpoints"]) for r in spec["modules"]] == ' + repr(counts),
              "Preserve the original per-module counts after copying index zero")
    old_guards = repr([(r["source"]["original_commit"], r["source"]["sha256"]) for r in old_rows])
    new_guards = repr([(r["source"]["original_commit"], r["source"]["sha256"]) for r in rows])
    e.replace(old_guards, new_guards, "Exact final source-owner/digest guard list")
    e.replace('\ndef prepare(args):', '\n' + adapter + '\ndef prepare(args):',
              "Insert the reviewed-model copy-only original-batch restorer")
    e.replace('        ("mirrored_acceptances", restore_mirrored_acceptance),\n',
              '        ("mirrored_acceptances", restore_mirrored_acceptance),\n'
              '        ("incoming_eleventh_acceptances", restore_incoming_eleventh_batch_acceptance),\n',
              "Copy accepted index zero only after all its thirty-five original imports")
    e.replace('require(dependencies == expected_union and len(dependencies) == 35',
              'require(dependencies == expected_union and len(dependencies) == 36',
              "Exact old original union count")
    e.replace('"Exact thirty-five copied original identities differ"',
              '"Exact thirty-six copied original identities differ"',
              "Old union count description")
    results[e.path], recipe = e.finish(); recipes.append(recipe)

    e = Edits("q16_reviewed_closure_gate.py", files["q16_reviewed_closure_gate.py"])
    for name, value, purpose in [
        ("MODULES", modules, "Seventeen remaining ordered targets"),
        ("COUNTS", counts, "Twenty-three original full types"),
        ("GROUPS", ast_assign(e.text, "GROUPS")[1:], "Remove accepted index-zero group from new work"),
        ("SCOPES", ast_assign(e.text, "SCOPES")[1:], "Retain each remaining target's original scope"),
        ("ADDED_BATCH", ast_assign(e.text, "ADDED_BATCH") + [INCOMING], "Copied accepted prefix is old")]:
        e.assignment(name, value, purpose)
    for before, after, purpose, count in [
        ('["batched"] * 18', '["batched"] * 17', "One audit layout for each remaining target", 1),
        ('and len(control["dependencies"]) == 35', 'and len(control["dependencies"]) == 36', "Thirty-six old imports", 1),
        ('"Exactly thirty-five staged original accepted modules required"', '"Exactly thirty-six staged original accepted modules required"', "Old import count description", 1),
        ('len(endpoints) == len(set(endpoints)) == 26, "Exactly twenty-six distinct endpoints required"',
         'len(endpoints) == len(set(endpoints)) == 23, "Exactly twenty-three distinct endpoints required"', "Exact endpoint count", 1),
        ('"Exact eighteen-new/thirty-five-old reachable closure differs"', '"Exact seventeen-new/thirty-six-old reachable closure differs"', "Preserve total reachable closure fifty-three", 1),
        ('h.NATIVE_PROCESSES == 54, "Exactly fifty-four new native proof stages required"',
         'h.NATIVE_PROCESSES == 51, "Exactly fifty-one new native proof stages required"', "Three stages for seventeen new targets", 1),
        ('EIGHTEEN_MODULES_TWENTY_SIX_ENDPOINTS_PASS', 'SEVENTEEN_MODULES_TWENTY_THREE_ENDPOINTS_PASS', "Explicit revised completion status", 2),
        ('"native_processes": 54', '"native_processes": 51', "Reported exact new native count", 1),
        (json.dumps(old_spec["scope"]["groups"]), json.dumps(SCOPE_TEXT), "Explicit accepted-prefix restoration and failure behavior", 1)]:
        e.replace(before, after, purpose, count)
    results[e.path], recipe = e.finish(); recipes.append(recipe)

    e = Edits("publish_evidence.py", files["publish_evidence.py"])
    e.assignment("MODULES", modules, "Publish only the seventeen newly attempted targets")
    old_groups = ast_assign(files["q16_reviewed_closure_gate.py"], "GROUPS")
    e.replace(repr(old_groups), repr(old_groups[1:]), "Publication groups retain the exact remaining order")
    for before, after, purpose in [
        ('EIGHTEEN_MODULES_TWENTY_SIX_ENDPOINTS_PASS', 'SEVENTEEN_MODULES_TWENTY_THREE_ENDPOINTS_PASS', "Revised success status"),
        ('len(accepted) == 18 and sum(len(row["endpoints"]) for row in accepted) == 26',
         'len(accepted) == 17 and sum(len(row["endpoints"]) for row in accepted) == 23', "Exact new completed module/type counts"),
        ('result["native_processes"] == 54', 'result["native_processes"] == 51', "Exact completed new stage count"),
        (json.dumps(old_spec["scope"]["groups"]), json.dumps(SCOPE_TEXT), "Retain complete original context in explicit scope")]:
        e.replace(before, after, purpose)
    results[e.path], recipe = e.finish(); recipes.append(recipe)

    e = Edits("workflow.template.yml", files["workflow.template.yml"])
    e.replace('Prepare eighteen frozen sources with thirty-five copied accepted imports',
              'Prepare seventeen frozen sources with thirty-six copied accepted imports',
              "Accurate preparation title")
    e.replace('Ordered compilation same-object replay and twenty-six explicit type audits',
              'Ordered compilation same-object replay and twenty-three explicit type audits',
              "Accurate imported type-audit title")
    results[e.path], recipe = e.finish(); recipes.append(recipe)

    native_start = '            before = h.NATIVE_PROCESSES'
    native_end = '            result = {'
    def native_span(text):
        start = text.index(native_start)
        return text[start:text.index(native_end, start)]
    assert native_span(results["q16_reviewed_closure_gate.py"]) == native_span(files["q16_reviewed_closure_gate.py"])
    assert pin(native_span(results["q16_reviewed_closure_gate.py"]))["bytes"] == 1015
    assert files["successor_gate.py"] == baseline["files"]["successor_gate.py"]
    scope = dict(old_spec["scope"], new_module_count=17, per_module_endpoint_counts=counts,
                 new_endpoint_count=23, new_native_processes=51, old_module_count=36,
                 groups=SCOPE_TEXT)
    report = {
        "schema": "p196-r91-remaining17-text-controls-v1",
        "status": "TEXT_ONLY_DRAFT_FINAL_SOURCE_BINDING_HELD" if final_rows is None else "TEXT_CONTROLS_BOUND_TO_SUPPLIED_FINAL_ROWS",
        "baseline_packet": pin(raw.decode()), "baseline_candidate": plan["baseline_candidate"],
        "required_primary_parent": plan["expected_primary_failure_parent"],
        "scope": scope, "recipes": recipes, "native_call_block": pin(native_span(results["q16_reviewed_closure_gate.py"])),
        "source_bindings_final": final_rows is not None,
        "workflow_runtime_permissions_timeouts_and_native_commands_unchanged": True,
        "generated_controller_executions": 0, "native_executions": 0, "ref_mutations": 0,
    }
    return results, report


if __name__ == "__main__":
    controls, report = build()
    out = HERE / "draft-controls"
    out.mkdir(exist_ok=True)
    for name, text in controls.items():
        (out / name).write_text(text)
    (HERE / "CONTROL_TEXT_RECIPES.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "files": {k: pin(v) for k, v in controls.items()},
                      "native_call_block": report["native_call_block"], "scope": report["scope"]}, indent=2))
