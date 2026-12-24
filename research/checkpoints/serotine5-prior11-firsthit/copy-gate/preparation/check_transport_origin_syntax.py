#!/usr/bin/env python3
"""Validate only the changed transport-origin controller syntax and pin delta."""
from pathlib import Path
import ast,hashlib,json,re
ROOT=Path(__file__).resolve().parent
def digest(raw):return hashlib.sha256(raw).hexdigest()
source=(ROOT/"strict_gate.py").read_bytes()
ast.parse(source.decode(),filename="strict_gate.py")
initial_raw=(ROOT/"syntax_receipt.initial.json").read_bytes()
initial=json.loads(initial_raw)
assert initial["status"]=="CHANGED_SOURCE_SYNTAX_PASS_PREPARATION_HELD"
workflow=(ROOT/"workflow.yml").read_text()
restored=re.sub(r"      INPUTS_SHA256: [0-9a-f]{64}","      INPUTS_SHA256: faa7cc251cee37b49385725fe5518f38107bedc5e11e057608f7f0407e275992",workflow)
assert digest(restored.encode())==initial["workflow_sha256"]
inputs=json.loads((ROOT/"inputs.json").read_text())
assert inputs["preparation_status"]=="PREPARATION_HOLD_ORIGINAL_PADDED_TRANSPORT_PENDING"
assert inputs["padded_export_inputs_sha256"] is None
assert inputs["historical_closure_inputs_sha256"]=="7bf39a53295223acd5dcea0919489e57e50f161817c7d28cfe96cda46f37e8c1"
assert inputs["carriers"]["padded"]["sha256"] is None and inputs["carriers"]["padded"]["bytes"] is None
assert inputs["control_files"]["strict_gate.py"]=={"bytes":len(source),"sha256":digest(source)}
receipt={"schema":1,"status":"CHANGED_SOURCE_SYNTAX_PASS_PREPARATION_HELD",
 "controller_sha256":digest(source),"workflow_sha256":digest(workflow.encode()),
 "inputs_sha256":digest((ROOT/"inputs.json").read_bytes()),
 "accepted_manifest_sha256":digest((ROOT/"accepted_inputs.json").read_bytes()),
 "initial_changed_source_syntax_receipt_sha256":digest(initial_raw),
 "additional_controller_ast_parses":1,"additional_bash_syntax_checks":0,
 "workflow_delta_only_inputs_sha_binding":True,"original_source_key_closure_unchanged":True,
 "actual_exporter_input_identity_pending":True,
 "unchanged_runtime_policy_tests_repeated":0,"compiler_invocations":0,"checker_invocations":0,
 "gate_invocations":0,"runtime_setup_invocations":0,"original_artifact_intakes":0,"git_actions":0}
(ROOT/"syntax_receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
print(json.dumps(receipt))
