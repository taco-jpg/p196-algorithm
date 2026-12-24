#!/usr/bin/env python3
"""Syntax-only validation of changed gate code; never imports or runs a gate."""
from pathlib import Path
import ast,hashlib,json,re,subprocess
import yaml
ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent/"next-gate"
def digest(raw):return hashlib.sha256(raw).hexdigest()
source=(ROOT/"strict_gate.py").read_text()
baseline=(BASE/"strict_gate.py").read_text()
tree=ast.parse(source,filename="strict_gate.py")
old=yaml.safe_load((BASE/"workflow.yml").read_text())
new=yaml.safe_load((ROOT/"workflow.yml").read_text())
before=baseline[baseline.index("def limits():"):baseline.index('FOUNDATION="')]
after=source[source.index("def limits():"):source.index('FOUNDATION="')]
assert before==after
mark='        need(all((a.lean,a.checker,a.runtime_receipt,a.expected_runtime_receipt))'
old_suffix=baseline[baseline.index(mark):]
new_suffix=source[source.index(mark):]
normalized=new_suffix.replace('native_proof_invocations"]==9 and len(result["axioms"])==5','native_proof_invocations"]==6 and len(result["axioms"])==4')
assert old_suffix==normalized
runtime=(ROOT/"runtime_setup.sh").read_bytes()
policy=(ROOT/"lean_source.py").read_bytes()
assert digest(runtime)=="e138d7590a19995b5b93a4ada42a27082888e7138de51f2e011c598e63f70013"
assert digest(policy)=="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
assert runtime==(BASE/"runtime_setup.sh").read_bytes()
assert policy==(BASE/"lean_source.py").read_bytes()
candidates=None
for node in tree.body:
    if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="CANDIDATES" for t in node.targets):
        candidates=json.loads(ast.literal_eval(node.value.args[0]))
assert candidates is not None and len(candidates)==3 and sum(len(c["endpoints"]) for c in candidates)==5
previous=[s.get("run") for s in old["jobs"]["verify"]["steps"] if "run" in s]
changed=[s["run"] for s in new["jobs"]["verify"]["steps"] if "run" in s and s["run"] not in previous]
fragments=0
for run in changed:
    completed=subprocess.run(["bash","-n"],input=run,text=True,capture_output=True)
    assert completed.returncode==0,completed.stderr
    lines=run.splitlines()
    for i,line in enumerate(lines):
        if "<<'PY'" in line:
            end=next(j for j in range(i+1,len(lines)) if lines[j]=="PY")
            ast.parse("\n".join(lines[i+1:end]),filename="changed-workflow-fragment")
            fragments+=1
assert len(changed)==2 and fragments==2
assert new["jobs"]["verify"]["timeout-minutes"]==260
proof=next(s for s in new["jobs"]["verify"]["steps"] if s.get("id")=="proof")
assert proof["timeout-minutes"]==185
inputs=json.loads((ROOT/"inputs.json").read_text())
assert inputs["preparation_status"]=="PREPARATION_HOLD_ORIGINAL_PADDED_TRANSPORT_PENDING"
assert inputs["carriers"]["padded"]["bytes"] is None and inputs["carriers"]["padded"]["sha256"] is None
assert inputs["expected_new_modules"]==3 and inputs["expected_new_endpoints"]==5 and inputs["expected_new_native_stages"]==9
receipt={"schema":1,"status":"CHANGED_SOURCE_SYNTAX_PASS_PREPARATION_HELD",
 "controller_sha256":digest(source.encode()),"workflow_sha256":digest((ROOT/"workflow.yml").read_bytes()),
 "inputs_sha256":digest((ROOT/"inputs.json").read_bytes()),
 "accepted_manifest_sha256":digest((ROOT/"accepted_inputs.json").read_bytes()),
 "controller_ast_parses":1,"changed_workflow_python_fragments":fragments,"changed_bash_syntax_checks":len(changed),
 "native_executor_unchanged":True,"runtime_and_proof_suffix_unchanged_except_9_stage_5_endpoint_scope":True,
 "runtime_script_unchanged":True,"lexical_policy_unchanged":True,"unchanged_runtime_or_policy_tests_repeated":0,
 "job_minutes":260,"proof_step_minutes":185,"per_native_cpu_seconds":1200,"per_native_wall_seconds":1200,
 "compiler_invocations":0,"checker_invocations":0,"gate_invocations":0,"runtime_setup_invocations":0,
 "original_artifact_intakes":0,"git_actions":0,"missing_carrier_hold_preserved":True}
(ROOT/"syntax_receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
print(json.dumps(receipt))
