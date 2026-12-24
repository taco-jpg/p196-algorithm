#!/usr/bin/env python3
"""Syntax and frozen-binding checks only; never imports or runs the gate."""
import ast,hashlib,json,re,subprocess
from pathlib import Path
import yaml
ROOT=Path(__file__).resolve().parent
receipt={"schema":1,"status":"RUNNING","compiler_invocations":0,"checker_invocations":0,
         "gate_invocations":0,"runtime_setup_invocations":0,"shell_syntax_checks":[],"python_fragments":0}
def identity(path):
    data=path.read_bytes()
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
def parse_python(text):
    ast.parse(text);receipt["python_fragments"]+=1
def shell_syntax(text,label):
    p=subprocess.run(["bash","--noprofile","--norc","-n"],input=text,text=True,capture_output=True,timeout=10)
    receipt["shell_syntax_checks"].append({"label":label,"exit_code":p.returncode,"stdout":p.stdout,"stderr":p.stderr})
    if p.returncode:raise ValueError("Shell syntax failed: "+label)
    for match in re.finditer(r"<<'PY'\n(.*?)\nPY(?:\n|$)",text,re.S):parse_python(match.group(1))
try:
    receipt["files"]={n:identity(ROOT/n) for n in ("strict_gate.py","runtime_setup.sh","workflow.yml","inputs.json","accepted_inputs.json","lean_source.py")}
    controller=(ROOT/"strict_gate.py").read_text()
    parse_python(controller)
    tree=ast.parse(controller)
    node=next(n.value for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="CANDIDATES" for t in n.targets))
    candidates=json.loads(ast.literal_eval(node.args[0]))
    assert len(candidates)==2 and sum(len(r["endpoints"]) for r in candidates)==4
    for row in candidates:
        path=ROOT/row["audit"]["path"]
        assert identity(path)=={k:row["audit"][k] for k in ("bytes","sha256")}
        text=path.read_text()
        assert text.count("#check (")==len(row["endpoints"])
        assert re.findall(r"(?m)^#print axioms (\S+)\s*$",text)==row["endpoints"]
    plan=json.loads((ROOT/"inputs.json").read_text())
    for name,binding in plan["control_files"].items():assert identity(ROOT/name)==binding
    workflow=yaml.load((ROOT/"workflow.yml").read_text(),Loader=yaml.BaseLoader)
    job=workflow["jobs"]["verify"]
    assert workflow["permissions"]=={"contents":"read"}
    assert workflow["on"]["push"]["branches"]==["research/serotine5-rank-certificate"]
    assert job["env"]["INPUTS_SHA256"]==identity(ROOT/"inputs.json")["sha256"]
    assert job["steps"][0]["with"]["persist-credentials"]=="false"
    shell_syntax((ROOT/"runtime_setup.sh").read_text(),"runtime_setup.sh")
    for step in job["steps"]:
        if "run" in step:shell_syntax(step["run"],step["name"])
    receipt["status"]="SYNTAX_AND_CONTROL_BINDINGS_PASS"
except Exception as error:
    receipt["status"]="FAILED";receipt["error"]={"type":type(error).__name__,"message":str(error)}
    raise
finally:
    receipt["syntax_checker_identity"]=identity(Path(__file__))
    (ROOT/"syntax_receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    print(json.dumps(receipt,sort_keys=True))
