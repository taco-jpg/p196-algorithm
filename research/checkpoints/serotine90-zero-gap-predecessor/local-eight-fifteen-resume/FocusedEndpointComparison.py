#!/usr/bin/env python3
"""Focused completion of only the first observer's endpoint-qualification aggregate."""
import json
import pathlib
import re
import sys
p=pathlib.Path(__file__).resolve().parent
I=json.loads((p/"ExactInputs.json").read_text())
M=I["selected_manifest"]
B=I["baseline_manifest"]
checks=[]
available={x["module"] for x in M["providers"]}

def printed_names(source,module):
    active=[]
    opened=set()
    names=[]
    contexts=[]
    for line in source.splitlines():
        if line.startswith("namespace "):
            active.append(line[len("namespace "):].strip())
        elif line.startswith("open "):
            opened.update(line[len("open "):].split())
        elif line.startswith("end ") or line=="end":
            if active:
                active.pop()
        elif line.startswith("#print axioms "):
            name=line[len("#print axioms "):].strip()
            if "." not in name:
                assert module in active or module in opened, "missing explicit target namespace"
                contexts.append({"spelling":name,"qualification":module,
                                 "active":module in active,"opened":module in opened})
                name=module+"."+name
            else:
                contexts.append({"spelling":name,"qualification":"already fully qualified"})
            names.append(name)
    return names,contexts

for i,t in enumerate(M["targets"]):
    try:
        old=B["targets"][i+2]
        assert t["module"]==old["module"]
        assert t["audit"]==old["audit"]
        assert t["axiom_endpoints"]==old["axiom_endpoints"]
        if i:
            assert t["source"]==old["source"]
        source=I["cache_bodies"][t["source"]["git_blob"]]
        audit=I["cache_bodies"][t["audit"]["git_blob"]]
        assert re.findall(r"^import ([^\n]+)$",source,re.M)==t["imports"]
        assert set(t["imports"])<=available
        assert re.findall(r"^import ([^\n]+)$",audit,re.M)==[t["module"]]
        sp,sc=printed_names(source,t["module"])
        ap,ac=printed_names(audit,t["module"])
        assert sp==t["axiom_endpoints"]
        assert ap==t["axiom_endpoints"]
        checks.append({"module":t["module"],"pass":True,"endpoints":sp,
                       "source_context":sc,"audit_context":ac})
        available.add(t["module"])
    except Exception as e:
        checks.append({"module":t["module"],"pass":False,
                       "error":type(e).__name__+": "+str(e)})
result={"schema":"p196.local-eight-fifteen-focused-endpoints.v1",
        "status":"PASS" if all(x["pass"] for x in checks) else "FAILED",
        "original_first":"e5deba8ccc6a94fa94f2226dfbb8f9511b5e663a",
        "original_observation":"19/20 passed. The remaining aggregate compared local #print names literally with fully qualified expected endpoint names.",
        "scope":"Complete only that aggregate with explicit existing namespace/open qualification; do not rerun the other19 checks.",
        "candidate_changes":0,"controller_executions":0,"native_invocations":0,
        "checks":checks,"passed":sum(x["pass"] for x in checks),"total":len(checks)}
(p/"FocusedEndpointComparison.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"passed":result["passed"],"total":result["total"]}))
sys.exit(0 if result["status"]=="PASS" else 1)
