#!/usr/bin/env python3
"""Optional offline text validation. PREPARED, NOT EXECUTED for this review.
No controller imports, intake, process creation, network, Lean, checker or query.
"""
import argparse, ast, hashlib, json, re, textwrap
from pathlib import Path

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checkout",required=True)
    p.add_argument("--output",required=True)
    a=p.parse_args()
    root=Path(a.checkout).resolve()
    out=Path(a.output).resolve()
    expected_path=Path(__file__).with_name("expected_readbacks.json")
    e=json.loads(expected_path.read_bytes())
    rows=e["files"]
    assert len(rows)==len({r["path"] for r in rows})==246
    data={}
    parsed={}
    for r in rows:
        path=root/r["path"]
        assert path.resolve()!=out and expected_path.resolve()!=out
        raw=path.read_bytes()
        assert len(raw)==r["bytes"]
        assert hashlib.sha256(raw).hexdigest()==r["sha256"]
        assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==r["git_blob_sha"]
        data[r["path"]]=raw
        if r["path"].endswith(".py"):
            parsed[r["path"]]=ast.parse(raw,filename=r["path"])
    h,s,i=(e["paths"][k] for k in ("hosted","source","intake"))
    control=json.loads(data[h+"/control_manifest.json"])
    assert len(control["files"])==227
    expected={r["path"]:r for r in rows}
    for r in control["files"]:
        assert r["sha256"]==expected[r["path"]]["sha256"]
        assert r["bytes"]==expected[r["path"]]["bytes"]
    old={n.name:n for n in parsed[h+"/baseline_completion13_runner.py"].body if isinstance(n,ast.FunctionDef)}
    new={n.name:n for n in parsed[h+"/completion18_runner.py"].body if isinstance(n,ast.FunctionDef)}
    assert old.keys()==new.keys()
    for name in ("gate_targets","read_plan","main"):
        assert ast.dump(old[name],include_attributes=False)==ast.dump(new[name],include_attributes=False)
    manifest=json.loads(data[s+"/manifest.json"])
    registry=json.loads(data[s+"/registry.json"])["Completion18"]
    review=json.loads(data[h+"/source_interface_review.json"])
    core=json.loads(data[i+"/accepted289_core.json"])["pairs"]
    assert len(core)==289 and len(manifest["targets"])==18
    names={r["module"] for r in core}
    assert len(names)==289
    endpoints=[]
    for r in manifest["targets"]:
        assert r["module"] not in names
        assert all(not dep.startswith("P196.") or dep in names for dep in r["imports"])
        names.add(r["module"])
        endpoints.extend(r["endpoints"])
        raw=data[s+"/"+r["source_path"]]
        assert len(raw)==r["source_utf8_bytes"] and hashlib.sha256(raw).hexdigest()==r["source_sha256"]
    assert len(endpoints)==len(set(endpoints))==33
    assert registry["endpoints"]==endpoints
    assert registry["modules"]==[r["module"] for r in manifest["targets"]]
    assert registry["endpoint_modules"]=={ep:r["module"] for r in manifest["targets"] for ep in r["endpoints"]}
    assert len(registry["roots"])==5
    projection=[dict({k:r[k] for k in ("module","source_sha256","source_utf8_bytes","imports","endpoints")},scope=r["provenance"]["scope"]) for r in manifest["targets"]]
    assert projection==review["source_bindings"]
    assert review["status"]=="PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
    binding=json.loads(data[h+"/source_tree_binding.json"])
    assert binding["status"]=="ALL140_EXACT_ACTUAL_TREE_BINDINGS_PASS"
    assert binding["source_commit"]==e["source_commit"] and binding["actual_tree"]==e["source_tree"]
    assert len(binding["actual_tree_file_readbacks"])==140
    for r in binding["actual_tree_file_readbacks"]:
        b=data[r["path"]]
        assert r["exact"] and len(b)==r["utf8_bytes"]
        assert hashlib.sha256(b).hexdigest()==r["source_sha256"]
        assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==r["git_blob_sha"]
    wf=data[e["paths"]["workflow"]].decode()
    blocks=[]
    for m in re.finditer(r"(?m)^([ ]+)python3 - <<'PY'\n",wf):
        end=wf.find("\n"+m.group(1)+"PY",m.end())
        assert end>=0
        block=textwrap.dedent(wf[m.end():end])
        ast.parse(block)
        blocks.append(block)
    assert len(blocks)==5 and "continue-on-error" not in wf
    assert wf.count("        if: always()\n")==2
    assert wf.index("Validate the exact source and controller interfaces before intake")<wf.index("Download the original partially successful completion13 artifact")
    for r in rows:
        assert hashlib.sha256((root/r["path"]).read_bytes()).hexdigest()==r["sha256"]
    result={"schema":"p196-completion18-optional-offline-text-validation/v1",
      "status":"PASS_LOCAL_TEXT_AST_AND_DATA_BINDINGS_ONLY",
      "execution_kind":"OPTIONAL_OFFLINE_TEXT_VALIDATION_NO_CONTROLLER_IMPORT",
      "actual_tree_files":246,"required_inputs":227,"accepted_pairs":289,
      "new_modules":18,"new_endpoint_audits":33,"python_files_parsed":len(parsed),
      "workflow_python_blocks_parsed":5,"general_yaml_parser_executed":False,
      "controller_api_executed":False,"hosted_validator_executed":False,
      "prepare_calls":0,"read_intake_calls":0,"compiler_calls":0,
      "checker_calls":0,"downloads":0,"queries":0}
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps(result,sort_keys=True))

if __name__=="__main__":
    main()
