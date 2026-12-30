#!/usr/bin/env python3
"""Check exact original074 controls and the external-import repair before Lean."""
from pathlib import Path, PurePosixPath
import ast, hashlib, json, os, shutil
PACKET=Path(os.environ["P196_PACKET"])
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162"/"evidence"
def pin(raw):
 return {"blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def main():
 assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
 assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 act=json.loads((PACKET/"ACTIVATE.json").read_bytes())
 assert act["operation_id"]=="original074-e8-numeric-history-first-entry"
 assert act["target_source"]["blob"]=="4017ac7074783f62e0fd4639779a3bc8dfaea205"
 assert act["project_provider_count"]==0
 copied=OUT/"controls";copied.mkdir(parents=True,exist_ok=False)
 rows=[]
 for row in act["controls"]:
  rel=PurePosixPath(row["path"])
  assert not rel.is_absolute() and ".." not in rel.parts
  assert row["path"].startswith(str(PACKET)+"/") or row["path"]==".github/workflows/2fda-checkpoint162-native.yml"
  path=Path.cwd()/rel;raw=path.read_bytes()
  assert pin(raw)==row["pin"],row["path"]
  if path.suffix==".py":ast.parse(raw,filename=row["path"])
  target=copied/path.name;assert not target.exists();target.write_bytes(raw)
  rows.append({"path":row["path"],"pin":row["pin"]})
 shutil.copyfile(PACKET/"ACTIVATE.json",copied/"ACTIVATE.json")
 cfg=json.loads((PACKET/"native162-inputs.json").read_bytes())
 assert cfg["parents"]==[] and len(cfg["targets"])==1
 spec=cfg["targets"][0]
 assert spec["source"]==act["target_source"] and spec["imports"]==["Std"]
 assert spec["module"]=="P196.SourceNineE8NumericHistoryWitness"
 assert spec["endpoints"]==["SourceNineE8NumericHistoryWitness.exact_numeric_history"]
 assert cfg["operation_boundary"]["source_native_entries"]==0
 old=(PACKET/"native162_driver.original.py").read_text()
 new=(PACKET/"native162_driver.py").read_text()
 delta=cfg["provenance"]["driver_delta"]
 assert old.count(delta["before"])==1 and new==old.replace(delta["before"],delta["after"])
 tree=ast.parse(new)
 func=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=="target")
 nodes=[n for n in ast.walk(func) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="missing" for t in n.targets)]
 assert len(nodes)==1
 expression=compile(ast.Expression(nodes[0].value),"<missing-import-preflight>","eval")
 tests=[(["Std"],{},[]),(["Lean","Init.Prelude"],{},[]),(["P196.Absent"],{},["P196.Absent"]),(["Std","P196.Absent"],{},["P196.Absent"]),(["P196.Present"],{"P196.Present":{}},[]),(["Std.Fake"],{},["Std.Fake"])]
 observed=[]
 for imports,expected,wanted in tests:
  result=eval(expression,{"__builtins__":{},"spec":{"imports":imports},"expected":expected},{})
  assert result==wanted,(imports,result,wanted)
  observed.append({"imports":imports,"missing":result})
 report={"schema":"p196.native074.control-preflight.v1","status":"PASSED","commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"checked_controls":rows,"external_import_tests":observed,"driver_changes":"One direct-import exemption matching the existing transitive visitor.","native_proof_invocations":0,"accepted_provider_compilations":0}
 (OUT/"control-preflight.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps({"control_preflight":"PASSED","controls":len(rows),"external_import_tests":len(observed)}),flush=True)
if __name__=="__main__":main()
