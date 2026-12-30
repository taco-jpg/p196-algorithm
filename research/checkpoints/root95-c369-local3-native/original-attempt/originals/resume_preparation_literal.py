#!/usr/bin/env python3
"""Resume input preparation after exact additional bootstrap files were materialized."""
import importlib.util,json,pathlib,shutil
HERE=pathlib.Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("local_envelope",HERE/"local_envelope.py")
E=importlib.util.module_from_spec(spec);spec.loader.exec_module(E)
config=json.loads((E.TEMP/"config.json").read_text())
assert not (E.OUT/"LOCAL_PREPARATION.json").exists()
assert not (E.OUT/"target-work").exists()
assert not (E.OUT/"dependency-scheduler.json").exists()
assert E.pin(E.ROOT/E.PACKET/"run_gate.py")==E.CONTROLLER
bootstrap=json.loads((HERE/"BOOTSTRAP_LITERAL_CLOSURE.json").read_text())
checked=[]
for row in bootstrap["all_literal_pins"]:
 p=E.ROOT/row["path"];assert p.is_file() and not p.is_symlink()
 got=E.pin(p);assert got["bytes"]==row["bytes"] and got["sha256"]==row["sha256"]
 b=row.get("blob") or row.get("git_blob")
 if b is not None:assert got["git_blob"]==b
 checked.append({"path":row["path"],**got})
E.save(E.OUT/"local-bootstrap-literal-restoration.json",{"source_commit":E.SOURCE,"status":"ALL_ADDITIONAL_LITERAL_BOOTSTRAP_PINS_MATCH","files":checked,"controller_changed":False,"native_invocations":0})
shutil.copyfile(HERE/"resume_preparation_literal.py",E.OUT/"resume_preparation_literal.py")
stages=[
 ("preflight-after-literal-closure-restoration",["python3","-B",str(E.ROOT/E.PACKET/"run_gate.py"),"preflight"]),
 ("fixture",["python3","-B",str(E.ROOT/"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c269-legacy-r1-transport-offline-synthetic-tests.py.txt"),str(E.ROOT/"research/checkpoints/serotine94-ten-seventeen-six-20261224/inputs/c269-legacy-r1-git-blob-transport.py")]),
 ("restore",["python3","-B",str(E.ROOT/E.PACKET/"run_gate.py"),"restore"])]
for name,argv in stages:
 r=E.run_stage(name,argv,config)
 assert r["returncode"]==0,name
shutil.copyfile(E.OUT/"local-fixture-stdout.log",E.OUT/"legacy-r1-transport-synthetic-tests.json")
E.tools_reuse(config)
E.save(E.OUT/"LOCAL_PREPARATION.json",{"status":"READY_FOR_UNCHANGED_VERIFY","native_targets_started":0,"observed_at":E.now(),"local_execution_id":config["local_execution_id"],"successful_preflight_receipt":"local-preflight-after-literal-closure-restoration-outcome.json","original_failed_preflight_retained":True})
print("LOCAL_PREPARATION_READY",flush=True)
