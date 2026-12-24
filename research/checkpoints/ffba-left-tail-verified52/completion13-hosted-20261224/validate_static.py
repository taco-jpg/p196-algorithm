#!/usr/bin/env python3
"""Blocking hosted source/control validation; no artifact intake or proof."""
import argparse,ast,hashlib,importlib.util,json,pathlib,re,subprocess,sys,textwrap
sys.dont_write_bytecode=True
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument("--checkout",required=True)
cli.add_argument("--output",required=True)
args=cli.parse_args()
ROOT=pathlib.Path(args.checkout).resolve()
OUT=pathlib.Path(args.output).resolve()
PREFIX=pathlib.Path("research/checkpoints/ffba-left-tail-verified52")
PACKET=ROOT/PREFIX/"completion13-hosted-20261224"
SOURCE=ROOT/PREFIX/"completion13-source-20261224"
INTAKE=ROOT/PREFIX/"accepted284-intake-controls-20261224"
sha=lambda raw:hashlib.sha256(raw).hexdigest()
def frozen(path,pin):
 raw=path.read_bytes()
 assert sha(raw)==pin,str(path)
 return raw
def prohibited(*args,**kwargs):
 raise AssertionError("Static validation forbids subprocess, proof and full intake")
for key in ["Popen","run","call","check_call","check_output"]:
 setattr(subprocess,key,prohibited)
def main():
 control=json.loads((PACKET/"control_manifest.json").read_bytes())
 rows=control["files"]
 assert len(rows)==len({r["path"] for r in rows})==146
 for row in rows:
  raw=frozen(ROOT/row["path"],row["sha256"])
  assert len(raw)==row["bytes"]
  if row["path"].endswith(".py"):ast.parse(raw)
 controller=(PACKET/"completion13_runner.py").read_bytes()
 baseline=(PACKET/"baseline_completion10_runner.py").read_bytes()
 assert sha(baseline)=="083da66e278e808c3bc3f73755a490408441f330a51f18ed33eeef2f2bccdad7"
 old={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(baseline).body if isinstance(n,ast.FunctionDef)}
 new={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(controller).body if isinstance(n,ast.FunctionDef)}
 assert set(old)==set(new)
 assert old["gate_targets"]==new["gate_targets"]
 assert old["read_plan"]==new["read_plan"]
 spec=importlib.util.spec_from_file_location("p196_completion13_root_static",PACKET/"completion13_runner.py")
 module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
 module.intake_adapter.prepare=prohibited
 module.intake_adapter.read_intake=prohibited
 module.prepare=module.read_plan=module.gate_targets=prohibited
 source_review,intake_review=module.reviews()
 manifest=json.loads((SOURCE/"manifest.json").read_bytes())
 registry=json.loads((SOURCE/"registry.json").read_bytes())
 core=json.loads((INTAKE/"accepted284_core.json").read_bytes())
 targets=module.target_rows(manifest,registry,core["pairs"])
 assert len(targets)==13
 assert sum(len(r["endpoints"]) for r in targets)==24
 assert len(core["pairs"])==284
 assert {r["module"] for r in core["pairs"]}.isdisjoint({r["module"] for r in targets})
 assert module.PRIOR_GATE_SHA=="59aa241d72e2ee4177a1fb261c48de396d037f732e5fd91dd1b290d3af6aab2d"
 assert module.intake_adapter.PARSER_RELATIVE=="prior278/prior270/prior255/lean_source.py"
 assert module.intake_adapter.ARTIFACT_ID==17798558060
 assert module.intake_adapter.ARTIFACT_BYTES==129939336
 assert module.intake_adapter.ARTIFACT_SHA=="5e7e308ca0a613b94d9f22b6da7f5ad5b96ce3fab304d276aa014733d7b5303f"
 assert module.LIMITS=={"address_space_bytes":8589934592,"cpu_seconds":1200,"lean_threads":1,"wall_seconds":1200}
 parser=module.load_python(INTAKE/module.intake_adapter.PARSER_RELATIVE,module.PARSER_SHA,"p196_completion13_source_parser_static")
 for row in targets:
  raw=frozen(SOURCE/row["source_path"],row["source_sha256"])
  assert len(raw)==row["source_utf8_bytes"]
  module.validate_imports(parser,raw,row["imports"],new=True)
 binding=json.loads((PACKET/"source_tree_binding.json").read_bytes())
 for row in binding["actual_tree_file_readbacks"]:
  raw=frozen(ROOT/row["path"],row["source_sha256"])
  assert len(raw)==row["utf8_bytes"] and row["exact"] is True
  assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\x00"+raw).hexdigest()==row["git_blob_sha"]
 source_paths={r["path"] for r in binding["actual_tree_file_readbacks"]}
 assert source_paths=={r["path"] for r in rows if r["path"].startswith(str(PREFIX/"completion13-source-20261224")+"/")}
 assert sum(r["utf8_bytes"] for r in binding["actual_tree_file_readbacks"])==binding["frozen_utf8_bytes"]
 intake_rows=[r for r in rows if r["path"].startswith(str(PREFIX/"accepted284-intake-controls-20261224")+"/")]
 assert len(intake_rows)==67
 workflow=(ROOT/".github/workflows/ffba-completion13.yml").read_bytes()
 wf=workflow.decode("utf-8")
 for snippet in [
  "'on':\n  push:\n    branches:\n      - research/ffba-completion13-20261224\n",
  "permissions:\n  contents: read\n  actions: read\n",
  "concurrency:\n  group: ffba-completion13\n  cancel-in-progress: false\n",
  "    timeout-minutes: 360\n",
  "      LEAN_NUM_THREADS: '1'\n      KERNEL_REPLAY_JOBS: '1'\n      KERNEL_REPLAY_BATCH_SIZE: '1'\n",
  "          persist-credentials: false\n",
  "      - name: Validate the exact source and controller interfaces before intake\n",
  "        timeout-minutes: 20\n","        timeout-minutes: 330\n",
  "        uses: actions/upload-artifact@v4\n","          if-no-files-found: error\n",
  "          retention-days: 90\n"]:
  assert snippet in wf,snippet
 assert wf.count("        if: always()\n")==2
 assert "continue-on-error" not in wf
 assert wf.index("Validate the exact source and controller interfaces before intake")<wf.index("Download the original partially successful completion10 artifact")
 assert 'python3 "$P196_PACKET/validate_static.py" --checkout "$GITHUB_WORKSPACE" --output "$RUNNER_TEMP/p196_completion13_static_validation.json"' in wf
 sparse=[".github/workflows",str(PREFIX/"completion13-hosted-20261224"),
  str(PREFIX/"completion13-source-20261224"),str(PREFIX/"accepted284-intake-controls-20261224"),
  str(PREFIX/"accepted222-artifact-inventory-preparation-20261224")]
 assert all("            "+p+"\n" in wf for p in sparse)
 assert all(any(r["path"]==p or r["path"].startswith(p+"/") for p in sparse) for r in rows)
 blocks=[]
 for found in re.finditer(r"(?m)^([ ]+)python3 - <<'PY'\n",wf):
  indent=found.group(1)
  end=wf.find("\n"+indent+"PY",found.end())
  assert end>=0
  embedded=textwrap.dedent(wf[found.end():end])
  ast.parse(embedded);blocks.append(embedded)
 assert len(blocks)==5
 assert sha((PACKET/"control_manifest.json").read_bytes()) in blocks[0]
 assert '"id":17798558060' in blocks[1]
 assert "coupling-artifact" not in wf
 assert "BEGIN_FULL_RECEIPT " in wf and "END_FULL_RECEIPT " in wf
 assert "FAILED_AND_BLOCKED_NOT_ACCEPTED" in wf
 assert "static_review_validation.json" in blocks[-1] and "static_review_validation.log" in blocks[-1]
 plan=module.plan_binding(pathlib.Path("/tmp/static-only-not-created"))
 assert plan["core284_sha256"]=="127a57a447e38dfe51aaec10e84a95d04e87ee7f5a56971742b3e72701187417"
 assert plan["completion10_original_bindings_sha256"]=="603e472caee61f82d27a570aa93901473cf31f9db664b0ef629e54262b5816e7"
 report={"schema":"p196-completion13-hosted-static-validation/v1","status":"PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE",
 "input_files":len(rows),"source_files":len(source_paths),"intake_files":67,
 "new_modules":13,"endpoints":24,"accepted_pairs":284,
 "accepted_direct_dependencies":len(manifest["accepted_direct_dependencies"]),
 "gate_function_identical_to_reviewed_completion10":True,"read_plan_identical":True,
 "gate_targets_ast_sha256":sha(new["gate_targets"].encode()),
 "controller_python_ast_parsed":True,"workflow_structure_asserted":True,"general_yaml_parser_executed":False,"workflow_execution_requires_github_yaml_parse":True,"workflow_python_blocks":5,"actual_source_tree_binding_required":True,
 "single_prior_artifact":17798558060,"subprocess_calls":0,"subprocess_calls_blocked":True,"full_reviewed_rows_and_aggregate_projection_match":True,"proof_execution":False,
 "artifact_downloads":0,"prepare_calls":0,"read_intake_calls":0,
 "controller_sha256":sha(controller),"control_manifest_sha256":sha((PACKET/"control_manifest.json").read_bytes()),
 "workflow_sha256":sha(workflow),"validator_sha256":sha(pathlib.Path(__file__).read_bytes()),
 "p196_decided":False}
 return report

try:
 report=main()
except BaseException as exc:
 report={"schema":"p196-completion13-hosted-static-validation/v1","status":"FAILED_NOT_ACCEPTED",
  "execution_kind":"HOSTED_PYTHON_STATIC_VALIDATION","error_class":type(exc).__name__,
  "error":str(exc)[:1000],"prepare_calls":0,"read_intake_calls":0,"proof_calls":0,"queries":0,"p196_decided":False}
 OUT.parent.mkdir(parents=True,exist_ok=True)
 OUT.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
 print(json.dumps(report),flush=True)
 raise
report["execution_kind"]="HOSTED_PYTHON_STATIC_VALIDATION"
OUT.parent.mkdir(parents=True,exist_ok=True)
OUT.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
print(json.dumps(report),flush=True)
