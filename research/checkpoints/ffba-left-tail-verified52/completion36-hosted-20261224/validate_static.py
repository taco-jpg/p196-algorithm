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
PACKET=ROOT/PREFIX/"completion36-hosted-20261224"
SOURCE=ROOT/PREFIX/"completion36-source-20261224"
INTAKE=ROOT/PREFIX/"accepted501-intake-controls-20261224"
sha=lambda raw:hashlib.sha256(raw).hexdigest()
def frozen(path,pin):
 raw=path.read_bytes()
 assert sha(raw)==pin,str(path)
 return raw
def prohibited(*args,**kwargs):
 raise AssertionError("Static validation forbids subprocess, proof and full intake")
for key in ["Popen","run","call","check_call","check_output"]:
 setattr(subprocess,key,prohibited)
def original_workflow_from_exact_optional(candidate):
 suffix="      - name: Export existing pinned runtime after original proof artifact\n        id: optional_runtime_export\n        if: always() && !cancelled() && steps.original_proof_artifact.outcome == 'success'\n        continue-on-error: true\n        timeout-minutes: 6\n        env:\n          EXPECTED_RUNTIME_EXPORTER_SHA256: \"145d6c4577377b953ba733b0f64c4ec275156b47b439e08ae73d0bdc1be5feeb\"\n          ORIGINAL_PROOF_ARTIFACT_ID: ${{ steps.original_proof_artifact.outputs.artifact-id }}\n        run: |\n          set -euo pipefail\n          exporter=\"$P196_PACKET/optional_toolkit/export_existing_runtime.py\"\n          printf '%s  %s\\n' \"$EXPECTED_RUNTIME_EXPORTER_SHA256\" \"$exporter\" | sha256sum --check --strict\n          python3 \"$exporter\" \\\n            --work \"$RUNNER_TEMP/p196_exact501_completion36\" \\\n            --checker-root \"$RUNNER_TEMP/ffba-completion36-official-checker\" \\\n            --output \"$RUNNER_TEMP/p196_completion36_optional_runtime\" \\\n            --proof-artifact-id \"$ORIGINAL_PROOF_ARTIFACT_ID\"\n      - name: Save optional runtime separately after original proof evidence\n        if: always() && !cancelled() && steps.optional_runtime_export.outcome != 'skipped'\n        continue-on-error: true\n        timeout-minutes: 10\n        uses: actions/upload-artifact@v4\n        with:\n          name: p196-optional-pinned-runtime-completion36-${{ github.run_id }}-${{ github.run_attempt }}\n          path: ${{ runner.temp }}/p196_completion36_optional_runtime\n          if-no-files-found: warn\n          compression-level: 0\n          retention-days: 90\n"
 marker="      - name: Save original closure and all proof and failure records\n"
 identifier="        id: original_proof_artifact\n"
 assert sha(suffix.encode())=="388da1daa621b26c8cd0f95e42a56df6670f6e61adaa9178a948991e3d406cff"
 assert len(re.findall(r"^      - name:",suffix,re.M))==2
 assert candidate.endswith(suffix),"Optional output steps differ from the exact reviewed suffix"
 prefix=candidate[:-len(suffix)]
 assert prefix.count(marker+identifier)==1,"Original evidence upload identifier differs"
 assert prefix.count(identifier)==1,"Unexpected original evidence upload identifier"
 return prefix.replace(marker+identifier,marker)

def main():
 control=json.loads((PACKET/"control_manifest.json").read_bytes())
 rows=control["files"]
 assert len(rows)==len({r["path"] for r in rows})==1966
 for row in rows:
  raw=frozen(ROOT/row["path"],row["sha256"])
  assert len(raw)==row["bytes"]
  if row["path"].endswith(".py"):ast.parse(raw)
 controller=(PACKET/"completion36_runner.py").read_bytes()
 baseline=(PACKET/"baseline_completion13_runner.py").read_bytes()
 assert sha(baseline)=="f664c639f425d97457f018170acaa4de89ee6f1e1152b20b872f8079170e2b45"
 old={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(baseline).body if isinstance(n,ast.FunctionDef)}
 new={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(controller).body if isinstance(n,ast.FunctionDef)}
 assert set(old)==set(new)
 assert old["gate_targets"]==new["gate_targets"]
 assert old["read_plan"]==new["read_plan"]
 assert old["main"]==new["main"]
 spec=importlib.util.spec_from_file_location("p196_completion36_root_static",PACKET/"completion36_runner.py")
 module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
 module.intake_adapter.prepare=prohibited
 module.intake_adapter.read_intake=prohibited
 module.prepare=module.read_plan=module.gate_targets=prohibited
 source_review,intake_review=module.reviews()
 manifest=json.loads((SOURCE/"manifest.json").read_bytes())
 registry=json.loads((SOURCE/"registry.json").read_bytes())
 core=json.loads((INTAKE/"accepted501_core.json").read_bytes())
 targets=module.target_rows(manifest,registry,core["pairs"])
 assert len(targets)==24
 assert sum(len(r["endpoints"]) for r in targets)==61
 assert len(core["pairs"])==501
 assert {r["module"] for r in core["pairs"]}.isdisjoint({r["module"] for r in targets})
 assert module.PRIOR_GATE_SHA=="ef4491c5587ffdd19d157fe715fcfc81e1e99d5a4e68d742aa179c604b7ad3ca"
 assert module.intake_adapter.PARSER_RELATIVE=="prior488/prior486/prior470/prior461/prior444/prior439/prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py"
 assert module.intake_adapter.ARTIFACT_ID==17855232578
 assert module.intake_adapter.ARTIFACT_BYTES==541178142
 assert module.intake_adapter.ARTIFACT_SHA=="ea9295528ce3d92458a297970f12b2c38cf4d89a51083725ea66362c3deacc6a"
 assert module.LIMITS=={"address_space_bytes":8589934592,"cpu_seconds":1200,"lean_threads":1,"wall_seconds":1200}
 parser=module.load_python(INTAKE/module.intake_adapter.PARSER_RELATIVE,module.PARSER_SHA,"p196_completion36_source_parser_static")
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
 assert source_paths=={r["path"] for r in rows if r["path"].startswith(str(PREFIX/"completion36-source-20261224")+"/")}
 assert sum(r["utf8_bytes"] for r in binding["actual_tree_file_readbacks"])==binding["source_packet_utf8_bytes"]
 intake_rows=[r for r in rows if r["path"].startswith(str(PREFIX/"accepted501-intake-controls-20261224")+"/")]
 assert len(intake_rows)==1004
 workflow=(ROOT/".github/workflows/ffba-completion36.yml").read_bytes()
 candidate_wf=workflow.decode("utf-8")
 wf=original_workflow_from_exact_optional(candidate_wf)
 optional_exporter_relative="research/checkpoints/ffba-left-tail-verified52/completion36-hosted-20261224/optional_toolkit/export_existing_runtime.py"
 optional_exporter=frozen(ROOT/optional_exporter_relative,"145d6c4577377b953ba733b0f64c4ec275156b47b439e08ae73d0bdc1be5feeb")
 assert any(r["path"]==optional_exporter_relative and r["sha256"]=="145d6c4577377b953ba733b0f64c4ec275156b47b439e08ae73d0bdc1be5feeb" and r["bytes"]==len(optional_exporter) for r in rows)
 for snippet in [
  "'on':\n  push:\n    branches:\n      - research/ffba-completion36-20261224\n",
  "permissions:\n  contents: read\n  actions: read\n",
  "concurrency:\n  group: ffba-completion36\n  cancel-in-progress: false\n",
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
 assert wf.index("Validate the exact source and controller interfaces before intake")<wf.index("Download the original partially successful completion35 artifact")
 assert 'python3 "$P196_PACKET/validate_static.py" --checkout "$GITHUB_WORKSPACE" --output "$RUNNER_TEMP/p196_completion36_static_validation.json"' in wf
 sparse=[".github/workflows",str(PREFIX/"completion36-hosted-20261224"),
  str(PREFIX/"completion36-source-20261224"),str(PREFIX/"accepted501-intake-controls-20261224"),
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
 assert '"id":17855232578' in blocks[1]
 assert "coupling-artifact" not in wf
 assert "BEGIN_FULL_RECEIPT " in wf and "END_FULL_RECEIPT " in wf
 assert "FAILED_AND_BLOCKED_NOT_ACCEPTED" in wf
 assert "static_review_validation.json" in blocks[-1] and "static_review_validation.log" in blocks[-1]
 plan=module.plan_binding(pathlib.Path("/tmp/static-only-not-created"))
 assert plan["core501_sha256"]=="794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77"
 assert plan["completion35_original_bindings_sha256"]=="d09bdad80832015b913fd8dea0dc1172ee7bd391f2a50cc8146eb9e2b8f613fb"
 report={"schema":"p196-completion36-hosted-static-validation/v1","status":"PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE",
 "input_files":len(rows),"source_files":len(source_paths),"intake_files":1004,
 "new_modules":24,"endpoints":61,"accepted_pairs":501,
 "accepted_direct_dependencies":len(manifest["accepted_direct_dependencies"]),
 "gate_function_identical_to_reviewed_completion13":True,"read_plan_identical":True,
 "gate_targets_ast_sha256":sha(new["gate_targets"].encode()),
 "controller_python_ast_parsed":True,"workflow_structure_asserted":True,"general_yaml_parser_executed":False,"workflow_execution_requires_github_yaml_parse":True,"workflow_python_blocks":5,"actual_source_tree_binding_required":True,
 "single_prior_artifact":17855232578,"subprocess_calls":0,"subprocess_calls_blocked":True,"full_reviewed_rows_and_aggregate_projection_match":True,"proof_execution":False,
 "artifact_downloads":0,"prepare_calls":0,"read_intake_calls":0,
 "controller_sha256":sha(controller),"control_manifest_sha256":sha((PACKET/"control_manifest.json").read_bytes()),
 "workflow_sha256":sha(workflow),"original_workflow_after_optional_inverse_sha256":sha(wf.encode()),"exact_optional_output_steps":2,"optional_exporter_sha256":"145d6c4577377b953ba733b0f64c4ec275156b47b439e08ae73d0bdc1be5feeb","validator_sha256":sha(pathlib.Path(__file__).read_bytes()),
 "p196_decided":False}
 return report

try:
 report=main()
except BaseException as exc:
 report={"schema":"p196-completion36-hosted-static-validation/v1","status":"FAILED_NOT_ACCEPTED",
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
