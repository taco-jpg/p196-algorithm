#!/usr/bin/env python3
"""Blocking local selected-source/control validation; immutable full history remains Git-bound; no intake or proof."""
import argparse,ast,hashlib,importlib.util,json,pathlib,re,subprocess,sys,textwrap
sys.dont_write_bytecode=True
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument("--checkout",required=True)
cli.add_argument("--output",required=True)
args=cli.parse_args()
ROOT=pathlib.Path(args.checkout).resolve()
OUT=pathlib.Path(args.output).resolve()
PREFIX=pathlib.Path("research/checkpoints/ffba-left-tail-verified52")
PACKET=ROOT/PREFIX/"completion37-hosted-20261224"
SOURCE=ROOT/PREFIX/"completion37-source-20261224"
INTAKE=ROOT/PREFIX/"accepted506-intake-controls-20261224"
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
 suffix="      - name: Export existing pinned runtime after original proof artifact\n        id: optional_runtime_export\n        if: always() && !cancelled() && steps.original_proof_artifact.outcome == 'success'\n        continue-on-error: true\n        timeout-minutes: 6\n        env:\n          EXPECTED_RUNTIME_EXPORTER_SHA256: \"145d6c4577377b953ba733b0f64c4ec275156b47b439e08ae73d0bdc1be5feeb\"\n          ORIGINAL_PROOF_ARTIFACT_ID: ${{ steps.original_proof_artifact.outputs.artifact-id }}\n        run: |\n          set -euo pipefail\n          exporter=\"$P196_PACKET/optional_toolkit/export_existing_runtime.py\"\n          printf '%s  %s\\n' \"$EXPECTED_RUNTIME_EXPORTER_SHA256\" \"$exporter\" | sha256sum --check --strict\n          python3 \"$exporter\" \\\n            --work \"$RUNNER_TEMP/p196_exact506_completion37\" \\\n            --checker-root \"$RUNNER_TEMP/ffba-completion37-official-checker\" \\\n            --output \"$RUNNER_TEMP/p196_completion37_optional_runtime\" \\\n            --proof-artifact-id \"$ORIGINAL_PROOF_ARTIFACT_ID\"\n      - name: Save optional runtime separately after original proof evidence\n        if: always() && !cancelled() && steps.optional_runtime_export.outcome != 'skipped'\n        continue-on-error: true\n        timeout-minutes: 10\n        uses: actions/upload-artifact@v4\n        with:\n          name: p196-optional-pinned-runtime-completion37-${{ github.run_id }}-${{ github.run_attempt }}\n          path: ${{ runner.temp }}/p196_completion37_optional_runtime\n          if-no-files-found: warn\n          compression-level: 0\n          retention-days: 90\n"
 marker="      - name: Save original closure and all proof and failure records\n"
 identifier="        id: original_proof_artifact\n"
 assert sha(suffix.encode())=="b950cff12fbe8a4da4d28dabc3b82a4096cffd6ae4fa933541a443961c897163"
 assert len(re.findall(r"^      - name:",suffix,re.M))==2
 assert candidate.endswith(suffix),"Optional output steps differ from the exact reviewed suffix"
 prefix=candidate[:-len(suffix)]
 assert prefix.count(marker+identifier)==1,"Original evidence upload identifier differs"
 assert prefix.count(identifier)==1,"Unexpected original evidence upload identifier"
 return prefix.replace(marker+identifier,marker)

NATIVE_CONTROL_MANIFEST_SHA="03911d4f440a54bbd556e42a37b110410f9cb0f2aea2a02ccc1f67d6abf9d7e5"
NATIVE_SOURCE_BINDING_SHA="4729967844b5ff82e322d620cfdc2756e7cb97a7275f2c4a6cc18559cc224413"
NATIVE_MANIFEST_SHA="81a4c69bf377a9b879f913ecfeac991d6b59c0a6f82580775e8b4ddb112fbcf5"
NATIVE_CHECKOUT=pathlib.Path("/tmp/p196-completion37-native-checkout")
NATIVE_WORK=pathlib.Path("/dev/shm/p196-exact506-completion37")
NATIVE_LEAN=pathlib.Path("/dev/shm/p196-native-runtime36/lean4/bin/lean")
NATIVE_CHECKER=pathlib.Path("/dev/shm/p196-native-runtime36/checker/.lake/build/bin/lean4checker")
NATIVE_ORIGINAL=pathlib.Path("/dev/shm/p196-preserved-original36/P196_Completion36_Original_51818078399.zip")

def local_execution_partition(rows):
 assert ROOT==NATIVE_CHECKOUT.resolve(),"Unexpected native checkout"
 assert not NATIVE_WORK.exists(),"Native work already exists; no silent restart"
 assert NATIVE_ORIGINAL.is_file() and NATIVE_ORIGINAL.stat().st_size==153528871
 assert sha(NATIVE_LEAN.read_bytes())=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
 assert sha(NATIVE_CHECKER.read_bytes())=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
 assert OUT!=ROOT and ROOT not in OUT.parents and OUT!=NATIVE_WORK and NATIVE_WORK not in OUT.parents
 binding=json.loads(frozen(PACKET/"source_tree_binding.json",NATIVE_SOURCE_BINDING_SHA))
 manifest=json.loads(frozen(SOURCE/"manifest.json",NATIVE_MANIFEST_SHA))
 assert binding["source_commit"]=="0f2285fd8bbc3ae78c69c9c2fc64b66f26b81c81"
 assert binding["source_tree"]=="5810a5e598b1c6010068647bd260dfd435b1d9fe"
 assert binding["source_subtree"]=="0f2127757a9437cd4866fc13fe1d267639ada0ce"
 source_prefix=str(PREFIX/"completion37-source-20261224")+"/"
 bound={r["path"]:r for r in binding["actual_tree_file_readbacks"]}
 published={r["path"]:r for r in rows if r["path"].startswith(source_prefix)}
 assert len(bound)==len(published)==1064 and set(bound)==set(published)
 for path,row in bound.items():
  assert row["exact"] is True and row["source_sha256"]==published[path]["sha256"]
  assert row["utf8_bytes"]==published[path]["bytes"]
  assert re.fullmatch(r"[0-9a-f]{40}",row["git_blob_sha"])
  assert row["path"]==source_prefix+row["relative_path"] and ".." not in pathlib.PurePosixPath(row["relative_path"]).parts
 selected={source_prefix+r["source_path"] for r in manifest["targets"]}
 assert len(selected)==36 and len(manifest["targets"])==36
 local_source=selected|{source_prefix+"manifest.json",source_prefix+"registry.json"}
 assert len(local_source)==38 and local_source.issubset(bound)
 omitted=set(bound)-local_source
 assert len(omitted)==1026
 local_rows=[r for r in rows if r["path"] not in omitted]
 assert len(local_rows)==226 and len(local_rows)+len(omitted)==len(rows)
 return local_source,omitted,local_rows

def main():
 control=json.loads(frozen(PACKET/"control_manifest.json",NATIVE_CONTROL_MANIFEST_SHA))
 rows=control["files"]
 assert len(rows)==len({r["path"] for r in rows})==1252
 local_source,omitted_source_paths,local_rows=local_execution_partition(rows)
 for row in local_rows:
  raw=frozen(ROOT/row["path"],row["sha256"])
  assert len(raw)==row["bytes"]
  if row["path"].endswith(".py"):ast.parse(raw)
 controller=(PACKET/"completion37_runner.py").read_bytes()
 baseline=(PACKET/"baseline_completion13_runner.py").read_bytes()
 assert sha(baseline)=="f664c639f425d97457f018170acaa4de89ee6f1e1152b20b872f8079170e2b45"
 old={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(baseline).body if isinstance(n,ast.FunctionDef)}
 new={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(controller).body if isinstance(n,ast.FunctionDef)}
 assert set(old)==set(new)
 assert old["gate_targets"]==new["gate_targets"]
 assert old["read_plan"]==new["read_plan"]
 assert old["main"]==new["main"]
 spec=importlib.util.spec_from_file_location("p196_completion37_root_static",PACKET/"completion37_runner.py")
 module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
 module.intake_adapter.prepare=prohibited
 module.intake_adapter.read_intake=prohibited
 module.prepare=module.read_plan=module.gate_targets=prohibited
 source_review,intake_review=module.reviews()
 manifest=json.loads((SOURCE/"manifest.json").read_bytes())
 registry=json.loads((SOURCE/"registry.json").read_bytes())
 core=json.loads((INTAKE/"accepted506_core.json").read_bytes())
 targets=module.target_rows(manifest,registry,core["pairs"])
 assert len(targets)==36
 assert sum(len(r["endpoints"]) for r in targets)==83
 assert len(core["pairs"])==506
 assert {r["module"] for r in core["pairs"]}.isdisjoint({r["module"] for r in targets})
 assert module.PRIOR_GATE_SHA=="089ed8565bcc1be7507d16f4af4c8c7661e47c16afd892f6550922797ddacd94"
 assert module.intake_adapter.PARSER_RELATIVE=="helpers/lean_source.py"
 assert module.intake_adapter.ARTIFACT_ID==17860712870
 assert module.intake_adapter.ARTIFACT_BYTES==153528871
 assert module.intake_adapter.ARTIFACT_SHA=="c4db6749790229c5ad5781f816f1c6cd2e630cf7046b4861e15560def4a7cca1"
 assert module.LIMITS=={"address_space_bytes":8589934592,"cpu_seconds":1200,"lean_threads":1,"wall_seconds":1200}
 parser=module.load_python(INTAKE/module.intake_adapter.PARSER_RELATIVE,module.PARSER_SHA,"p196_completion37_source_parser_static")
 for row in targets:
  raw=frozen(SOURCE/row["source_path"],row["source_sha256"])
  assert len(raw)==row["source_utf8_bytes"]
  module.validate_imports(parser,raw,row["imports"],new=True)
 binding=json.loads((PACKET/"source_tree_binding.json").read_bytes())
 for row in binding["actual_tree_file_readbacks"]:
  if row["path"] in omitted_source_paths:
   continue
  assert row["path"] in local_source
  raw=frozen(ROOT/row["path"],row["source_sha256"])
  assert len(raw)==row["utf8_bytes"] and row["exact"] is True
  assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\x00"+raw).hexdigest()==row["git_blob_sha"]
 source_paths={r["path"] for r in binding["actual_tree_file_readbacks"]}
 assert source_paths=={r["path"] for r in rows if r["path"].startswith(str(PREFIX/"completion37-source-20261224")+"/")}
 assert sum(r["utf8_bytes"] for r in binding["actual_tree_file_readbacks"])==binding["source_packet_utf8_bytes"]
 intake_rows=[r for r in rows if r["path"].startswith(str(PREFIX/"accepted506-intake-controls-20261224")+"/")]
 assert len(intake_rows)==178
 workflow=(ROOT/".github/workflows/ffba-completion37.yml").read_bytes()
 candidate_wf=workflow.decode("utf-8")
 wf=original_workflow_from_exact_optional(candidate_wf)
 optional_exporter_relative="research/checkpoints/ffba-left-tail-verified52/completion37-hosted-20261224/optional_toolkit/export_existing_runtime.py"
 optional_exporter=frozen(ROOT/optional_exporter_relative,"145d6c4577377b953ba733b0f64c4ec275156b47b439e08ae73d0bdc1be5feeb")
 assert any(r["path"]==optional_exporter_relative and r["sha256"]=="145d6c4577377b953ba733b0f64c4ec275156b47b439e08ae73d0bdc1be5feeb" and r["bytes"]==len(optional_exporter) for r in rows)
 for snippet in [
  "'on':\n  push:\n    branches:\n      - research/ffba-completion37-20261224\n",
  "permissions:\n  contents: read\n  actions: read\n",
  "concurrency:\n  group: ffba-completion37\n  cancel-in-progress: false\n",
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
 assert wf.index("Validate the exact source and controller interfaces before intake")<wf.index("Download the original partially successful completion36 artifact")
 assert 'python3 "$P196_PACKET/validate_static.py" --checkout "$GITHUB_WORKSPACE" --output "$RUNNER_TEMP/p196_completion37_static_validation.json"' in wf
 sparse=[".github/workflows",str(PREFIX/"completion37-hosted-20261224"),
  str(PREFIX/"completion37-source-20261224"),str(PREFIX/"accepted506-intake-controls-20261224"),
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
 assert '"id":17860712870' in blocks[1]
 assert "coupling-artifact" not in wf
 assert "BEGIN_FULL_RECEIPT " in wf and "END_FULL_RECEIPT " in wf
 assert "FAILED_AND_BLOCKED_NOT_ACCEPTED" in wf
 assert "static_review_validation.json" in blocks[-1] and "static_review_validation.log" in blocks[-1]
 plan=module.plan_binding(pathlib.Path("/tmp/static-only-not-created"))
 assert plan["core506_sha256"]=="cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57"
 assert plan["completion36_original_bindings_sha256"]=="abe50a906262191be2970b237ff2c5d5a52eec67bef5141b796fe73e28c03698"
 report={"schema":"p196-completion37-native-static-validation/v1","status":"PASS_NATIVE_SELECTED_SOURCE_CONTROL_AND_IMMUTABLE_HISTORY_BINDING",
 "input_files":len(rows),"source_files":len(source_paths),"intake_files":178,
 "execution_context":"LOCAL_NATIVE_STATIC_SELECTED_SOURCE_AND_IMMUTABLE_HISTORY_BINDING",
 "local_input_files":len(local_rows),"local_source_files":len(local_source),
 "immutable_history_files_adopted_from_published_binding":len(omitted_source_paths),
 "all_published_source_bytes_read_locally":False,"all36_selected_source_bytes_read_locally":True,
 "source_commit":"0f2285fd8bbc3ae78c69c9c2fc64b66f26b81c81","source_tree":"5810a5e598b1c6010068647bd260dfd435b1d9fe",
 "source_binding_sha256":NATIVE_SOURCE_BINDING_SHA,"fresh_native_work":str(NATIVE_WORK),
 "restored_runtime_binaries_hash_checked":True,"original_archive_stat_only_before_prepare":True,
 "new_modules":36,"endpoints":83,"accepted_pairs":506,
 "accepted_direct_dependencies":len(manifest["accepted_direct_dependencies"]),
 "gate_function_identical_to_reviewed_completion13":True,"read_plan_identical":True,
 "gate_targets_ast_sha256":sha(new["gate_targets"].encode()),
 "controller_python_ast_parsed":True,"workflow_structure_asserted":True,"general_yaml_parser_executed":False,"workflow_execution_requires_github_yaml_parse":True,"workflow_python_blocks":5,"actual_source_tree_binding_required":True,
 "single_prior_artifact":17860712870,"subprocess_calls":0,"subprocess_calls_blocked":True,"full_reviewed_rows_and_aggregate_projection_match":True,"proof_execution":False,
 "artifact_downloads":0,"prepare_calls":0,"read_intake_calls":0,
 "controller_sha256":sha(controller),"control_manifest_sha256":sha((PACKET/"control_manifest.json").read_bytes()),
 "workflow_sha256":sha(workflow),"original_workflow_after_optional_inverse_sha256":sha(wf.encode()),"exact_optional_output_steps":2,"optional_exporter_sha256":"145d6c4577377b953ba733b0f64c4ec275156b47b439e08ae73d0bdc1be5feeb","validator_sha256":sha(pathlib.Path(__file__).read_bytes()),
 "p196_decided":False}
 return report

try:
 report=main()
except BaseException as exc:
 report={"schema":"p196-completion37-native-static-validation/v1","status":"FAILED_NOT_ACCEPTED",
  "execution_kind":"LOCAL_NATIVE_PYTHON_STATIC_VALIDATION","error_class":type(exc).__name__,
  "error":str(exc)[:1000],"prepare_calls":0,"read_intake_calls":0,"proof_calls":0,"queries":0,"p196_decided":False}
 OUT.parent.mkdir(parents=True,exist_ok=True)
 OUT.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
 print(json.dumps(report),flush=True)
 raise
report["execution_kind"]="LOCAL_NATIVE_PYTHON_STATIC_VALIDATION"
OUT.parent.mkdir(parents=True,exist_ok=True)
OUT.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
print(json.dumps(report),flush=True)
