from pathlib import Path
import hashlib,json,re,ast
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");O=R/"native636";B=R/"native635_reconstructed/sealed_author";C=O/"controls";P=O/"provider"
rows=[]
def ck(n,v):rows.append({"id":n,"pass":bool(v)})
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def run():
 provider=(P/"copy_original635_selected317.py").read_text();harness=(C/"run_new_targets.py").read_text();runtime=(C/"restore_runtime36.py").read_text();workflow=(C/"workflow.template.yml.txt").read_text()
 for x in ['acceptance["accepted_ordinals"] == [649, 650, 651, 652]','acceptance["new_pairs"] == core["pairs"][648:652]','plan["paths"]["provider_work_children"]["original634"]','"p196_native635_original634_copy313"','len(originals) == 4','[1, 2, 3, 4]','plan["targets"][:4]','acceptance["failed_target"]["position"] == 5','spec["opened_member_body_limit"] == 635','receipt["opened_archive_member_bodies"] <= 635','len(resolved) == 635','len(copied) == 317','MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES','require(len(infos) <= 10000','P196_Original635_52037595427.zip','return copy635(packet, work)']:
  ck("provider field "+x,x in provider)
 ck("old runtime key absent",'provider_work_children"]["original633"]' not in provider)
 constants={n.targets[0].id:ast.literal_eval(n.value) for n in ast.parse(provider).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and isinstance(n.value,ast.Constant)}
 for k,v in {"ARTIFACT_ID":17947780056,"ARTIFACT_BYTES":1026860409,"PAIR_BYTES":230679447,"MAX_TOTAL":791096025,"CORE_SHA":sha(C/"core652.json"),"SPEC_SHA":sha(P/"copy635_spec.json"),"MAIN_ROOT":"p196_native635_five_ten_sources_remaining/lean","RUNTIME_SUFFIX":"p196_native635_original634_copy313/runtime/P196_Completion36_Runtime_51818078399.zip"}.items():ck("provider constant "+k,constants.get(k)==v)
 for x in ['len(targets) == 1','len({t["module"] for t in targets}) == 1','sum(len(t["expected_audits"]) for t in targets) == 8','"new_target_count": 1, "expected_audit_count": 8','selected_bytes == plan["provider_catalog"]["selected_bytes"] == 230679447','len(actual_staged) == 634','report["builder_call_attempts"] == 1','sum(len(r["axioms"]) for r in report["completed_targets"]) == 8','PASS_1_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING','"all317_and1_sources_tools_and_verified_prefix_unchanged"','"all317_provider_pairs_runtime_zip_and_receipts_unchanged"','"completed_targets": report["completed_targets"]','"active_target": report.get("active_target")','"original_result_sha256": sha(output)']:
  ck("harness field "+x,x in harness)
 for text,label in [(harness,"harness"),(runtime,"runtime")]:
  ck("plan literal "+label,'PLAN_SHA = "'+sha(C/"target_plan.json")+'"' in text)
  ck("copy635 CLI "+label,'--copy635-work' in text and 'args.copy635_work' in text)
  ck("652 authority "+label,'== 652' in text)
  ck("runtime transport "+label,'ORIGINAL635_PROVIDER_SAVED_RUNTIME_ZIP' in text)
 ck("runtime artifact label",'rec["transport_artifact_id"] = 17947780056' in runtime)
 ck("runtime no download invocation",'download_artifact(' not in runtime)
 ck("provider sole historical download route",'.build(' not in provider and 'subprocess.run(' not in provider and 'module.download_artifact(' in provider)
 ck("old target counts absent",all(x not in harness for x in ['PASS_5_NEW_TARGET','"new_target_count": 5','Incomplete5-target','all313_and5']))
 oldwf=(B/"controls/workflow.template.yml.txt").read_text()
 ck("workflow timeout guards literal",re.findall(r"timeout-minutes: (\d+)",workflow)==re.findall(r"timeout-minutes: (\d+)",oldwf))
 ck("workflow actions literal",re.findall(r"uses: (.+)",workflow)==re.findall(r"uses: (.+)",oldwf))
 for x in ["persist-credentials: false","fetch-depth: 1","compression-level: 0","include-hidden-files: true","retention-days: 90","cancel-in-progress: false","github.run_attempt == 1","if: always()","ref: "+'$'+"{{ github.sha }}","contents: read","actions: read"]:
  ck("literal workflow guard "+x,x in workflow)
 ck("reserved branch selectors",workflow.count("ci/ffba-five-exclusion-repair636-20261223")==2)
 ck("sole enclosing upload exclusion",workflow.count("!$")==1 and "!"+'$'+"{{ runner.temp }}/p196_native636_original635_copy317/P196_Original635_52037595427.zip" in workflow)
 ck("old workflow context absent",all(x not in workflow for x in ["native635","original634","repair635","copy313","selected313","52030549422"]))
 ck("manifest literal",'--manifest-sha '+sha(C/"controls_manifest.json") in workflow)
 ck("complete source import regex",'[A-Za-z_][A-Za-z_0-9.' in harness)
error=None
try:run()
except Exception as e:error={"type":type(e).__name__,"message":str(e)};ck("adapter completed",False)
result={"schema":"p196-native636-author-field-migration-checklist/v1","status":"PASS" if all(x["pass"] for x in rows) and error is None else "FAIL","checks":rows,"check_count":len(rows),"error":error,"subject_imports":0,"subject_execution":0}
p=O/"preparation/validation/field_checks.json";p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"checks":len(rows),"failures":[r for r in rows if not r["pass"]],"error":error}))
raise SystemExit(0 if result["status"]=="PASS" else 1)
