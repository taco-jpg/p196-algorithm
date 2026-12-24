"""Read-only byte rebinding after temporary-cache loss; no native execution."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, zipfile

R=Path(__file__).resolve().parent.parent
E=R/'verification/hosted003-run51658663634';A=E/'artifact'
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
J=lambda p:json.loads(Path(p).read_text())
checks,errors=0,[]
def ck(ok,label):
 global checks
 checks+=1
 if not ok: errors.append(label)

pins={
 'original-ci-artifact.zip':'24bb0088024a3b73ce25bbb724fd2c3b2f12727198de27a8f0ad44afe88fe982',
 'original-run-metadata.json':'b8580ad4d431d229de11dbf10a451d3859cf8adb1e06b3c96c5f9329dddccb1a',
 'original-job-metadata.json':'d396bf826ad86637e241f8910f3a259e2d5bc4acf3018bacadb0914289854270',
 'original-artifact-metadata.json':'c102fde85d0d9d84424ecb7d0f9f2dade29dbdc95ff7626c79d77e2eba515026',
 'original-job.log':'95aa9e5092d4f9c39029ca580e1a66b82cb149b9f5c9bc3b3517352ccd43f16a',
 'artifact/attempt/bundle-result.json':'89732b7830dc86a403a0139a8206750f04dc31b03761c41f18015dc69aa611fa',
 'artifact/hosted-result.json':'b474a14934847951629b8616d628e618d16cf0cc24635148e84487382cd96b34',
 'artifact/attempt/06-endpoint-inventory-validation.json':'1f5e232e43acba5924360c11c81272cea7df7eef4f173358e08e654d1d04b5db',
 'artifact/relocation-map.json':'239dda62f71ab35df552708d48f55e708ca0735d64bc2d42115d2f30a345748b',
 'artifact/preflight-complete.json':'58e3877ff03dd89af3a7415f625904da32a3f22a0fce3fd15bcaf1cd92533fef',
 'artifact/relocated/short-bundle-003-manifest.json':'95011ed628f62d257b827070c89d911caf1dc437954aa672fd1a40f59c388505',
 'artifact/relocated/short-bundle-003-seal.json':'95d8e4de0cb1de63364edc08cc161f75b6a984c81d71c4f7f9841daf055229d5',
}
for p,h in pins.items(): ck(H(E/p)==h,'Exact retained original '+p)
with zipfile.ZipFile(E/'original-ci-artifact.zip') as z:
 names=z.namelist();ck(len(names)==len(set(names))==52,'Original52 unique members')
 for p in names:ck(z.read(p)==(A/p).read_bytes(),'Original ZIP byte identity '+p)
index=J(A/'export-index.json');ck(len(index)==47,'Original47 export records')
for p,v in index.items(): ck(H(A/p)==v['sha256'] and (A/p).stat().st_size==v['bytes'],'Original index '+p)
plan=J(A/'original/short-bundle-003-manifest.json.txt');bundle=J(A/'attempt/bundle-result.json');host=J(A/'hosted-result.json');validation=J(A/'attempt/06-endpoint-inventory-validation.json')
targets={x['module']:x for x in plan['targets']};rows=[]
for m,x in targets.items():
 stem=m.replace('.','/');source=A/'target-sources'/(stem+'.lean.txt');obj=A/'attempt/produced-objects'/(stem+'.olean')
 ck(H(source)==x['source_sha256'] and H(obj)==bundle['produced_objects'][m],'Original source/object '+m)
 rows.append({'module':m,'source_sha256':H(source),'object_sha256':H(obj),'endpoints':x['endpoints']})
native=[]
for ref in bundle['stage_receipts']:
 p=A/'attempt'/Path(ref['path']).name;receipt=J(p)
 ck(H(p)==ref['sha256'] and receipt['status']==ref['status'],'Original bound stage receipt '+p.name)
 if 'process_exit_code' in receipt:
  log=A/'attempt/logs'/Path(receipt['raw_log']).name
  ck(receipt['process_exit_code']==0 and H(log)==receipt['raw_log_sha256'],'Original process/log '+p.name)
  native.append(receipt)
ck(len(native)==bundle['native_process_count']==11 and sum(x['native_wall_seconds'] for x in native)==bundle['aggregate_native_wall_seconds']==12.042257556000003,'Original process count/time')
ck(len(plan['dependencies'])==184 and len(targets)==5 and len(plan['endpoint_inventory'])==28,'Original184/five/28 scope')
ck(validation['requested_endpoints']==plan['endpoint_inventory'] and set(validation['observed_axioms'])==set(plan['endpoint_inventory']) and validation['errors']==[],'Original complete imported audit')
ck(all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in validation['observed_axioms'].values()),'Only permitted standard axioms')
ck(host['native_result']==bundle and host['status']=='PASSED_FIVE_TARGETS_AND_EXACT_IMPORTED_AUDIT' and host['controller_exit_code']==0,'Original completed hosted result')
ck(host['new_dependency_builds']==host['new_tool_builds']==0,'No original rebuild')
ck(host['carrier_commit']=='dd7e4c724003270a568657e489eaad1923d8496b','Original immutable source')
record={'schema':'p196-hosted003-post-reset-evidence-binding-v1','reviewer':'/root/long_nongrowth_entry','created_utc':datetime.now(timezone.utc).isoformat(),'status':'PASS_ORIGINAL_EVIDENCE_REBOUND_AFTER_RESET' if not errors else 'FAILED_EVIDENCE_REBINDING','checks':checks,'errors':errors,'permanent_original_evidence_commit':'e43c427341fedabddaf6bb04496662b1508b8c09','original_source_commit':host['carrier_commit'],'run_id':51658663634,'job_id':159682201774,'artifact_id':17797464427,'original_files':[{'path':str(E/p),'sha256':h} for p,h in pins.items()],'accepted_targets':rows,'native_wall_seconds':bundle['aggregate_native_wall_seconds'],'native_process_count':11,'imported_endpoint_count':28,'accepted_dependency_count':184,'address_space_limit_bytes':2147483648,'aggregate_native_limit_seconds':60.0,'historical_completed_review':{'receipt_sha256':'067346398de90550af9e1e8af4387c54911061c9019fa2e12fc3ecc391e19ed5','status':'Genuinely completed and hash-reported before reset; original local receipt bytes were subsequently lost. This new sidecar does not impersonate that receipt.','own_stage_checks':216,'own_archive_restoration_checks':1152,'delegated_metadata_checks':52,'observed_errors':[],'stage_output_sha256':'b3f0d4ade473485e09cc0b23200670aae8640f9caa99d89f1b6ae907ee9b0ccd','archive_output_sha256':'1377eec3d05e4f37c1ba13e2175b2c8d1f7141364fd87b362e4ac09662b3c367','delegated_receipt_sha256':'756086f62bfd0154f0f0e73aa99371e9f612812e59175cc11d3ec13c1543d4e4','scope':'Same-object chains, all11 stage commands/resources/logs/timestamps, all28 endpoint axioms, original52 ZIP members/47 index records,563 path-only relocations,184 dependency identities/ten records/34 fetch records, and original run/job/artifact controls passed.'},'current_review_scope':'Read-only byte rebinding of the exact original evidence after reset. No dependency cache restoration, proof execution, or re-download. The original hosted preflight contains the unchanged184 exact restored pins.','relocated_intake_path':str(E/'accepted-cache-intake.json'),'relocated_intake_sha256':H(E/'accepted-cache-intake.json'),'reviewer_native_commands_run':[],'network_requests_run':[],'original_evidence_mutations':[],'mathematical_scope':'Acceptance is limited to these five exact modules and28 endpoints. No P196 verdict or actual196 membership for the fixed ordinary controls is claimed.'}
print(json.dumps(record,indent=2))
raise SystemExit(0 if not errors else 1)
