from pathlib import Path
import hashlib,json,shutil
D=Path('/tmp/p196-native509-checkpoint');P=Path('/tmp/p196-accepted509-preparation');F=P/'frozen'
assert not F.exists();F.mkdir()
H=lambda b:hashlib.sha256(b).hexdigest()
E=lambda x:(json.dumps(x,sort_keys=True,indent=2)+'\n').encode()
def put(n,b):
 p=F/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
for f in sorted((D/'evidence').rglob('*')):
 if f.is_file():put(f.relative_to(D/'evidence').as_posix(),f.read_bytes())
for n in ['accepted509.json','accepted509_core.json','accepted_new3.json','checkpoint_manifest.json']:put(n,(D/n).read_bytes())
put('original37/independent_acceptance.json',(P/'independent_acceptance.json').read_bytes())
put('baseline506/intake_reuse506.py',Path('/tmp/p196-accepted506-preparation/frozen/intake_reuse506.py').read_bytes())
C=Path('/tmp/p196-completion37-native-checkout/research/checkpoints/ffba-left-tail-verified52/completion37-hosted-20261224')
for n in ['completion37_runner.py','native_launch.json','launch_native.sh','intake_independent_review.json']:put('baseline37/'+n,(C/n).read_bytes())
g=json.loads((F/'original37/gate.json').read_text());snap=json.loads((F/'checkpoint_manifest.json').read_text())
binding={'schema':'p196-original-native37-bindings/v1','status':'EXACT_NATIVE37_TERMINAL_AND_ACCEPTED509_SNAPSHOT','execution_context':'LOCAL_NATIVE','controller_commit':'8c93e10e14569a86a1f0cd4a08969cff65b638dd','controller_tree':'af436efefba2775dafb49d8382ec51be20902b90','source_commit':'0f2285fd8bbc3ae78c69c9c2fc64b66f26b81c81','source_tree':'5810a5e598b1c6010068647bd260dfd435b1d9fe','native_session_id':91990,'native_exit_code':1,'github_run':None,'github_job':None,'artifact':None,'source_work':'/dev/shm/p196-exact506-completion37','gate_sha256':H((F/'original37/gate.json').read_bytes()),'plan_sha256':H((F/'original37/plan.json').read_bytes()),'intake_sha256':H((F/'original37/intake506.json').read_bytes()),'core506_sha256':H((F/'original37/accepted506_core.json').read_bytes()),'core509_sha256':H((F/'accepted509_core.json').read_bytes()),'accepted_manifest_sha256':H((F/'accepted509.json').read_bytes()),'checkpoint_manifest_sha256':H((F/'checkpoint_manifest.json').read_bytes()),'independent_acceptance_sha256':H((F/'original37/independent_acceptance.json').read_bytes()),'selected_modules':36,'selected_audits':83,'passed_modules':[r['module'] for r in g['targets'] if r['status']=='PASSED'],'failed_modules':g['failed_modules'],'blocked_modules':g['blocked_modules'],'individual_passes':3,'individual_endpoint_audits':6,'whole_original_gate_passed':False,'source_compilations_in_reuse':0,'accepted_replays':0,'archive_reads':0,'original_proof_execution_preserved_without_rerun':True,'historical_evidence_retained_in_original_work_and_published_lineage':True}
put('original_completion37_bindings.json',E(binding))
evidence={}
for f in sorted(F.rglob('*')):
 if f.is_file():b=f.read_bytes();evidence[f.relative_to(F).as_posix()]={'bytes':len(b),'sha256':H(b)}
config={'schema':'p196-exact509-direct-native-bindings/v1','accepted_count':509,'previous_count':506,'core506_sha256':binding['core506_sha256'],'core509_sha256':binding['core509_sha256'],'accepted509_manifest_sha256':binding['accepted_manifest_sha256'],'original_bindings_sha256':H(E(binding)),'checkpoint':{'kind':'PINNED_LOCAL_DIRECTORY','manifest_sha256':binding['checkpoint_manifest_sha256'],'file_count':snap['file_count'],'payload_files':1018,'total_regular_bytes':snap['total_bytes'],'manifest_bytes':len((F/'checkpoint_manifest.json').read_bytes()),'compatibility_artifact_id':None,'compatibility_artifact_sha_meaning':'SHA256_OF_CHECKPOINT_MANIFEST_NOT_AN_ARCHIVE','compatibility_artifact_bytes_meaning':'SUM_OF_LISTED_REGULAR_FILES_NOT_AN_ARCHIVE'},'original37':{'gate_sha256':binding['gate_sha256'],'plan_sha256':binding['plan_sha256'],'intake_sha256':binding['intake_sha256'],'selected_modules':36,'selected_endpoints':83,'passed':binding['passed_modules'],'failed':binding['failed_modules'],'blocked':binding['blocked_modules'],'passed_endpoints':6,'whole_gate_passed':False},'evidence_files':evidence,'resource_limits_changed':False,'accepted_proofs_to_compile':0,'accepted_objects_to_replay':0,'archive_reads_required':0,'historical_receipt_reaudits_required':False}
put('cohort_binding.json',E(config))
print(json.dumps({'config_sha256':H(E(config)),'config_bytes':len(E(config)),'original_bindings_sha256':H(E(binding)),'original_bindings_bytes':len(E(binding)),'evidence_files':len(evidence),'frozen':str(F),'checkpoint_manifest_sha256':binding['checkpoint_manifest_sha256']}))
