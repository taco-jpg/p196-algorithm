#!/usr/bin/env python3
"""Assemble inactive selective retry data; no preparation or native process."""
from pathlib import Path
import ast,copy,difflib,hashlib,importlib.util,json,re,sys,textwrap,yaml
sys.dont_write_bytecode=True
root=Path('/workspace/scratch/30fd3ccf47f1/p196-research8');cp=root/'research/checkpoints/serotine8-nongrowth-20261224'
base=cp/'standalone_oddblock_staging';stage=cp/'standalone_oddblock_retry_staging';packet=stage/'packet'
failure=base/'native_failure_01'
def ident(b):return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(p,b):
 assert not p.exists(),str(p)
 p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def dump(p,v):put(p,(json.dumps(v,sort_keys=True,indent=2)+'\n').encode())
original=json.loads((base/'packet/control.json').read_bytes())
deps=[p for p in original['packet_files'] if p.startswith(('bundles/','helpers/','manifests/')) or p=='dependency_manifest.json'];assert len(deps)==17
for p in deps:
 raw=(base/'packet'/p).read_bytes();assert ident(raw)==original['packet_files'][p];put(packet/p,raw)
put(stage/'original_archives.json',(base/'original_archives.json').read_bytes())
for name in ['original_partial_two_module_cache.tar.gz','original_partial_two_module_cache_manifest.json']:
 put(packet/'bundles/original_partial'/name,(failure/name).read_bytes())
pm=json.loads((packet/'bundles/original_partial/original_partial_two_module_cache_manifest.json').read_bytes())
partial={'archive_path':'bundles/original_partial/original_partial_two_module_cache.tar.gz','manifest_path':'bundles/original_partial/original_partial_two_module_cache_manifest.json','pin':ident((failure/'original_partial_two_module_cache.tar.gz').read_bytes()),'original_failure_checkpoint':'5269c31e0929274c237943d59f5572deca43859f'}
for k in ['original_run','original_job','original_artifact_id','original_source_commit','original_artifact_sha256','original_control_sha256']:partial[k]=pm[k]
assert partial['pin']['git_blob']=='731edc7c90f833dcb0763334ad2cafbcf2c66f48'
assert partial['original_source_commit']=='c6a940f1a9061e8708ffe4574c0c6a091697019a'
audit=(base/'packet/ImportedExpandedAudit.lean').read_bytes();assert ident(audit)['sha256']=='c6734f1d81ffa2802995f86e499be862b54f1396f0b64cc9e1ba21d29e904eba'
put(packet/'ImportedExpandedAudit.lean',audit)
targets=copy.deepcopy(original['targets'])
for i,t in enumerate(targets):
 if i<2:
  raw=(base/'packet'/t['source_path']).read_bytes()
  assert ident(raw)=={k:t[k] for k in ['sha256','bytes','git_blob']}
  t['execution_mode']='REUSE_ORIGINAL_PARTIAL'
  t['verification_status']='ORIGINAL_STRICT_COMPILE_OFFICIAL_REPLAY_PASS_FULL_IMPORTED_AUDIT_PENDING'
 else:
  raw=(base/'performance_audit/Original1110OddBlockWitness_structural_clock_std.lean.txt').read_bytes()
  assert len(raw)==7235 and ident(raw)['sha256']=='8db807d39cbb3ad174b999842a275608896fe75a7a495cb5ffe049a8ee2afc4d'
  t.update(ident(raw));t['execution_mode']='FRESH_COMPILE_REPLAY'
  t['verification_status']='UNVERIFIED_PRIVATE_CLOCK_PROOF_REPAIR_PUBLIC_STATEMENT_UNCHANGED'
 put(packet/t['source_path'],raw)
dm=json.loads((packet/'dependency_manifest.json').read_bytes())
assert ident((packet/'dependency_manifest.json').read_bytes())['sha256']=='7ec48dcbd213170aaec3ab51a45b753d6109c02b07065911e10929a739e1204d'
spec=importlib.util.spec_from_file_location('retry_parser',packet/'helpers/lean_source.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
available={r['module'] for r in dm['module_bindings']};assert len(available)==86
for t in targets:
 assert parser.imports((packet/t['source_path']).read_text())==t['imports']
 assert all(x in available or x in ['Std','Init'] for x in t['imports']);available.add(t['module'])
assert parser.imports(audit.decode())==[t['module'] for t in targets]
c=copy.deepcopy(original)
c.update({'schema':'p196-oddblock-selective-retry-standalone-gate-v1','status':'INACTIVE_SELECTIVE_RETRY_ORIGINAL_TWO_REUSED_FULL_AUDIT_PENDING','planned_native_processes':3,'fresh_module_count':1,'partial_reused_module_count':2,'partial_target_reuse':partial,'required_source_ancestor':'5269c31e0929274c237943d59f5572deca43859f','root_review':{'approved':False,'status':'Source-only selective retry assembly. Two original strict/replayed objects await the unchanged complete imported audit. Only repaired witness compile/replay and full four-type audit may run after independent and root release review. No preparation or new native process has run.'},'targets':targets})
c['packet_files']={p.relative_to(packet).as_posix():ident(p.read_bytes()) for p in sorted(packet.rglob('*')) if p.is_file()}
assert len(c['packet_files'])==25
dump(packet/'control.json',c);cpin=ident((packet/'control.json').read_bytes())
workflow=(base/'workflow.yml').read_text()
workflow=workflow.replace('name: research-serotine8-oddblock','name: research-serotine8-oddblock-selective-retry')
workflow=workflow.replace('standalone_oddblock_staging/packet','standalone_oddblock_retry_staging/packet')
workflow=workflow.replace(ident((base/'packet/control.json').read_bytes())['sha256'],cpin['sha256'])
workflow=workflow.replace(original['required_source_ancestor'],c['required_source_ancestor'])
workflow=workflow.replace('r8-oddblock-','r8-oddblock-retry-')
workflow=workflow.replace('Three strict builds and same-object replays with four expanded endpoint audits','One repaired witness build and same-object replay with unchanged four-type audit')
workflow=workflow.replace('Preserve oddblock three-source four-endpoint standalone proof receipt','Preserve oddblock selective completion using two original replayed objects')
needle='          assert c["new_module_count"]==3 and c["new_endpoint_count"]==4 and c["original_module_count"]==86'
assert needle in workflow
workflow=workflow.replace(needle,needle+'\n          assert c["fresh_module_count"]==1 and c["partial_reused_module_count"]==2 and c["planned_native_processes"]==3')
yaml.safe_load(workflow)
for block in re.findall(r"python3 - <<'PY'\n(.*?)\n          PY",workflow,re.S):ast.parse(textwrap.dedent(block))
for n in ['gate.py','publish_receipt.py']:ast.parse((packet/n).read_text())
put(stage/'workflow.yml',workflow.encode())
put(stage/'pre_release/control.json',(packet/'control.json').read_bytes())
put(stage/'pre_release/workflow.yml',workflow.encode())
diff=''
for n in ['packet/gate.py','packet/publish_receipt.py','workflow.yml']:
 diff+=''.join(difflib.unified_diff((base/n).read_text().splitlines(True),(stage/n).read_text().splitlines(True),fromfile='original_oddblock/'+n,tofile='inactive_selective_retry/'+n))
put(stage/'controller_scope_diff.patch',diff.encode())
protected=['toolchain','checker_commit','runtime','runtime_hydration','limits','old_compilations_allowed','old_replays_allowed','publish_to_main','canonical_verifier_or_policy_changes','original_archives','original_module_count','audit','prior_accepted_receipt_commit','prior_accepted_source_commit']
assert all(c[k]==original[k] for k in protected)
for p in deps:assert c['packet_files'][p]==original['packet_files'][p]
assert targets[0]['sha256']==original['targets'][0]['sha256'] and targets[1]['sha256']==original['targets'][1]['sha256']
s={'PACKET/control.json'}|{'PACKET/'+p for p in c['packet_files']}
for a in c['original_archives']:
 m=json.loads((packet/a['manifest_path']).read_bytes())
 s.add('EXTERNAL/accepted32_original_import_cache.tar.gz' if a['kind']=='accepted32' else 'PACKET/'+a['archive_path'])
 s|={'OUTPUT/'+a['destination']+'/'+r['path'] for r in m['archive_members']}
s|={'OUTPUT/partial_reuse/'+r['path'] for r in pm['archive_members']}
for row in dm['module_bindings']:
 s.add('OUTPUT/'+row['source_path']);s.add('OUTPUT/'+row['object_path'])
 s.add('OUTPUT/work/new_lib/'+row['module'].replace('.','/')+'.olean')
for row in pm['bindings']:s.add('OUTPUT/work/new_lib/'+row['module'].replace('.','/')+'.olean')
s|={'OUTPUT/work/new_sources/'+t['module'].replace('.','/')+'.lean' for t in targets}
s.add('OUTPUT/ImportedExpandedAudit.lean')
s|={'OUTPUT/evidence/'+n for n in ['dependency-reuse.json','control.json','dependency_manifest.json']}
assert len(s)==858
forecast={'status':'STATIC_METADATA_FORECAST_ONLY_NO_PREPARATION','expected_preparation_snapshots':len(s),'expected_final_success_snapshots':865,'original_modules':86,'original_source_object_entries':172,'reused_original_target_modules':2,'reused_original_target_source_object_entries':4,'fresh_target_modules':1,'planned_native_processes':3,'actual_preparation_receipt':None,'prepare_invocations':0,'native_processes':0}
dump(stage/'snapshot_forecast.json',forecast)
inventory={'schema':'p196-inactive-oddblock-selective-retry-inventory-v1','status':'INACTIVE_SOURCE_ONLY_ROOT_REVIEW_FALSE','root_release_approved':False,'cohort_modules':3,'audited_endpoints':4,'fresh_modules':1,'original_partial_modules':2,'planned_native_processes':3,'original_modules':86,'required_source_ancestor':c['required_source_ancestor'],'packet_files':[{'path':p.relative_to(root).as_posix(),'mode':'100644','type':'blob',**ident(p.read_bytes())} for p in sorted(packet.rglob('*')) if p.is_file()],'workflow':{'path':(stage/'workflow.yml').relative_to(root).as_posix(),**ident(workflow.encode()),'activated':False},'targets':targets,'audit':c['audit'],'partial_target_reuse':partial,'preparation_invocations':0,'native_processes':0,'remote_mutations':0,'active_prior_files_changed':False}
dump(stage/'packet_inventory.json',inventory)
review={'schema':'p196-inactive-oddblock-selective-retry-assembly-v1','status':'SOURCE_ONLY_INDEPENDENT_AND_ROOT_REVIEW_PENDING','control':cpin,'gate':ident((packet/'gate.py').read_bytes()),'publisher':ident((packet/'publish_receipt.py').read_bytes()),'workflow':ident(workflow.encode()),'required_source_ancestor':c['required_source_ancestor'],'scope':forecast,'targets':targets,'audit':c['audit'],'partial_target_reuse':partial,'old_dependency_files_unchanged':17,'old_dependency_manifest_sha256':ident((packet/'dependency_manifest.json').read_bytes())['sha256'],'protected_fields_unchanged':protected,'prior_failure_stage':'Witness strict compile timed out124 with empty log; exact declaration unknown.','repair_causality':'Only inspected private clock reduction risk is addressed; no claim that the empty original timeout identifies it.','new_native_processes':0,'new_preparation_invocations':0,'root_release_approved':False,'workflow_activated':False,'partial_proof_status':'First2 original strict/replayed modules remain full imported-audit pending until this exact complete audit passes.','pre_release_preserved':True}
dump(stage/'assembly_review.json',review)
print(json.dumps({'control':cpin,'gate':review['gate'],'publisher':review['publisher'],'workflow':review['workflow'],'packet_files':len(inventory['packet_files']),'forecast':forecast,'audit':ident(audit)}))

