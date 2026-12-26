#!/usr/bin/env python3
"""Seal only text review artifacts; no subject execution or network."""
import hashlib,json
from pathlib import Path
B=Path('/workspace/scratch/ffba608bf883/ffba_recovery91/native628')
O=Path(__file__).resolve().parent
def pin(x):
    if isinstance(x,str):x=x.encode()
    return dict(bytes=len(x),sha256=hashlib.sha256(x).hexdigest(),computed_git_blob=hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest())
def put(n,v):
    p=O/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2)+'\n')
def copy(a,b):
    x=(B/a).read_bytes();p=O/b;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(x);assert p.read_bytes()==x
findings=[
 ('provider authority','verify_inputs','The complete fixed spec and every retained input pin are authenticated before invoking the downloader. Current627 tuples, original run/job/attempt/candidate, successful prefix and executed upload layout are distinct bindings. Original console acquisition remains closed.'),
 ('provider selection','verify_inputs','Exactly prior291 plus accepted627 is selected. The failed second target is absent. Every source/object tuple and import list matches current627; accepted627 is precisely the successful first original targetfe300.'),
 ('provider roots','verify_inputs','All584 proof members use the actual executed p196_native627_trailing_pairs_remaining/lean root. The runtime uses its different historical p196_native627_original624_copy291/runtime suffix. Full archive prefix and CRC remain unobserved until the authorized copy.'),
 ('provider bounds','verify_inputs and copy627','Proof-member bytes181483281 plus runtime560416578 total741899859;585 bodies may open. The exact artifact and expanded cap are4794640486. The10000-member and64MiB proof-member caps remain unchanged, with only the exact runtime-size exception.'),
 ('archive validation','copy627','All member names, duplicates, types, encryption flags, member count and total expanded size are checked. Each selected suffix must resolve uniquely under one observed canonical prefix. Nested original624 ZIP and original log bodies are not opened.'),
 ('copy integrity','copy_selected_member','Fresh exclusive writes, exact streaming size/hash checks and0444 output modes remain. All selected bodies and the enclosing artifact are authenticated. The runtime receives no general size exception beyond its exact pin.'),
 ('copy failure evidence','copy627 and main','The unchanged authenticated downloader is called once. Safe errors redact redirect credentials; partial manifests and receipts remain. The provider never runs installer, Lean, checker, original intake or acceptance updates.'),
 ('consumer provider receipt','verify_providers','The full script/spec/input manifest, original identity, expected receipt fields and zero counters are verified. Every copied path/hash/size/mode/CRC/common-prefix identity is checked, together with the separate saved runtime record.'),
 ('consumer authority','validate_authority','The full current627 core and exact292 transitive closure are bound. Independent reachability from all26 target imports yields the same set. Accepted modules cannot become new compiler/checker targets.'),
 ('consumer cohort','inspect_sources and run','Target1 is only the reviewed567c repair. Whole old627 target records3-27 remain literal for the other25 entries. Every source/import/audit list is pinned. No later research target enters this cohort.'),
 ('stage ownership','run','Saved inputs remain read-only, new source bytes are separately staged, and existing new-object collisions fail. Every project dependency is either an accepted pair or an earlier successful target of this exact run.'),
 ('before-after authentication','inspect_pairs, inspect_sources, inspect_completed, tools_unchanged and run','Tools, accepted pairs, new sources and completed predecessors are hashed around each target. A predecessor is usable only after its original compile, same-object official checker and requested audits pass.')
]
findings += [
 ('original success','verify_success and original_receipt','Exact commands, source snapshot, object, logs and receipt hashes are required. All107 endpoint audits use the fixed standard allowlist. Accepted proofs are not rebuilt or replayed.'),
 ('stop and partial state','run and main','No automatic retry exists. Failure stops the sequence and preserves successful-prefix and partial-original evidence. Final binding failure can fail the job after targets; no catalog append is performed.'),
 ('runtime custody','restore','Only the already copied exact ZIP is consumed. Its provider receipt, prefix, CRC, hash, size and mode are bound before the unchanged installer. No second download or Lean/checker execution occurs during restore.'),
 ('runtime postcheck','restore','Installer credentials are scrubbed. Complete manifest/tree and exact tools are checked under fresh roots and retained disk/tmpfs guards. The input ZIP and provider receipt are rehashed after installation.'),
 ('preflight and builder','validate_static and trusted_build','Both complete current files were read. Preflight uses AST parsing and both exact sparse siblings. The trusted builder is byte-identical to its reviewed predecessor, retaining8GiB,1200-second CPU/wall limits, one CPU, -j1 and4M heartbeats.'),
 ('activation template','workflow.template.yml.txt','Repository/branch/attempt1 guards, triggering-commit checkout, read-only permissions, pinned actions and non-canceling concurrency are retained. Root alone owns activation; this review changes no ref or workflow.'),
 ('execution sequence','workflow.template.yml.txt','Preflight, one copy, runtime restore, ordered targets and always-upload evidence keep the same order and timeouts. Both complete sparse siblings were compared to their actual local attachment paths.'),
 ('upload exclusion','workflow and exact pinned action README','Only one negative path excludes the newly downloaded enclosing original627 ZIP from the next upload. The pinned action supports exclusions and absolute paths. There is no deletion or authentication change. Copied inputs, runtime ZIP, metadata, snapshots and partial evidence remain; compression0, hidden files and90-day retention are literal.'),
 ('complete inverse','source_delta.json and execution_delta.json','Every replacement matches both complete endpoint texts. Full forward/inverse reconstruction recovers the executed native627 provider/harness/runtime. Removing only the upload exclusion before the metadata inverse recovers the old workflow. Eight utility bodies and five fixed execution files are exact.'),
 ('repair authority','target_01_repair_cap_peer.json','The full Cap140567c proof-delta report is adopted verbatim. Historical Tail533 remains authority for unchanged mathematics. This control review claims neither a new proof review nor a native result; failed5fe6 and unexecuted166c remain explicit.'),
 ('packet integrity','LOCAL_BINDING and COMPLETE_RECOVERY_MAP','All99 complete section bodies match the embedded map, local binding and section manifests. All72 actual sparse-sibling bodies match intended paths. These are local and computed Git identities; no new remote readback is claimed.'),
 ('observation boundary','entire review','Artifact metadata and accepted-prefix records are retained Root authority, not newly acquired payload observations. Current archive prefix/CRC, provider success, runtime restoration and target outcomes remain pending Root-authorized execution.')
]
findings=[dict(id='F%02d'%(i+1),area=a,path=p,status='PASS_STATIC_REVIEW',finding=f) for i,(a,p,f) in enumerate(findings)]
v=json.loads((O/'validation.json').read_text());assert v['all_pass'] and v['check_count']==2292
plan=json.loads((B/'controls/target_plan.json').read_text())
subjects={p:pin((B/p).read_bytes()) for p in ['provider/copy_original627_selected292.py','provider/copy627_spec.json','controls/run_new_targets.py','controls/restore_runtime36.py','controls/workflow.template.yml.txt','controls/target_plan.json','controls/controls_manifest.json']}
report={
 'schema':'p196-native628-independent-cap-provider-control-review/v1','date':'2026-12-23',
 'reviewer':'/root/left_cap_formalization','author':'/root/environment_recovery',
 'status':'PASS_STATIC_SOURCE_DATA_AND_EXECUTION_PATH_REVIEW_ROOT_ACTIVATION_REQUIRED',
 'source_correction_requested':False,
 'subject_packet':{'local_root':str(B),'local_binding':pin((B/'LOCAL_BINDING.json').read_bytes()),'complete_recovery_map':pin((B/'COMPLETE_RECOVERY_MAP.json').read_bytes()),'section_files':99,'section_bytes':3802519,'actual_sparse_sibling_files':72},
 'fixed_subjects':subjects,
 'scope':{'accepted_authority':627,'saved_accepted_pairs':292,'new_targets':26,'requested_audits':107,'first_new_target':'TargetPairs567c, repaired old627 target2','unchanged_tail':'Literal complete old627 target records3-27','selected_proof_bodies':584,'saved_runtime_bodies':1,'opened_body_limit':585,'selected_proof_bytes':181483281,'saved_runtime_bytes':560416578,'total_copied_bytes':741899859},
 'original_authority':{'run':52000184635,'job':160778344100,'attempt':1,'candidate':'2d43c20a4df3cec55ac5c0718f47bcb8999dabb9','accepted_ordinals':[627],'failed_position':2,'artifact_id':17931748875,'artifact_bytes':4794640486,'artifact_sha256':'3a38b6b211b7a5e87d724cb895c703a0cec59622d2b148f441ff38f96f7e22c8','console':'CLOSED_NOT_REACQUIRED','artifact_body':'NOT_ACQUIRED_BY_REVIEWER'},
 'complete_read_scope':{'current_functions':{'provider':12,'harness':17,'runtime_consumer':7,'preflight':5,'trusted_builder':4},'complete_workflow':True,'installer_and_downloader':'Exact complete file identities adopted from executed native627 full Cap2880 review; no execution.','all26_target_sources':'Full bytes/imports/options/audits checked as inputs; existing mathematical peers adopted by exact identity.'},
 'prior_full_review':{'path':'adopted/native627_cap_full_review.json','bytes':10164,'sha256':'d601aafd6fcac8e2e07cb4521e72bcc89edd0a3a5950226128bff92834d10869','computed_git_blob':'ebb781b2c5f17d5681cb5e5df8f228ec94d916ba','checks':2880,'path_findings':22,'adoption':'Complete report read; current delta and complete execution paths reviewed independently.'},
 'repair_full_review':{'path':'adopted/target_01_repair_cap_peer.json','bytes':8125,'sha256':'808c535e8a7b43ce49919ca3807a87d0d13d976b0a98bc05792def9e8d9f3888','computed_git_blob':'ae5a2dc78a4918aab7d05a0194bfd13aded7f8e9','checks':140,'scope':'Previously completed proof-delta review, not a current native result.'},
 'independent_validation':{'checks':2292,'passed':2292,'failed':0,'file':'validation.json','groups':v['groups'],'method':'Standard-library reading, hashes, JSON/AST parsing, exact text inverses and import-graph comparisons only.'},
 'complete_execution_path_findings':findings,
 'resources':plan['resources'],
 'transport_caps':{'max_members':10000,'max_proof_member_bytes':67108864,'max_expanded_bytes':4794640486,'minimum_disk_free':5603649209,'runtime_exact_exception_bytes':560416578,'authority':'Exact original627 artifact-specific bound in retained Root delegation; native proof guards unchanged.'},
 'history':[
  'Original627 accepted only first targetfe300; second5fe6 failed. Its console is permanently closed.',
  'Prior native627 full review preserves its original ordinal/runtime-root draft blockers and corrections; these are not failures of current628.',
  'Unexecuted native628 generation-v0 normalized the0444 string and retained a SELECTED291 label. Both are corrected in current184ab; the complete author history is preserved.',
  'Initial independent2292-check run had one reviewer metadata-example mismatch. The exact README uses !path/**/*.tmp, not the longer path expected by the reviewer. Initial script/result are retained; only that reviewer string check changed. No subject bytes changed.',
  'Two long review-file writes were aborted before dispatch. Shorter subsequent writes created the actual files; no subject mutation was attempted.'
 ],
 'limitations':['No reviewed code import, provider, installer, Lean, checker, native object or original endpoint action by reviewer.','No current artifact prefix or CRC observation is claimed.','No ref, workflow or activation action performed.','No native success, acceptance or measured performance improvement inferred.','Root owns final candidate authentication, activation and original intake.']
}
put('code_findings.json',findings);put('review.json',report)
copies={
 'provider/adopted_peers/native627_cap_full_review.json':'adopted/native627_cap_full_review.json',
 'provider/adopted_peers/native627_root_gate.json':'adopted/native627_root_gate.json',
 'controls/adopted_peers/target_01_repair_cap_peer.json':'adopted/target_01_repair_cap_peer.json',
 'provider/source_delta.json':'inputs/provider_source_delta.json',
 'preparation/execution_delta.json':'inputs/execution_delta.json',
 'preparation/upload_exclusion.json':'inputs/upload_exclusion.json',
 'preparation/upload_action_contract.json':'inputs/upload_action_contract.json',
 'provider/transport_bound_authorization.json':'inputs/transport_bound_authorization.json',
 'preparation/history/provider_generation_v0/findings.json':'history/author_generation_v0_findings.json',
 'preparation/scope_migration_checklist.json':'inputs/author_scope_migration_checklist.json',
 'LOCAL_BINDING.json':'inputs/author_LOCAL_BINDING.json'}
for a,b in copies.items():copy(a,b)
for p in ['provider/copy_original627_selected292.py','controls/run_new_targets.py','controls/restore_runtime36.py','controls/workflow.template.yml.txt']:
    copy(p,'reviewed_code/'+Path(p).name)
payload={p.relative_to(O).as_posix():p.read_bytes() for p in sorted(O.rglob('*')) if p.is_file() and p.name not in {'LOCAL_BINDING.json','COMPLETE_PEER_MAP.json','FINAL_READBACK.json'}}
rows=[dict(path=k,**pin(x)) for k,x in payload.items()]
binding={'schema':'p196-native628-cap-peer-local-binding/v1','status':'EXACT_LOCAL_COMPLETE_READBACK_STATIC_REVIEW_ONLY','local_root':str(O),'file_count':len(rows),'file_bytes':sum(r['bytes'] for r in rows),'files':rows,'subject_packet_unchanged':True,'remote_published':False,'subject_execution':False}
put('LOCAL_BINDING.json',binding)
for r in rows:assert pin((O/r['path']).read_bytes())=={k:r[k] for k in ('bytes','sha256','computed_git_blob')}
mp={'schema':'p196-native628-cap-complete-peer-map/v1','files':{k:x.decode() for k,x in payload.items()},'binding':binding,'binding_text':(O/'LOCAL_BINDING.json').read_text(),'scope':'Complete local text recovery packet; no native or remote publication claim.'}
put('COMPLETE_PEER_MAP.json',mp)
assert json.loads((O/'COMPLETE_PEER_MAP.json').read_text())['files']==mp['files']
result={'report':pin((O/'review.json').read_bytes()),'binding':pin((O/'LOCAL_BINDING.json').read_bytes()),'map':pin((O/'COMPLETE_PEER_MAP.json').read_bytes()),'all_payload_files_exact':True,'payload_file_count':len(rows),'payload_bytes':sum(r['bytes'] for r in rows),'subject_binding':pin((B/'LOCAL_BINDING.json').read_bytes()),'subject_binding_still_exact':pin((B/'LOCAL_BINDING.json').read_bytes())['sha256']=='0f9475f0e16326634e42f60dbf06984ab6b2a09719af850ee1688ebdadf061cc'}
put('FINAL_READBACK.json',result);print(json.dumps(result,indent=2))
