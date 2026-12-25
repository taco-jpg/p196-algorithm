#!/usr/bin/env python3
"""Preserve exact attempt01, then promote the independently reviewed Q8 source locally."""
from pathlib import Path
import copy,difflib,hashlib,json,re

P=Path(__file__).resolve().parent
S=P.parent.parent
B=S.parent
R=B.parents[2]
G=B/'eight-eighteen-output-gate'
A=B/'eight-eighteen-attempt01'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(p):return json.loads(p.read_text())
def pin(p):return {'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())}
def write(p,obj):p.write_text(json.dumps(obj,indent=2)+'\n')
def spec(p):
 raw=p.read_bytes();return {'path':str(p.relative_to(R)),'bytes':len(raw),'sha256':sha(raw),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def keep(path,raw):
 if path.exists():assert path.read_bytes()==raw,str(path)
 else:path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw)

candidate=P/'EightEighteenFifthOutput.candidate.lean.txt'
source=S/'EightEighteenFifthOutput.lean.txt'
audit=S/'EightEighteenFifthOutput.expected-audit.lean.txt'
review=P/'independent-repair-review.json'
assert pin(candidate)=={'bytes':16183,'sha256':'d28f4b5a3a0dd1c23cfca8d04737005c48ac83fc710b28db5d99dec49995f98e'}
assert read(review)['status']=='PASS_STATIC_Q8_OOM_REPAIR_REVIEW' and read(review)['findings']==[]
assert read(review)['candidate']==pin(candidate)
assert sha(source.read_bytes())=='ff34be5b2c1cdfc1bd5cf7b9507b2b6e97fc635f110b0782f2b4ab866d098726'
assert sha(audit.read_bytes())=='0020cdfb97f8da21946ee7a48cf9a4e92a491ecda12a0940c6fb5fb536f3508b'
assert sha((G/'plan.json').read_bytes())=='725a4a0483febce0952ae7bf295a498c031457b21805d459817af2df45c5d8ed'
original_manifest=read(A/'original-artifact-manifest.json')
assert original_manifest['source_commit']=='0962f91faef7004f95a4cee2cca0e91c0dcee0be'
original_bindings=read(A/'artifact-bindings.json')['files']
original_members={m['path']:m for m in original_manifest['members']}
old_gate={p.name:p.read_bytes() for p in G.iterdir() if p.is_file()}
assert len(old_gate)==24
for name,raw in old_gate.items():
 key='packet/'+name
 assert original_bindings[key]==original_members[key]['sha256']==sha(raw)
 assert original_members[key]['bytes']==len(raw)
 keep(A/'original-gate'/name,raw)
assert (A/'original-plan.json').read_bytes()==old_gate['plan.json']
original_work_source=A/'work/sources/P196/Prefix10176/EightEighteenFifthOutput.lean'
original_work_audit=A/'work/audits/EightEighteenFifthOutputAudit.lean'
assert original_work_source.read_bytes()==source.read_bytes()
assert original_work_audit.read_bytes()==audit.read_bytes()
old_artifacts=(S/'ARTIFACTS.json').read_bytes()
keep(A/'original-source-ARTIFACTS.json',old_artifacts)
preservation={'status':'EXACT_ORIGINAL0962_GATE_PRESERVED','source_commit':original_manifest['source_commit'],
 'run_id':original_manifest['run_id'],'job_id':original_manifest['job_id'],
 'original_artifact_manifest':pin(A/'original-artifact-manifest.json'),'artifact_bindings':pin(A/'artifact-bindings.json'),
 'copied_original_gate_files':{n:{'bytes':len(raw),'sha256':sha(raw)} for n,raw in sorted(old_gate.items())},
 'source_already_preserved':{'path':str(original_work_source.relative_to(R)),**pin(original_work_source)},
 'audit_already_preserved':{'path':str(original_work_audit.relative_to(R)),**pin(original_work_audit)},
 'original_plan_already_preserved':pin(A/'original-plan.json'),
 'source_metadata_snapshot':{'path':'original-source-ARTIFACTS.json','basis':'Local pre-promotion source metadata; not an original native-artifact member.',**pin(A/'original-source-ARTIFACTS.json')},
 'original_native_failure':'Preserved unchanged; no accepted object, replay, or audit.',
 'accepted_input_members':'Existing immutable input carriers and original artifact retained; no archive extraction repeated.',
 'archive_reads':0,'old_loader_calls':0,'native_invocations':0}
write(A/'retry-preservation.json',preservation)

protected=B/'seventeen-control-gate'
protected_before={str(p.relative_to(protected)):pin(p) for p in protected.rglob('*') if p.is_file()}
live=R/'.github/workflows/research-r89-eight-eighteen-output-strict.yml'
live_before=live.read_bytes() if live.exists() else None
original_source=source.read_bytes()
source.write_bytes(candidate.read_bytes())
new_source=spec(source)
plan=json.loads(old_gate['plan.json']); old_plan=copy.deepcopy(plan)
plan['modules'][0]['source'].update({k:new_source[k] for k in ('bytes','sha256','git_blob')})
write(G/'plan.json',plan)
assert plan['modules'][0]['source']==new_source
original_failure=read(P/'ORIGINAL_FAILURE.json')
source_metadata=json.loads(old_artifacts)
source_metadata['status']='SOURCE_ONLY_REPAIRED_UNCOMPILED'
source_metadata['private_helper_count']=5
source_metadata['private_helpers_verbatim']=False
source_metadata['independent_binding_review']='PASS_STATIC_Q8_OOM_REPAIR_REVIEW'
source_metadata['native_invocations_scope']='Current repair candidate; previous failed native attempt remains in attempt01.'
source_metadata['publication']='PARENT_OWNED_RETRY_PENDING'
source_metadata['files'][source.name]=pin(source)
for name in ('independent-repair-review.json','independent-repair-review.md'):
 source_metadata['files']['repairs/oom01/'+name]=pin(P/name)
source_metadata['proof_body_repair']={'original_source_sha256':sha(original_source),'candidate_source_sha256':new_source['sha256'],
 'review_path':'repairs/oom01/independent-repair-review.json','review_sha256':sha(review.read_bytes()),
 'original_failure':original_failure,'original_metadata_path':str((A/'original-source-ARTIFACTS.json').relative_to(R)),
 'original_scalar_fragment_and_static_review':'Historical ff34 source artifacts; retained unchanged. Current private bodies use the reviewed finite certificates.',
 'public_header_unchanged':True,'full22_audit_unchanged':True,'runtime_limits_changed':False,'retry_native_invocations':0}
write(S/'ARTIFACTS.json',source_metadata)
held=json.loads(old_gate['HELD.json'])
held.update(status='HELD_RETRY_AFTER_ORIGINAL_OOM',hold='Root independent review and actual PreA receipt intake precede retry activation.',
 retry_attempt=2,retry_native_invocations=0,retry_workflow_activated=False,
 original_attempt={'source_commit':original_manifest['source_commit'],'run_id':original_manifest['run_id'],'job_id':original_manifest['job_id'],'status':'FAILED_OOM'},
 original_live_workflow_file_present_locally=live_before is not None,live_workflow_changed_by_retry=False)
held.pop('live_workflow_installed',None)
write(G/'HELD.json',held)
write(G/'source-freeze.json',{'status':'RETRY_SOURCE_FROZEN_UNCOMPILED','attempt':2,'source':plan['modules'][0]['source'],
 'audit':plan['modules'][0]['audit'],'module':plan['modules'][0]['module'],'endpoints':plan['modules'][0]['endpoints'],
 'full_expected_type_arguments':22,'original_source_sha256':sha(original_source),'original_plan':{'path':str((A/'original-plan.json').relative_to(R)),**pin(A/'original-plan.json')},
 'independent_repair_review':{'path':str(review.relative_to(R)),**pin(review)},'actual_original_failure':original_failure,
 'new_target_native_acceptance':False,'controller_runtime_caps_changed':False,'retry_workflow_activated':False})
(G/'README.md').write_text('''# Held EightEighteenFifthOutput retry

**HELD — local retry2 prepared; native acceptance pending.** Root owns final review 和 activation after actual PreA receipt intake.

Original producer0962f91faef7004f95a4cee2cca0e91c0dcee0be, run51687975079/job159779137541, failed during strict compilation after152.232522361 seconds with an out-of-memory panic. The unchanged8 GiB limit was active; the diagnostic named no declaration or source line. The original source, plan, raw failure, 和 all24 original gate files are preserved under `../eight-eighteen-attempt01/`, with exact original artifact-hash verification. No successful source/object/replay/audit acceptance is inferred.

The current source is the independently reviewed16183-byte d28f4b5a candidate. The complete3428-byte full22 audit0020cdfb is unchanged. Public header, imports, options, six accepted imports,76 original member bindings, controller, preflight, archived workflow, cache69,1CPU8GiB/1200-second bounds, 和 the three mandatory proof stages remain fixed.

The independent proof-body review passed23 data checks 和 six manual static assessments with zero concrete findings. This does not establish successful elaboration, kernel acceptance, warning cleanliness, or memory sufficiency. `source-freeze.json` 和 `retry-delta.json` bind the exact current source. Prior root-release/narrow-review files describe the originalff34 attempt 和 remain historical. The new retry review supersedes their source pin only; accepted intake verification is reused.

Preparation changed source proof bytes 和 necessary source/readiness bindings. Native invocations, archive loads, dependency-proof repeats, live workflow/ref changes, 和 external writes remain0. The first8/first10 control gate is unchanged. Computed Git blob identities are local content identities; root owns immutable publication.
''')

changed={str(source.relative_to(R)):(original_source,source.read_bytes()),str((S/'ARTIFACTS.json').relative_to(R)):(old_artifacts,(S/'ARTIFACTS.json').read_bytes())}
for name in ('plan.json','HELD.json','README.md'):
 changed[str((G/name).relative_to(R))]=(old_gate[name],(G/name).read_bytes())
metadata_patch=''
for path,(before,after) in changed.items():
 if path==str(source.relative_to(R)):continue
 metadata_patch+=''.join(difflib.unified_diff(before.decode().splitlines(True),after.decode().splitlines(True),fromfile='original/'+path,tofile=path))
(G/'retry-metadata.patch').write_text(metadata_patch)
code_names=['preflight_inputs.py','verify_eight_eighteen_output.py','workflow.yml.txt','selected-inputs.json','ninefourth-intake.json','furthergrowth-intake.json','fourthchain-intake.json','fifthchain-intake.json','fifthchain_loader.fragment.py']
assert all((G/n).read_bytes()==old_gate[n] for n in code_names)
assert audit.read_bytes()==original_work_audit.read_bytes()
normalized=copy.deepcopy(plan);normalized['modules'][0]['source']=old_plan['modules'][0]['source']
assert normalized==old_plan
assert live_before==(live.read_bytes() if live.exists() else None)
assert protected_before=={str(p.relative_to(protected)):pin(p) for p in protected.rglob('*') if p.is_file()}
write(G/'retry-delta.json',{'status':'HELD_SAME_GATE_SOURCE_ONLY_RETRY','original_producer':original_manifest['source_commit'],
 'original_run_id':original_manifest['run_id'],'attempt_number':2,
 'changed_files':{path:{'before':{'bytes':len(before),'sha256':sha(before)},'after':{'bytes':len(after),'sha256':sha(after)}} for path,(before,after) in changed.items()},
 'plan_fields_changed':['modules[0].source.bytes','modules[0].source.sha256','modules[0].source.git_blob'],
 'proof_body_patch':{'path':str((P/'proof-body-repair.patch').relative_to(R)),**pin(P/'proof-body-repair.patch')},
 'metadata_patch':pin(G/'retry-metadata.patch'),'original_preservation':{'path':str((A/'retry-preservation.json').relative_to(R)),**pin(A/'retry-preservation.json')},
 'unchanged_files':{n:pin(G/n) for n in code_names},'audit':pin(audit),'scope':{'new_modules':1,'endpoints':1,'accepted_imports':6,'original_member_bindings':76,'new_compile_replay_audit_each':1},
 'source_metadata_corrections':['Private helper count2 to5','Original scalar bodies no longer marked verbatim','Original reviews retained historically; new review binds repair','Original failed native attempt preserved separately'],
 'native_invocations':0,'old_loader_calls':0,'archive_loads':0,'live_workflow_changes':0,'ref_mutations':0,'external_writes':0,'first8_first10_gate_changed':False})
print(json.dumps({'status':'HELD_LOCAL_RETRY_PROMOTED_UNCOMPILED','source':new_source,'plan':pin(G/'plan.json'),
 'retry_delta':pin(G/'retry-delta.json'),'preserved_original_gate_files':len(old_gate),'native_invocations':0,'live_workflow_changes':0}))
