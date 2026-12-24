#!/usr/bin/env python3
"""Review actual failed hostedV2 receipts. No native or query reruns."""
import ast, hashlib, json, math, re, zipfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
SNAP=ROOT/'snapshot'
SOURCE='202ad93bdb2e74f248621579ed4517c3f281d183876e84c8832f2da20ce66fa4'
CONTROLLER='223af09fd108f40a46988b01cbfdcf03e960acb3cea0394902de27f8a2b353c6'
LIMITS={'address_space_bytes':3221225472,'cpu_seconds':1200,'threads':1,'wall_seconds':1200}
def pin(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def read(p):return json.loads(p.read_text())
def need(c,m):
 if not c:raise AssertionError(m)
archive=ROOT/'final_artifact.zip'
need(pin(archive)['sha256']=='b0a41b861598e2f77f386232e9486f7a820309fea9eb148cf49b9ab59ee00880','Archive differs')
artifact=read(SNAP/'artifact_manifest.json');mapping={}
need(artifact['github_run_id']=='51660725300' and artifact['source_sha256']==SOURCE,'Run/source differs')
for item in artifact['files']:
 name=Path(item['snapshot']);need(not name.is_absolute() and '..' not in name.parts,'Unsafe snapshot')
 p=SNAP/name;actual=pin(p)
 need(actual['sha256']==item['sha256'] and actual['bytes']==item['bytes'],'Snapshot differs')
 need(item['original'] not in mapping,'Duplicate original path');mapping[item['original']]=p
leaves={str(p.relative_to(SNAP)) for p in SNAP.rglob('*') if p.is_file()}
need(leaves=={x['snapshot'] for x in artifact['files']}|{'artifact_manifest.json'},'Leaf inventory differs')
with zipfile.ZipFile(archive) as z:
 names=[x.filename for x in z.infolist() if not x.is_dir()]
 need(len(names)==len(set(names)) and set(names)==leaves,'Archive inventory differs')
 for name in names:need(hashlib.sha256(z.read(name)).hexdigest()==pin(SNAP/name)['sha256'],'Archive/extraction differs')
def ref(item):
 p=mapping[item['path']];need(pin(p)['sha256']==item['sha256'],'Referenced evidence differs');return p
a=SNAP/'gate/attempts/compile/attempt001'
s=read(a/'started.json');c=read(a/'child.json');f=read(a/'final.json')
outer=read(SNAP/'gate/invocations/attempt001/final.json')
before=read(ref(f['inputs_before']));after=read(ref(f['inputs_after']))
need(before==after and before['input_pair_count']==len(before['imports'])==155,'Input context changed')
need(f['status']=='FAILED_OR_INCOMPLETE' and f['returncode']==1,'Expected compile failure')
need(f['native_processes_started']==1 and c['pid']==c['process_group']==f['child_pid']==2322,'Child PID differs')
need(ref(f['started_receipt'])==a/'started.json' and ref(f['child_receipt'])==a/'child.json','Receipt references differ')
need(c['started_receipt_sha256']==pin(a/'started.json')['sha256'],'Child/start binding differs')
need(c['started_monotonic']==f['child_started_monotonic'] and c['stage_deadline_monotonic']==f['stage_deadline_monotonic'],'Child timing differs')
for key in ['stage','module','symbols','command','toolchain','environment','limits','slot_receipt',
 'source_before_sha256','snapshot_before_sha256','inputs_before','one_cpu_affinity','stage_started_monotonic',
 'stage_deadline_monotonic','stage_budget_seconds','controller_sha256','input_manifest_sha256','endpoint_manifest_sha256']:
 need(s[key]==f[key],'Started/final differs: '+key)
need(f['limits']==LIMITS and f['one_cpu_affinity']==[0],'Recorded limits differ')
need(f['timed_out'] is False and f['execution_error'] is None,'Expected observed clean exit1')
need(all(f[k]==SOURCE for k in ['source_before_sha256','source_after_sha256','snapshot_before_sha256','snapshot_after_sha256']),'Source differs')
need(f['controller_sha256']==CONTROLLER==pin(SNAP/'gate/gate.py')['sha256'],'Controller differs')
need(pin(SNAP/'gate/input_manifest.json')['sha256']==f['input_manifest_sha256'],'Input manifest differs')
need(pin(SNAP/'gate/endpoints.json')['sha256']==f['endpoint_manifest_sha256'],'Endpoint manifest differs')
need(pin(SNAP/'new-module/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.lean.txt')['sha256']==SOURCE,'Actual source snapshot differs')
need(f['environment']==before['environment'] and f['environment']['LEAN_NUM_THREADS']=='1','Environment differs')
need('-j1' in f['command'] and '-DwarningAsError=true' in f['command'],'Strict flags missing')
need(f['command'][0]==f['toolchain']['lean'] and f['command'][-1].endswith('/EightBulkCompleteWidthContinuationV2.lean'),'Wrong compiler target')
tree=ast.parse((SNAP/'gate/gate.py').read_text())
timing=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='verify_stage_timing')
scope={'need':need,'LIMITS':LIMITS,'math':math}
exec(compile(ast.Module(body=[timing],type_ignores=[]),'actual_timing_review','exec'),scope)
scope['verify_stage_timing'](f)
need(math.isclose(f['elapsed_seconds'],f['completed_monotonic']-f['stage_started_monotonic'],abs_tol=1e-9),'Elapsed differs')
manifest=read(SNAP/'gate/input_manifest.json')
need(before['imports']==sorted([{k:e[k] for k in ['module','source','object','source_sha256','object_sha256','imports']}
 for e in manifest['imports']],key=lambda x:x['module']),'Import pairs differ')
for e in before['imports']:
 need(before['files'][e['source']]==e['source_sha256'] and before['files'][e['object']]==e['object_sha256'],'Snapshot pair differs')
current_matched=0;unavailable=[]
for name,digest in before['files'].items():
 p=Path(name)
 if p.is_file():need(pin(p)['sha256']==digest,'Current input differs: '+name);current_matched+=1
 else:unavailable.append(name)
restore=read(SNAP/'hosted-packet/restore_receipt.json')
need(restore['status']=='RESTORED_AND_SOURCE_PREFLIGHT_PASS' and restore['native_processes_launched']==0,'Restore not source-only passed')
need(restore['input_snapshot_sha256']==f['inputs_before']['sha256'],'Restore/input binding differs')
need(restore['accepted_proofs_rebuilt']==restore['accepted_proofs_replayed']==0 and len(restore['restored_files'])==357,'Restore scope differs')
for key,name in [('host_manifest_sha256','host_manifest.json'),('host_supervisor_sha256','host_runner.py'),('host_authorization_sha256','activation.json')]:
 need(pin(SNAP/'hosted-packet'/name)['sha256']==outer[key],'Host receipt differs: '+key)
need(outer['github_run_id']=='51660725300' and outer['github_run_attempt']=='1','Outer run differs')
need(outer['status']=='BLOCKED_OR_FAILED' and outer['stage_index']==0 and outer['receipts']==outer['stage_completions']==[],'Failure claims acceptance')
need(list((SNAP/'gate/attempts').glob('*/attempt*/started.json'))==[a/'started.json'],'Unexpected native stage')
need(not list(SNAP.rglob('*.olean')) and not (a/'completion.json').exists(),'Unexpected new object or completion')
need(not (SNAP/'gate/hosted_full_gate_acceptance.json').exists(),'Unexpected full-gate acceptance')
log=a/'native.log';need(pin(log)['sha256']==f['log_sha256'],'Native log differs');text=log.read_text()
errors=re.findall(r'ContinuationV2\.lean:(\d+):(\d+): error: ([^\n]+)',text)
need({int(x[0]) for x in errors}=={267,489,538,633},'Error locations differ')
pairs=[]
for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text):
 pairs.append((m[1],[x.strip() for x in (m[2] or '').split(',') if x.strip()]))
need(len(pairs)==31 and {n for n,_ in pairs}==set(f['symbols']),'Printed endpoint inventory differs')
recovery_axioms={n:v for n,v in pairs if 'sorryAx' in v};need(len(recovery_axioms)==5,'Recovery axiom count differs')
result={'schema':'p196-r24-failed-hosted-v2-independent-review-v1','status':'PASS_AS_ACCURATE_FAILED_EXECUTION_EVIDENCE',
 'reviewer':'/root/dependency_audit','archive':pin(archive),'artifact_manifest':pin(SNAP/'artifact_manifest.json'),
 'artifact_leaf_count':len(leaves),'all_archive_and_extracted_leaf_hashes_match':True,
 'actual_run_id':'51660725300','actual_native_processes':1,'actual_child_pid':2322,'actual_compile_exit_code':1,
 'actual_stage_seconds':f['elapsed_seconds'],'actual_limits':LIMITS,'deadline_overrun':False,'timed_out':False,
 'limits_scope':'Recorded limits are bound to exact223 enforcement code; no independent RSS or child-affinity sampling is claimed.',
 'restored_files':357,'input_pairs':155,'unchanged_snapshot_files':len(before['files']),
 'currently_matching_exact_input_files':current_matched,'currently_unavailable_paths':unavailable,
 'receipts':{p.name:pin(p) for p in [a/'started.json',a/'child.json',a/'final.json']},
 'outer_failed_receipt':pin(SNAP/'gate/invocations/attempt001/final.json'),'native_log':pin(log),
 'diagnostics':[{'line':int(x),'column':int(y),'message':z} for x,y,z in errors],
 'printed_endpoint_count':31,'elaborator_recovery_sorryAx_endpoints':recovery_axioms,
 'acceptance':'NONE. Exit1, no emitted object, no completion seal, no accepted stage, no replay/imported audit. Printed intermediate declarations are not accepted theorem results.',
 'later_native_stage_receipts':0,'new_theorem_credit':0,'source_changes_by_reviewer':0,
 'review_native_processes_launched':0,'graph_queries':0}
out=ROOT/'independent_receipt_review.json';out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'review':pin(out),'status':result['status'],'exit_code':1,'seconds':f['elapsed_seconds'],
 'current_matched':current_matched,'unavailable':len(unavailable),'new_theorem_credit':0}))
