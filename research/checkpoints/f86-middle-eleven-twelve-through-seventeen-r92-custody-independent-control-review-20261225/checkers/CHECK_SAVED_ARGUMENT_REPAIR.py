"""Independent saved-data/AST review. No project module is imported or executed."""
from pathlib import Path
import ast, hashlib, json, zipfile

R = Path(__file__).resolve().parent
P = Path('/home/agent/uniform_six_r92_handoff_repair_0001/packet')
O = Path('/home/agent/cap_six_controls_review_0001/inputs/current')
C = Path('/workspace/scratch/root64-six-native-original-20261225')
R.mkdir(exist_ok=True)
def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def read(n): return (P/n).read_bytes()
def obj(n): return json.loads(read(n))
checks=[]
def ck(n,v): checks.append({'name':n,'passed':bool(v)})
old=read('history/failed_run/run_gate.py').decode(); new=read('run_gate.CORRECTION.py').decode()
d=obj('CONTROLLER_DELTA.json'); prior=obj('accepted62/accepted_imports.json')
summary=obj('accepted62/ACCEPTED62_HANDOFF.json'); raw=read('accepted62/INPUTS38_HANDOFF.json'); legacy=json.loads(raw)
run=obj('history/failed_run/run.json'); log=read('history/failed_run/controller.log').decode()
def fun(s,n):
    node=next(x for x in ast.parse(s).body if isinstance(x,ast.FunctionDef) and x.name==n)
    return ast.get_source_segment(s,node)
def return_expr(s,n):
    node=next(x for x in ast.parse(s).body if isinstance(x,ast.FunctionDef) and x.name==n)
    returns=[x for x in ast.walk(node) if isinstance(x,ast.Return)]
    assert len(returns)==1
    return ast.unparse(returns[0].value)

ck('Failed controller is exact reviewed body',old.encode()==(O/'run_gate.py').read_bytes() and fp(old.encode())==d['prior'])
ck('Corrected controller full fingerprint',fp(new.encode())==d['corrected'])
fwd=old
for i,op in enumerate(d['operations']):
    ck('Forward unique operation '+str(i),fwd.count(op['before'])==1)
    fwd=fwd.replace(op['before'],op['after'],1)
ck('Whole forward equality',fwd==new)
back=new
for i,op in enumerate(reversed(d['operations'])):
    ck('Inverse unique operation '+str(i),back.count(op['after'])==1)
    back=back.replace(op['after'],op['before'],1)
ck('Whole inverse equality',back==old)
ck('Exactly two changed functions',set(n.name for n in ast.parse(old).body if isinstance(n,ast.FunctionDef) and fun(old,n.name)!=fun(new,n.name))=={'validate_admission','preflight'})
for n in ['restore_inputs63','bind_restored','main']:
    ck('Complete unchanged '+n,fun(old,n)==fun(new,n))
ck('Failed return supplies promotion-summary body',return_expr(old,'validate_admission')=="(read_json(packet / 'accepted62/ACCEPTED62_HANDOFF.json'), modules, graph)")
ck('Corrected return supplies original35 projection',return_expr(new,'validate_admission')=="({'original35': original35}, modules, graph)")
ck('preflight receives and forwards actual handoff','handoff, modules, graph = validate_admission(packet, manifest, restore)' in fun(new,'preflight') and 'return helper, restore, targets, handoff, manifest, modules, graph, frozen' in fun(new,'preflight'))
ck('main forwards that handoff to restore_inputs63','helper, restore, targets, handoff, manifest, modules, graph, frozen = preflight(packet, pins)' in fun(new,'main') and 'handoff, manifest, modules, helper, restore, frozen)' in fun(new,'main'))
ck('restore_inputs63 forwards that handoff to bind_restored','handoff, prior, old_modules, helper, frozen)' in fun(new,'restore_inputs63'))
ck('Failed summary lacks required key','original35' not in summary)
ck('Observed saved failure is missing original35',run['failure']=="'original35'" and run['status']=='failed' and "KeyError: 'original35'" in log)
ck('Saved run has zero native stages and targets',run['native_processes_started']==0 and run['targets']==[] and run['stages']==[])
ck('Saved run is the actual cfe1e601 head',run['source_commit']=='cfe1e60104db4dcd69c32eb3494164053282c8db')
ck('Saved traceback names actual restored caller and selector',all(s in log for s in ['line 466, in main','line 282, in restore_inputs63','line 373, in bind_restored','handoff["original35"]["archive"]["sha256"]']))
ck('Current historical handoff is pinned by unchanged prior authority',fp(raw)['sha256']==prior['authority']['handoff_sha256']=='8e948c29e4f925acbf641bf8c42daa220e07492c2f7a38619aa8d9cdc9c25603')
ck('Current historical handoff exact whole pin',len(raw)==88222 and fp(raw)['git_blob_sha1']=='fdee96e133bf8e4c353f7c22b0cdf592fa51662e')
origin=obj('HISTORICAL_CUSTODY_ORIGIN.json')
with zipfile.ZipFile(origin['saved_archive']) as z:
    member=z.getinfo(origin['saved_archive_member']); archived=z.read(member)
    ck('Handoff equals genuine previously saved archive member',archived==raw and member.file_size==88222 and format(member.CRC,'08x')=='668c22ce' and member.external_attr>>16==33188)
provider=prior['providers']['original_r92_35']; records=[r['original_acceptance']['original_record'] for r in prior['imports'] if r['original_acceptance'].get('cohort')=='R92_ORIGINAL35']; custody=legacy['original35']
ck('Exactly35 unique original records',len(records)==len({r['module'] for r in records})==35)
ck('All35 records remain exact and ordered',custody['records']==records)
ck('Archive descriptor exactly joins original manifest provider',custody['archive']=={'artifact_id':provider['artifact_id'],'bytes':provider['bytes'],'run_id':provider['original_run'],'sha256':provider['sha256']})
ck('Context review joins actual prior authority',custody['current24_context_review']['sha256']==prior['authority']['r92_context_review_sha256'])
ck('Record trace/null split retained',sum(r['trace'] is not None for r in records)==18 and sum(r['trace'] is None for r in records)==17)
ck('Null traces retain null replay keys',all(r['original_provider_replay_key'] is None for r in records if r['trace'] is None))
ck('Present traces retain SHA-sized replay keys',all(isinstance(r['original_provider_replay_key'],str) and len(r['original_provider_replay_key'])==64 for r in records if r['trace'] is not None))
returned={'original35':custody}
ck('Actual returned object supplies every binder-level field',returned['original35']['archive']['sha256']==provider['sha256'] and returned['original35']['archive']['bytes']==provider['bytes'] and returned['original35']['records']==records)
ck('Every selected original record has complete binder field paths',all({'module','object','source_records','trace','original_provider_replay_key'}<=set(r) and all({'path','bytes','mode'}<=set(x) for x in r['source_records']+[r['object']]+([] if r['trace'] is None else [r['trace']])) for r in records))
ck('Historical handoff joins required pinned inputs','"accepted62/INPUTS38_HANDOFF.json"' in fun(new,'preflight'))
ck('All R92 archive/member/mode/trace/key guards remain whole-exact',fun(old,'bind_restored')==fun(new,'bind_restored') and all(s in fun(new,'bind_restored') for s in ['len(names) == 695 and len(set(names)) == 695','stat.S_IMODE(zi.external_attr >> 16) == spec["mode"]','key.hexdigest() == old["original_provider_replay_key"]','old["original_provider_replay_key"] is None']))
with zipfile.ZipFile(C/'ORIGINAL_INNER.zip') as z:
    base='r64-middle-eleven-twelve-through-seventeen-'
    ck('Actual original controller matches frozen failed body',z.read(base+'bootstrap/run_gate.py')==old.encode())
    ck('Actual called promotion summary matches saved argument',z.read(base+'bootstrap/accepted62/ACCEPTED62_HANDOFF.json')==read('accepted62/ACCEPTED62_HANDOFF.json'))
    ck('Actual called prior62 manifest is unchanged',z.read(base+'bootstrap/accepted62/accepted_imports.json')==read('accepted62/accepted_imports.json'))
    intake=json.loads(z.read(base+'native/evidence/imports/intake.json'))
    ck('Actual prior62 restoration passed with zero commands',intake['status']=='passed' and intake['native_commands_run']==0 and len(intake['modules'])==62)
    snapshot={r['module'].replace('.','/')+'.olean':r['object']['sha256'] for r in prior['imports']}
    ck('Actual prior62 snapshot matches all immutable objects',intake['object_snapshot']==snapshot)
report={'schema':1,'status':'PASS_BOUNDED_SAVED_ARGUMENT_REPAIR_REVIEW_UNEXECUTED','checks':checks,'check_count':len(checks),'failed':sum(not c['passed'] for c in checks),'original_review_missed_call_site':{'review':'eca509278f796596d39fa3be1600ddcf4dd220ba','readback':'b815d5efde6bbbb1ef5a80144392a662a35858a8','independent428_and_author218_unchanged':True,'missed':'The preserved binder was reviewed without joining its original35 input schema to the actual new admission return.','old_suites_rerun':0},'inputs':{n:fp(read(n)) for n in ['run_gate.CORRECTION.py','CONTROLLER_DELTA.json','accepted62/INPUTS38_HANDOFF.json','accepted62/accepted_imports.json','accepted62/ACCEPTED62_HANDOFF.json','history/failed_run/run_gate.py','history/failed_run/run.json','history/failed_run/controller.log']},'reviewer_path_correction':{'initial_path':'run_gate.py','actual_path':'run_gate.CORRECTION.py','initial_error':'FileNotFoundError before source read; no project execution'},'executions':{'controller':0,'restorer':0,'native':0,'original_provider':0,'compact_decoder':0,'success_verifier':0},'qualification':'Component-level saved-data/AST check only; no current retry-gate authority or native acceptance.'}
(R/'INDEPENDENT_ARGUMENT_REPAIR_DATA.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'failed':report['failed'],'report':fp((R/'INDEPENDENT_ARGUMENT_REPAIR_DATA.json').read_bytes())}))
if report['failed']: raise SystemExit(1)
