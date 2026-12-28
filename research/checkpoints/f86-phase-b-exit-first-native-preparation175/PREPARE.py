from pathlib import Path
import json,hashlib,os,stat,re,ast
root=Path(__file__).resolve().parent;parent=Path('/workspace/scratch/audit-one-ten-eight-seventeen-phase-first-native-0001');source=Path('/workspace/scratch/root468-phase-b-exit175/packet');peer=Path('/workspace/scratch/cap-eight-seventeen-phase-b-exit-independent-review175/packet')
def save(n,v):p=root/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2)+'\n')
def pin(p):
 p=Path(p);n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b);g.update(b)
 return {'bytes':n,'sha256':h.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
for d in ['objects','source','reference','source_review']:(root/d).mkdir(exist_ok=True)
i=json.loads((parent/'INPUT_BINDINGS.json').read_text());old=json.loads(json.dumps(i));assert len(i['objects'])==98
core=json.loads((parent/'LEAN_VERIFICATION.json').read_text());corepin=core['generated_objects']['OneTenEightSeventeenNinePhase'];assert core['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
for row in i['objects']:
 src=Path(row['path']);dst=root/'objects'/(row['module'].replace('.','/')+'.olean');dst.parent.mkdir(parents=True,exist_ok=True);os.link(src,dst);row['path']=str(dst)
cp=parent/'objects/OneTenEightSeventeenNinePhase.olean';dst=root/'objects/OneTenEightSeventeenNinePhase.olean';os.link(cp,dst)
i['objects'].append({'module':'OneTenEightSeventeenNinePhase','path':str(dst),'binding':corepin,'permissions':stat.S_IMODE(dst.stat().st_mode)})
i.update({'status':'NEW_PHASE_B_COMPONENT_DISABLED','source_commit':'02f3e333f11766a3a210bb6a4f2f98a521c0224f','source_readback':'8a3335077879d85b05a6b4d5efd8a71cc66eab19','source_root':'research/checkpoints/f86-eight-seventeen-phase-b-exit-source175','module':'EightSeventeenExitPorts','component_order':['EightSeventeenExitPorts'],'explicit_imports':['OneTenEightSeventeenNinePhase'],'explicit_project_imports':['OneTenEightSeventeenNinePhase'],'component_imports':{'source':['OneTenEightSeventeenNinePhase'],'audit':['EightSeventeenExitPorts']},'new_native_processes':0})
i['sources']={}
for k,n in [('source','EightSeventeenExitPorts.lean'),('audit','EightSeventeenExitPortsAudit.lean')]:
 dst=root/'source'/n;dst.write_bytes((source/n).read_bytes());dst.chmod(0o444);i['sources'][k]={'path':str(dst),'relative_path':n,'binding':pin(dst),'permissions':0o444}
i['search_path']['LEAN_PATH']=str(root/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
save('INPUT_BINDINGS.json',i)
text=(parent/'verify_three_stages.py').read_text();baseline=text;groups=[]
def sub(before,after,count=1):
 global text
 assert text.count(before)==count,(before,text.count(before));text=text.replace(before,after);groups.append({'before':before,'after':after,'count':count})
sub("'cpu':3}","'cpu':1}")
sub("len(inputs['objects'])==98","len(inputs['objects'])==99")
sub("'input_objects':98","'input_objects':99")
sub("authority['fence']==4","authority['fence']==1")
sub("authority['task']['fence']==4","authority['task']['fence']==1")
sub('p196-f86-u26-one-sevenrows49-column50-continuation','p196-f86-eight-seventeen-phase-b-exit-native')
sub('3969de22f3d10448f860fc4c9f6498b840a6145d','02f3e333f11766a3a210bb6a4f2f98a521c0224f')
sub('assert 3 in os.sched_getaffinity(0)','assert 1 in os.sched_getaffinity(0)')
sub("module=inputs['module'];assert module=='OneTenEightSeventeenNinePhase'","module=inputs['module'];assert module=='EightSeventeenExitPorts'")
sub("assert inputs['explicit_imports']==['OneTenLow011High100NextPorts']","assert inputs['explicit_imports']==['OneTenEightSeventeenNinePhase']")
sub("for fresh_module in ['OneTenEightSeventeenNinePhase']:","for fresh_module in ['EightSeventeenExitPorts']:")
sub("Decimal('873.2538104379926')","Decimal('0')")
sub('all_column50_seconds','all_component_seconds',text.count('all_column50_seconds'))
oldspec=next(x for x in text.splitlines() if x.startswith('component_specs='))
newspec="component_specs=[['EightSeventeenExitPorts','source','audit',['same_eight_seventeen_non_nine_exit_ports'],['P196.Research.EightSeventeenExitPortsAudit.literal_same_eight_seventeen_non_nine_exit_ports']]]"
sub(oldspec,newspec)
sub('os.sched_setaffinity(0,{3})','os.sched_setaffinity(0,{1})')
sub("'affinity':[3]}","'affinity':[1]}")
restored=text
for g in reversed(groups):assert restored.count(g['after'])==g['count'];restored=restored.replace(g['after'],g['before'])
assert restored==baseline
(root/'verify_three_stages.py').write_text(text)
(root/'reference/PARENT_RUNNER.py').write_bytes((parent/'verify_three_stages.py').read_bytes());(root/'reference/PARENT_INPUT_BINDINGS.json').write_bytes((parent/'INPUT_BINDINGS.json').read_bytes())
for src,n in [(parent/'LEAN_VERIFICATION.json','PARENT_LEAN_VERIFICATION.json'),(parent/'CHECKED_PUBLICATION_COMPLETE.json','PARENT_CHECKED_PUBLICATION.json'),(peer/'INDEPENDENT_SOURCE_REVIEW.json','INDEPENDENT_SOURCE_REVIEW.json')]:
 target=root/('source_review' if n.startswith('INDEPENDENT') else 'reference')/n;target.write_bytes(src.read_bytes())
save('RUNNER_DELTA.json',{'schema':1,'before':pin(parent/'verify_three_stages.py'),'after':pin(root/'verify_three_stages.py'),'groups':groups,'whole_inverse_exact':True,'execution_cleanup_parser_engine_unchanged':True})
save('PRIOR_ATTEMPT_HISTORY.json',{'schema':1,'status':'NEW_PHASE_B_COMPONENT_SEPARATE_ACCOUNTING','prior_consumed_seconds':'0','cost_reset':False,'column50_history_separate_seconds':'1019.6252141409926','parallel_full_phase_component':'ac0f2e5c2ee9b729a0ca7566ff5018e0853ba08a','qualification':'Zero is only the first phase-B component attempt. All parent and parallel family costs remain separately recorded and must be added once when aggregating.','accepted_supplier_reruns':0,'parent_checked':'658c5ed38a2aa14bd4d703bc43658132ef50ea82','parent_readback':'7b3063b05baa2ab669edc2dd799863aeb4681131'})
claim=json.loads(Path('/workspace/scratch/root468-phase-b-native-claim175.json').read_text())['task']
save('DISABLED_AUTHORITY.json',{'schema':1,'native_enabled':False,'agent':468,'fence':1,'task':claim,'source_commit':i['source_commit'],'new_processes_allowed':0})
print(json.dumps({'objects':len(i['objects']),'runner':pin(root/'verify_three_stages.py'),'inputs':pin(root/'INPUT_BINDINGS.json'),'inverse_groups':len(groups),'native':0}))
