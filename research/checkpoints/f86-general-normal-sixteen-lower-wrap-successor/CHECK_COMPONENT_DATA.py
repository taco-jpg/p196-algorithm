import base64,gzip,hashlib,json,pathlib,re,sys
r=pathlib.Path(sys.argv[1]);out=pathlib.Path(sys.argv[2]);checks=[]
def c(n,x):checks.append({'name':n,'pass':bool(x)})
def raw(p):return (r/p).read_bytes()
def text(p):return raw(p).decode()
def js(p):return json.loads(text(p))
def fp(x):
 if isinstance(x,str):x=x.encode()
 return {'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'mode':'100644'}
name='same_u26_nine_one_nine_next_lower_return';module='NormalSixteenLowerWrapSuccessor'
s=text(module+'.lean');a=text(module+'Audit.lean');v=js('LEAN_VERIFICATION.json');it=js('PUBLIC_INTERFACES.json');old=js('references/PARENT_PUBLIC_INTERFACES.json')['same_u26_nine_one_nine_excludes_seventeen'];scope=js('PARENT_BOUNDARY_AND_NOVELTY.json');d=it[name]
c('whole current source',fp(s)==v['source']);c('whole expanded audit',fp(a)==v['audit'])
c('single actual51 public interface',list(it)==[name] and len(d['argument_names'])==51)
c('all51 ordered arguments exact',d['argument_names']==old['argument_names'])
c('all51 binder texts exact',d['header'].split('\n',1)[1].rsplit(' :\n',1)[0]==old['header'].split('\n',1)[1].rsplit(' :\n',1)[0])
c('complete source parent conclusion retained',old['header'].rsplit(' :\n',1)[1] in d['header'])
c('complete literal parent conclusion retained',old['literal_audit_header'].rsplit(' :\n',1)[1] in d['literal_audit_header'])
c('no new public arguments width or future guards',scope['new_public_arguments']==scope['new_width_assumptions']==scope['new_future_guard_assumptions']==0)
c('same original51 application',('same_u26_nine_one_nine_excludes_seventeen\n    '+' '.join(old['argument_names'])) in s)
c('parent conjunction first','refine ⟨current, ?_⟩' in s)
c('actual source header',s.count(d['header']+' := by')==1)
c('complete literal header',a.count(d['literal_audit_header'].replace('theorem '+name,'theorem literal_'+name,1))==1)
c('literal exact application',(name+' '+' '.join(d['argument_names'])) in a)
c('all old and new aliases expanded','Matched A' not in d['literal_audit_header'] and 'SixteenExitRows' not in d['literal_audit_header'])
c('only parent import',[l for l in s.splitlines() if l.startswith('import ')]==['import NormalSixteenZeroCutExclusion'])
c('no placeholder or new axiom',re.search(r'\b(sorry|admit|axiom|unsafe)\b',s) is None)
c('no incompatible lower endpoint or frame','same_two_lower_mismatch_returns_match' not in s and 'RunFrame' not in d['header'])
c('conditional supports exact',scope['conditional_support']=={'Q30=18':[3,4,9],'Q30=9':[4,5,6,9]})
c('terminal width retained','V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10' in d['header'])
c('interior SAME ancestor return','A 31 + 3 = U 31 ∧ P 31 = A 31 + 10' in d['header'] and 'Matched A V 31 (A 31)' in d['header'])
c('Qnine stronger width derived','Q U L 30 = 9 → 33 ≤ V ∧ 35 ≤ L' in d['header'])
c('existing terminal room reused','matched_terminal_room A V 31 (A 31) room' in s)
c('derived lower bound supplied to new scalar','(hLower : 2 ≤ u)' in s and '(Nat.le_trans (by decide : (2 : Nat) ≤ 3) uLower) eu emitT emitR' in s)
c('prior scalar is after SAME ancestor bound',s.index('obtain ⟨pl31, uLower, boundary⟩')<s.index('have support := successor_polarity_support'))
copies=js('EXACT_PRIVATE_COPIES.json')['copies'];c('six exact private copies',len(copies)==6)
for x in copies:
 carrier='references/Parent.lean' if x['name']!='lower_mismatch_scalar' else 'references/ExistingLowerMismatch.lean'
 c(x['name']+' exact complete body',s.count(x['text'])==text(carrier).count(x['text'])==1 and fp(x['text'])==x['fingerprint'])
for x in js('EXACT_REUSED_API_BINDINGS.json')['bindings']:
 c(x['name']+' complete API carrier',fp(raw(x['file']))==x['whole_carrier'])
 c(x['name']+' exact API span',text(x['file']).count(x['text'])==1 and fp(x['text'])==x['fingerprint'])
c('current attempt exactly three stages',v['launch_attempts']==v['native_processes_started']==3 and [x['stage'] for x in v['stages']]==['compile','official_replay','imported_audit'])
c('all actual current stages successful',v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and all(x['returncode']==0 and x['timed_out'] is False for x in v['stages']))
c('actual strict limits',v['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
deps=js('INPUT_OBJECT_BINDINGS.json');c('26 exact dependency objects',len(deps)==v['dependency_count']==len(v['dependency_objects_before'])==26)
for path,sha in deps.items():c('dependency '+path,v['dependency_objects_before'][path]['sha256']==sha)
for st in v['stages']:
 c(st['stage']+' complete original log',fp(raw(st['log']))==st['log_binding'])
 c(st['stage']+' measured receipt',fp(raw(st['resource_receipt_file']))==st['resource_receipt'])
 p=js(st['resource_receipt_file']);c(st['stage']+' actual measured caps',p['cpu']==[60,60] and p['memory']==[8589934592,8589934592] and p['stack']==[67108864,67108864] and len(p['affinity'])==1)
 c(st['stage']+' same object',st['object']==v['object'])
 c(st['stage']+' dependencies and runtime unchanged',st['dependency_objects_unchanged'] and st['foundation_unchanged'] and st['runtime_unchanged'])
c('empty official replay',raw('official_replay.log')==b'')
c('only standard current axioms',v['axioms']==['Classical.choice','Quot.sound','propext'] and 'sorryAx' not in text('compile.log')+text('imported_audit.log'))
for file,prefix in [('compile.log','P196.Research.NormalSixteenLowerWrapSuccessor.'),('imported_audit.log','P196.Research.NormalSixteenLowerWrapSuccessorAudit.literal_')]:
 m=re.fullmatch("'"+re.escape(prefix+name)+"'\\s+depends on axioms:\\s*\\[([^\\]]*)\\]\\s*",text(file))
 c(file+' exact whole axiom line',bool(m) and {x.strip() for x in m.group(1).split(',')}=={'propext','Classical.choice','Quot.sound'})
enc=js('OBJECT_ENCODING.json');parts=[]
for p in enc['parts']:
 b=raw(p['path']);c('carrier '+str(p['index'])+' complete text',fp(b)==p['encoded']);chunk=base64.b64decode(b[:-1],validate=True);c('carrier '+str(p['index'])+' canonical bytes',base64.b64encode(chunk)+b'\n'==b and fp(chunk)==p['decoded']);parts.append(chunk)
z=b''.join(parts);obj=gzip.decompress(z);c('complete gzip',fp(z)==enc['gzip']);c('exact checked object',fp(obj)==enc['object']==v['object'])
parent=js('references/PARENT_LEAN_VERIFICATION.json')
c('parent checked object exact',parent['object']['sha256']==deps['/workspace/scratch/cap-normal-sixteen-zero-cut-0001/NormalSixteenZeroCutExclusion.olean'])
c('whole parent source retained',fp(raw('references/Parent.lean'))==parent['source']);c('whole parent audit retained',fp(raw('references/ParentAudit.lean'))==parent['audit'])
f=js('prior/failed_attempt1/LEAN_VERIFICATION.json');fs=text('prior/failed_attempt1/'+module+'.lean');fa=text('prior/failed_attempt1/'+module+'Audit.lean')
c('failed first source exact',fp(fs)==f['source']);c('failed first audit exact',fp(fa)==f['audit'])
c('failed attempt only one unsuccessful compile',f['status']=='FAILED' and f['native_processes_started']==1 and len(f['stages'])==1 and f['stages'][0]['returncode']==1 and f['stages'][0]['timed_out'] is False and 'object' not in f)
c('complete failed diagnostic retained',fp(raw('prior/failed_attempt1/compile.log'))==f['stages'][0]['log_binding'] and 'sorryAx' in text('prior/failed_attempt1/compile.log'))
c('exact unchanged public headers across failed repair',js('prior/failed_attempt1/PUBLIC_INTERFACES.json')==it)
c('exact unchanged literal audit across failed repair',fa==a)
delta=js('EXACT_SOURCE_REPAIR.json');c('complete source delta bindings',fp(fs)==delta['baseline'] and fp(s)==delta['current'])
fwd=fs
for op in reversed(delta['operations']):
 c('before source delta '+str(op['before_start']),fs[op['before_start']:op['before_end']]==op['before']);fwd=fwd[:op['before_start']]+op['after']+fwd[op['before_end']:]
inv=s
for op in reversed(delta['operations']):
 c('after source delta '+str(op['after_start']),s[op['after_start']:op['after_end']]==op['after']);inv=inv[:op['after_start']]+op['before']+inv[op['after_end']:]
c('complete source forward',fwd==s);c('complete source inverse',inv==fs)
bd=js('EXACT_ATTEMPT2_BUILDER_REPAIR.json');bs=text('prior/failed_attempt1/prepare_component.py');cs=text('prepare_component.py');c('builder full before and after',fp(bs)==bd['before'] and fp(cs)==bd['after'])
for op in bd['operations']:c('builder unique forward '+str(len(op['before'])),bs.count(op['before'])==1);bs=bs.replace(op['before'],op['after'])
c('complete builder forward',bs==cs)
for op in reversed(bd['operations']):c('builder unique inverse '+str(len(op['after'])),cs.count(op['after'])==1);cs=cs.replace(op['after'],op['before'])
c('complete builder inverse',cs==text('prior/failed_attempt1/prepare_component.py'))
c('full original consumer still uncompiled',v['full_original196_endpoint_compiled'] is False and scope['full_original196_consumer_compiled'] is False)
c('no new provider accepted pool or old stage rerun',v['provider_calls']==v['accepted_pool_change']==v['old_stage_reruns']==0)
c('no repeated finite enumeration',scope['new_finite_enumerations']==0)
report={'schema':1,'status':'PASS_CURRENT_LOWER_SUCCESSOR_COMPONENT_DATA' if all(x['pass'] for x in checks) else 'FAIL','checks':len(checks),'passed':sum(x['pass'] for x in checks),'failed':sum(not x['pass'] for x in checks),'records':checks,'data_checker_native_executions':0,'historical_suite_reruns':0,'new_finite_enumerations':0}
with out.open('x') as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='records'}))
if report['failed']:print(json.dumps([x for x in checks if not x['pass']],indent=2));sys.exit(1)
