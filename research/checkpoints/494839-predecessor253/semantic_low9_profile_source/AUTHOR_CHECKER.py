from pathlib import Path
import re,json,hashlib,shutil
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/return_five_six_trap';P=D/'low_nine_profiles_packet';P.mkdir(parents=True,exist_ok=True)
def pin(v):
 b=v if isinstance(v,bytes) else v.encode()
 return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
def save(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);t=json.dumps(v,ensure_ascii=False,indent=2)+'\n';p.write_text(t);return pin(t)
def parse(src,module,path,status):
 text=src.read_text();ns=re.search(r'^namespace (\S+)',text,re.M).group(1)
 starts=list(re.finditer(r'^(?:(private) )?(theorem|def|abbrev|structure) ([A-Za-z0-9_]+)',text,re.M));records=[]
 for i,m in enumerate(starts):
  end=starts[i+1].start() if i+1<len(starts) else len(text);b=text[m.start():end]
  for stop in ['\n#print axioms','\nend '+ns]:
   j=b.find(stop)
   if j>=0:b=b[:j]
  b=b.rstrip();end=m.start()+len(b)
  pattern=r' where\n' if m.group(2)=='structure' else r'\n  \|' if m.group(3)=='norm' and module.endswith('.Spec') else r'\s+:='
  sep=re.search(pattern,b);assert sep,(module,m.group(3))
  rec=dict(name=m.group(3),qualified_name=ns+'.'+m.group(3),kind=m.group(2),visibility='private' if m.group(1) else 'public',module=module,source_file=path,source=pin(text),span=dict(char_start=m.start(),char_end=end,byte_start=len(text[:m.start()].encode()),byte_end=len(text[:end].encode())),full=b,type=b[:sep.start()],separator=sep.group(),body=b[sep.end():])
  for k in ['full','type','body']:rec[k+'_pin']=pin(rec[k])
  records.append(rec)
 prints=[dict(module=module,name=ns+'.'+m.group(1),command=m.group(0)) for m in re.finditer(r'^#print axioms (\S+)$',text,re.M)]
 s=dict(module=module,namespace=ns,path=path,source_text=text,pin=pin(text),local_source=str(src),native_status=status)
 p=P/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text);return s,records,prints
whole=[];called=[];own=[];prints=[];subjects=[]
refs={}
for ap in [R/'semantic_pending/return_seven_tail_trap/packet/COMPLETE_API.json',R/'semantic_pending/return_seven/current03_packet/COMPLETE_API.json']:
 for s in json.loads(ap.read_text())['whole_sources']:
  refs[s['module']]=ap.parent/s['path']
refs.update({
 'P196.W20ScalarT240.Terminal0LowNineTrap':D/'source/P196/W20ScalarT240/Terminal0LowNineTrap.lean',
 'P196.W20ScalarT240.Terminal0SixTenFiveActual':R/'root_pending/checkpoint248/source/P196/W20ScalarT240/Terminal0SixTenFiveActual.lean',
 'P196.W20ScalarT240.Terminal76FifthThreeFiveSixAlgebra':R/'root_pending/checkpoint247/source/P196/W20ScalarT240/Terminal76FifthThreeFiveSixAlgebra.lean',
 'P196.W20ScalarT240.Terminal76FifthThreeFiveSixActual':R/'root_pending/checkpoint247/source/P196/W20ScalarT240/Terminal76FifthThreeFiveSixActual.lean',
 'P196.W20ScalarT240.Terminal76FifthThreeSeventhActual':R/'frontier_pending/late_join_context_repair/source/P196/W20ScalarT240/Terminal76FifthThreeSeventhActual.lean',
 'P196.W20ScalarT240.Terminal76FifthThreeEarlyJoinAlgebra':R/'runtime_pending/actual_continuation/early_three_join_algebra/local_7bdbd0_attempt01/work/P196/W20ScalarT240/Terminal76FifthThreeEarlyJoinAlgebra.lean'})
names=['Spec','Tail','ColumnNormalization','Terminal73WholeIncomingDefs','Terminal73IncomingTrap','MovingColumnTrap','Terminal0LowNineTrap','Terminal0SixTenFiveActual','ActualPrefixForward','HeadDomains','Terminal76BoundaryAlgebra','Terminal76FifthThreeFiveSixAlgebra','Terminal76FifthThreeFiveSixActual','Terminal76FifthThreeSeventhActual','Terminal76FifthThreeReturnAlgebra','Terminal76FifthThreeEarlyJoinAlgebra']
for name in names:
 mod='P196.W20ScalarT240.'+name
 s,ds,_=parse(refs[mod],mod,'reference/'+mod.replace('.','/')+'.lean.txt','ACCEPTED_ORIGINAL_RESTORE_ONLY');whole.append(s);called.extend(ds)
for name in ['Terminal0LowNineAlgebra','Terminal0LowNineActual']:
 mod='P196.W20ScalarT240.'+name
 s,ds,ps=parse(D/'source/P196/W20ScalarT240'/f'{name}.lean',mod,'source/'+mod.replace('.','/')+'.lean.txt','NOT_INVOKED');whole.append(s);subjects.append(s);own.extend(ds);prints.extend(ps)
sm={s['module']:s for s in whole};checks=[]
def ck(n,v):checks.append(dict(name=n,pass_=bool(v)))
for s in whole:
 ck(s['module']+' source identity',pin(s['source_text'])==s['pin']);ck(s['module']+' physical bytes',pin((P/s['path']).read_bytes())==s['pin'])
for rec in own+called:
 s=sm[rec['module']];t=s['source_text'];sp=rec['span']
 ck(rec['module']+'.'+rec['name']+' char interval',t[sp['char_start']:sp['char_end']]==rec['full'])
 ck(rec['module']+'.'+rec['name']+' UTF8 interval',t.encode()[sp['byte_start']:sp['byte_end']].decode()==rec['full'])
 ck(rec['module']+'.'+rec['name']+' split',rec['type']+rec['separator']+rec['body']==rec['full'])
 for k in ['full','type','body']:ck(rec['module']+'.'+rec['name']+' '+k,pin(rec[k])==rec[k+'_pin'])
for s in subjects:
 ck(s['module']+' no holes',re.search(r'\b(sorry|admit|axiom)\b',s['source_text']) is None)
 ck(s['module']+' direct source closure',all(m=='Std' or m in sm for m in re.findall(r'^import (\S+)$',s['source_text'],re.M)))
graph={};rows={}
for name in ['return_seven_tail_trap','late_three_early_join']:
 rt=R/'runtime_pending/actual_continuation'/name;v=json.loads((rt/'PROJECTION.json').read_text());graph.update(v['complete_import_map']);rows.update({r['module']:r for r in v['accepted_rows']})
 for r in json.loads((rt/'ACCEPTED_ORIGINALS.json').read_text()):rows[r['module']]=r
pending='P196.W20ScalarT240.Terminal0LowNineTrap'
graph[pending]=re.findall(r'^import (\S+)$',sm[pending]['source_text'],re.M)
for v in whole:
 if v['module']==pending:v['native_status']='SEPARATE_RUNTIME_FIRST_INVOCATION_PENDING'
for v in subjects:graph[v['module']]=re.findall(r'^import (\S+)$',v['source_text'],re.M)
root_receipts={}
for p in (R/'root_pending').glob('checkpoint*/native/**/RECEIPT.json'):
 v=json.loads(p.read_text())
 if v.get('status')=='PASS' and v.get('module') and v.get('source_git_blob'):
  root_receipts.setdefault(v['module'],[]).append((p,v))
new={v['module'] for v in subjects};order=[]
def ensure(m):
 if m in new or m==pending:return
 if m in rows and m in graph:return
 candidates=[]
 for p,v in root_receipts.get(m,[]):
  src=Path(v['source'])
  if src.is_file() and pin(src.read_bytes())['git_blob']==v['source_git_blob']:
   if m in sm and sm[m]['pin']['git_blob']!=v['source_git_blob']:continue
   candidates.append((p,v))
 assert candidates,('missing exact accepted module',m)
 p,v=sorted(candidates,key=lambda it:str(it[0]))[-1]
 raw=Path(v['object']).read_bytes();obj=pin(raw)
 assert obj['bytes']==v['object_bytes'] and obj['sha256']==v['object_sha256']
 src=Path(v['source']);sp=pin(src.read_bytes())
 graph[m]=re.findall(r'^import (\S+)$',src.read_text(),re.M)
 rows[m]=dict(module=m,source=sp,object=obj,path=v['object'],read_only=True,qualification='ROOT_ORIGINAL_PASS_RAW_IDENTITY_VERIFIED_RESTORE_ONLY',retained_original_receipt=v,receipt=pin(p.read_bytes()),receipt_path=str(p))
 q=P/'history'/m.split('.')[-1];q.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q/'RECEIPT.json')
def visit(m):
 if m=='Std' or m in order:return
 ensure(m)
 for x in graph[m]:visit(x)
 order.append(m)
visit('P196.W20ScalarT240.Terminal0LowNineActual')
accepted=[rows[m] for m in order if m not in new and m!=pending]
for m in names:
 mod='P196.W20ScalarT240.'+m
 if mod==pending:continue
 row=rows[mod]
 ck(mod+' exact accepted source',row['source']==sm[mod]['pin'] if 'source' in row else row['source_sha256']==sm[mod]['pin']['sha256'])
ck('no held manager imports',not any(m in order for m in ['P196.W20ScalarT240.Terminal73TwoCell','P196.W20ScalarT240.Terminal73ThreeCellFinite','P196.W20ScalarT240.Terminal73ThreeCellActual']))
ck('fourteen audits',len(prints)==14)
ck('rejected seven-exclusion absent from operative imports','P196.W20ScalarT240.Terminal5TenSevenExcludedActual' not in order)
ck('six unique profile explicitly conditional','(high3 : highCarryAt' in subjects[1]['source_text'])
ck('unconditional six cases retained','theorem caps_base_17361069_carry_cases' in subjects[1]['source_text'])
api=dict(schema='p196-low-nine-profiles-trap-api-v1',status='SOURCE_INTERFACE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),qualification=dict(same_actual_early_rows=True,separate_inlets_retained=True,low_nine_trap_separately_pending=True,no_query_or_graph=True,author_native_calls=0));save('COMPLETE_API.json',api)
projection=dict(schema='p196-low-nine-profiles-trap-native-v1',status='TWO_SUBJECTS_WAIT_FOR_SEPARATE_LOW_NINE_TRAP_ORIGINAL',scope=dict(subjects=2,pending_dependencies=1,accepted_originals=len(accepted),modules=len(order),audits=len(prints)),dependency_order=order,complete_import_map={m:graph[m] for m in order},subjects=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],accepted_rows=accepted,pending_dependencies=[dict(module=pending,source=sm[pending]['pin'],path=str(D/'source/P196/W20ScalarT240/Terminal0LowNineTrap.lean'),owner='runtime_setup')],prints=prints,limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000),author_native_calls=0,accepted_source_replays=0);save('NATIVE_PROJECTION.json',projection)
algebra=subjects[0];ao=[]
def av(m):
 if m=='Std' or m in ao:return
 for x in graph[m]:av(x)
 ao.append(m)
av(algebra['module'])
save('ALGEBRA_NATIVE_PROJECTION.json',dict(schema='p196-low-nine-profiles-algebra-native-v1',status='READY_FOR_RUNTIME_FIRST_INVOCATION',scope=dict(subjects=1,accepted_originals=len(ao)-1,modules=len(ao),audits=11),subject=dict(module=algebra['module'],source=algebra['pin'],path=algebra['local_source']),dependency_order=ao,complete_import_map={m:graph[m] for m in ao},accepted_rows=[rows[m] for m in ao if m!=algebra['module']],prints=[p for p in prints if p['module']==algebra['module']],limits=projection['limits']))
save('SOURCE_INDEX.json',dict(schema='p196-low-nine-profiles-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin'] if m!='Std' else None) for m in graph[s['module']]]) for s in subjects]))
report=dict(schema='p196-low-nine-profiles-comparison-v1',status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks);assert not report['failed'];save('COMPARISON.json',report)
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NATIVE_PENDING',moving_link='Actual base173610x9 with highbasecut6 one forces highphase1cut5 zero; supplied by separately queued LowNineTrap.',five='For early17361059, the existing phase3cut4 zero plus exact early equations leaves complementary (highbase6,highphase1_5)=(0,1) or(1,0), retaining the actual phase2cut5 in the phase3 fifth value.',six='For early17361069 the unconditional correlated alternatives are: highbase6 zero gives phase3 fifth7+highphase1cut5 and phase3cut4 zero; highbase6 one gives highphase1cut5 zero, phase3 fifth9, and phase3cut4=phase3cut5. Only under the explicit additional actual phase3cut4=one hypothesis does the unique phase3/4/5 prefix follow.',scope='Same caps/base,width>=6. No all-x5 or all-x6 exclusion is claimed. Archived rejected7107 exclusion is absent from the operative cone.',native_owner='runtime_setup'))
history=D/'history/low_nine_profile_dependency'
for name in ['FINDING.json','Terminal0LowNineActual.uninvoked_draft01.lean.txt','build_low_nine_profiles_packet.source01.py']:
 target=P/'history/dependency_correction'/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(history/name,target)
import difflib
before=(history/'Terminal0LowNineActual.uninvoked_draft01.lean.txt').read_text();after=subjects[1]['source_text']
ops=[]
for tag,i,j,a,b in difflib.SequenceMatcher(None,before,after,autojunk=False).get_opcodes():
 if tag!='equal':ops.append(dict(tag=tag,before_start=i,before_end=j,after_start=a,after_end=b,before=before[i:j],after=after[a:b]))
forward=before
for op in reversed(ops):forward=forward[:op['before_start']]+op['after']+forward[op['before_end']:]
inverse=after
for op in reversed(ops):inverse=inverse[:op['after_start']]+op['before']+inverse[op['after_end']:]
assert forward==after and inverse==before
save('DEPENDENCY_CORRECTION_INVERSE.json',dict(schema='p196-uninvoked-draft-dependency-correction-v1',before=pin(before),after=pin(after),before_text=before,after_text=after,regions=ops,forward_exact=True,inverse_exact=True,qualification='Uninvoked draft correction; the conditional theorem is explicitly weaker than the rejected unconditional draft. No accepted theorem or statement was changed.'))
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']};ix=save('INDEX.json',dict(schema='p196-low-nine-profiles-index-v1',files=files))
hand=save('HANDOFF.json',dict(schema='p196-low-nine-profiles-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),sources=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],counts=api['counts'],checks=report['passed'],scope=projection['scope'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=hand,index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),sources=[s['pin'] for s in subjects],scope=projection['scope'],counts=api['counts'],checks=report['passed']),indent=2))
