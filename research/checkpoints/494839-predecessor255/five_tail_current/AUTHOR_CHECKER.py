from pathlib import Path
import re,json,hashlib,shutil
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/return_five_six_trap';P=D/'five_tail_type_successor/packet';P.mkdir(parents=True,exist_ok=True)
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
refs={}
for ap in [R/'semantic_pending/return_seven_tail_trap/packet/COMPLETE_API.json',R/'semantic_pending/return_seven/current03_packet/COMPLETE_API.json',D/'low_nine_profiles_packet/COMPLETE_API.json']:
 for s in json.loads(ap.read_text())['whole_sources']:refs[s['module']]=ap.parent/s['path']
refs.update({
 'P196.W20ScalarT240.Terminal5TenMiddleActual':R/'root_pending/checkpoint254/source/P196/W20ScalarT240/Terminal5TenMiddleActual.lean',
 'P196.W20ScalarT240.Terminal5TenMiddleAlgebra':R/'root_pending/checkpoint254/source/P196/W20ScalarT240/Terminal5TenMiddleAlgebra.lean',
 'P196.W20ScalarT240.Terminal5ThreeFourthActual':R/'root_pending/checkpoint249/source/P196/W20ScalarT240/Terminal5ThreeFourthActual.lean'})
names=['Spec','Tail','ColumnNormalization','ExceptionalPrefix','OuterHead','HeadDomains','ActualPrefixForward','PrefixNextBaseTransport','Terminal76BoundaryAlgebra','Terminal0LowNineTrap','Terminal0SixTenFiveActual','Terminal76FifthThreeFiveSixActual','Terminal76FifthThreeSeventhActual','Terminal5TenMiddleActual','Terminal5TenMiddleAlgebra','Terminal5ThreeFourthActual']
whole=[];called=[];own=[];prints=[];subjects=[]
for name in names:
 mod='P196.W20ScalarT240.'+name
 s,ds,_=parse(refs[mod],mod,'reference/'+mod.replace('.','/')+'.lean.txt','ACCEPTED_ORIGINAL_RESTORE_ONLY');whole.append(s);called.extend(ds)
for name in ['Terminal0FiveTailAlgebra','Terminal0FiveTailActual']:
 mod='P196.W20ScalarT240.'+name
 src=(D/'five_tail_type_successor/source/P196/W20ScalarT240'/f'{name}.lean') if name=='Terminal0FiveTailActual' else (D/'source/P196/W20ScalarT240'/f'{name}.lean')
 s,ds,ps=parse(src,mod,'source/'+mod.replace('.','/')+'.lean.txt','NOT_INVOKED');whole.append(s);subjects.append(s);own.extend(ds);prints.extend(ps)
sm={s['module']:s for s in whole};checks=[]
def ck(n,v):checks.append(dict(name=n,pass_=bool(v)))
for s in whole:
 ck(s['module']+' source identity',pin(s['source_text'])==s['pin']);ck(s['module']+' physical bytes',pin((P/s['path']).read_bytes())==s['pin'])
for rec in own+called:
 s=sm[rec['module']];t=s['source_text'];sp=rec['span']
 ck(rec['qualified_name']+' char interval',t[sp['char_start']:sp['char_end']]==rec['full'])
 ck(rec['qualified_name']+' UTF8 interval',t.encode()[sp['byte_start']:sp['byte_end']].decode()==rec['full'])
 ck(rec['qualified_name']+' split',rec['type']+rec['separator']+rec['body']==rec['full'])
 for k in ['full','type','body']:ck(rec['qualified_name']+' '+k,pin(rec[k])==rec[k+'_pin'])
for s in subjects:
 ck(s['module']+' no holes',re.search(r'\b(sorry|admit|axiom)\b',s['source_text']) is None)
 ck(s['module']+' complete direct source bindings',all(m=='Std' or m in sm for m in re.findall(r'^import (\S+)$',s['source_text'],re.M)))
graph={};rows={}
for name in ['return_seven_tail_trap','late_three_early_join','phase11_one_second','low_nine_trap','phase10_zero_nine_trap']:
 rt=R/'runtime_pending/actual_continuation'/name;v=json.loads((rt/'PROJECTION.json').read_text());graph.update(v['complete_import_map']);rows.update({r['module']:r for r in v['accepted_rows']})
 for r in json.loads((rt/'ACCEPTED_ORIGINALS.json').read_text()):rows[r['module']]=r
for v in subjects:graph[v['module']]=re.findall(r'^import (\S+)$',v['source_text'],re.M)
root_receipts={}
for p in (R/'root_pending').glob('checkpoint*/native/**/RECEIPT.json'):
 v=json.loads(p.read_text())
 if v.get('status')=='PASS' and v.get('module') and v.get('source_git_blob'):root_receipts.setdefault(v['module'],[]).append((p,v))
new={v['module'] for v in subjects};order=[]
def ensure(m):
 if m in new:return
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
 src=Path(v['source']);sp=pin(src.read_bytes());graph[m]=re.findall(r'^import (\S+)$',src.read_text(),re.M)
 rows[m]=dict(module=m,source=sp,object=obj,path=v['object'],read_only=True,qualification='ROOT_ORIGINAL_PASS_RAW_IDENTITY_VERIFIED_RESTORE_ONLY',retained_original_receipt=v,receipt=pin(p.read_bytes()),receipt_path=str(p))
 q=P/'history'/m.split('.')[-1];q.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q/'RECEIPT.json')
def visit(m):
 if m=='Std' or m in order:return
 ensure(m)
 for x in graph[m]:visit(x)
 order.append(m)
visit(subjects[1]['module']);accepted=[rows[m] for m in order if m not in new]
for name in names:
 mod='P196.W20ScalarT240.'+name;row=rows[mod]
 ck(mod+' exact accepted source',row['source']==sm[mod]['pin'] if 'source' in row else row['source_sha256']==sm[mod]['pin']['sha256'])
ck('no held manager imports',not any(m in order for m in ['P196.W20ScalarT240.Terminal73TwoCell','P196.W20ScalarT240.Terminal73ThreeCellFinite','P196.W20ScalarT240.Terminal73ThreeCellActual']))
ck('twelve declared audits',len(prints)==12)
ck('all cuts actual',all(x in subjects[1]['source_text'] for x in ['←ea','←eb','←ec','←ed','←ee','nextBase_allowed base hb']))
ck('phase3 low-carry plus-one retained','(m+1)%10+m+d' in subjects[0]['source_text'])
ck('only actual permitted old fifth tails','hy : y=9 ∨ y=15 ∨ y=16 ∨ y=18' in subjects[1]['source_text'])
ck('current accepted Middle supplier',sm['P196.W20ScalarT240.Terminal5TenMiddleActual']['pin']['git_blob']=='59eb7aea2b75c4893c07ec6ed9e3b605e4bf3ce1')
ck('superseded fourth-nine port absent','P196.W20ScalarT240.Terminal5ThreeNinePort' not in order)
api=dict(schema='p196-five-tail-type-successor-api-v1',status='SOURCE_INTERFACE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),qualification=dict(same_actual_rows=True,separate_five_reverse_cuts=True,no_query_or_graph=True,author_native_calls=0));save('COMPLETE_API.json',api)
projection=dict(schema='p196-five-tail-type-successor-native-v1',status='READY_FOR_RUNTIME_FIRST_INVOCATIONS',scope=dict(subjects=2,accepted_originals=len(accepted),modules=len(order),audits=len(prints)),dependency_order=order,complete_import_map={m:graph[m] for m in order},subjects=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],accepted_rows=accepted,prints=prints,limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000),author_native_calls=0,accepted_source_replays=0);save('NATIVE_PROJECTION.json',projection)
algebra=subjects[0];ao=[]
def av(m):
 if m=='Std' or m in ao:return
 for x in graph[m]:av(x)
 ao.append(m)
av(algebra['module'])
save('ALGEBRA_NATIVE_PROJECTION.json',dict(schema='p196-five-tail-type-successor-algebra-native-v1',status='READY_FOR_RUNTIME_FIRST_INVOCATION',scope=dict(subjects=1,accepted_originals=len(ao)-1,modules=len(ao),audits=9),subject=dict(module=algebra['module'],source=algebra['pin'],path=algebra['local_source']),dependency_order=ao,complete_import_map={m:graph[m] for m in ao},accepted_rows=[rows[m] for m in ao if m!=algebra['module']],prints=[p for p in prints if p['module']==algebra['module']],limits=projection['limits']))
save('SOURCE_INDEX.json',dict(schema='p196-five-tail-type-successor-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin'] if m!='Std' else None) for m in graph[s['module']]]) for s in subjects]))
oldP=D/'five_tail_packet';old=json.loads((oldP/'COMPLETE_API.json').read_text())
oldBy={(r['module'],r['name']):r for r in old['own']}
for rec in own:
 oldR=oldBy[(rec['module'],rec['name'])]
 ck(rec['qualified_name']+' original type preserved',rec['type']==oldR['type'])
 if rec['name']!='caps_base_1736105_selected_tail':ck(rec['qualified_name']+' original full body preserved',rec['full']==oldR['full'])
ck('all twelve audits exact',prints==old['prints'])
ck('Algebra complete source unchanged',subjects[0]['pin']==next(v['pin'] for v in old['whole_sources'] if v['module']==subjects[0]['module']))
before=next(v['source_text'] for v in old['whole_sources'] if v['module']==subjects[1]['module']);after=subjects[1]['source_text']
ck('exact six local type annotations',after.count('  change '+chr(97))>=1 and len(after.encode())-len(before.encode())==484)
import difflib
ops=[]
for tag,i,j,a,b in difflib.SequenceMatcher(None,before,after,autojunk=False).get_opcodes():
 if tag!='equal':ops.append(dict(tag=tag,before_start=i,before_end=j,after_start=a,after_end=b,before=before[i:j],after=after[a:b]))
f=before
for op in reversed(ops):f=f[:op['before_start']]+op['after']+f[op['before_end']:]
b=after
for op in reversed(ops):b=b[:op['after_start']]+op['before']+b[op['after_end']:]
ck('complete source forward',f==after);ck('complete source inverse',b==before)
ck('six insertion regions only',len(ops)==6 and all(x['before']=='' and 'change ' in x['after'] and 'highCarryAt' in x['after'] for x in ops))
save('WHOLE_INVERSE.json',dict(schema='p196-five-tail-local-types-inverse-v1',before=pin(before),after=pin(after),before_text=before,after_text=after,regions=ops,forward_exact=f==after,inverse_exact=b==before,qualification='FiveTail remains uninvoked. Preventive normalization is based on the exact observed LowNine06425 diagnostics, not a FiveTail compiler failure.'))
for name in ['HANDOFF.json','INDEX.json','COMPLETE_API.json','NATIVE_PROJECTION.json']:
 p=P/'history/source01'/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(oldP/name,p)
origin=R/'runtime_pending/actual_continuation/low_nine_profiles/local_low_nine_profiles_attempt01/source_1'
for name in ['SOURCE.lean.txt','STDOUT.txt','STDERR.txt','RESULT.json']:
 p=P/'history/observed_low_nine'/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(origin/name,p)
save('FINDING.json',dict(status='PRE_NATIVE_SAME_PATTERN_NORMALIZATION',observed_source='06425a8cc31e14df72f39b3374b1b6540845f776',observed_result=pin((origin/'RESULT.json').read_bytes()),uninvoked_original=pin(before),current=pin(after),change='Six local equality types are restated as highCarryAt before reverse rw. Every statement, proof operation, import, option and audit otherwise stays exact.',native_owner='runtime_setup',author_native_calls=0,unchanged_algebra_source=subjects[0]['pin']))
report=dict(schema='p196-five-tail-type-successor-comparison-v1',status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks);save('COMPARISON.json',report);assert not report['failed']
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NATIVE_PENDING',entry='Actual same caps/base width>=6 with prefix1736105y, y9/15/16/18. The late caller retains width>=7 and nextBase=(base+80)%240.',transport='Five exact accepted actual prefix steps retain distinct reverse cuts a,b,c,d,e. Existing return-five theorem fixes phase3 cut4 zero. The phase3 low normalization contains the indispensable +1 on its fifth digit.',new_constraint='Accepted Middle at phase5 third3 forces highcut3 one, hence the fourth coefficient is at least9. Existing selected-fourth theorem excludes10. The low-nine moving trap supplies y9/a1=>b0. The algebra then forces phase5 fourth9 and excludes y15.',survivors='y9 requires a0,b1,c1,d0,e0; y16 retains b0/d1 or b1/d0/e0; y18 requires b1,c1,d0,e0. All are necessary conditions; no complete x5 exclusion is claimed.',boundary='The late wrapper applies the early theorem at nextBase while preserving the original rows list. No equality between words at distinct bases is asserted.',native_owner='runtime_setup'))
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']};ix=save('INDEX.json',dict(schema='p196-five-tail-type-successor-index-v1',files=files))
hand=save('HANDOFF.json',dict(schema='p196-five-tail-type-successor-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),sources=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],counts=api['counts'],checks=report['passed'],scope=projection['scope'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=hand,index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),sources=[s['pin'] for s in subjects],scope=projection['scope'],counts=api['counts'],checks=report['passed']),indent=2))
