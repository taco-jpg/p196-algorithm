from pathlib import Path
import re,json,hashlib,shutil
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/return_five_six_trap';P=D/'phase10_zero_nine_packet';P.mkdir(parents=True,exist_ok=True)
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
for ap in [D/'return_six_fourteen_packet/COMPLETE_API.json',D/'low_nine_profiles_packet/COMPLETE_API.json']:
 for s in json.loads(ap.read_text())['whole_sources']:
  refs[s['module']]=ap.parent/s['path']
refs.update({
 'P196.W20ScalarT240.Terminal11TenFutureActual':R/'root_pending/checkpoint250/source/P196/W20ScalarT240/Terminal11TenFutureActual.lean',
 'P196.W20ScalarT240.Terminal11OneTwoNineExcluded':R/'root_pending/checkpoint249/source/P196/W20ScalarT240/Terminal11OneTwoNineExcluded.lean'})
names=['Spec','Tail','ColumnNormalization','Terminal73WholeIncomingDefs','Terminal73IncomingTrap','MovingColumnTrap','ShiftedColumnTrap','Terminal11TenFutureActual','Terminal11OneTwoNineExcluded','ActualPrefixForward','HeadDomains','Terminal76BoundaryAlgebra']
for name in names:
 mod='P196.W20ScalarT240.'+name
 s,ds,_=parse(refs[mod],mod,'reference/'+mod.replace('.','/')+'.lean.txt','ACCEPTED_ORIGINAL_RESTORE_ONLY');whole.append(s);called.extend(ds)
mod='P196.W20ScalarT240.Terminal10ZeroNineTrap'
s,ds,ps=parse(D/'source/P196/W20ScalarT240/Terminal10ZeroNineTrap.lean',mod,'source/'+mod.replace('.','/')+'.lean.txt','NOT_INVOKED');whole.append(s);subjects.append(s);own.extend(ds);prints.extend(ps)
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
for name in ['return_seven_tail_trap','late_three_early_join','phase11_one_second']:
 rt=R/'runtime_pending/actual_continuation'/name;v=json.loads((rt/'PROJECTION.json').read_text());graph.update(v['complete_import_map']);rows.update({r['module']:r for r in v['accepted_rows']})
 for r in json.loads((rt/'ACCEPTED_ORIGINALS.json').read_text()):rows[r['module']]=r
for v in subjects:graph[v['module']]=re.findall(r'^import (\S+)$',v['source_text'],re.M)
root_receipts={}
for p in (R/'root_pending').glob('checkpoint*/native/**/RECEIPT.json'):
 v=json.loads(p.read_text())
 if v.get('status')=='PASS' and v.get('module') and v.get('source_git_blob'):
  root_receipts.setdefault(v['module'],[]).append((p,v))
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
 src=Path(v['source']);sp=pin(src.read_bytes())
 graph[m]=re.findall(r'^import (\S+)$',src.read_text(),re.M)
 rows[m]=dict(module=m,source=sp,object=obj,path=v['object'],read_only=True,qualification='ROOT_ORIGINAL_PASS_RAW_IDENTITY_VERIFIED_RESTORE_ONLY',retained_original_receipt=v,receipt=pin(p.read_bytes()),receipt_path=str(p))
 q=P/'history'/m.split('.')[-1];q.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q/'RECEIPT.json')
def visit(m):
 if m=='Std' or m in order:return
 ensure(m)
 for x in graph[m]:visit(x)
 order.append(m)
visit(mod)
accepted=[rows[m] for m in order if m not in new]
for name in names:
 m='P196.W20ScalarT240.'+name;row=rows[m]
 ck(m+' exact accepted source',row['source']==sm[m]['pin'] if 'source' in row else row['source_sha256']==sm[m]['pin']['sha256'])
ck('one audit',len(prints)==1)
ck('no held manager imports',not any(m in order for m in ['P196.W20ScalarT240.Terminal73TwoCell','P196.W20ScalarT240.Terminal73ThreeCellFinite','P196.W20ScalarT240.Terminal73ThreeCellActual']))
api=dict(schema='p196-phase10-zero-nine-trap-api-v1',status='SOURCE_INTERFACE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),qualification=dict(same_actual_early_rows=True,separate_actual_reverse_cuts=True,accepted_trace_induction_reused=True,no_query_or_graph=True,author_native_calls=0));save('COMPLETE_API.json',api)
projection=dict(schema='p196-phase10-zero-nine-trap-native-v1',status='READY_FOR_RUNTIME_FIRST_INVOCATION',scope=dict(subjects=1,accepted_originals=len(accepted),modules=len(order),audits=1),dependency_order=order,complete_import_map={m:graph[m] for m in order},subjects=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],accepted_rows=accepted,prints=prints,limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000),author_native_calls=0,accepted_source_replays=0);save('NATIVE_PROJECTION.json',projection)
save('SOURCE_INDEX.json',dict(schema='p196-phase10-zero-nine-trap-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin']) for m in graph[s['module']]]) for s in subjects]))
report=dict(schema='p196-phase10-zero-nine-trap-comparison-v1',status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks);assert not report['failed'];save('COMPARISON.json',report)
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NATIVE_PENDING',theorem='Same caps/base,width>=3: actual phase10 prefix[11,0,9] is impossible.',entry='The exact step10 produces[1,2,9+c]. Accepted phase11 lower10 forces the actual phase10 cut3 c=1. Accepted1210 future supplier forces actual phase11 cut3=1.',trap='The same phase10 prefix has lowcut3=0 and reverse digit2=(9+1)%10=0. Accepted shifted_no_trap uses actual edges9/10, C cut index3, and the identical phase10 scalar endpoint.',scope='No width4 prefix, hidden inlet assumption, row periodicity or finite query is used.',native_owner='runtime_setup'))
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']};ix=save('INDEX.json',dict(schema='p196-phase10-zero-nine-trap-index-v1',files=files))
hand=save('HANDOFF.json',dict(schema='p196-phase10-zero-nine-trap-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),sources=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],counts=api['counts'],checks=report['passed'],scope=projection['scope'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=hand,index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),sources=[s['pin'] for s in subjects],scope=projection['scope'],counts=api['counts'],checks=report['passed']),indent=2))
