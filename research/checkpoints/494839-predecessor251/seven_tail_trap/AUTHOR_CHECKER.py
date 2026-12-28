from pathlib import Path
import re,json,hashlib,shutil
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/return_seven_tail_trap';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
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
 ps=[dict(module=module,name=ns+'.'+m.group(1),command=m.group(0)) for m in re.finditer(r'^#print axioms (\S+)$',text,re.M)]
 s=dict(module=module,namespace=ns,path=path,source_text=text,pin=pin(text),local_source=str(src),native_status=status)
 p=P/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text);return s,records,ps
whole=[];own=[];called=[];prints=[];subjects=[]
refs=[('Spec',R/'semantic_pending/return_seven/current03_packet/reference/P196/W20ScalarT240/Spec.lean.txt','de7351243e4138128234e625253cd72c0a45e6e8'),('Tail',R/'frontier_pending/fifteen_fifth/packet/reference/P196/W20ScalarT240/Tail.lean.txt',None),('ColumnNormalization',R/'semantic_pending/return_seven/current03_packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt','cfdebe634cd209b4b2d14224c280c69b395cac4c'),('Terminal73WholeIncomingDefs',R/'frontier_pending/fifteen_fifth/packet/reference/P196/W20ScalarT240/Terminal73WholeIncomingDefs.lean.txt','11a350ce563d08f8fbbf0bb869311969849cb8ad'),('Terminal73IncomingTrap',R/'frontier_pending/fifteen_fifth/packet/reference/P196/W20ScalarT240/Terminal73IncomingTrap.lean.txt','cc6b9428a5cf1ec537fb3ae3490677baf48bdfa9'),('Terminal76FifthThreeReturnSevenActual',R/'semantic_pending/return_seven/source/P196/W20ScalarT240/Terminal76FifthThreeReturnSevenActual.lean','5a57ca9c7bff995744745df8686b678501167251')]
for name,src,expected in refs:
 mod='P196.W20ScalarT240.'+name;s,ds,_=parse(src,mod,'reference/'+mod.replace('.','/')+'.lean.txt','ACCEPTED_ORIGINAL_RESTORE_ONLY')
 if expected:assert s['pin']['git_blob']==expected
 whole.append(s);called.extend(ds)
for src in sorted((D/'source/P196/W20ScalarT240').glob('*.lean')):
 mod='P196.W20ScalarT240.'+src.stem;s,ds,ps=parse(src,mod,'source/'+mod.replace('.','/')+'.lean.txt','NOT_INVOKED');whole.append(s);subjects.append(s);own.extend(ds);prints.extend(ps)
sm={s['module']:s for s in whole};checks=[]
def ck(n,v):checks.append(dict(name=n,pass_=bool(v)))
for s in whole:
 ck(s['module']+' source identity',pin(s['source_text'])==s['pin']);ck(s['module']+' physical bytes',pin((P/s['path']).read_bytes())==s['pin'])
for r in own+called:
 s=sm[r['module']];t=s['source_text'];sp=r['span']
 ck(r['module']+'.'+r['name']+' char interval',t[sp['char_start']:sp['char_end']]==r['full']);ck(r['module']+'.'+r['name']+' UTF8 interval',t.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(r['module']+'.'+r['name']+' split',r['type']+r['separator']+r['body']==r['full'])
 for k in ['full','type','body']:ck(r['module']+'.'+r['name']+' '+k,pin(r[k])==r[k+'_pin'])
for s in subjects:
 ck(s['module']+' no holes',re.search(r'\b(sorry|admit|axiom)\b',s['source_text']) is None);ck(s['module']+' local bytes',pin(Path(s['local_source']).read_bytes())==s['pin']);ck(s['module']+' direct sources',all(m=='Std' or m in sm for m in re.findall(r'^import (\S+)$',s['source_text'],re.M)))
api=dict(schema='p196-x7-moving-tail-trap-api-v1',status='SOURCE_INTERFACE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),qualification=dict(accepted_suppliers_reused=True,accepted_column_trap='cc6b9428a5cf1ec537fb3ae3490677baf48bdfa9',no_incoming_Run_prefix_assumed=True,no_graph_premise=True,author_native_calls=0));save('COMPLETE_API.json',api)
old=json.loads((R/'runtime_pending/actual_continuation/return_seven_actuals/PROJECTION.json').read_text());graph=old['complete_import_map'];rows={r['module']:r for r in old['accepted_rows']}
for r in json.loads((R/'runtime_pending/actual_continuation/return_seven_actuals/ACCEPTED_ORIGINALS.json').read_text()):rows[r['module']]=r
trap=json.loads((R/'runtime_pending/checkpoint240/ROOT_INCOMING_TRAP_IMPORTS.json').read_text())
for r in trap['rows']:
 graph[r['module']]=r['source_import_record']['imports']
 if r['module'] not in rows:rows[r['module']]=r['original_row']
for s in subjects:graph[s['module']]=re.findall(r'^import (\S+)$',s['source_text'],re.M)
order=[]
def visit(m):
 if m=='Std' or m in order:return
 for x in graph[m]:visit(x)
 order.append(m)
visit('P196.W20ScalarT240.Terminal76FifthThreeReturnSevenClosed');newmods={s['module'] for s in subjects};accepted=[rows[m] for m in order if m not in newmods]
ck('all exact old rows available',len(accepted)==len(order)-2)
ck('accepted x7 exact source',sm['P196.W20ScalarT240.Terminal76FifthThreeReturnSevenActual']['pin']['git_blob']=='5a57ca9c7bff995744745df8686b678501167251')
for m in ['P196.W20ScalarT240.Terminal73TwoCell','P196.W20ScalarT240.Terminal73ThreeCellFinite','P196.W20ScalarT240.Terminal73ThreeCellActual']:ck('held manager source absent '+m,m not in order)
projection=dict(schema='p196-x7-moving-tail-trap-native-v1',status='READY_FOR_RUNTIME_FIRST_INVOCATIONS',scope=dict(subjects=2,accepted_originals=len(accepted),modules=len(order),audits=4),dependency_order=order,complete_import_map={m:graph[m] for m in order},subjects=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],accepted_rows=accepted,prints=prints,limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000),author_native_calls=0,accepted_source_replays=0);save('NATIVE_PROJECTION.json',projection)
generic='P196.W20ScalarT240.MovingColumnTrap';go=[]
def gv(m):
 if m=='Std' or m in go:return
 for x in graph[m]:gv(x)
 go.append(m)
gv(generic)
save('GENERIC_NATIVE_PROJECTION.json',dict(schema='p196-x7-moving-tail-trap-generic-native-v1',status='READY_FOR_RUNTIME_FIRST_INVOCATION',scope=dict(subjects=1,accepted_originals=len(go)-1,modules=len(go),audits=2),subject=dict(module=generic,source=sm[generic]['pin'],path=sm[generic]['local_source']),dependency_order=go,complete_import_map={m:graph[m] for m in go},accepted_rows=[rows[m] for m in go if m!=generic],prints=[p for p in prints if p['module']==generic],limits=projection['limits'],author_native_calls=0))
save('SOURCE_INDEX.json',dict(schema='p196-x7-moving-tail-trap-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin']) for m in graph[s['module']]]) for s in subjects]))
report=dict(schema='p196-x7-moving-tail-trap-comparison-v1',status='PASS' if all(x['pass_'] for x in checks) else 'FAIL',passed=sum(x['pass_'] for x in checks),failed=sum(not x['pass_'] for x in checks),checks=checks);assert report['failed']==0;save('COMPARISON.json',report)
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NATIVE_PENDING',entry='Accepted x7 fixes D76prefix1204399, highDcut7=1, highEcut6=1. Actual forward cut7=0 and previous reverse digit=0.',propagation='Actual A75/B76/C77 normalization cuts instantiate accepted Incoming.Column at each i>0. IncomingTrap.column_trap propagates loB0/hiB1/hiC1/prevB0.',endpoint='At width, edge_ports of the identical B76 word give both lowB and highB equal to scalarCarry76, contradicting the propagated0/1.',scope='Same caps/base,width>=7,Q76take7=12043wz,actual next-base fifth7. No extra cut, Run prefix, graph premise, independent suffix, or separate-base word equality.',native_owner='runtime_setup'))
for n,src in [('X7_ACCEPTED_ROWS.json',R/'runtime_pending/actual_continuation/return_seven_actuals/ACCEPTED_ORIGINALS.json'),('X7_AUTHENTICATION.json',R/'runtime_pending/actual_continuation/return_seven_actuals/AUTHENTICATION.json'),('INCOMING_TRAP_RESTORATION.json',R/'runtime_pending/checkpoint240/ROOT_INCOMING_TRAP_IMPORTS.json')]:
 p=P/'history'/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p)
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']};ix=save('INDEX.json',dict(schema='p196-x7-moving-tail-trap-index-v1',files=files))
h=save('HANDOFF.json',dict(schema='p196-x7-moving-tail-trap-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),sources=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],counts=api['counts'],checks=report['passed'],scope=projection['scope'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=h,index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),scope=projection['scope'],generic_scope=dict(subjects=1,accepted_originals=len(go)-1,modules=len(go),audits=2),counts=api['counts'],checks=report['passed']),indent=2))
