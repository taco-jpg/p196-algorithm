from pathlib import Path
import re,json,hashlib,copy,shutil
R=Path('/workspace/scratch/494839441414')
B=R/'semantic_pending/return_seven_fifteen/packet'
S=R/'semantic_pending/return_seven_fifteen_tail/source/P196/W20ScalarT240'
P=R/'semantic_pending/return_seven_fifteen_tail/packet'
P.mkdir(parents=True,exist_ok=True)
def pin(v):
 b=v if isinstance(v,bytes) else v.encode()
 return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
def save(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True)
 t=json.dumps(v,ensure_ascii=False,indent=2)+'\n';p.write_text(t);return pin(t)
def parse(src,module,path):
 text=src.read_text();namespace=re.search(r'^namespace (\S+)',text,re.M).group(1)
 starts=list(re.finditer(r'^(?:(private) )?(theorem|def|abbrev) ([A-Za-z0-9_]+)',text,re.M));records=[]
 for i,m in enumerate(starts):
  end=starts[i+1].start() if i+1<len(starts) else len(text);block=text[m.start():end]
  for stop in ['\n#print axioms','\nend '+namespace]:
   j=block.find(stop)
   if j>=0:block=block[:j]
  block=block.rstrip();end=m.start()+len(block)
  sep=re.search(r'\s+:=',block);assert sep,(module,m.group(3))
  rec=dict(name=m.group(3),qualified_name=namespace+'.'+m.group(3),kind=m.group(2),visibility='private' if m.group(1) else 'public',module=module,source_file=path,source=pin(text),span=dict(char_start=m.start(),char_end=end,byte_start=len(text[:m.start()].encode()),byte_end=len(text[:end].encode())),full=block,type=block[:sep.start()],separator=sep.group(),body=block[sep.end():])
  for k in ['full','type','body']:rec[k+'_pin']=pin(rec[k])
  records.append(rec)
 prints=[dict(module=module,name=namespace+'.'+m.group(1),command=m.group(0)) for m in re.finditer(r'^#print axioms (\S+)$',text,re.M)]
 return dict(module=module,namespace=namespace,path=path,source_text=text,pin=pin(text),local_source=str(src),native_status='NOT_INVOKED'),records,prints
a=json.loads((B/'COMPLETE_API.json').read_text());whole=copy.deepcopy(a['whole_sources']);pool=copy.deepcopy(a['own']+a['called'])
for s in whole:
 s['path']='reference/'+s['module'].replace('.','/')+'.lean.txt'
 p=P/s['path'];p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s['source_text'])
for r in pool:r['source_file']='reference/'+r['module'].replace('.','/')+'.lean.txt'
own=[];prints=[];subjects=[]
for src in sorted(S.glob('*.lean')):
 module='P196.W20ScalarT240.'+src.stem;path='source/'+module.replace('.','/')+'.lean.txt'
 s,ds,ps=parse(src,module,path);whole.append(s);subjects.append(s);own.extend(ds);prints.extend(ps)
 p=P/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s['source_text'])
assert len({r['qualified_name'] for r in own})==len(own)
api=dict(schema='p196-return-seven-fifteen-tail-api-v1',status='SOURCE_INTERFACE_ONLY_NOT_INVOKED',own=own,called=pool,whole_sources=whole,prints=prints,counts=dict(own=len(own),retained_called=len(pool),whole_sources=len(whole),prints=len(prints)),qualification=dict(called_scope='Complete retained supplier declarations from the previous x7 packet; unchanged source bodies and historical status snapshots are preserved.',native_owner='runtime_setup',physical_queries=0,author_native_calls=0,predecessor_handoff=pin((B/'HANDOFF.json').read_bytes())))
sm={s['module']:s for s in whole};checks=[]
def ck(n,v):checks.append(dict(name=n,pass_=bool(v)))
for s in whole:
 ck(s['module']+' whole pin',pin(s['source_text'])==s['pin']);ck(s['module']+' disk pin',pin((P/s['path']).read_bytes())==s['pin'])
for r in own+pool:
 s=sm[r['module']];t=s['source_text'];sp=r['span']
 ck(r['qualified_name']+' char span',t[sp['char_start']:sp['char_end']]==r['full'])
 ck(r['qualified_name']+' byte span',t.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full'])
 ck(r['qualified_name']+' full split',r['type']+r['separator']+r['body']==r['full'])
 for k in ['full','type','body']:ck(r['qualified_name']+' '+k+' pin',pin(r[k])==r[k+'_pin'])
for s in subjects:
 ck(s['module']+' no unproved declaration',re.search(r'\b(sorry|admit|axiom)\b',s['source_text']) is None)
 ck(s['module']+' local bytes',pin(Path(s['local_source']).read_bytes())==s['pin'])
 ck(s['module']+' all direct complete sources',all(m=='Std' or m in sm for m in re.findall(r'^import (\S+)$',s['source_text'],re.M)))
report=dict(schema='p196-return-seven-fifteen-tail-comparison-v1',status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks)
assert report['failed']==0
save('COMPLETE_API.json',api);save('COMPARISON.json',report)
save('SOURCE_INDEX.json',dict(schema='p196-return-seven-fifteen-tail-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin']) for m in re.findall(r'^import (\S+)$',s['source_text'],re.M)]) for s in subjects],qualification='Two new subjects NOT_INVOKED; full direct sources supplied. Complete actual native cone remains Runtime-owned.'))
baseproj=json.loads((R/'semantic_pending/return_seven/current03_packet/NATIVE_PROJECTION.json').read_text());graph=baseproj['complete_import_map']
mod='P196.W20ScalarT240.Terminal0SixTenSevenFifteenTailAlgebra';graph[mod]=['P196.W20ScalarT240.Terminal76BoundaryAlgebra'];order=[]
def visit(m):
 if m=='Std' or m in order:return
 for x in graph[m]:visit(x)
 order.append(m)
visit(mod);accepted=[r for r in baseproj['accepted_rows'] if r['module'] in order]
assert len(order)==7 and len(accepted)==6
save('ALGEBRA_NATIVE_PROJECTION.json',dict(schema='p196-return-seven-fifteen-tail-native-v1',status='READY_FOR_RUNTIME_FIRST_INVOCATION',subject=dict(module=mod,source=sm[mod]['pin'],path=sm[mod]['local_source']),scope=dict(subjects=1,accepted_originals=6,modules=7,audits=4),dependency_order=order,complete_import_map={m:graph[m] for m in order},accepted_rows=accepted,prints=[r for r in prints if r['module']==mod],limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000),author_native_calls=0))
for n,src in [('PREDECESSOR_HANDOFF.json',B/'HANDOFF.json'),('PREDECESSOR_API.json',B/'COMPLETE_API.json'),('CURRENT_X7_ACCEPTED_ROWS.json',R/'runtime_pending/actual_continuation/return_seven_actuals/ACCEPTED_ORIGINALS.json')]:
 p=P/'history'/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p)
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NOT_INVOKED',scope='The same actual early word [17,3,6,10,7,15], width at least7. No generic phase5 exclusion is added.',results=['The preceding actual profile fixes the phase3 sixth u in7/8/9 and retains the actual depth6 carry d with (u+d)/10=0.','The actual phase4 prefix is [0,7,12,9,11,m] with m=(u+1)%10+(u+d)%10.','Its distinct actual depth6 inlet e gives phase5 prefix [7,10,3,2,n], n=(m+1)%10+1+(m+e)/10.','If u7 then n=8+d; if u8 then n=10+d; if u9 then d0 and n=1+e. Thus n belongs to1/2/8/9/10/11.'],physical_queries=0,author_native_calls=0))
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']}
ix=save('INDEX.json',dict(schema='p196-return-seven-fifteen-tail-index-v1',files=files))
h=save('HANDOFF.json',dict(schema='p196-return-seven-fifteen-tail-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),source_index=pin((P/'SOURCE_INDEX.json').read_bytes()),sources=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],counts=api['counts'],checks=report['passed'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=h,index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),sources=[(s['module'],s['pin']) for s in subjects],counts=api['counts'],checks=report['passed']),indent=2))
