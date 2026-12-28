from pathlib import Path
import re,json,hashlib,shutil
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/return_five_six_trap';P=D/'low_nine_packet';P.mkdir(parents=True,exist_ok=True)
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
oldP=R/'semantic_pending/return_seven_tail_trap/packet'
oldapi=json.loads((oldP/'COMPLETE_API.json').read_text())
whole=[];called=[];own=[];prints=[]
for old in oldapi['whole_sources']:
 if old['module'].endswith('Terminal76FifthThreeReturnSevenActual') or old['module'].endswith('Terminal76FifthThreeReturnSevenClosed'):continue
 s,ds,_=parse(oldP/old['path'],old['module'],'reference/'+old['module'].replace('.','/')+'.lean.txt','ACCEPTED_ORIGINAL_RESTORE_ONLY')
 assert s['pin']==old['pin'];whole.append(s);called.extend(ds)
mod='P196.W20ScalarT240.Terminal0LowNineTrap'
s,own,prints=parse(D/'source/P196/W20ScalarT240/Terminal0LowNineTrap.lean',mod,'source/'+mod.replace('.','/')+'.lean.txt','NOT_INVOKED');whole.append(s)
sm={v['module']:v for v in whole};checks=[]
def ck(n,v):checks.append(dict(name=n,pass_=bool(v)))
for v in whole:
 ck(v['module']+' source identity',pin(v['source_text'])==v['pin']);ck(v['module']+' physical bytes',pin((P/v['path']).read_bytes())==v['pin'])
for rec in own+called:
 v=sm[rec['module']];t=v['source_text'];sp=rec['span']
 ck(rec['module']+'.'+rec['name']+' char interval',t[sp['char_start']:sp['char_end']]==rec['full'])
 ck(rec['module']+'.'+rec['name']+' UTF8 interval',t.encode()[sp['byte_start']:sp['byte_end']].decode()==rec['full'])
 ck(rec['module']+'.'+rec['name']+' split',rec['type']+rec['separator']+rec['body']==rec['full'])
 for k in ['full','type','body']:ck(rec['module']+'.'+rec['name']+' '+k,pin(rec[k])==rec[k+'_pin'])
ck('new source no holes',re.search(r'\b(sorry|admit|axiom)\b',s['source_text']) is None)
ck('new source exact import',re.findall(r'^import (\S+)$',s['source_text'],re.M)==['P196.W20ScalarT240.MovingColumnTrap'])
ck('actual predecessor239 retained','actual_edge width rows hc 239' in s['source_text'])
ck('periodic physical time240 only','moving_no_trap width 240 (rows.getD 239 []) (rows.getD 0 [])' in s['source_text'])
rt=R/'runtime_pending/actual_continuation/return_seven_tail_trap'
old=json.loads((rt/'PROJECTION.json').read_text());graph=old['complete_import_map'];rows={r['module']:r for r in old['accepted_rows']}
for r in json.loads((rt/'ACCEPTED_ORIGINALS.json').read_text()):rows[r['module']]=r
graph[mod]=re.findall(r'^import (\S+)$',s['source_text'],re.M)
order=[]
def visit(m):
 if m=='Std' or m in order:return
 for x in graph[m]:visit(x)
 order.append(m)
visit(mod);accepted=[rows[m] for m in order if m!=mod]
ck('six accepted originals',len(accepted)==6)
ck('seven modules',len(order)==7)
ck('one audit',len(prints)==1)
for m in order:
 if m!=mod:
  row=rows[m]
  ck(m+' exact source row',row['source']==sm[m]['pin'] if 'source' in row else row['source_sha256']==sm[m]['pin']['sha256'])
api=dict(schema='p196-low-nine-moving-trap-api-v1',status='SOURCE_INTERFACE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),qualification=dict(accepted_suppliers_reused=True,actual_239_to_0_preserved=True,no_distinct_base_row_identification=True,no_graph_premise=True,author_native_calls=0));save('COMPLETE_API.json',api)
projection=dict(schema='p196-low-nine-moving-trap-native-v1',status='READY_FOR_RUNTIME_FIRST_INVOCATION',scope=dict(subjects=1,accepted_originals=len(accepted),modules=len(order),audits=1),dependency_order=order,complete_import_map={m:graph[m] for m in order},subject=dict(module=mod,source=s['pin'],path=s['local_source']),accepted_rows=accepted,prints=prints,limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000),author_native_calls=0,accepted_source_replays=0);save('NATIVE_PROJECTION.json',projection)
save('SOURCE_INDEX.json',dict(schema='p196-low-nine-moving-trap-source-index-v1',sources=[dict(module=mod,source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin']) for m in graph[mod]])]))
report=dict(schema='p196-low-nine-moving-trap-comparison-v1',status='PASS' if all(x['pass_'] for x in checks) else 'FAIL',passed=sum(x['pass_'] for x in checks),failed=sum(not x['pass_'] for x in checks),checks=checks);assert report['failed']==0;save('COMPARISON.json',report)
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NATIVE_PENDING',entry='The actual base prefix173610x9 with x<=8 has lowcut6=0. Highcut6=1 gives previous reverse digit0.',consequence='The actual successor highcut5 cannot be1 by the accepted moving_no_trap; its binary bound forces0.',wrap='At base0 use actual rows239,0,1 and exact edge239/edge0. Edge0 and time240 differ only by definitionally equal physical constants; no row equality across bases is assumed.',scope='Same caps/base,width>=6. No conclusion is yet asserted for all x5 or x6 branches.',native_owner='runtime_setup'))
for name in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:
 p=P/'history'/('MOVING_TRAP_'+name);p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(rt/name,p)
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']};ix=save('INDEX.json',dict(schema='p196-low-nine-moving-trap-index-v1',files=files))
hand=save('HANDOFF.json',dict(schema='p196-low-nine-moving-trap-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),source=dict(module=mod,source=s['pin'],path=s['local_source']),counts=api['counts'],checks=report['passed'],scope=projection['scope'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=hand,index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),source=s['pin'],scope=projection['scope'],counts=api['counts'],checks=report['passed']),indent=2))
