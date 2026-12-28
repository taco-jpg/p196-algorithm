from pathlib import Path
import re,json,hashlib,copy,shutil
R=Path('/workspace/scratch/494839441414')
B=R/'semantic_pending/return_seven/current03_packet'
S=R/'semantic_pending/return_seven_fourth/source/P196/W20ScalarT240'
P=R/'semantic_pending/return_seven_fourth/packet'
P.mkdir(parents=True,exist_ok=True)
def pin(v):
 b=v if isinstance(v,bytes) else v.encode()
 return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
def save(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True)
 t=json.dumps(v,ensure_ascii=False,indent=2)+'\n';p.write_text(t);return pin(t)
def parse(src,module,path):
 text=src.read_text();namespace=re.search(r'^namespace (\S+)',text,re.M).group(1)
 starts=list(re.finditer(r'^(?:(private) )?(theorem|def|abbrev) ([A-Za-z0-9_]+)',text,re.M))
 records=[]
 for i,m in enumerate(starts):
  end=starts[i+1].start() if i+1<len(starts) else len(text)
  block=text[m.start():end]
  for stop in ['\n#print axioms','\nend '+namespace]:
   j=block.find(stop)
   if j>=0:block=block[:j]
  block=block.rstrip();end=m.start()+len(block)
  sep=re.search(r'\s+:=',block);assert sep,(module,m.group(3))
  tp=block[:sep.start()];separator=sep.group();body=block[sep.end():]
  rec=dict(name=m.group(3),qualified_name=namespace+'.'+m.group(3),kind=m.group(2),visibility='private' if m.group(1) else 'public',module=module,source_file=path,source=pin(text),span=dict(char_start=m.start(),char_end=end,byte_start=len(text[:m.start()].encode()),byte_end=len(text[:end].encode())),full=block,type=tp,separator=separator,body=body)
  for k in ['full','type','body']:rec[k+'_pin']=pin(rec[k])
  records.append(rec)
 prints=[dict(module=module,name=namespace+'.'+m.group(1),command=m.group(0)) for m in re.finditer(r'^#print axioms (\S+)$',text,re.M)]
 return dict(module=module,namespace=namespace,path=path,source_text=text,pin=pin(text),local_source=str(src),native_status='NOT_INVOKED'),records,prints
a=json.loads((B/'COMPLETE_API.json').read_text())
whole=copy.deepcopy(a['whole_sources'])
for s in whole:
 s['path']='reference/'+s['module'].replace('.','/')+'.lean.txt'
 p=P/s['path'];p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s['source_text'])
pool=copy.deepcopy(a['own']+a['called'])
for r in pool:r['source_file']='reference/'+r['module'].replace('.','/')+'.lean.txt'
rp=R/'root_pending/checkpoint249/source/P196/W20ScalarT240/Terminal5TenThreeZeroActual.lean'
rs,rr,_=parse(rp,'P196.W20ScalarT240.Terminal5TenThreeZeroActual','reference/P196/W20ScalarT240/Terminal5TenThreeZeroActual.lean.txt')
assert rs['pin']['git_blob']=='c2b6898cef190ccb5874e701d3ada137ff58d864'
rs['native_status']='ROOT_ACCEPTED_ORIGINAL_RESTORE_ONLY'
whole.append(rs);(P/rs['path']).write_text(rs['source_text'])
pool.extend(r for r in rr if r['name']=='caps_phase5_71030_excluded')
own=[];prints=[]
for src in sorted(S.glob('*.lean')):
 module='P196.W20ScalarT240.'+src.stem;path='source/'+module.replace('.','/')+'.lean.txt'
 s,decls,ps=parse(src,module,path);whole.append(s);own.extend(decls);prints.extend(ps)
 p=P/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s['source_text'])
names={r['qualified_name'] for r in own}
assert len(names)==len(own)
api=dict(schema='p196-return-seven-fourth-api-v1',status='SOURCE_INTERFACE_ONLY_NOT_INVOKED',own=own,called=pool,whole_sources=whole,prints=prints,counts=dict(own=len(own),retained_called=len(pool),whole_sources=len(whole),prints=len(prints)),qualification=dict(called_scope='Retained complete supplier declarations include the preceding closed x7 packet; only source/API comparisons are executed here.',native_owner='runtime_setup',physical_queries=0,author_native_calls=0,predecessor_handoff=pin((B/'HANDOFF.json').read_bytes())))
checks=[]
def ck(n,v):checks.append(dict(name=n,pass_=bool(v)))
sm={s['module']:s for s in whole}
for s in whole:
 ck(s['module']+' whole pin',pin(s['source_text'])==s['pin'])
 ck(s['module']+' disk pin',pin((P/s['path']).read_bytes())==s['pin'])
for r in own+pool:
 s=sm[r['module']];text=s['source_text'];sp=r['span']
 ck(r['qualified_name']+' char span',text[sp['char_start']:sp['char_end']]==r['full'])
 ck(r['qualified_name']+' byte span',text.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full'])
 ck(r['qualified_name']+' full split',r['type']+r['separator']+r['body']==r['full'])
 for k in ['full','type','body']:ck(r['qualified_name']+' '+k+' identity',pin(r[k])==r[k+'_pin'])
for s in whole[-3:]:
 ck(s['module']+' no unproved declaration',re.search(r'\b(sorry|admit|axiom)\b',s['source_text']) is None)
 ck(s['module']+' local bytes',pin(Path(s['local_source']).read_bytes())==s['pin'])
 ck(s['module']+' all direct source imports',all(m=='Std' or m in sm for m in re.findall(r'^import (\S+)$',s['source_text'],re.M)))
report=dict(schema='p196-return-seven-fourth-comparison-v1',status='PASS' if all(x['pass_'] for x in checks) else 'FAIL',checks=checks,passed=sum(x['pass_'] for x in checks),failed=sum(not x['pass_'] for x in checks))
assert report['failed']==0,report
save('COMPLETE_API.json',api);save('COMPARISON.json',report)
save('SOURCE_INDEX.json',dict(schema='p196-return-seven-fourth-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin']) for m in re.findall(r'^import (\S+)$',s['source_text'],re.M)]) for s in whole[-3:]],native='All three new subjects NOT_INVOKED; direct complete sources supplied; complete actual native cone belongs to Runtime intake.'))
proj=json.loads((B/'NATIVE_PROJECTION.json').read_text());graph=proj['complete_import_map'];mod='P196.W20ScalarT240.Terminal0SixTenSevenFourthAlgebra';graph[mod]=['P196.W20ScalarT240.Terminal0SixTenSevenAlgebra'];order=[]
def visit(m):
 if m=='Std' or m in order:return
 for d in graph[m]:visit(d)
 order.append(m)
visit(mod);accepted=[r for r in proj['accepted_rows'] if r['module'] in order]
assert len(order)==8 and len(accepted)==7
save('ALGEBRA_NATIVE_PROJECTION.json',dict(schema='p196-return-seven-fourth-algebra-native-v1',status='READY_FOR_RUNTIME_FIRST_INVOCATION',subject=dict(module=mod,source=sm[mod]['pin'],path=sm[mod]['local_source']),scope=dict(subjects=1,accepted_originals=7,modules=8,audits=4),dependency_order=order,complete_import_map={m:graph[m] for m in order},accepted_rows=accepted,prints=[r for r in prints if r['module']==mod],limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000),author_native_calls=0))
for name,src in [('PREDECESSOR_HANDOFF.json',B/'HANDOFF.json'),('PREDECESSOR_API.json',B/'COMPLETE_API.json'),('ROOT_ZERO_RECEIPT.json',R/'root_pending/checkpoint249/native/zero_actual_c2b689/RECEIPT.json')]:
 p=P/'history'/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p)
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NOT_INVOKED',same_word='Every early theorem uses rows[base]; the late join uses only nextBase=(base+80)%240 and nextBase_allowed.',results=['For early sixth15, phase5 fourth is twice the actual phase1 depth5 carry plus the actual phase3 depth5 carry, hence at most3.','For early sixth16, actual phase1 depth5 carry is0 and phase5 fourth is4 plus the actual phase3 depth5 carry, hence4 or5.','The late x7 attachment retains actual H79cut6: bit0 selects the first case; bit1 selects the second.','Accepted Root caps_phase5_71030_excluded removes fourth0 from this same next-base word.'],unchanged_prior_sources=True,no_new_physical_calculation=True))
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']}
ix=save('INDEX.json',dict(schema='p196-return-seven-fourth-index-v1',files=files))
h=save('HANDOFF.json',dict(schema='p196-return-seven-fourth-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),source_index=pin((P/'SOURCE_INDEX.json').read_bytes()),sources=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in whole[-3:]],counts=api['counts'],checks=report['passed'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=h,index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),sources=[(s['module'],s['pin']) for s in whole[-3:]],counts=api['counts'],checks=report['passed']),indent=2))
