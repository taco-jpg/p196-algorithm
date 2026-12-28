from pathlib import Path
import re,json,hashlib,shutil
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/return_five_six_trap';P=D/'low_nine_repair/packet';P.mkdir(parents=True,exist_ok=True)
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
oldP=D/'low_nine_profiles_packet';old=json.loads((oldP/'COMPLETE_API.json').read_text())
module='P196.W20ScalarT240.Terminal0LowNineActual'
current=D/'low_nine_repair/source/P196/W20ScalarT240/Terminal0LowNineActual.lean'
newS,own,prints=parse(current,module,'source/'+module.replace('.','/')+'.lean.txt','REPAIRED_SOURCE_NOT_INVOKED')
whole=[]
for v in old['whole_sources']:
 if v['module']==module:whole.append(newS);continue
 v=dict(v);v['native_status']='ACCEPTED_ORIGINAL_RESTORE_ONLY';whole.append(v)
 target=P/v['path'];target.parent.mkdir(parents=True,exist_ok=True);target.write_text(v['source_text'])
called=old['called']+[r for r in old['own'] if r['module']!=module]
oldOwn=[r for r in old['own'] if r['module']==module];byName={r['name']:r for r in oldOwn}
sm={v['module']:v for v in whole};checks=[]
def ck(n,v):checks.append(dict(name=n,pass_=bool(v)))
for v in whole:ck(v['module']+' full source',pin(v['source_text'])==v['pin'] and pin((P/v['path']).read_bytes())==v['pin'])
for rec in own+called:
 v=sm[rec['module']];t=v['source_text'];sp=rec['span']
 ck(rec['qualified_name']+' span',t[sp['char_start']:sp['char_end']]==rec['full'])
 ck(rec['qualified_name']+' UTF8',t.encode()[sp['byte_start']:sp['byte_end']].decode()==rec['full'])
 ck(rec['qualified_name']+' split',rec['type']+rec['separator']+rec['body']==rec['full'])
 for k in ['type','body','full']:ck(rec['qualified_name']+' '+k,pin(rec[k])==rec[k+'_pin'])
for rec in own:
 oldR=byName[rec['name']];ck(rec['name']+' exact type',rec['type']==oldR['type'])
 if rec['visibility']=='private':ck(rec['name']+' exact full block',rec['full']==oldR['full'])
ck('same declaration names',[x['name'] for x in own]==[x['name'] for x in oldOwn])
ck('same three audits',prints==[p for p in old['prints'] if p['module']==module])
ck('source has no holes',not re.search(r'\b(sorry|admit|axiom)\b',newS['source_text']))
before=next(s['source_text'] for s in old['whole_sources'] if s['module']==module);after=newS['source_text']
ck('exact 328-byte typed normalization addition',len(after.encode())-len(before.encode())==328)
ck('header imports and options exact',before[:before.index('private theorem')]==after[:after.index('private theorem')])
import difflib
ops=[]
for tag,i,j,a,b in difflib.SequenceMatcher(None,before,after,autojunk=False).get_opcodes():
 if tag!='equal':ops.append(dict(tag=tag,before_start=i,before_end=j,after_start=a,after_end=b,before=before[i:j],after=after[a:b]))
f=before
for op in reversed(ops):f=f[:op['before_start']]+op['after']+f[op['before_end']:]
b=after
for op in reversed(ops):b=b[:op['after_start']]+op['before']+b[op['after_end']:]
ck('complete forward delta',f==after);ck('complete inverse',b==before)
ck('only four local type changes',len(ops)==4 and all(x['before']=='' and 'change ' in x['after'] and 'highCarryAt' in x['after'] for x in ops))
save('WHOLE_INVERSE.json',dict(schema='p196-low-nine-high-carry-type-inverse-v1',before=pin(before),after=pin(after),before_text=before,after_text=after,regions=ops,forward_exact=f==after,inverse_exact=b==before))
rt=R/'runtime_pending/actual_continuation/low_nine_profiles';projection=json.loads((rt/'PROJECTION.json').read_text());rows=projection['accepted_rows']+json.loads((rt/'ACCEPTED_ORIGINALS.json').read_text())
ck('sixty accepted rows',len(rows)==60)
ck('all source imports exact',set(re.findall(r'^import (\S+)$',after,re.M)).issubset({r['module'] for r in rows}))
algebra=next(r for r in rows if r['module'].endswith('Terminal0LowNineAlgebra'))
ck('accepted Algebra source exact',algebra['source']==sm[algebra['module']]['pin'])
ck('accepted Algebra raw identity',pin(Path(algebra['path']).read_bytes())==algebra['object'])
original=rt/'local_low_nine_profiles_attempt01/source_1'
for name in ['SOURCE.lean.txt','RESULT.json','STDOUT.txt','STDERR.txt']:
 t=P/'history/original'/name;t.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(original/name,t)
for name in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json','PROJECTION.json']:
 t=P/'history/accepted_algebra'/name;t.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(rt/name,t)
for name in ['HANDOFF.json','INDEX.json']:
 t=P/'history/source01'/name;t.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(oldP/name,t)
result=json.loads((original/'RESULT.json').read_text());ck('failed source consumed once',result['source']==pin(before) and result['compiler_invocations']==1 and result['status']=='FAILURE' and result['object'] is None)
api=dict(schema='p196-low-nine-carry-type-api-v1',status='PROOF_ONLY_SUCCESSOR_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),original_api=pin((oldP/'COMPLETE_API.json').read_bytes()),qualification=dict(exact_public_types=True,exact_imports_options_audits=True,only_four_local_type_normalizations=True,author_native_calls=0));save('COMPLETE_API.json',api)
save('SOURCE_INDEX.json',dict(schema='p196-low-nine-carry-type-successor-source-index-v1',sources=[dict(module=module,source=newS['pin'],path=newS['path'],local_source=str(current),imports=[dict(module=m,source=sm[m]['pin']) for m in re.findall(r'^import (\S+)$',after,re.M)])]))
np=dict(schema='p196-low-nine-carry-type-successor-native-v1',status='READY_FOR_RUNTIME_CHANGED_SOURCE_ORIGINAL',scope=dict(subjects=1,accepted_originals=60,modules=61,audits=3),dependency_order=projection['dependency_order'],complete_import_map=projection['complete_import_map'],subjects=[dict(module=module,source=newS['pin'],path=str(current))],accepted_rows=rows,prints=prints,limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000),original_failed_result=pin((original/'RESULT.json').read_bytes()),author_native_calls=0,accepted_source_replays=0);save('NATIVE_PROJECTION.json',np)
report=dict(status='PASS' if all(x['pass_'] for x in checks) else 'FAIL',passed=sum(x['pass_'] for x in checks),failed=sum(not x['pass_'] for x in checks),checks=checks);save('COMPARISON.json',report);assert report['failed']==0
save('ARGUMENT.json',dict(status='MEASURED_PROOF_ONLY_REPAIR',diagnostics='Original06425 has three rw failures at103/155/208. ed is stated using raw norm while rec names highCarryAt. Four change commands normalize the three d equalities and the same-pattern later c rewrite to the definitionally identical highCarryAt type.',mathematics='All assumptions, conclusions, declarations, imports, options and three audits remain byte-exact. Three public proof bodies gain only local type annotations. The original rejected diagnostics and sole failed result are retained. The Algebra is accepted and restore-only.',native_owner='runtime_setup'))
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']};ix=save('INDEX.json',dict(schema='p196-low-nine-carry-type-repair-index-v1',files=files))
hand=save('HANDOFF.json',dict(schema='p196-low-nine-carry-type-repair-handoff-v1',status='SOURCE_INTERFACE_CLOSED_CHANGED_SOURCE_NATIVE_PENDING',source=newS['pin'],path=str(current),index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),inverse=pin((P/'WHOLE_INVERSE.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),checks=report['passed'],scope=np['scope'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=hand,index=ix,api=pin((P/'COMPLETE_API.json').read_bytes()),inverse=pin((P/'WHOLE_INVERSE.json').read_bytes()),source=newS['pin'],checks=report['passed'],scope=np['scope']),indent=2))
