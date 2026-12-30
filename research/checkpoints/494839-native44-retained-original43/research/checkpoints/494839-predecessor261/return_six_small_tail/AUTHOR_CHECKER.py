from pathlib import Path
import re, json, hashlib, shutil, difflib

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/return_six_small_tail'
P = D / 'packet'
P.mkdir(parents=True, exist_ok=True)

def pin(value):
    b = value if isinstance(value, bytes) else value.encode()
    return dict(git_blob=hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
                bytes=len(b), sha256=hashlib.sha256(b).hexdigest())

def save(name, value):
    p = P / name
    p.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(value, ensure_ascii=False, indent=2) + '\n'
    p.write_text(text)
    return pin(text)

def parse(src, module, path, status):
    text = src.read_text()
    ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
    starts = list(re.finditer(r'^(?:(private) )?(theorem|def|abbrev|structure) ([A-Za-z0-9_]+)', text, re.M))
    records = []
    for i, m in enumerate(starts):
        end = starts[i + 1].start() if i + 1 < len(starts) else len(text)
        block = text[m.start():end]
        for stop in ['\n#print axioms', '\nend ' + ns]:
            j = block.find(stop)
            if j >= 0:
                block = block[:j]
        block = block.rstrip()
        end = m.start() + len(block)
        pattern = r' where\n' if m.group(2) == 'structure' else r'\n  \|' if m.group(3) == 'norm' and module.endswith('.Spec') else r'\s+:='
        sep = re.search(pattern, block)
        assert sep, (module, m.group(3))
        record = dict(name=m.group(3), qualified_name=ns + '.' + m.group(3), kind=m.group(2),
                      visibility='private' if m.group(1) else 'public', module=module,
                      source_file=path, source=pin(text),
                      span=dict(char_start=m.start(), char_end=end,
                                byte_start=len(text[:m.start()].encode()), byte_end=len(text[:end].encode())),
                      full=block, type=block[:sep.start()], separator=sep.group(), body=block[sep.end():])
        for k in ['full', 'type', 'body']:
            record[k + '_pin'] = pin(record[k])
        records.append(record)
    prints = [dict(module=module, name=ns + '.' + m.group(1), command=m.group(0))
              for m in re.finditer(r'^#print axioms (\S+)$', text, re.M)]
    source = dict(module=module, namespace=ns, path=path, source_text=text, pin=pin(text),
                  local_source=str(src), native_status=status)
    target = P / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text)
    return source, records, prints

api_paths=[R/'semantic_pending/return_five_six_trap/six_phase5_packet/COMPLETE_API.json']
refs={}
for p in api_paths:
 for s in json.loads(p.read_text())['whole_sources']:
  if s['module'].rsplit('.',1)[-1] in {'Spec','Tail','ColumnNormalization','ExceptionalPrefix','OuterHead','HeadDomains','ActualPrefixForward','Terminal76BoundaryAlgebra'}:refs[s['module']]=p.parent/s['path']
new_names=['Terminal0SixSmallTailAlgebra','Terminal0SixSmallTailActual']
new={'P196.W20ScalarT240.'+n for n in new_names}
for n in new_names:refs['P196.W20ScalarT240.'+n]=D/'source/P196/W20ScalarT240'/(n+'.lean')
pending=set()
whole=[];own=[];called=[];prints=[];subjects=[]
for module in [m for m in sorted(refs) if m not in new]+['P196.W20ScalarT240.'+n for n in new_names]:
 kind='source' if module in new else 'reference'
 source,records,audits=parse(refs[module],module,kind+'/'+module.replace('.','/')+'.lean.txt','NOT_INVOKED' if module in new else ('SOURCE_INTERFACE_CLOSED_NATIVE_PENDING' if module in pending else 'RETAINED_REFERENCE_NATIVE_STATUS_NOT_ASSERTED'))
 whole.append(source)
 if module in new:own.extend(records);prints.extend(audits);subjects.append(source)
 else:called.extend(records)
sm={s['module']:s for s in whole};checks=[]
def ck(name,value):checks.append(dict(name=name,pass_=bool(value)))
for s in whole:
 ck(s['module']+' full source identity',pin(s['source_text'])==s['pin'])
 ck(s['module']+' physical bytes',pin((P/s['path']).read_bytes())==s['pin'])
for row in own+called:
 text=sm[row['module']]['source_text'];sp=row['span']
 ck(row['qualified_name']+' complete character span',text[sp['char_start']:sp['char_end']]==row['full'])
 ck(row['qualified_name']+' complete byte span',text.encode()[sp['byte_start']:sp['byte_end']].decode()==row['full'])
 ck(row['qualified_name']+' type separator body',row['type']+row['separator']+row['body']==row['full'])
 for k in ['full','type','body']:ck(row['qualified_name']+' '+k+' identity',pin(row[k])==row[k+'_pin'])
for s in subjects:
 ck(s['module']+' no proof holes',re.search(r'\b(sorry|admit|axiom)\b',s['source_text']) is None)
 ck(s['module']+' no native evaluator',re.search(r'\bnative_decide\b|^#(?:eval|reduce)',s['source_text'],re.M) is None)
 ck(s['module']+' direct imports complete',all(m=='Std' or m in sm for m in re.findall(r'^import (\S+)$',s['source_text'],re.M)))
seed=R/'runtime_pending/actual_continuation/six_phase5/PROJECTION.json';j=json.loads(seed.read_text())
graph=dict(j['complete_import_map']);rows={r['module']:r for r in j['accepted_rows']}
restore=R/'runtime_pending/actual_continuation/six_phase5/ACCEPTED_ORIGINALS.json'
for row in json.loads(restore.read_text()):
 if row['module'] not in rows:rows[row['module']]=row
history=[]
for name in ['six_phase5']:
 folder=R/'runtime_pending/actual_continuation'/name
 if (folder/'PROJECTION.json').is_file():
  p=json.loads((folder/'PROJECTION.json').read_text());graph.update(p.get('complete_import_map',{}));rows.update({r['module']:r for r in p.get('accepted_rows',[])})
  fs=['PROJECTION.json']
  if (folder/'ACCEPTED_ORIGINALS.json').is_file():
   vals=json.loads((folder/'ACCEPTED_ORIGINALS.json').read_text())
   rows.update({r['module']:r for r in vals});pending.difference_update(r['module'] for r in vals)
   fs+=['ACCEPTED_ORIGINALS.json','AUTHENTICATION.json']
  history.append((name,folder,fs))
for s in whole:graph[s['module']]=re.findall(r'^import (\S+)$',s['source_text'],re.M)
order=[]
def visit(m):
 if m=='Std' or m in order:return
 assert m in graph,('missing source graph',m)
 if m not in new|pending:assert m in rows,('missing accepted row',m)
 for dep in graph[m]:visit(dep)
 order.append(m)
for s in subjects:visit(s['module'])
pending.intersection_update(order)
accepted=[rows[m] for m in order if m not in new|pending]
for s in whole:
 m=s['module']
 if m not in new|pending and m in rows:
  row=rows[m]
  ck(m+' exact accepted source',row.get('source')==s['pin'] if row.get('source') else row['source_sha256']==s['pin']['sha256'])
  s['native_status']='ACCEPTED_ORIGINAL_RESTORE_ONLY'
for m in pending:ck(m+' pending exact complete source',m in sm and graph[m]==re.findall(r'^import (\S+)$',sm[m]['source_text'],re.M))
ck('seven exact audits',len(prints)==7)
a=sm['P196.W20ScalarT240.Terminal0SixSmallTailActual']['source_text']
g=sm['P196.W20ScalarT240.Terminal0SixSmallTailAlgebra']['source_text']
ck('same actual cut1 and cut3 retained',all(x in a for x in ['change b.val=highCarryAt','change d.val=highCarryAt','eb,ed,q1,q2,q3,q4,q5,cut4']))
ck('phase4 uses its own omitted bit',all(x in a for x in ['change e.val=highCarryAt','rw [cell4,←ee] at rec4','small_tail_cut4_zero b.val d.val e.val']))
ck('public width6 preserved','(hw : 6≤width)' in a)
ck('source selected sixth values only','(hy : y=1 ∨ y=6 ∨ y=10)' in a)
ck('actual source allows every scalar base','(hb : base=0 ∨ base=80 ∨ base=160)' in a)
ck('no generic6/8 or held73 supplier imported',all('Terminal5Six' not in m and 'Terminal73' not in m for m in order))
ck('no pending imports',not pending)
for phase,before,after in [(0,6,5),(1,5,5),(2,5,5),(3,5,5),(4,5,4)]:
 ck('actual phase'+str(phase)+' exact prefix crop',re.search(r'\b'+str(phase)+r' \(by decide\) '+str(before)+r' \(by decide\) \w+ '+str(after)+r' \(by decide\)',a) is not None)
ck('public actual proof has no large-context omega',all('omega' not in x['body'] for x in own if x['module'].endswith('Actual') and x['visibility']=='public'))
api=dict(schema='p196-return-six-small-tail-api-v1',status='SOURCE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,
 counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),
 qualification=dict(same_caps_rows_base=True,separate_actual_suffixes=True,native_calls=0,query_calls=0))
save('COMPLETE_API.json',api)
limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000)
projection=dict(schema='p196-return-six-small-tail-native-v1',status='READY_FOR_RUNTIME_FIRST_ORIGINALS',
 scope=dict(subjects=2,pending_imports=len(pending),accepted_originals=len(accepted),modules=len(order),audits=len(prints)),
 subjects=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],pending_dependencies=[],
 accepted_rows=accepted,dependency_order=order,complete_import_map={m:graph[m] for m in order},prints=prints,limits=limits,
 author_native_calls=0,accepted_source_replays=0)
save('NATIVE_PROJECTION.json',projection)
ao=[]
def av(m):
 if m=='Std' or m in ao:return
 for dep in graph[m]:av(dep)
 ao.append(m)
av(subjects[0]['module'])
save('ALGEBRA_NATIVE_PROJECTION.json',dict(schema='p196-return-six-small-tail-algebra-native-v1',
 status='READY_FOR_RUNTIME_FIRST_ORIGINAL',scope=dict(subjects=1,accepted_originals=len(ao)-1,modules=len(ao),audits=6),
 subject=projection['subjects'][0],dependency_order=ao,complete_import_map={m:graph[m] for m in ao},
 accepted_rows=[rows[m] for m in ao if m!=subjects[0]['module']],prints=[x for x in prints if x['module']==subjects[0]['module']],limits=limits))
save('SOURCE_INDEX.json',dict(schema='p196-return-six-small-tail-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin'] if m!='Std' else None) for m in graph[s['module']]]) for s in subjects]))
for i,path in enumerate(api_paths):
 for filename in ['HANDOFF.json','INDEX.json',path.name]:
  src=path.parent/filename;dest=P/'history'/('retained'+str(i))/filename;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dest)
for tag,folder,names in history:
 for name in names:
  dest=P/'history'/tag/name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(folder/name,dest)
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NATIVE_PENDING',
 statement='For the same actual caps/base and width>=6, source prefix [17,3,6,10,6,y], y=1/6/10, has the displayed five-step actual profile and phase4 reverse cut4 zero.',
 profiles=[dict(y=[1,10],phase1=[11,9,7,7,7],phase2=[3,9,15,14,'14+b'],phase3=[9,13,5,11,'10+b'],phase4=[0,7,12,3,'1+2*b+d'],phase5=[7,10,6,'4+2*b+d']),
           dict(y=[6],phase1=[11,9,7,7,12],phase2=[3,9,15,15,'4+b'],phase3=[9,13,5,12,'10+b'],phase4=[0,7,12,5,'1+2*b+d'],phase5=[7,10,8,'6+2*b+d'])],
 actual_ports=dict(b='H(base+1,5)',d='H(base+3,5)',both_binary=True,phase4_cut4=0),
 proof_contract='Each pure identity splits only its explicit binary parameters and selected y values. The Actual source obtains all five bits from caps_forward_prefix, preserves the chosen b and d as exact actual cuts, and proves cut4 zero from the same phase4 fifth coefficient<=4 and its own binary inward bit.',
 limitations='This is a necessary same-witness profile, not a new value exclusion or a constructed caps witness. Generic phase5 third6/8 fourth/fifth results remain Frontier-owned and are not imported. No physical/query replay, finite external evaluator, or author native call occurred.'))
report=dict(status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks)
save('COMPARISON.json',report)
assert report['failed']==0,[c for c in checks if not c['pass_']]
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and str(f.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
idx=save('INDEX.json',dict(schema='p196-return-six-small-tail-index-v1',files=files))
handoff=save('HANDOFF.json',dict(schema='p196-return-six-small-tail-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=idx,
 api=pin((P/'COMPLETE_API.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),
 sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=handoff,index=idx,api=pin((P/'COMPLETE_API.json').read_bytes()),sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed']),indent=2))
