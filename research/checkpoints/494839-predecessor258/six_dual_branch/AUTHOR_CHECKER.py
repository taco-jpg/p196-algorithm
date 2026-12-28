from pathlib import Path
import re, json, hashlib, shutil, difflib

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/return_five_six_trap'
P = D / 'six_three_twelve/packet'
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

api_paths=[D/'six_tail_cover_packet/COMPLETE_API.json',R/'frontier_pending/phase5_six_four_dual/packet/API.json',D/'bad_tail_phase_bound/packet/COMPLETE_API.json']
refs={}
for p in api_paths:
 for s in json.loads(p.read_text())['whole_sources']:refs[s['module']]=p.parent/s['path']
refs['P196.W20ScalarT240.Terminal73IncomingTrapEntry']=R/'frontier_pending/trap_entry_repair/Terminal73IncomingTrapEntry.lean'
refs['P196.W20ScalarT240.Terminal73IncomingTrap']=D/'low_nine_repair/packet/reference/P196/W20ScalarT240/Terminal73IncomingTrap.lean.txt'
new_names=['Terminal0SixThreeTwelveAlgebra','Terminal0SixThreeTwelveActual']
new={'P196.W20ScalarT240.'+n for n in new_names}
for n in new_names:refs['P196.W20ScalarT240.'+n]=D/'source/P196/W20ScalarT240'/(n+'.lean')
pending={'P196.W20ScalarT240.'+n for n in ['Terminal0SixTailCoverAlgebra','Terminal0SixTailCoverActual','Terminal0SixBadTailAlgebra','Terminal0SixBadTailActual','Terminal5SixEightFourthAlgebra','Terminal5SixEightFourthActual','ShiftedColumnDualTrap','Terminal5SixFourDualExcluded']}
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
seed=D/'six_tail_cover_packet/NATIVE_PROJECTION.json';j=json.loads(seed.read_text())
graph=dict(j['complete_import_map']);rows={r['module']:r for r in j['accepted_rows']}
restore=R/'runtime_pending/outgoing_dual_bridge/IMPORTS.json'
for row in json.loads(restore.read_text())['installed']:
 if row['module'] not in rows:rows[row['module']]=row
history=[]
for name in ['six_phase5','phase5_six_eight_fourth','phase5_six_four_dual']:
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
ck('ten exact audits',len(prints)==10)
ck('current BadTail preventive successor bound',sm['P196.W20ScalarT240.Terminal0SixBadTailActual']['pin']['git_blob']=='5968a9f3369b7d1e8c37761b237701556f68a562')
ck('generic dual supplier exact',sm['P196.W20ScalarT240.Terminal5SixFourDualExcluded']['pin']['git_blob']=='d44d1a56d66e24f4ab0379e57d0a8e612d61eaf7')
ck('accepted Dual successor exact',sm['P196.W20ScalarT240.Terminal73IncomingDualTrap']['pin']['git_blob']=='8c2ca55826102efcba55537fe36fb6c85c85d5cb')
ck('accepted Entry successor exact',sm['P196.W20ScalarT240.Terminal73IncomingTrapEntry']['pin']['git_blob']=='c192952d18504d5f0b67d57a79d69facdb373434')
a=sm['P196.W20ScalarT240.Terminal0SixThreeTwelveActual']['source_text']
ck('explicit actual suffix normalization','change d.val=highCarryAt' in a)
ck('actual phase bound is isolated','(caps_head_data width rows hc (base+3) (phase3_lt base hb))' in a)
ck('no broad arithmetic in actual public bodies',all('omega' not in r['body'] for r in own if r['visibility']=='public' and r['module'].endswith('Actual')))
ck('canonical nextBase retained','nextBase_allowed base hb' in a)
ck('no held73 dependencies',not any(m in order for m in ['P196.W20ScalarT240.Terminal73TwoCell','P196.W20ScalarT240.Terminal73ThreeCellFinite','P196.W20ScalarT240.Terminal73ThreeCellActual']))
api=dict(schema='p196-six-three-twelve-source-api-v1',status='SOURCE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),qualification=dict(same_caps_base_rows=True,distinct_actual_suffixes=True,author_native_calls=0,query_calls=0))
save('COMPLETE_API.json',api)
limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000)
projection=dict(schema='p196-six-three-twelve-native-v1',status='WAITING_FOR_EXACT_PENDING_SUPPLIERS',scope=dict(subjects=2,pending_imports=len(pending),accepted_originals=len(accepted),modules=len(order),audits=len(prints)),subjects=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],pending_dependencies=[dict(module=m,source=sm[m]['pin'],path=sm[m]['local_source'],status='UNINVOKED_OR_RUNTIME_ORIGINAL_PENDING') for m in sorted(pending)],accepted_rows=accepted,dependency_order=order,complete_import_map={m:graph[m] for m in order},prints=prints,limits=limits,author_native_calls=0,accepted_source_replays=0)
save('NATIVE_PROJECTION.json',projection)
alg=subjects[0];ao=[]
def av(m):
 if m=='Std' or m in ao:return
 for dep in graph[m]:av(dep)
 ao.append(m)
av(alg['module'])
save('ALGEBRA_NATIVE_PROJECTION.json',dict(schema='p196-six-three-twelve-algebra-native-v1',status='READY_FOR_RUNTIME_FIRST_ORIGINAL',scope=dict(subjects=1,accepted_originals=len(ao)-1,modules=len(ao),audits=8),subject=dict(module=alg['module'],source=alg['pin'],path=alg['local_source']),dependency_order=ao,complete_import_map={m:graph[m] for m in ao},accepted_rows=[rows[m] for m in ao if m!=alg['module']],prints=[p for p in prints if p['module']==alg['module']],limits=limits))
save('SOURCE_INDEX.json',dict(schema='p196-six-three-twelve-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin'] if m!='Std' else None) for m in graph[s['module']]]) for s in subjects]))
for i,path in enumerate(api_paths):
 folder=path.parent
 for filename in ['HANDOFF.json','INDEX.json',path.name]:
  target=P/'history'/('supplier'+str(i))/filename;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(folder/filename,target)
for tag,folder,files in history:
 for name in files:
  target=P/'history'/tag/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(folder/name,target)
target=P/'history/accepted_dual_imports/IMPORTS.json';target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(restore,target)
draft=D/'six_three_twelve/history/DRAFT_BEFORE_PHASE_HELPER.lean.txt'
target=P/'history/DRAFT_BEFORE_PHASE_HELPER.lean.txt';shutil.copyfile(draft,target)
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NATIVE_PENDING',early='The identical initial row sixth3 or12 forces phase1 [11,9,7,7,9]. Its actual phase1 depth5 bit b gives phase3 fifth14 when b=0, or5+c when b=1. The accepted actual phase3 cut4=1 rules out b=1. Subsequent same-row edges give phase5 fourth12+e or4. The complete generic third6 fourth cover forces4, contradicting the reused actual dual-trap exclusion.',late='The previous eight-value actual next-sixth cover loses3 and12, leaving {1,5,6,8,9,10}. The canonical nextBase is retained and no word at another base is identified.',width='The early exclusion uses width>=6; the late consumer uses width>=7.',pending='Two new sources and the exact listed source-only suppliers await Runtime. All accepted originals are restore-only. No physical predicate, graph, query or native invocation occurred in this author lane.',phase_helper='Before the first source freeze, the actual phase3 bound was isolated in a private helper. The initial draft is retained and no compiled result is asserted for either draft.'))
report=dict(status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks)
save('COMPARISON.json',report);assert not report['failed'],[c for c in checks if not c['pass_']]
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and str(f.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',dict(schema='p196-six-three-twelve-index-v1',files=files))
handoff=save('HANDOFF.json',dict(schema='p196-six-three-twelve-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=index,api=pin((P/'COMPLETE_API.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=handoff,index=index,api=pin((P/'COMPLETE_API.json').read_bytes()),sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed']),indent=2))
