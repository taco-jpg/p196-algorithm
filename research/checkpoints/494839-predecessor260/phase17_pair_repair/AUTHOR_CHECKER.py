from pathlib import Path
import re, json, hashlib, shutil, difflib

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/phase17_pair_profile_decidable_repair'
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
new_names=['Terminal17PairProfileAlgebra','Terminal17PairProfileActual']
new={'P196.W20ScalarT240.'+n for n in new_names}
for n in new_names:refs['P196.W20ScalarT240.'+n]=D/'source/P196/W20ScalarT240'/(n+'.lean')
refs['P196.W20ScalarT240.Terminal17PairProfileActual']=R/'semantic_pending/phase17_pair_profile/source/P196/W20ScalarT240/Terminal17PairProfileActual.lean'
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
ck('four exact audits',len(prints)==4)
a=sm['P196.W20ScalarT240.Terminal17PairProfileActual']['source_text']
g=sm['P196.W20ScalarT240.Terminal17PairProfileAlgebra']['source_text']
ck('actual bits17 and19 retained','rw [aEq,cEq]' in a and 'ea.symm' in a and 'ec.symm' in a)
ck('moving phase20 retains one target coefficient','20 (by decide) 2 (by decide) hw 1 (by decide)' in a)
ck('all required heads drawn from caps',all('caps_head_domain width rows hc (base+'+str(t)+')' in a for t in [18,20,21]))
ck('all four exact actual edges',all(str(t)+' (by decide) 2 (by decide) hw' in a for t in [17,18,19,20]))
ck('public width2',all('(hw : 2≤width)' in r['type'] for r in own if r['visibility']=='public' and r['module'].endswith('Actual')))
ck('public coefficient bound18',all('(hk : k≤18)' in r['type'] for r in own if r['visibility']=='public' and r['module'].endswith('Actual')))
ck('all four correlated alternatives preserved',all(x in g for x in ['k=0 ∧ a=1 ∧ c=0','k=2 ∧ a=1 ∧ c=1','k=5 ∧ a=0 ∧ c=0','k=7 ∧ a=0 ∧ c=1']))
ck('kernel bound19 and four independent binary ports','∀ k : Fin 19, ∀ a b c d : Fin 2' in g)
ck('no broad omega in Actual public bodies',all('omega' not in r['body'] for r in own if r['visibility']=='public' and r['module'].endswith('Actual')))
ck('no pending supplier',not pending)
ck('no held73 dependencies',not any(m in order for m in ['P196.W20ScalarT240.Terminal73TwoCell','P196.W20ScalarT240.Terminal73ThreeCellFinite','P196.W20ScalarT240.Terminal73ThreeCellActual']))
api=dict(schema='p196-phase17-pair-profile-source-api-v1',status='SOURCE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),qualification=dict(same_caps_base_rows=True,distinct_actual_suffixes=True,author_native_calls=0,query_calls=0))
save('COMPLETE_API.json',api)
limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000)
projection=dict(schema='p196-phase17-pair-profile-native-v1',status='READY_FOR_RUNTIME_FIRST_ORIGINALS',scope=dict(subjects=2,pending_imports=len(pending),accepted_originals=len(accepted),modules=len(order),audits=len(prints)),subjects=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],pending_dependencies=[dict(module=m,source=sm[m]['pin'],path=sm[m]['local_source'],status='UNINVOKED_OR_RUNTIME_ORIGINAL_PENDING') for m in sorted(pending)],accepted_rows=accepted,dependency_order=order,complete_import_map={m:graph[m] for m in order},prints=prints,limits=limits,author_native_calls=0,accepted_source_replays=0)
save('NATIVE_PROJECTION.json',projection)
alg=subjects[0];ao=[]
def av(m):
 if m=='Std' or m in ao:return
 for dep in graph[m]:av(dep)
 ao.append(m)
av(alg['module'])
save('ALGEBRA_NATIVE_PROJECTION.json',dict(schema='p196-phase17-pair-profile-algebra-native-v1',status='READY_FOR_RUNTIME_FIRST_ORIGINAL',scope=dict(subjects=1,accepted_originals=len(ao)-1,modules=len(ao),audits=2),subject=dict(module=alg['module'],source=alg['pin'],path=alg['local_source']),dependency_order=ao,complete_import_map={m:graph[m] for m in ao},accepted_rows=[rows[m] for m in ao if m!=alg['module']],prints=[p for p in prints if p['module']==alg['module']],limits=limits))
save('SOURCE_INDEX.json',dict(schema='p196-phase17-pair-profile-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin'] if m!='Std' else None) for m in graph[s['module']]]) for s in subjects]))
for i,path in enumerate(api_paths):
 folder=path.parent
 for filename in ['HANDOFF.json','INDEX.json',path.name]:
  target=P/'history'/('supplier'+str(i))/filename;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(folder/filename,target)
for tag,folder,files in history:
 for name in files:
  target=P/'history'/tag/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(folder/name,target)
target=P/'history/accepted_phase5_originals/ACCEPTED_ORIGINALS.json';target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(restore,target)
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NATIVE_PENDING',statement='Same actual caps/rows/base, width>=2 and phase17 prefix [10,k], k<=18, imply exactly the necessary alternatives (k,H17cut2,H19cut2)=(0,1,0),(2,1,1),(5,0,0),(7,0,1). No alternative is claimed to construct caps.',derivation=['Required phase18 head1 forces (k+a)/10=0 for the actual phase17 bit a.','The phase18 edge is shifted and nonmoving. Its actual bit b remains independent.','Required phase20 head12 forces (w+c)/10=0, where w is the phase19 second coefficient and c is its actual omitted bit.','Required phase21 head9 selects phase20 second6 or15, hence (w,c)=(3,0) or(7,1). Pulling these back through the two exact earlier equations gives the four stated alternatives.','The formal gate uses the exact four step expressions over Fin19 and four Fin2 inputs. It is a small kernel proposition, not a supplied result or graph premise.','The actual theorem obtains all four bits from caps_forward_prefix and uses actual caps headDomain facts18/20/21. Actual a and c are identified with their own suffix cuts; no cross-base row identity is used.'],scope='The sealed narrow k5/6 source is unchanged and is not imported by this refinement. No physical predicate/query replay or author native call. Runtime owns first invocations.'))
report=dict(status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks)
save('COMPARISON.json',report);assert not report['failed'],[c for c in checks if not c['pass_']]
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and str(f.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',dict(schema='p196-phase17-pair-profile-index-v1',files=files))
handoff=save('HANDOFF.json',dict(schema='p196-phase17-pair-profile-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=index,api=pin((P/'COMPLETE_API.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=handoff,index=index,api=pin((P/'COMPLETE_API.json').read_bytes()),sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed']),indent=2))
