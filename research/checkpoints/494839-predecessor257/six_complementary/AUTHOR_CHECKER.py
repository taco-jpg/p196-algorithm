from pathlib import Path
import re, json, hashlib, shutil, difflib

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/return_five_six_trap'
P = D / 'six_tail_cover_packet'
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


api_paths = [D/'six_tail_packet/COMPLETE_API.json',
             R/'frontier_pending/phase5_six_eight_fourth/packet/API.json']
refs = {}
for path in api_paths:
    for source in json.loads(path.read_text())['whole_sources']:
        refs[source['module']] = path.parent/source['path']
new_names = ['Terminal0SixTailCoverAlgebra','Terminal0SixTailCoverActual']
new = {'P196.W20ScalarT240.'+name for name in new_names}
for name in new_names:
    refs['P196.W20ScalarT240.'+name] = D/'source/P196/W20ScalarT240'/(name+'.lean')
pending = {'P196.W20ScalarT240.Terminal0SixBadTailAlgebra',
           'P196.W20ScalarT240.Terminal0SixBadTailActual',
           'P196.W20ScalarT240.Terminal5SixEightFourthAlgebra',
           'P196.W20ScalarT240.Terminal5SixEightFourthActual'}
whole, own, called, prints, subjects = [], [], [], [], []
module_order = [m for m in sorted(refs) if m not in new] + ['P196.W20ScalarT240.'+name for name in new_names]
for module in module_order:
    path = refs[module]
    kind = 'source' if module in new else 'reference'
    status = 'NOT_INVOKED' if module in new else ('SOURCE_INTERFACE_CLOSED_RUNTIME_NATIVE_PENDING' if module in pending else 'RETAINED_REFERENCE_NATIVE_STATUS_NOT_ASSERTED')
    source, records, audits = parse(path, module, kind+'/'+module.replace('.','/')+'.lean.txt', status)
    whole.append(source)
    if module in new:
        subjects.append(source);own.extend(records);prints.extend(audits)
    else:
        called.extend(records)
sm = {s['module']:s for s in whole}
checks=[]
def ck(name,value):checks.append(dict(name=name,pass_=bool(value)))
for source in whole:
    ck(source['module']+' full source identity',pin(source['source_text'])==source['pin'])
    ck(source['module']+' physical complete source',pin((P/source['path']).read_bytes())==source['pin'])
for row in own+called:
    source=sm[row['module']];text=source['source_text'];span=row['span']
    ck(row['qualified_name']+' exact character span',text[span['char_start']:span['char_end']]==row['full'])
    ck(row['qualified_name']+' exact UTF8 span',text.encode()[span['byte_start']:span['byte_end']].decode()==row['full'])
    ck(row['qualified_name']+' complete type and body',row['type']+row['separator']+row['body']==row['full'])
    for key in ['full','type','body']:ck(row['qualified_name']+' '+key+' identity',pin(row[key])==row[key+'_pin'])
for source in subjects:
    ck(source['module']+' no holes',re.search(r'\b(sorry|admit|axiom)\b',source['source_text']) is None)
    ck(source['module']+' no native evaluator',re.search(r'\bnative_decide\b|^#(?:eval|reduce)',source['source_text'],re.M) is None)
    ck(source['module']+' complete direct source imports',all(m=='Std' or m in sm for m in re.findall(r'^import (\S+)$',source['source_text'],re.M)))

graph,rows={},{}
seed=D/'six_tail_packet/NATIVE_PROJECTION.json'
v=json.loads(seed.read_text());graph.update(v['complete_import_map']);rows.update({row['module']:row for row in v['accepted_rows']})
history=[('old_six_tail',D/'six_tail_packet',['HANDOFF.json','INDEX.json','NATIVE_PROJECTION.json'])]
for name in ['six_phase5','phase5_six_eight_fourth']:
    folder=R/'runtime_pending/actual_continuation'/name
    v=json.loads((folder/'PROJECTION.json').read_text())
    graph.update(v['complete_import_map']);rows.update({row['module']:row for row in v['accepted_rows']})
    files=['PROJECTION.json']
    accepted=folder/'ACCEPTED_ORIGINALS.json'
    if accepted.is_file():
        accepted_values=json.loads(accepted.read_text());rows.update({row['module']:row for row in accepted_values})
        for row in accepted_values:pending.discard(row['module'])
        files+=['ACCEPTED_ORIGINALS.json','AUTHENTICATION.json']
    history.append((name,folder,files))
for source in subjects:
    graph[source['module']]=re.findall(r'^import (\S+)$',source['source_text'],re.M)
for module in pending:
    ck(module+' pending source graph exact',graph[module]==re.findall(r'^import (\S+)$',sm[module]['source_text'],re.M))
order=[]
def visit(module):
    if module=='Std' or module in order:return
    assert module in graph,('missing graph',module)
    if module not in new|pending:assert module in rows,('missing accepted row',module)
    for dep in graph[module]:visit(dep)
    order.append(module)
for source in subjects:visit(source['module'])
accepted=[rows[m] for m in order if m not in new|pending]
for source in whole:
    module=source['module']
    if module not in new|pending and module in rows:
        row=rows[module]
        ck(module+' current accepted source identity',row.get('source')==source['pin'] if row.get('source') else row['source_sha256']==source['pin']['sha256'])
    if module in rows and module not in new|pending:source['native_status']='ACCEPTED_ORIGINAL_RESTORE_ONLY'
for tag,folder,files in history:
    for filename in files:
        target=P/'history'/tag/filename;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(folder/filename,target)
for path in api_paths:
    target=P/'history'/path.parent.name/(path.parent.parent.name+'_'+path.name)
    target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(path,target)
ck('eighteen exact audits',len(prints)==18)
ck('Algebra precedes Actual in subject order', [s['module'] for s in subjects] == ['P196.W20ScalarT240.'+name for name in new_names])
ck('accepted SixPhase5 supplier',sm['P196.W20ScalarT240.Terminal0SixPhase5Actual']['pin']['git_blob']=='f284589088f08254f36c25298661bf46e9dd9705' and 'P196.W20ScalarT240.Terminal0SixPhase5Actual' in rows)
ck('pending BadTail source unchanged',sm['P196.W20ScalarT240.Terminal0SixBadTailActual']['pin']['git_blob']=='930cd97efcc6c6eb2bed3a900a3c530207f5db00')
ck('generic SixEight supplier unchanged',sm['P196.W20ScalarT240.Terminal5SixEightFourthActual']['pin']['git_blob']=='9d2f6440e8ac29a22e636735dcaf1e6932278234')
ck('phase3 actual carry is normalized', 'change d.val=highCarryAt' in sm['P196.W20ScalarT240.Terminal0SixTailCoverActual']['source_text'])
ck('nextBase is retained without word identification','nextBase_allowed base hb' in sm['P196.W20ScalarT240.Terminal0SixTailCoverActual']['source_text'])
ck('held manager modules absent',not any(m in order for m in ['P196.W20ScalarT240.Terminal73TwoCell','P196.W20ScalarT240.Terminal73ThreeCellFinite','P196.W20ScalarT240.Terminal73ThreeCellActual']))
api=dict(schema='p196-six-tail-cover-source-api-v1',status='SOURCE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,
         counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),
         qualification=dict(same_caps_base_rows=True,distinct_actual_suffixes=True,author_native_calls=0,query_calls=0))
save('COMPLETE_API.json',api)
limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000)
projection=dict(schema='p196-six-tail-cover-native-v1',status='WAITING_FOR_EXACT_PENDING_SUPPLIERS',
    scope=dict(subjects=2,pending_imports=len(pending),accepted_originals=len(accepted),modules=len(order),audits=len(prints)),
    subjects=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],
    pending_dependencies=[dict(module=m,source=sm[m]['pin'],path=sm[m]['local_source'],status='UNINVOKED_OR_RUNTIME_ORIGINAL_PENDING') for m in sorted(pending)],
    accepted_rows=accepted,dependency_order=order,complete_import_map={m:graph[m] for m in order},prints=prints,limits=limits,
    author_native_calls=0,accepted_source_replays=0)
save('NATIVE_PROJECTION.json',projection)
algebra=sm['P196.W20ScalarT240.Terminal0SixTailCoverAlgebra'];ao=[]
def av(module):
    if module=='Std' or module in ao:return
    for dep in graph[module]:av(dep)
    ao.append(module)
av(algebra['module'])
save('ALGEBRA_NATIVE_PROJECTION.json',dict(schema='p196-six-tail-cover-algebra-native-v1',status='READY_FOR_RUNTIME_FIRST_ORIGINAL',
    scope=dict(subjects=1,accepted_originals=len(ao)-1,modules=len(ao),audits=14),
    subject=dict(module=algebra['module'],source=algebra['pin'],path=algebra['local_source']),dependency_order=ao,
    complete_import_map={m:graph[m] for m in ao},accepted_rows=[rows[m] for m in ao if m!=algebra['module']],
    prints=[p for p in prints if p['module']==algebra['module']],limits=limits))
save('SOURCE_INDEX.json',dict(schema='p196-six-tail-cover-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],
    imports=[dict(module=m,source=sm[m]['pin'] if m!='Std' else None) for m in graph[s['module']]]) for s in subjects]))
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NATIVE_PENDING',
    zero='Actual initial [17,3,6,10,6,0] gives phase3 [9,13,5,11,8+b]. The already-proved actual phase3 cut4=1 forces b=d=1. The same phase3 and phase4 edges then produce phase5 [7,10,6,3], excluded by the existing generic third-six fourth cover.',
    two_eleven='Actual initial sixth2 or11 gives phase3 [9,13,5,11,12+b], phase4 [0,7,12,3,5+2*b+d], and phase5 [7,10,6,8+2*b+d]. This actual fourth is at least8, outside the generic third-six fourth cover.',
    late='The existing late next-sixth bound12 plus exclusions4/7 joins these three new exclusions on the identical nextBase row, giving sixth in {1,3,5,6,8,9,10,12}.',
    width='Early exclusions need width>=6; the late canonical consumer needs width>=7. No different-base words or actual omitted carries are identified.',
    qualifications='Two new sources and four exact older source-only suppliers await Runtime. SixPhase5 is now accepted and is reused only. No query, predicate replay, or author native call.'))
report=dict(status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks)
save('COMPARISON.json',report);assert not report['failed'],[c for c in checks if not c['pass_']]
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',dict(schema='p196-six-tail-cover-index-v1',files=files))
handoff=save('HANDOFF.json',dict(schema='p196-six-tail-cover-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=index,api=pin((P/'COMPLETE_API.json').read_bytes()),
    comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=handoff,index=index,api=pin((P/'COMPLETE_API.json').read_bytes()),sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed']),indent=2))
