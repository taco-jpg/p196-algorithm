from pathlib import Path
import re, json, hashlib, shutil, difflib

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/return_six_small_seventh'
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

api_paths=[R/'semantic_pending/return_six_small_tail/packet/COMPLETE_API.json']
refs={}
for p in api_paths:
 for s in json.loads(p.read_text())['whole_sources']:
  if s['module'].rsplit('.',1)[-1] in {'Spec','Tail','ColumnNormalization','ExceptionalPrefix','OuterHead','HeadDomains','ActualPrefixForward','Terminal76BoundaryAlgebra','Terminal0SixSmallTailAlgebra','Terminal0SixSmallTailActual'}:refs[s['module']]=p.parent/s['path']
refs['P196.W20ScalarT240.Terminal5SixOneSixClosed']=R/'frontier_pending/phase5_six_one_six_closed/source/P196/W20ScalarT240/Terminal5SixOneSixClosed.lean'
new_names=['Terminal0SixSmallSeventhAlgebra','Terminal0SixSmallSeventhActual','Terminal0SixSmallSeventhClosed']
new={'P196.W20ScalarT240.'+n for n in new_names}
for n in new_names:refs['P196.W20ScalarT240.'+n]=D/'source/P196/W20ScalarT240'/(n+'.lean')
pending={'P196.W20ScalarT240.Terminal0SixSmallTailAlgebra','P196.W20ScalarT240.Terminal0SixSmallTailActual','P196.W20ScalarT240.Terminal5SixOneSixClosed'}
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
seed=R/'semantic_pending/return_six_small_tail/packet/NATIVE_PROJECTION.json'
j=json.loads(seed.read_text())
graph=dict(j['complete_import_map']);rows={r['module']:r for r in j['accepted_rows']}
for s in whole:graph[s['module']]=re.findall(r'^import (\S+)$',s['source_text'],re.M)
native_subjects=subjects[:2]
native_names={s['module'] for s in native_subjects}
order=[]
def visit(m):
 if m=='Std' or m in order:return
 assert m in graph,('missing graph',m)
 if m not in native_names|pending:assert m in rows,('missing original',m)
 for dep in graph[m]:visit(dep)
 order.append(m)
for s in native_subjects:visit(s['module'])
native_pending=pending.intersection(order)
accepted=[rows[m] for m in order if m not in native_names|native_pending]
for s in whole:
 m=s['module']
 if m in rows:
  r=rows[m]
  ck(m+' exact accepted source',r.get('source')==s['pin'] if r.get('source') else r['source_sha256']==s['pin']['sha256'])
  s['native_status']='ACCEPTED_ORIGINAL_RESTORE_ONLY'
g=subjects[0]['source_text'];a=subjects[1]['source_text'];c=subjects[2]['source_text']
ck('eleven exact selectors',len(prints)==11)
ck('actual conditional fifth premise explicit','(hfive : (rows.getD (base+5) []).take 5=[7,10,6,6,9])' in a)
ck('actual exact width7','(hw : 7≤width)' in a and '(hw : 7≤width)' in c)
ck('same actual base all3','(hb : base=0 ∨ base=80 ∨ base=160)' in a and '(hb : base=0 ∨ base=80 ∨ base=160)' in c)
ck('separate actual base/phase1/phase3 suffixes',all(x in a for x in ['change a.val=highCarryAt','change beta.val=highCarryAt','change delta.val=highCarryAt','rw [cell1,←ebeta] at rec1','rw [cell3,←edelta] at rec3']))
ck('phase5 condition discharged by whole generic statement','Terminal5SixOneSixClosed.caps_phase5_71066_fifth_nine' in c and 'hfourth,fifth.1' in c)
ck('actual public proof uses no broad context omega',all('omega' not in x['body'] for x in own if x['visibility']=='public' and not x['module'].endswith('Algebra')))
ck('bounded pure gate eliminates computed variables before splitting','subst s t u' in g and g.index('subst s t u')<g.index('have rr :'))
ck('all finite step identities are source kernel decisions','native_decide' not in g and '#eval' not in g)
ck('no generic6/8 held source in selected native cone',all('Terminal5Six' not in m and 'Terminal73' not in m for m in order))
for phase,before,after in [(0,7,6),(1,6,6),(2,6,6),(3,6,6),(4,6,5)]:
 ck('actual phase'+str(phase)+' exact crop',re.search(r'\b'+str(phase)+r' \(by decide\) '+str(before)+r' \(by decide\) \w+ '+str(after)+r' \(by decide\)',a) is not None)
limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000)
native_prints=[p for p in prints if p['module'] in native_names]
projection=dict(schema='p196-return-six-small-seventh-native-v1',status='WAITING_FOR_EXACT_SMALL_TAIL_ORIGINALS',
 scope=dict(subjects=len(native_subjects),pending_imports=len(native_pending),accepted_originals=len(accepted),modules=len(order),audits=len(native_prints)),
 subjects=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in native_subjects],
 pending_dependencies=[dict(module=m,source=sm[m]['pin'],path=sm[m]['local_source'],status='NOT_INVOKED_IN_AUTHOR_LANE') for m in order if m in native_pending],
 accepted_rows=accepted,dependency_order=order,complete_import_map={m:graph[m] for m in order},prints=native_prints,limits=limits,
 excluded_sources=[dict(module=subjects[2]['module'],source=subjects[2]['pin'],path=subjects[2]['local_source'],reason='FRONTIER_GENERIC_6_8_AND_ONE_SIX_CLOSED_NATIVE_PENDING; NO_COMPLETE_NATIVE_CONE_CLAIMED')],
 author_native_calls=0,accepted_source_replays=0)
save('NATIVE_PROJECTION.json',projection)
ao=[]
def av(m):
 if m=='Std' or m in ao:return
 for dep in graph[m]:av(dep)
 ao.append(m)
av(subjects[0]['module'])
save('ALGEBRA_NATIVE_PROJECTION.json',dict(schema='p196-return-six-small-seventh-algebra-native-v1',status='READY_FOR_RUNTIME_FIRST_ORIGINAL',
 scope=dict(subjects=1,accepted_originals=len(ao)-1,modules=len(ao),audits=9),subject=projection['subjects'][0],
 dependency_order=ao,complete_import_map={m:graph[m] for m in ao},accepted_rows=[rows[m] for m in ao if m!=subjects[0]['module']],
 prints=[p for p in prints if p['module']==subjects[0]['module']],limits=limits))
api=dict(schema='p196-return-six-small-seventh-api-v1',status='SOURCE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,
 counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),
 qualification=dict(same_caps_rows_base=True,separate_actual_suffixes=True,native_calls=0,query_calls=0,
 conditional_actual_premise='phase5.take5=[7,10,6,6,9]',closed_wrapper='discharges only the fifth-nine part using pending Frontier whole theorem; retains phase5.take4=[7,10,6,6] as its explicit branch premise'))
save('COMPLETE_API.json',api)
save('SOURCE_INDEX.json',dict(schema='p196-return-six-small-seventh-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin'] if m!='Std' else None) for m in graph[s['module']]]) for s in subjects]))
for filename in ['HANDOFF.json','INDEX.json','NATIVE_PROJECTION.json']:
 src=seed.parent/filename;dst=P/'history/small_tail'/filename;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst)
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NATIVE_PENDING',
 statement='Same actual width>=7 base prefix [17,3,6,10,6,y,z], y=1 or10, and phase5 prefix [7,10,6,6,9] imply y1 with z9/H0cut7zero orz18, or y10 with z18.',
 actual_cuts=dict(phase1_cut5=1,phase1_cut6=1,phase3_cut5=0,phase3_cut6=0),
 retained_rows=dict(phase1=[11,9,7,7,7,10],phase2=[3,9,15,14,15,1],phase3=[9,13,5,11,11,7],phase4=[0,7,12,3,3,15]),
 proof='The existing small-tail profile and phase5 fourth6 select its two actual cuts. Five deeper actual prefix edges give r,s,t,u and distinct binary inlets; r<=11 follows from the first source tail. The actual phase1/3 recurrences give (r+beta)/10=1 and (t+delta)/10=0. The actual phase5 fifth9 forces r10,beta1,s1,t7,delta0,u15. The first formula then gives the stated original seventh choices.',
 wrapper='The separate Closed file obtains phase5 fifth9 from Frontier caps_phase5_71066_fifth_nine under the same caps/rows/base/width; it does not introduce a new Selection or identify different words.',
 limitations='This does not cover the alternative actual phase5 fourth5 branch, or y6/y8. The conditional pair has two exact small-tail native dependencies; the Closed wrapper is excluded from native projection until the genuine Frontier dependency cone is accepted. No new numerical query, predicate replay, native evaluator or author Lean invocation occurred.'))
report=dict(status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks)
save('COMPARISON.json',report)
assert report['failed']==0,[c for c in checks if not c['pass_']]
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and str(f.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
idx=save('INDEX.json',dict(schema='p196-return-six-small-seventh-index-v1',files=files))
hand=save('HANDOFF.json',dict(schema='p196-return-six-small-seventh-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=idx,api=pin((P/'COMPLETE_API.json').read_bytes()),
 comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),
 sources=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],counts=api['counts'],scope=projection['scope'],checks=report['passed'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=hand,index=idx,api=pin((P/'COMPLETE_API.json').read_bytes()),sources=[dict(module=s['module'],source=s['pin']) for s in subjects],counts=api['counts'],scope=projection['scope'],checks=report['passed']),indent=2))
