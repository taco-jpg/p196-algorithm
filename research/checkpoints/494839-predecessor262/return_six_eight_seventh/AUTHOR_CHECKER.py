from pathlib import Path
import re, json, hashlib, shutil, difflib

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/return_six_six_eight_seventh'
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

api_paths=[R/'semantic_pending/return_six_small_tail/packet/COMPLETE_API.json',R/'semantic_pending/return_five_six_trap/six_eight/packet/COMPLETE_API.json']
refs={}
for p in api_paths:
 for s in json.loads(p.read_text())['whole_sources']:
  if s['module'].rsplit('.',1)[-1] in {'Spec','Tail','ColumnNormalization','ExceptionalPrefix','OuterHead','HeadDomains','ActualPrefixForward','Terminal76BoundaryAlgebra','Terminal0SixSmallTailAlgebra','Terminal0SixSmallTailActual','Terminal0SixEightAlgebra','Terminal0SixEightActual','Terminal0SixPhase5Algebra','Terminal0SixPhase5Actual'}:refs[s['module']]=p.parent/s['path']
new_names=['Terminal0SixSixEightSeventhAlgebra','Terminal0SixSixEightSeventhActual']
new={'P196.W20ScalarT240.'+n for n in new_names}
for n in new_names:refs['P196.W20ScalarT240.'+n]=D/'source/P196/W20ScalarT240'/(n+'.lean')
pending={'P196.W20ScalarT240.Terminal0SixSmallTailAlgebra','P196.W20ScalarT240.Terminal0SixSmallTailActual'}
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
j=json.loads(seed.read_text());graph=dict(j['complete_import_map']);rows={r['module']:r for r in j['accepted_rows']}
rt=R/'runtime_pending/actual_continuation/six_eight'
k=json.loads((rt/'PROJECTION.json').read_text());graph.update(k['complete_import_map']);rows.update({r['module']:r for r in k['accepted_rows']})
accepted_new=json.loads((rt/'ACCEPTED_ORIGINALS.json').read_text())
rows.update({r['module']:r for r in accepted_new})
for s in whole:graph[s['module']]=re.findall(r'^import (\S+)$',s['source_text'],re.M)
order=[]
def visit(m):
 if m=='Std' or m in order:return
 assert m in graph,('missing graph',m)
 if m not in new|pending:assert m in rows,('missing accepted original',m)
 for dep in graph[m]:visit(dep)
 order.append(m)
for s in subjects:visit(s['module'])
pending.intersection_update(order)
accepted=[rows[m] for m in order if m not in new|pending]
for s in whole:
 m=s['module']
 if m in rows:
  row=rows[m]
  ck(m+' exact accepted source',row.get('source')==s['pin'] if row.get('source') else row['source_sha256']==s['pin']['sha256'])
  s['native_status']='ACCEPTED_ORIGINAL_RESTORE_ONLY'
g=subjects[0]['source_text'];a=subjects[1]['source_text']
ck('eleven exact audits',len(prints)==11)
ck('explicit phase5 small fifth condition','(hsmall : (rows.getD (base+5) []).getD 4 0≤6)' in a)
ck('explicit same actual phase5 fourth6 branch','(hfourth : (rows.getD (base+5) []).take 4=[7,10,8,6])' in a)
ck('same caps and all3 actual bases','(hc : capsB width rows=true)' in a and '(hb : base=0 ∨ base=80 ∨ base=160)' in a)
ck('exact public width7','(hw : 7≤width)' in a)
ck('separate actual phase1 and phase3 depth6 cuts',all(x in a for x in ['change beta.val=highCarryAt','change delta.val=highCarryAt','rw [cell1,←ebeta] at rec1','rw [cell3,←edelta] at rec3']))
ck('y8 uses accepted exact SixEight source','Terminal0SixEight.caps_base_17361068_phase5_profile' in a)
ck('y6 uses pending exact SmallTail source','Terminal0SixSmallTail.caps_base_1736106_small_tail_profile' in a)
ck('gate context isolated before numeral cases','subst s t u v' in g and g.index('subst s t u v')<g.index('rcases hy with rfl | rfl',g.index('theorem selected_tail_gate')))
ck('conditional public actual no broad omega',all('omega' not in x['body'] for x in own if x['visibility']=='public' and x['module'].endswith('Actual')))
ck('no generic6/8 or held73 source in this native cone',all('Terminal5Six' not in m and 'Terminal5Eight' not in m and ('Terminal73' not in m or m.rsplit('.',1)[-1] in {'Terminal73WholeIncomingDefs','Terminal73IncomingTrap'}) for m in order))
for phase,before,after in [(0,7,6),(1,6,6),(2,6,6),(3,6,6),(4,6,5)]:
 ck('actual phase'+str(phase)+' exact crop',re.search(r'\b'+str(phase)+r' \(by decide\) '+str(before)+r' \(by decide\) \w+ '+str(after)+r' \(by decide\)',a) is not None)
api=dict(schema='p196-return-six-six-eight-seventh-api-v1',status='SOURCE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,
 counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),
 qualification=dict(same_caps_rows_base=True,separate_actual_suffixes=True,explicit_condition='same actual phase5 fifth<=6',generic_condition_provider_not_imported=True,native_calls=0,query_calls=0))
save('COMPLETE_API.json',api)
limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000)
projection=dict(schema='p196-return-six-six-eight-seventh-native-v1',status='WAITING_FOR_EXACT_SMALL_TAIL_ORIGINALS',
 scope=dict(subjects=2,pending_imports=len(pending),accepted_originals=len(accepted),modules=len(order),audits=len(prints)),
 subjects=[dict(module=s['module'],source=s['pin'],path=s['local_source']) for s in subjects],
 pending_dependencies=[dict(module=m,source=sm[m]['pin'],path=sm[m]['local_source'],status='NOT_INVOKED_IN_AUTHOR_LANE') for m in order if m in pending],
 accepted_rows=accepted,dependency_order=order,complete_import_map={m:graph[m] for m in order},prints=prints,limits=limits,author_native_calls=0,accepted_source_replays=0)
save('NATIVE_PROJECTION.json',projection)
ao=[]
def av(m):
 if m=='Std' or m in ao:return
 for dep in graph[m]:av(dep)
 ao.append(m)
av(subjects[0]['module'])
save('ALGEBRA_NATIVE_PROJECTION.json',dict(schema='p196-return-six-six-eight-seventh-algebra-native-v1',status='READY_FOR_RUNTIME_FIRST_ORIGINAL',
 scope=dict(subjects=1,accepted_originals=len(ao)-1,modules=len(ao),audits=10),subject=projection['subjects'][0],
 dependency_order=ao,complete_import_map={m:graph[m] for m in ao},accepted_rows=[rows[m] for m in ao if m!=subjects[0]['module']],
 prints=[p for p in prints if p['module']==subjects[0]['module']],limits=limits))
save('SOURCE_INDEX.json',dict(schema='p196-return-six-six-eight-seventh-source-index-v1',sources=[dict(module=s['module'],source=s['pin'],path=s['path'],local_source=s['local_source'],imports=[dict(module=m,source=sm[m]['pin'] if m!='Std' else None) for m in graph[s['module']]]) for s in subjects]))
for filename in ['HANDOFF.json','INDEX.json','NATIVE_PROJECTION.json']:
 src=seed.parent/filename;dest=P/'history/small_tail'/filename;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dest)
for filename in ['PROJECTION.json','ACCEPTED_ORIGINALS.json','AUTHENTICATION.json']:
 dest=P/'history/accepted_six_eight'/filename;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(rt/filename,dest)
save('ARGUMENT.json',dict(status='SOURCE_ONLY_NATIVE_PENDING',
 statement='Same actual width>=7 base [17,3,6,10,6,y,z], y6/8, phase5.take4=[7,10,8,6], and phase5 fifth<=6 force y8,z0 and the correlated actual profile.',
 actual_rows=dict(phase1=[11,9,7,7,14,8],phase2=[3,9,15,15,8,17],phase3=[9,13,5,12,14,16]),
 alternatives=[dict(phase3_cut6=0,phase4=[0,7,12,5,10,13],phase5=[7,10,8,6,5]),dict(phase3_cut6=1,phase4=[0,7,12,5,10,14],phase5=[7,10,8,6,6])],
 phase1_cut6=0,
 proof='SmallTail or accepted SixEight selects actual H1cut5zero and H3cut5zero/one. Five deeper actual prefix edges preserve distinct binary suffixes. r>=y and (r+b)/10=0 leave r6..9 or8..9. The isolated arithmetic gate excludes y6 under the explicit phase5 bound and selects y8,r8,b0,s17,t16, then the two correlated last cases. The first actual formula gives z0.',
 limitations='The phase5 fifth<=6 premise is not proved or assumed globally here. Frontier owns its generic supplier, which is not imported into this conditional native cone. No different-base row equality, shared unrelated inward bit, query, physical predicate evaluation, or author native invocation is used.'))
report=dict(status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks)
save('COMPARISON.json',report);assert report['failed']==0,[c for c in checks if not c['pass_']]
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and str(f.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
idx=save('INDEX.json',dict(schema='p196-return-six-six-eight-seventh-index-v1',files=files))
hand=save('HANDOFF.json',dict(schema='p196-return-six-six-eight-seventh-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=idx,
 api=pin((P/'COMPLETE_API.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=hand,index=idx,api=pin((P/'COMPLETE_API.json').read_bytes()),sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed']),indent=2))
