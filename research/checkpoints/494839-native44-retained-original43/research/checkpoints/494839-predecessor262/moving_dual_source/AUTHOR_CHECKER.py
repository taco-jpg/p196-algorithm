from pathlib import Path
import re, json, hashlib, shutil, difflib

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/moving_column_dual_trap'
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

baseapi=R/'semantic_pending/return_seven_tail_trap/packet/COMPLETE_API.json'
allowed={'Spec','Tail','ColumnNormalization','Terminal73WholeIncomingDefs','Terminal73IncomingTrap','MovingColumnTrap'}
refs={s['module']:baseapi.parent/s['path'] for s in json.loads(baseapi.read_text())['whole_sources'] if s['module'].rsplit('.',1)[-1] in allowed}
refs['P196.W20ScalarT240.MovingColumnTrap']=R/'semantic_pending/return_seven_tail_trap/source/P196/W20ScalarT240/MovingColumnTrap.lean'
refs['P196.W20ScalarT240.Terminal73IncomingTrapEntry']=R/'runtime_pending/trap_entry_successor/local_c192_fb2a_import_root_attempt02/source_0/SOURCE.lean.txt'
refs['P196.W20ScalarT240.Terminal73IncomingDualTrap']=R/'frontier_pending/dual_entry_repair/source03/Terminal73IncomingDualTrap.lean'
module='P196.W20ScalarT240.MovingColumnDualTrap'
refs[module]=D/'source/P196/W20ScalarT240/MovingColumnDualTrap.lean'
whole=[];own=[];called=[];prints=[]
for m in list(sorted(set(refs)-{module}))+[module]:
 source,records,audits=parse(refs[m],m,('source/' if m==module else 'reference/')+m.replace('.','/')+'.lean.txt','NOT_INVOKED' if m==module else 'ACCEPTED_ORIGINAL_RESTORE_ONLY')
 whole.append(source)
 if m==module:own.extend(records);prints.extend(audits);subject=source
 else:called.extend(records)
sm={s['module']:s for s in whole};checks=[]
def ck(name,value):checks.append(dict(name=name,pass_=bool(value)))
for s in whole:
 ck(s['module']+' complete source identity',pin(s['source_text'])==s['pin'])
 ck(s['module']+' exact physical text',pin((P/s['path']).read_bytes())==s['pin'])
for x in own+called:
 s=sm[x['module']];text=s['source_text'];sp=x['span']
 ck(x['qualified_name']+' exact character span',text[sp['char_start']:sp['char_end']]==x['full'])
 ck(x['qualified_name']+' exact byte span',text.encode()[sp['byte_start']:sp['byte_end']].decode()==x['full'])
 ck(x['qualified_name']+' type separator body',x['type']+x['separator']+x['body']==x['full'])
 for part in ['full','type','body']:ck(x['qualified_name']+' '+part+' identity',pin(x[part])==x[part+'_pin'])
old=sm['P196.W20ScalarT240.MovingColumnTrap']['source_text'];dual=sm['P196.W20ScalarT240.Terminal73IncomingDualTrap']['source_text'];src=subject['source_text']
oldhelpers=old[old.index('private theorem take_getD'):old.index('/-- Only the accepted column propagator')]
newhelpers=src[src.index('private theorem take_getD'):src.index('/-- The accepted dual propagator')]
ck('six accepted private helpers copied byte-exact',oldhelpers==newhelpers and len(re.findall(r'^private theorem ',newhelpers,re.M))==6)
start=old.index('  rcases edge_ports width (t-1) A B edgeA with',old.index('theorem moving_no_trap'))
oldcolumns=old[start:old.index('  have sharedExit',start)]
newstart=src.index('  rcases edge_ports width (t-1) A B edgeA with',src.index('theorem moving_columns'))
newcolumns=src[newstart:src.index('  exact columns',newstart)]
ck('entire accepted actual-column construction copied byte-exact',oldcolumns==newcolumns)
oldtrace=old[old.index('theorem trace_no_trap'):old.index('#print axioms trace_no_trap')].rstrip()
expectedtrace=re.sub(r'\bTrap\b','DualTrap',oldtrace.replace('theorem trace_no_trap','theorem trace_no_dual_trap')).replace('column_trap','column_dual_trap')
newtrace=src[src.index('theorem trace_no_dual_trap'):src.index('#print axioms trace_no_dual_trap')].rstrip()
ck('trace proof differs only by exact dual names',newtrace==expectedtrace)
ck('accepted Moving source unchanged',sm['P196.W20ScalarT240.MovingColumnTrap']['pin']['git_blob']=='082efd58680a06e5cf43e670dde75d8b01879c20')
ck('accepted Dual source03 exact',sm['P196.W20ScalarT240.Terminal73IncomingDualTrap']['pin']['git_blob']=='8c2ca55826102efcba55537fe36fb6c85c85d5cb')
ck('accepted Entry source exact',sm['P196.W20ScalarT240.Terminal73IncomingTrapEntry']['pin']['git_blob']=='c192952d18504d5f0b67d57a79d69facdb373434')
ck('no actualState shadow or replacement',re.search(r'^def actualState',src,re.M) is None and 'open MovingColumnTrap' in src)
public=[x for x in own if x['visibility']=='public']
ck('three exact public declarations',[x['name'] for x in public]==['trace_no_dual_trap','moving_columns','moving_no_dual_trap'])
ck('three exact audits',[x['name'] for x in prints]==['W20ScalarT240.MovingColumnDualTrap.'+n for n in ['trace_no_dual_trap','moving_columns','moving_no_dual_trap']])
final=next(x for x in own if x['name']=='moving_no_dual_trap')
ck('same two actual edges explicit',all(s in final['type'] for s in ['edgeB width (t-1) A B=true','edgeB width t B C=true']))
ck('aligned A and moving B predicates exact',all(s in final['type'] for s in ['clock (t-1)=0','advance (t-1)≠1','clock t=1','advance t=1']))
ck('positive finite cut explicit','(hi : 0<i) (hiw : i≤width)' in final['type'])
ck('four dual entry fields exact',all(s in final['type'] for s in ['lowCarryAt B (leftLow t (cut t)) i=1','highCarryAt B (scalarCarry t) i=0','highCarryAt C (scalarCarry ((t+1)%240)) (i-1)=0','highDigitAt B (scalarCarry t) (i-1)=9']))
ck('actual B end equality from same edge',"edge_ports width t B C edgeB'" in final['body'] and 'endB.trans exitB.symm' in final['body'])
ck('no Run prefix or base premise','Run ' not in final['type'] and 'base' not in final['type'] and 'take ' not in final['type'])
ck('no proof holes or invented axiom',re.search(r'\b(sorry|admit|axiom)\b',src) is None)
ck('no evaluator or native decision',re.search(r'\bnative_decide\b|^#(?:eval|reduce)',src,re.M) is None)
graph={m:re.findall(r'^import (\S+)$',s['source_text'],re.M) for m,s in sm.items()}
ck('all exact transitive source imports present',all(dep=='Std' or dep in graph for deps in graph.values() for dep in deps))
seed=R/'runtime_pending/actual_continuation/six_eight/PROJECTION.json'
rows={r['module']:r for r in json.loads(seed.read_text())['accepted_rows']}
imports=R/'runtime_pending/outgoing_dual_bridge/IMPORTS.json'
rows.update({r['module']:r for r in json.loads(imports.read_text())['installed']})
order=[]
def visit(m):
 if m=='Std' or m in order:return
 assert m in graph,('missing exact source',m)
 if m!=module:assert m in rows,('missing accepted original',m)
 for dep in graph[m]:visit(dep)
 order.append(m)
visit(module)
accepted=[rows[m] for m in order if m!=module]
for r in accepted:
 s=sm[r['module']]
 ck(r['module']+' source matches accepted original',r.get('source')==s['pin'] if r.get('source') else r['source_sha256']==s['pin']['sha256'])
 ck(r['module']+' retained object read-only qualification',r['read_only'] and bool(r['object']['sha256']) and r['object']['bytes']>0)
ck('minimal exact cone one plus eight',len(accepted)==8 and len(order)==9)
construction=json.loads((D/'SOURCE_CONSTRUCTION.json').read_text())
ck('generator source identity exact',construction['source']==subject['pin'])
ck('generator exact helpers pin',construction['byte_exact_helpers']['pin']==pin(oldhelpers))
ck('generator exact actual columns pin',construction['byte_exact_column_construction']==pin(oldcolumns))
limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000)
projection=dict(schema='p196-moving-column-dual-native-v1',status='READY_FOR_ROOT_FIRST_ORIGINAL',
 scope=dict(subjects=1,accepted_originals=len(accepted),modules=len(order),audits=len(prints)),
 subjects=[dict(module=module,source=subject['pin'],path=subject['local_source'])],accepted_rows=accepted,
 dependency_order=order,complete_import_map=graph,prints=prints,limits=limits,native_owner='root',author_native_calls=0,accepted_source_replays=0)
save('NATIVE_PROJECTION.json',projection)
api=dict(schema='p196-moving-column-dual-api-v1',status='SOURCE_ONLY_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,
 counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),
 qualification=dict(reuses_accepted_actualState=True,actual_columns_copied_byte_exact=True,accepted_column_dual_propagation=True,source_only=True,native_owner='root'))
save('COMPLETE_API.json',api)
save('SOURCE_INDEX.json',dict(schema='p196-moving-column-dual-source-index-v1',sources=[dict(module=module,source=subject['pin'],path=subject['path'],local_source=subject['local_source'],imports=[dict(module=m,source=sm[m]['pin']) for m in graph[module]])]))
for file in ['SOURCE_CONSTRUCTION.json','make_source.py']:
 shutil.copyfile(D/file,P/file)
dst=P/'history/OUTGOING_IMPORTS.json';dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(imports,dst)
save('history/ACCEPTED_MOVING_ORIGINAL.json',rows['P196.W20ScalarT240.MovingColumnTrap'])
review=dict(schema='p196-moving-column-dual-author-review-v1',status='SOURCE_MATH_API_CLOSED_NATIVE_PENDING',
 conclusion='The exact four-field dual entry is impossible for the same two actual edges, under the original moving alignment and positive finite cut. No particular caps prefix is proved to reach it.',
 evidence=[
 'actualState is the original accepted public definition: A/B carry cuts i, C carry cuts i-1, previous reverse-normalized B digit at i-1.',
 'The six private normalization/word-cell helpers and complete actual column construction are copied byte-for-byte from accepted MovingColumnTrap. The original source is unchanged.',
 'The generic trace induction is the accepted finite induction with Trap/column_trap replaced only by accepted DualTrap/column_dual_trap; its successor index normalization is unchanged.',
 'The propagated lowB1/highB0 fields contradict equality of the actual low/high B normalization exits, both supplied by edgeB width t B C and scalarCarry t.',
 'No incoming Run initial prefix, source-row equality across bases, future phase5/Q9 restriction, or phase-specific entry theorem is assumed.',
 'The i=width case closes at the same scalar endpoint without an additional C column. The i>0 assumption preserves the actual moving C offset throughout.'],
 direct_dependencies=[dict(module=m,source=sm[m]['pin']) for m in graph[module]],
 native_cone=projection['scope'],native_status='NOT_INVOKED',query_calls=0,author_native_calls=0,original_source_edits=0)
save('REVIEW.json',review)
report=dict(status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks)
save('COMPARISON.json',report);assert report['failed']==0,[c for c in checks if not c['pass_']]
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and str(f.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
idx=save('INDEX.json',dict(schema='p196-moving-column-dual-index-v1',files=files))
hand=save('HANDOFF.json',dict(schema='p196-moving-column-dual-handoff-v1',status='SOURCE_MATH_API_CLOSED_NATIVE_PENDING',index=idx,
 api=pin((P/'COMPLETE_API.json').read_bytes()),review=pin((P/'REVIEW.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),
 sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed'],native_owner='root'))
print(json.dumps(dict(handoff=hand,index=idx,api=pin((P/'COMPLETE_API.json').read_bytes()),review=pin((P/'REVIEW.json').read_bytes()),source=subject['pin'],counts=api['counts'],scope=projection['scope'],checks=report['passed']),indent=2))
