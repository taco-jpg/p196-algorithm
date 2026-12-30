from pathlib import Path
import json, re, hashlib, shutil

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/seven_row_projection'
P = D / 'packet'
P.mkdir(parents=True, exist_ok=True)

def pin(value):
    b = value if isinstance(value, bytes) else value.encode()
    return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
                bytes=len(b), sha256=hashlib.sha256(b).hexdigest())

def save(name, value):
    p = P/name
    p.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(value, ensure_ascii=False, indent=2)+'\n'
    p.write_text(text)
    return pin(text)

def parse(src, module, path, status):
    text = src.read_text()
    ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
    starts = list(re.finditer(r'^(?:(private) )?(theorem|def|abbrev|structure|inductive|instance)\b([^\n]*)', text, re.M))
    records, count = [], 0
    for i,m in enumerate(starts):
        end = starts[i+1].start() if i+1<len(starts) else len(text)
        block = text[m.start():end]
        for stop in ['\n#print axioms','\nend '+ns]:
            j=block.find(stop)
            if j>=0: block=block[:j]
        block=block.rstrip()
        end=m.start()+len(block)
        kind=m.group(2)
        if kind=='instance':
            count+=1
            name='<anonymous-instance-'+str(count)+'>'
        else:
            name=re.match(r'\s+([A-Za-z0-9_]+)',m.group(3)).group(1)
        pattern=r' where\n' if kind in ['structure','inductive'] else r'\n  \|' if name=='norm' and module.endswith('.Spec') else r'\s+:='
        sep=re.search(pattern,block)
        assert sep,(module,name)
        rec=dict(name=name,qualified_name=ns+'.'+name,kind=kind,visibility='private' if m.group(1) else 'public',
                 module=module,source_file=path,source=pin(text),
                 span=dict(char_start=m.start(),char_end=end,byte_start=len(text[:m.start()].encode()),byte_end=len(text[:end].encode())),
                 full=block,type=block[:sep.start()],separator=sep.group(),body=block[sep.end():])
        for k in ['full','type','body']:rec[k+'_pin']=pin(rec[k])
        records.append(rec)
    prints=[dict(module=module,name=ns+'.'+m.group(1),command=m.group(0)) for m in re.finditer(r'^#print axioms (\S+)$',text,re.M)]
    source=dict(module=module,namespace=ns,path=path,local_source=str(src),pin=pin(text),source_text=text,native_status=status)
    target=P/path;target.parent.mkdir(parents=True,exist_ok=True);target.write_text(text)
    return source,records,prints

module='P196.W20ScalarT240.Terminal5SevenRowProjection'
src=D/'source/P196/W20ScalarT240/Terminal5SevenRowProjection.lean'
subject,own,prints=parse(src,module,'source/'+module.replace('.','/')+'.lean.txt','NOT_INVOKED')
refs={
 'P196.W20ScalarT240.Spec':R/'semantic_pending/return_seven/current03_packet/reference/P196/W20ScalarT240/Spec.lean.txt',
 'P196.W20ScalarT240.Terminal73WholeIncomingDefs':R/'semantic_pending/return_seven_tail_trap/packet/reference/P196/W20ScalarT240/Terminal73WholeIncomingDefs.lean.txt'
}
whole=[subject];called=[]
for mod,p in refs.items():
    s,ds,_=parse(p,mod,'reference/'+mod.replace('.','/')+'.lean.txt','ACCEPTED_ORIGINAL_RESTORE_ONLY')
    whole.append(s);called.extend(ds)
sm={s['module']:s for s in whole};checks=[]
def ck(name,value):checks.append(dict(name=name,pass_=bool(value)))
for s in whole:
    ck(s['module']+' whole identity',pin(s['source_text'])==s['pin'])
    ck(s['module']+' physical whole identity',pin((P/s['path']).read_bytes())==s['pin'])
for rec in own+called:
    text=sm[rec['module']]['source_text'];sp=rec['span']
    ck(rec['qualified_name']+' char span',text[sp['char_start']:sp['char_end']]==rec['full'])
    ck(rec['qualified_name']+' UTF8 span',text.encode()[sp['byte_start']:sp['byte_end']].decode()==rec['full'])
    ck(rec['qualified_name']+' exact split',rec['type']+rec['separator']+rec['body']==rec['full'])
    for k in ['full','type','body']:ck(rec['qualified_name']+' '+k+' identity',pin(rec[k])==rec[k+'_pin'])
ck('no proof holes',re.search(r'\b(sorry|admit|axiom)\b',subject['source_text']) is None)
ck('no caps claim',not re.search(r'\b(capsB|Construction|edgeB)\b',subject['source_text']))
ck('eleven exact audits',len(prints)==11)
ck('all anonymous instances retained',sum(r['kind']=='instance' for r in own)==6)
ck('inductive path retained',any(r['name']=='Walk' and r['kind']=='inductive' for r in own))
ck('two exact coefficient joins',all(s in subject['source_text'] for s in ['l.x5 l.x6 l.x7','l.x7 l.x8 l.x9','l.x9 l.x10 l.x11']))
ck('all four shared carry joins',all(s in subject['source_text'] for s in ['s.first.loC=s.middle.loA','s.first.hiC=s.middle.hiA','s.middle.loC=s.last.loA','s.middle.hiC=s.last.hiA']))
ck('explicit middle append and last flush','Column s.last r (scalarDigit (base+8)+s.middle.prevB) y z' in subject['source_text'])
ck('separate exact base160 pumping theorem','all_lengths_one_sixty_pumped' in subject['source_text'])

cat=R/'root_pending/checkpoint255/reused_incoming_catalogue/CATALOGUE.json'
sel=R/'root_pending/checkpoint255/research/saved_seven_row_loop_paths.json'
rev=R/'root_pending/checkpoint256/research/seven_row_loop160_reverse_join_result.json'
bindings=json.loads((D/'SAVED_BINDINGS.json').read_text())
catalogue=json.loads(cat.read_text());selected=json.loads(sel.read_text())
ck('whole retained catalogue pin',pin(cat.read_bytes())==bindings['catalogue'])
ck('whole retained selected path pin',pin(sel.read_bytes())==bindings['selection'])
ck('whole new reverse-selected path pin',pin(rev.read_bytes())==bindings['reverse_selection'])
ck('literal emitter source pin',subject['pin']==bindings['source'])
for i,b in enumerate(bindings['joined_records']):
    ck('saved joined '+str(i)+' complete original edge rows',[catalogue['transitions'][j] for j in b['edge_ids']]==b['original_edges'])
    ck('saved joined '+str(i)+' original source states',[catalogue['states'][j] for j in b['from_state_ids']]==b['from_states'])
    ck('saved joined '+str(i)+' original target states',[catalogue['states'][j] for j in b['to_state_ids']]==b['to_states'])
for i,b in enumerate(bindings['flush_records']):
    ck('saved final flush '+str(i)+' complete original row',catalogue['transitions'][b['edge_id']]==b['original_edge'])
    ck('saved final flush '+str(i)+' literal source',catalogue['states'][b['original_edge'][0]]==b['from_state'])
    ck('saved final flush '+str(i)+' literal target',catalogue['states'][b['original_edge'][1]]==b['to_state'])
ck('all four saved base160 finite paths retained',sum(b['base']==160 and not b['selection_locator'].startswith('reverse.') for b in bindings['flush_records'])==len(selected['bases']['160']['saved_short_paths'])==4)
ck('one new saved base160 loop endpoint',sum(b['selection_locator'].startswith('reverse.') for b in bindings['flush_records'])==1)
ck('no source-side graph or endpoint evaluation',all(bindings[k]==0 for k in ['graph_expansions','endpoint_searches','arithmetic_evaluations','physical_replays']))
for name,p in [('input/CATALOGUE.json',cat),('input/SELECTED_PATHS.json',sel),('input/REVERSE_SELECTED_PATH.json',rev),('SAVED_BINDINGS.json',D/'SAVED_BINDINGS.json'),
               ('EMITTER_RECEIPT.json',D/'EMITTER_RECEIPT.json'),('SOURCE_EMITTER.py',D/'emit_saved_witnesses.py')]:
    target=P/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,target)

rt=R/'runtime_pending/actual_continuation/return_seven_tail_trap'
v=json.loads((rt/'PROJECTION.json').read_text())
rows={r['module']:r for r in v['accepted_rows']}
accepted=[rows[m] for m in refs]
for row in accepted:
    m=row['module'];ck(m+' exact accepted source',row['source']==sm[m]['pin'] if 'source' in row else row['source_sha256']==sm[m]['pin']['sha256'])
    ck(m+' exact accepted raw',pin(Path(row['path']).read_bytes())==row['object'])
save('ACCEPTED_IMPORTS.json',accepted)
api=dict(schema='p196-seven-row-saved-projection-api-v1',status='SOURCE_INTERFACE_ONLY_NATIVE_PENDING',
         own=own,called=called,whole_sources=whole,prints=prints,
         counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),
         qualification=dict(projection_only=True,actual_caps_claim=False,base160_projection_padding_from_new_saved_selection=True,
                            fresh_transition_evaluations=0,endpoint_searches=0,author_native_calls=0))
save('COMPLETE_API.json',api)
graph={s['module']:re.findall(r'^import (\S+)$',s['source_text'],re.M) for s in whole}
order=list(refs)+[module]
np=dict(schema='p196-seven-row-saved-projection-native-v1',status='READY_FOR_RUNTIME_FIRST_ORIGINAL',
        scope=dict(subjects=1,accepted_originals=2,modules=3,audits=11),
        subjects=[dict(module=module,source=subject['pin'],path=str(src))],accepted_rows=accepted,
        dependency_order=order,complete_import_map=graph,prints=prints,
        limits=dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000),
        query_invocations=0,accepted_source_replays=0,native_owner='runtime_setup')
save('NATIVE_PROJECTION.json',np)
save('SOURCE_INDEX.json',dict(schema='p196-seven-row-saved-projection-source-index-v1',sources=[
    dict(module=module,source=subject['pin'],path=subject['path'],local_source=str(src),
         imports=[dict(module=m,source=sm[m]['pin']) for m in graph[module]])]))
save('ARGUMENT.json',dict(status='PROJECTION_CERTIFICATES_SOURCE_ONLY_UNTIL_NATIVE',
    entry='Saved entries retain all seven actual-coordinate carry slots in each component. Their availability as actual caps entries is not claimed by this module.',
    alignment='At joint cut i, phases5/6/7 and phases7/8 have cut i; phases9/10/11 have cut i-1. The first/middle shared row7 and middle/last delayed row9 use identical low/high cuts and one shared letter.',
    finish='At the final joint cut, first5/6/7 closes its nonmoving scalar equations. Middle7/8 normalizations close, phase8 appends scalarDigit8+previousHighDigit8 to row9, and exactly one final9/10/11 column consumes it before the last scalar equations close.',
    finite='The original six selected terminal certificates retain the exact saved flush rows: one each for base0 and80, four finite paths for160. The new Root reverse selection adds one base160 loop suffix.',
    padding='The same saved interior joint self-loop pads base0 from6 joint columns, base80 from7, and base160 from7 using its separately retained new reverse-selected suffix. All allowed bases have projection witnesses at every joint suffix length>=7.',
    limitation='This is a seven-row relaxed projection witness result. No actual caps witness, full240-cycle construction, or exclusion is asserted. No saved graph or endpoint search was repeated.',
    primitive_math='Every selected JoinedColumn and Finish is proved by the Lean kernel using decide; only generic loop insertion uses induction. Source preparation did not evaluate these arithmetic predicates.'))
for old in sorted((D/'history/finite160_only').glob('*')):
    if old.is_file():
        target=P/'history/finite160_only'/old.name
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(old,target)
report=dict(status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks)
save('COMPARISON.json',report)
assert report['failed']==0,[c for c in checks if not c['pass_']]
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',dict(schema='p196-seven-row-saved-projection-index-v1',files=files))
handoff=save('HANDOFF.json',dict(schema='p196-seven-row-saved-projection-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',
    index=index,api=pin((P/'COMPLETE_API.json').read_bytes()),source=subject['pin'],path=str(src),
    native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),
    saved_bindings=pin((P/'SAVED_BINDINGS.json').read_bytes()),counts=api['counts'],checks=report['passed'],scope=np['scope'],native_owner='runtime_setup'))
print(json.dumps(dict(handoff=handoff,index=index,api=pin((P/'COMPLETE_API.json').read_bytes()),source=subject['pin'],
                     counts=api['counts'],checks=report['passed'],scope=np['scope']),indent=2))
