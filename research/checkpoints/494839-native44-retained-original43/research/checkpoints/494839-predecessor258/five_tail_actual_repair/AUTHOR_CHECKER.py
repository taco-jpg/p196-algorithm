from pathlib import Path
import re, json, hashlib, shutil, difflib

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/return_five_six_trap'
P = D / 'five_tail_actual_repair/packet'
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

B=D/'five_tail_selection_repair/packet'
RT=R/'runtime_pending/actual_continuation/five_tail_selection_repair'
ORIGINAL=RT/'local_five_tail_selection_repair_attempt01/source_1'
module='P196.W20ScalarT240.Terminal0FiveTailActual'
alg='P196.W20ScalarT240.Terminal0FiveTailAlgebra'
current=D/'five_tail_actual_repair/source/P196/W20ScalarT240/Terminal0FiveTailActual.lean'
old=json.loads((B/'COMPLETE_API.json').read_text())
old_source=next(s for s in old['whole_sources'] if s['module']==module)
before=old_source['source_text'];after=current.read_text()
assert pin(before)['git_blob']=='ae799d5d5535f20ccf1a5a86fa6f7ef05ff18ac9'
assert pin(after)['git_blob']=='828718b8c389d00729b20a04ffa6dc19c4334b2f'
assert before==(ORIGINAL/'SOURCE.lean.txt').read_text()
whole=[];own=[];prints=[]
for s in old['whole_sources']:
 src=current if s['module']==module else B/s['path']
 status='CHANGED_SOURCE_NOT_INVOKED_AFTER_REJECTED_ORIGINAL' if s['module']==module else ('ACCEPTED_ORIGINAL_RESTORE_ONLY' if s['module']==alg else s['native_status'])
 source,records,audits=parse(src,s['module'],s['path'],status)
 if s['module']!=module:source['local_source']=s['local_source']
 whole.append(source)
 if s['module']==module:own=records;prints=audits
called=old['called']+[r for r in old['own'] if r['module']!=module]
sm={s['module']:s for s in whole};checks=[]
def ck(name,value): checks.append(dict(name=name,pass_=bool(value)))
for s in whole:
 ck(s['module']+' complete source pin',pin(s['source_text'])==s['pin'])
 ck(s['module']+' complete physical bytes',pin((P/s['path']).read_bytes())==s['pin'])
for row in own+called:
 text=sm[row['module']]['source_text'];sp=row['span']
 ck(row['qualified_name']+' source pin',row['source']==sm[row['module']]['pin'])
 ck(row['qualified_name']+' character span',text[sp['char_start']:sp['char_end']]==row['full'])
 ck(row['qualified_name']+' byte span',text.encode()[sp['byte_start']:sp['byte_end']].decode()==row['full'])
 ck(row['qualified_name']+' type separator body',row['type']+row['separator']+row['body']==row['full'])
 for k in ['full','type','body']:ck(row['qualified_name']+' '+k+' identity',pin(row[k])==row[k+'_pin'])
oldmap={r['name']:r for r in old['own'] if r['module']==module};newmap={r['name']:r for r in own}
for name,row in oldmap.items():
 ck(name+' original type exact',newmap[name]['type']==row['type'])
 if name not in ['caps_base_1736105_selected_tail','caps_base_173610515_excluded']:
  ck(name+' complete original body exact',newmap[name]['full']==row['full'])
added=[r for r in own if r['name'] not in oldmap]
ck('only two private helper additions',len(added)==2 and {r['name'] for r in added}=={'phase_lt','retained_sixth_inlet_cover'} and all(r['visibility']=='private' for r in added))
ck('all three public types retained',[(r['name'],r['type']) for r in own if r['visibility']=='public']==[(r['name'],r['type']) for r in old['own'] if r['module']==module and r['visibility']=='public'])
ck('all three audits exact and ordered',prints==[p for p in old['prints'] if p['module']==module])
ck('imports options namespace opens exact',re.findall(r'^(?:import|set_option|namespace|open) .+$',before,re.M)==re.findall(r'^(?:import|set_option|namespace|open) .+$',after,re.M))
ck('no omega in public proof context',all('omega' not in r['body'] for r in own if r['visibility']=='public'))
ck('no holes added axioms native or evaluator commands',re.search(r'\b(sorry|admit|axiom|native_decide)\b|^#(eval|reduce)',after,re.M) is None)
helpers=after[after.index('private theorem phase_lt'):after.index('private theorem take_getD')]
expected=before.replace('private theorem take_getD',helpers+'private theorem take_getD',1)
expected=expected.replace('    (by omega) hentry\n  have cut3', '    (retained_sixth_inlet_cover y hy) hentry\n  have cut3')
for t in [3,5]: expected=expected.replace(f'(caps_head_data width rows hc (base+{t}) (by omega))',f'(caps_head_data width rows hc (base+{t}) (phase_lt base {t} hb (by decide)))')
expected=expected.replace('    15 (by decide) hentry).1\n  omega','    15 (by decide) hentry).1\n  exact (by decide : ¬(15=9 ∨ 15=16 ∨ 15=18)) h')
ck('exact isolated-obligation replacement only',expected==after)
ops=[dict(tag=tag,before_start=i,before_end=j,after_start=a,after_end=b,before=before[i:j],after=after[a:b]) for tag,i,j,a,b in difflib.SequenceMatcher(None,before,after,autojunk=False).get_opcodes() if tag!='equal']
f,b=before,after
for op in reversed(ops):
 f=f[:op['before_start']]+op['after']+f[op['before_end']:]
 b=b[:op['after_start']]+op['before']+b[op['after_end']:]
ck('complete forward inverse',f==after);ck('complete backward inverse',b==before)
save('WHOLE_INVERSE.json',dict(schema='p196-five-tail-actual-proof-context-inverse-v1',before=pin(before),after=pin(after),before_text=before,after_text=after,regions=ops,forward_exact=f==after,inverse_exact=b==before))
projection=json.loads((B/'NATIVE_PROJECTION.json').read_text())
rows={r['module']:r for r in json.loads((RT/'PROJECTION.json').read_text())['accepted_rows']}
accepted=json.loads((RT/'ACCEPTED_ORIGINALS.json').read_text())
assert isinstance(accepted,list)
rows.update({r['module']:r for r in accepted})
projection['accepted_rows']=[rows[m] for m in projection['dependency_order'] if m!=module]
projection['subjects']=[dict(module=module,source=pin(after),path=str(current),prior_status='REJECTED_ORIGINAL_EXIT_MINUS_NINE_CAUSE_UNATTRIBUTED',native_status='NOT_INVOKED')]
projection['scope']=dict(subjects=1,accepted_originals=len(projection['accepted_rows']),modules=len(projection['dependency_order']),audits=len(prints))
projection.update(schema='p196-five-tail-actual-proof-context-native-v1',status='READY_FOR_RUNTIME_FIRST_CHANGED_SOURCE',original_failure=pin((ORIGINAL/'RESULT.json').read_bytes()),accepted_algebra_authentication=pin((RT/'AUTHENTICATION.json').read_bytes()),accepted_row_binding=dict(projection=pin((RT/'PROJECTION.json').read_bytes()),current_originals=pin((RT/'ACCEPTED_ORIGINALS.json').read_bytes()),qualification='Exact Runtime current rows, including accepted repaired Algebra. No accepted source invocation is authorized.'))
projection['invocation_order']=[dict(module=module,condition='First changed-source invocation only; reuse all 85 accepted imports and preserve rejected original.')]
ck('same complete import graph',projection['complete_import_map']==json.loads((B/'NATIVE_PROJECTION.json').read_text())['complete_import_map'])
ck('one new eighty-five accepted eighty-six total three prints',projection['scope']==dict(subjects=1,accepted_originals=85,modules=86,audits=3))
ck('unchanged limits',projection['limits']==dict(wall_seconds=1200,address_space_bytes=6442450944,max_heartbeats=8000000))
ck('accepted Algebra exact source',rows[alg]['source']['git_blob']=='77917da0092cf9fb406bd0759c6a55fc5706afe1')
for row in projection['accepted_rows']:
 ck(row['module']+' complete retained accepted row exact',row==rows[row['module']])
 ck(row['module']+' failed Actual excluded from imports',row['module']!=module)
api=dict(schema='p196-five-tail-actual-proof-context-api-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',own=own,called=called,whole_sources=whole,prints=prints,counts=dict(own=len(own),called=len(called),whole_sources=len(whole),prints=len(prints)),qualification=dict(public_types_unchanged=True,failed_original_rejected=True,algebra_accepted_restore_only=True,author_native_calls=0,query_replays=0))
save('COMPLETE_API.json',api);save('NATIVE_PROJECTION.json',projection)
save('SOURCE_INDEX.json',dict(schema='p196-five-tail-actual-proof-context-source-index-v1',sources=[dict(module=module,source=pin(after),path=sm[module]['path'],local_source=str(current),imports=[dict(module=m,source=sm[m]['pin']) for m in projection['complete_import_map'][module]])]))
for name in ['SOURCE.lean.txt','RESULT.json','STDOUT.txt','STDERR.txt']:
 target=P/'history/failed_original'/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ORIGINAL/name,target)
for tag,folder,names in [('source03',B,['HANDOFF.json','INDEX.json','COMPLETE_API.json','NATIVE_PROJECTION.json']),('runtime_mixed_original',RT,['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json','PROJECTION.json','IMPORTS.json'])]:
 for name in names:
  target=P/'history'/tag/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(folder/name,target)
failure=json.loads((ORIGINAL/'RESULT.json').read_text())
ck('measured failure exit minus nine only',failure['returncode']==-9 and failure['termination'] is None and failure['stdout']['bytes']==failure['stderr']['bytes']==0 and failure['object'] is None)
save('FINDING.json',dict(schema='p196-five-tail-actual-proof-context-finding-v1',original=pin(before),current=pin(after),original_result=pin((ORIGINAL/'RESULT.json').read_bytes()),observed=dict(returncode=failure['returncode'],elapsed_seconds=failure['elapsed_seconds'],termination=failure['termination'],stdout_bytes=0,stderr_bytes=0,audits=0,object=None),attribution='No cause or declaration location was returned. The repair does not infer OOM, wall timeout, or a particular failed theorem.',repair='Two private small-context lemmas replace three broad-context obligations; the exclusion corollary uses a closed numerical contradiction. Every public type, actual-row/carry equation, import, option, audit and remaining proof byte is exact.',native_owner='runtime_setup',author_native_calls=0,accepted_algebra=rows[alg]))
report=dict(status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',passed=sum(c['pass_'] for c in checks),failed=sum(not c['pass_'] for c in checks),checks=checks)
save('history/PREPUBLICATION_CHECKER_FINDING.json',dict(observation='The first local packet build assumed every historical accepted row had a source.git_blob field. The retained Spec row uses source_sha256 instead. The checker stopped with KeyError before publication or native intake.',correction='Compare every complete accepted row with the exact Runtime projection/current originals without normalizing or replacing historical fields.',source_changed=False,native_invocations=0))
save('COMPARISON.json',report);assert not report['failed'],[c for c in checks if not c['pass_']]
shutil.copyfile(Path(__file__),P/'AUTHOR_CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and str(f.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',dict(schema='p196-five-tail-actual-proof-context-index-v1',files=files))
handoff=save('HANDOFF.json',dict(schema='p196-five-tail-actual-proof-context-handoff-v1',status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',index=index,api=pin((P/'COMPLETE_API.json').read_bytes()),inverse=pin((P/'WHOLE_INVERSE.json').read_bytes()),comparison=pin((P/'COMPARISON.json').read_bytes()),native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()),sources=projection['subjects'],counts=api['counts'],scope=projection['scope'],checks=report['passed'],native_owner='runtime_setup',original_failure=pin((ORIGINAL/'RESULT.json').read_bytes())))
print(json.dumps(dict(handoff=handoff,index=index,api=pin((P/'COMPLETE_API.json').read_bytes()),inverse=pin((P/'WHOLE_INVERSE.json').read_bytes()),source=pin(after),counts=api['counts'],scope=projection['scope'],checks=report['passed']),indent=2))
