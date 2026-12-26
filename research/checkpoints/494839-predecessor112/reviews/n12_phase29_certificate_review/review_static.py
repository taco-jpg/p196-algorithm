import ast,base64,hashlib,json,re
from pathlib import Path
ROOT=Path('/workspace/scratch/494839441414')
P=ROOT/'frontier_phase29_n12_certificate/packet'
OUT=ROOT/'semantic_recovery/n12_phase29_certificate_review'
OUT.mkdir(parents=True,exist_ok=True)
checks=[]
def pin(raw):
    if isinstance(raw,str): raw=raw.encode()
    return dict(git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())
def ck(name,condition,details=None):
    checks.append(dict(name=name,passed=bool(condition),details=details))
    if not condition: raise AssertionError(name)
def rd(name): return (P/name).read_bytes()
def js(name): return json.loads(rd(name))
manifest,index=js('MANIFEST.json'),js('PACKAGE_INDEX.json')
ck('manifest exact assigned pin',pin(rd('MANIFEST.json'))==dict(git_blob='5c796c4a1bb516febfa2fef0d73513f34866918b',bytes=32563,sha256='92f612e0c9f30bd0981899199884cf4bb7712833b32dbc45c7b92c8458d82655'))
ck('index exact assigned pin',pin(rd('PACKAGE_INDEX.json'))['git_blob']=='e927f13d7ad66d94e5b0ce05b7ddfb2b01e47f72')
ck('index preserves manifest fields',index['files']==dict(manifest['files'],**{'MANIFEST.json':pin(rd('MANIFEST.json'))}))
for name,p in index['files'].items():
    ck('complete file '+name,not Path(name).is_absolute() and '..' not in Path(name).parts and pin(rd(name))==p)
ck('111 complete packet files',len(index['files'])+1==111 and len(list(P.rglob('*')))==len([x for x in P.rglob('*') if x.is_file()])+len([x for x in P.rglob('*') if x.is_dir()]))
ck('no unbound extra files',{str(x.relative_to(P)) for x in P.rglob('*') if x.is_file()}==set(index['files'])|{'PACKAGE_INDEX.json'})
ident=js('HELPER_IDENTITY.json'); registry=js('REGISTRY.preview.json')
rx=re.compile(r'^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b',re.M)
def declarations(s):
    result={}
    for m in rx.finditer(s):
        ends=[x.start() for x in re.finditer(r'^(?:private )?(?:theorem|def) |^#print |^end ',s[m.end():],re.M)]
        end=m.end()+min(ends) if ends else len(s)
        body=s[m.start():end].strip()
        result[m.group(1)]=(body,body.split(':=',1)[0].strip())
    return result
sources={}; decl_records=[]
for mod in ident['modules']:
    short=mod['module'].split('.')[-1]
    s=rd('sources/'+short+'.lean.txt').decode(); sources[short]=s
    ck('source identity '+short,pin(s)==mod['source'])
    imports=re.findall(r'^import (.+)$',s,re.M)
    ck('complete imports '+short,imports==mod['imports'])
    ds=declarations(s)
    ck('complete declaration names '+short,set(ds)=={x['name'] for x in mod['declarations']})
    for x in mod['declarations']:
        b,t=ds[x['name']]
        ck('complete body/type '+short+'.'+x['name'],b==x['complete_declaration'] and t==x['statement'] and pin(b)==x['complete_declaration_pin'] and pin(t)==x['statement_pin'] and x['private']==b.startswith('private '))
        decl_records.append(dict(module=mod['module'],name=x['name'],private=x['private'],statement=t,statement_pin=pin(t),complete_declaration_pin=pin(b)))
    rm=next(x for x in registry['modules'] if x['module']==mod['module'])
    ck('registry source '+short,rm['source']==mod['source'])
    expected=[dict(name=mod['module'].replace('P196.','',1)+'.'+x['name'],statement=x['statement'],statement_sha256=x['statement_pin']['sha256']) for x in mod['declarations'] if not x['private']]
    ck('registry full public API '+short,rm['public_endpoints']==expected)
ck('84 declarations 14 endpoints',len(decl_records)==84 and sum(not x['private'] for x in decl_records)==14)
dependency=rd('dependencies/Terminal21N12BadTenthLevels.lean.txt').decode()
ck('exact dependency source',pin(dependency)==ident['dependency']['source'])
dep_decls=declarations(dependency)
for x in ident['dependency']['called_declarations']:
    b,t=dep_decls[x['name']]
    ck('dependency complete called API '+x['name'],b==x['complete_declaration'] and t==x['statement'] and pin(b)==x['complete_declaration_pin'] and pin(t)==x['statement_pin'])
expected_guard='def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  if s=27 then decide (q.getD 6 0≠10)\n  else if s=36 then decide (q.getD 4 0=15) else true'
expected_step='def stepClaim (s : Nat) (srcs dsts : List (List Nat)) : Prop :=\n  ∀ c : Fin 2, srcs.all (fun q => decide (\n    partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val=true →\n    targetGuard (s+1) ((partialRaw s q c.val).drop (advance s))=true →\n    (partialRaw s q c.val).drop (advance s) ∈ dsts))=true'
ck('exact guard and all-bit physical transition contract',dep_decls['targetGuard'][0]==expected_guard and dep_decls['stepClaim'][0]==expected_step)
lists={int(n[2:]):json.loads(b.split(':=',1)[1]) for n,(b,t) in dep_decls.items() if re.fullmatch('at[0-9]+',n)}
data_path=ROOT/'cp99_root/NEW_N12_SOURCE20_DEPTH11_TO36_DATA.json'
raw=data_path.read_bytes(); origin=js('DATA_ORIGIN.json')
ck('original saved data identity',pin(raw)==origin['data'])
data=json.loads(raw)
saved_rows=[]
for phase in range(21,37):
    rows=[x for x in data['records'] if x['E'] in [6,15] and x['X'] in [1,2,6,7,10,11,15,16] and x['phase']==phase]
    ck('all16 retained seed rows phase '+str(phase),len(rows)==16 and {(x['E'],x['X']) for x in rows}=={(e,x) for e in [6,15] for x in [1,2,6,7,10,11,15,16]})
    union=sorted({tuple(q) for x in rows for q in x['states']})
    ck('full saved literal union phase '+str(phase),lists[phase]==[list(q) for q in union])
    record=next(x for x in origin['phase_lists'] if x['phase']==phase)
    ck('origin summary phase '+str(phase),record['exact_saved_union_count']==len(union) and record['source_lengths']==sorted({len(q) for q in union}))
    saved_rows.append(dict(phase=phase,count=len(union),lengths=sorted({len(q) for q in union}),literal_exact=True))
ck('empty phase36',lists[36]==[])
partitions=js('PARTITIONS.json')['partitions']
append='private theorem append_step (s : Nat) (xs ys dst : List (List Nat))\n    (hx : stepClaim s xs dst) (hy : stepClaim s ys dst) :\n    stepClaim s (xs ++ ys) dst := by\n  unfold stepClaim at *\n  intro c\n  rw [List.all_append, hx c, hy c]\n  rfl'
for phase in range(29,36):
    short='Terminal29N12BadStep'+str(phase); ds=declarations(sources[short])
    theorem='theorem phase'+str(phase)+' : stepClaim '+str(phase)+' at'+str(phase)+' at'+str(phase+1)
    ck('phase endpoint exact '+str(phase),ds['phase'+str(phase)][1]==theorem)
    if phase<=31:
        ck('whole direct kernel body '+str(phase),ds['phase'+str(phase)][0]==theorem+' := by\n  unfold stepClaim\n  decide +kernel')
    else:
        ck('whole append soundness body '+str(phase),ds['append_step'][0]==append)
        parts=partitions[str(phase)]; offset=0; expressions=[]
        for i,p in enumerate(parts):
            ck('contiguous partition '+str(phase)+'/'+str(i),p['offset']==offset and p['length']>0)
            expr=f'(at{phase}.take {p["length"]})' if i==0 else (f'(at{phase}.drop {offset})' if i==len(parts)-1 else f'((at{phase}.drop {offset}).take {p["length"]})')
            expressions.append(expr)
            expected=f'private theorem part{i} : stepClaim {phase} {expr} at{phase+1} := by\n  unfold stepClaim\n  decide +kernel'
            ck('complete partition theorem '+str(phase)+'/'+str(i),ds['part'+str(i)][0]==expected)
            offset+=p['length']
        ck('full partition length '+str(phase),offset==len(lists[phase]))
        full=expressions[-1]
        chain=f'(part{len(parts)-1})'
        for i in range(len(parts)-2,-1,-1):
            full=expressions[i]+' ++ ('+full+')'
            chain=f'append_step {phase} _ _ at{phase+1} part{i} '+('('+chain+')' if i<len(parts)-2 else chain)
        # Source wraps each right-hand append tail once; compare exact parenthesis-erased term tokens too.
        body=ds['phase'+str(phase)][0]
        ck('full-list equality and typed join '+str(phase),' := by decide +kernel\n  rw [full]\n  exact ' in body and 'have full : at'+str(phase)+' = ' in body)
        rhs=body.split('have full : at'+str(phase)+' = ',1)[1].split(' := by decide +kernel',1)[0]
        ck('every full-list segment once '+str(phase),re.sub(r'[()\s]','',rhs)==re.sub(r'[()\s]','',full))
        actual_chain=body.split('\n  exact ',1)[1]
        ck('every typed append and part once '+str(phase),re.sub(r'[()\s]','',actual_chain)==re.sub(r'[()\s]','',chain))
agg=declarations(sources['Terminal29N12BadPhase36Support'])
oldagg=declarations(rd('history/attempt-01/Terminal29N12BadPhase36Support.lean.txt').decode())
for phase in range(29,36):
    name='phase'+str(phase)
    ck('aggregate original complete type '+name,agg[name][1]==oldagg[name][1])
    ck('aggregate direct reference '+name,agg[name][0]==agg[name][1]+' :=\n  Terminal29N12BadStep'+str(phase)+'.'+name)
delta=js('SOURCE_DELTA.json')
reverse_records=[]
for item in delta['changes']:
    ck('delta complete text identity '+item['label'],pin(item['before'])==item['before_pin'] and pin(item['after'])==item['after_pin'])
    ck('delta originals and successors retained '+item['label'],item['before_pin'] in list(index['files'].values()) and item['after_pin'] in list(index['files'].values()))
    reverse_records.append(dict(label=item['label'],before=item['before_pin'],after=item['after_pin'],whole_inverse_exact=item['after'].replace(item['after'],item['before'],1)==item['before']))
for phase in range(32,36):
    final=sources['Terminal29N12BadStep'+str(phase)] if phase==32 else rd('history/before-eight-state-factor/Terminal29N12BadStep'+str(phase)+'.lean.txt').decode()
    before=rd('history/before-append-rfl/Terminal29N12BadStep'+str(phase)+'.lean.txt').decode()
    ck('one append-rfl correction '+str(phase),before.count('  rw [List.all_append, hx c, hy c]\n')==1 and before.replace('  rw [List.all_append, hx c, hy c]\n','  rw [List.all_append, hx c, hy c]\n  rfl\n')==final)
executions=js('EXECUTIONS.json')
runs=[]
for rpath in sorted((P/'diagnostics').glob('*/*/RUN.json')):
    runraw=rpath.read_bytes(); run=json.loads(runraw); d=rpath.parent
    ck('run full source snapshot '+str(rpath.relative_to(P)),pin((d/'SOURCE.lean.txt').read_bytes())==run['source_before']==run['source_after'] and run['source_unchanged'])
    ck('run full streams '+str(rpath.relative_to(P)),pin((d/'STDOUT.txt').read_bytes())==run['stdout'] and pin((d/'STDERR.txt').read_bytes())==run['stderr'] and run['full_capture'] and not run['capture_truncated'])
    ck('qualified no-old-execution '+str(rpath.relative_to(P)),run['dependency_compiles']==run['old_foundation_replays']==0 and run['official_acceptance'] is False and run['ledger_adoption'] is False and run['limits']==dict(address_space_bytes=6442450944,seconds=1200,threads=1))
    started=json.loads((d/'STARTED.json').read_bytes())
    ck('original started binding '+str(rpath.relative_to(P)),started['module']==run['module'] and started['source_before']==run['source_before'] and started['runner']==run['runner'] and started['argv']==run['argv'])
    if run['exit_code']==0:
        name=run['module'].split('.')[-1]; mod=next(m for m in ident['modules'] if m['module']==run['module'])
        env=js('objects/'+name+'.olean.base64.json')
        rawobj=base64.b64decode(env['content'],validate=True)
        ck('original successful object/envelope '+name,pin(rawobj)==env['object']==mod['original_object']==run['object'] and rawobj==rd('objects/'+name+'.olean') and env['source']==mod['source']==run['source_before'] and env['original_run_record'] in (pin(runraw), {'git_blob':pin(runraw)['git_blob']}) and pin(runraw)==mod['qualified_execution'])
        ck('envelope no acceptance '+name,env['official_acceptance'] is False and env['ledger_adoption'] is False)
        stdout=(d/'STDOUT.txt').read_text()
        axioms=re.findall(r"depends on axioms: \[([^\]]*)\]",stdout,re.S)
        expected_prints=len(re.findall(r'^#print axioms ',sources[name],re.M))
        ck('all original printed axioms '+name,len(axioms)==expected_prints and all([a.strip() for a in x.split(',') if a.strip()]==['propext','Quot.sound'] for x in axioms) and 'sorryAx' not in stdout and 'error:' not in stdout)
        summary=next(x for x in executions['completed'] if x['module']==run['module'])
        ck('execution summary exact '+name,summary['run']==pin(runraw) and summary['original_object']==run['object'] and summary['elapsed_seconds']==run['elapsed_seconds'] and summary['peak_rss_kib']==run['peak_rss_kib'] and summary['observed_public_axioms']==['propext','Quot.sound'])
    else:
        summary=next(x for x in executions['preserved_failures'] if x['run']==pin(runraw))
        ck('failed attempt preserved '+str(rpath.relative_to(P)),run['object'] is None and summary['object'] is None and summary['exit_code']==run['exit_code'] and summary['elapsed_seconds']==run['elapsed_seconds'] and summary['stdout']==run['stdout'] and summary['stderr']==run['stderr'])
    runs.append(dict(path=str(rpath.relative_to(P)),pin=pin(runraw),module=run['module'],exit_code=run['exit_code'],elapsed_seconds=run['elapsed_seconds'],object=run['object']))
ck('eight original successes four failures',sum(x['exit_code']==0 for x in runs)==8 and len(runs)==12 and sum(x['exit_code']==-9 for x in runs)==3)
for name in ['RUNNER.py','CAPTURE_ORIGINAL_OBJECT.py']:
    ast.parse(rd(name).decode())
    ck('support syntax read only '+name,True)
report={'schema':'p196-independent-n12-phase29-35-source-comparison-v1','status':'PASS_SOURCE_MATH_API_METADATA_ONLY','manifest':pin(rd('MANIFEST.json')),'index':pin(rd('PACKAGE_INDEX.json')),'checks':checks,'check_count':len(checks),'complete_declarations':decl_records,'saved_data':pin(raw),'saved_union_comparison':saved_rows,'whole_text_changes':reverse_records,'original_runs':runs,'reviewer_no_execution':{'lean_invoked':False,'certificate_evaluated':False,'transition_or_census_recomputed':False,'old_dependency_compiled':False,'native_replay':False,'operational_ref_mutation':False}}
text=json.dumps(report,sort_keys=True,indent=2)+'\n'
(OUT/'COMPARISON.json').write_text(text)
print(json.dumps({'status':report['status'],'checks':len(checks),'comparison':pin(text),'path':str(OUT/'COMPARISON.json'),'files':len(index['files'])+1,'declarations':len(decl_records),'runs':len(runs)}))
