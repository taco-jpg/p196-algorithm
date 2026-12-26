#!/usr/bin/env python3
"""Independent DATA-only control review: no project code imports or invocations."""
import ast, hashlib, json, re, stat, sys
from pathlib import Path
W=Path('/home/agent/cap_eleventh_controls_0001')
P=Path('/home/agent/audit_eight17_eleventh_gate_0001/packet')
def unique(pairs):
    d={}
    for k,v in pairs:
        if k in d: raise ValueError('duplicate '+k)
        d[k]=v
    return d
def parse(b):return json.loads(b,object_pairs_hook=unique)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def pin(b):return dict(bytes=len(b),sha256=sha(b),git_blob_sha1=blob(b))
def write(n,v):(W/n).write_text(json.dumps(v,indent=2,ensure_ascii=True)+'\n')
C=[]
def check(n,ok,detail=None):
    r=dict(check=n,passed=bool(ok))
    if detail is not None:r['detail']=detail
    C.append(r)
A=parse((W/'AUTHENTICATED_GIT.json').read_bytes())
R={};F={}
for p in sorted(P.rglob('*')):
    if p.is_dir():continue
    n=p.relative_to(P).as_posix()
    if 'TRANSFER_PRIVATE' in n:raise ValueError('excluded private transfer')
    check('regular body '+n,p.is_file() and not p.is_symlink())
    R[n]=p.read_bytes();F[n]=dict(path=n,**pin(R[n]),mode='100755' if p.stat().st_mode&0o111 else '100644',local_lstat_mode=stat.S_IMODE(p.lstat().st_mode))
def J(n):return parse(R[n])
def T(n):return R[n].decode()
def matches(r,n,mode='mode'):
    return r['bytes']==len(R[n]) and r['sha256']==sha(R[n]) and r.get('git_blob_sha1',blob(R[n]))==blob(R[n]) and r.get(mode,F[n]['mode'])==F[n]['mode']
tree=A['trees']['actual_packet_tree'];G={r['path']:r for r in tree['tree'] if r['type']=='blob'}
check('complete1184 inventory',not tree['truncated'] and len(G)==1184 and set(G)==set(R))
for n,r in G.items():
    check('Git blob '+n,r['sha']==blob(R[n]))
    check('Git size/mode '+n,r['size']==len(R[n]) and r['mode']==F[n]['mode'])

def thash(es):
    b=b''
    for r in sorted(es,key=lambda x:(x['path']+('/' if x['type']=='tree' else '')).encode()):
        b+=('40000' if r['type']=='tree' else r['mode']).encode()+b' '+r['path'].encode()+b'\0'+bytes.fromhex(r['sha'])
    return hashlib.sha1(b'tree '+str(len(b)).encode()+b'\0'+b).hexdigest()
def trees(fs):
    ds={'':[]};hs={}
    for n,r in fs.items():
        ps=n.split('/')
        for i in range(1,len(ps)):ds.setdefault('/'.join(ps[:i]),[])
        ds['/'.join(ps[:-1])].append(dict(path=ps[-1],mode=r['mode'],type='blob',sha=r.get('sha',r.get('git_blob_sha1'))))
    for n in sorted(ds,key=lambda x:(-x.count('/'),-len(x))):
        hs[n]=thash(ds[n])
        if n:
            par,_,leaf=n.rpartition('/');ds[par].append(dict(path=leaf,mode='040000',type='tree',sha=hs[n]))
    return hs
H=trees(G);check('complete subtree hash',H['']==tree['sha']=='7994bf26b4dae0ea495695f4c314bcb0f2d4abc9')
for r in tree['tree']:
    if r['type']=='tree':check('directory '+r['path'],H[r['path']]==r['sha'])
current=A['commits']['actual_commit'];parent=A['commits']['parent_commit']
check('actual sole parent',current['parents']==[parent['sha']] and parent['sha']=='668178a6c8d595a99a626ae80e01cddd4996ef47')
for k,ts in A['ancestors'].items():
    for i,t in enumerate(ts):check('shallow tree '+k+':'+str(i),not t['truncated'] and thash(t['tree'])==t['sha'])
    check('commit root '+k,ts[0]['sha']==A['commits'][k]['tree'])
    for i,n in enumerate(['research','checkpoints']):check('actual link '+k+':'+n,next(r for r in ts[i]['tree'] if r['path']==n)['sha']==ts[i+1]['sha'])
for i,n in enumerate(['research','checkpoints']):check('unrelated paths unchanged '+n,[r for r in A['ancestors']['actual_commit'][i]['tree'] if r['path']!=n]==[r for r in A['ancestors']['parent_commit'][i]['tree'] if r['path']!=n])
folder='f86-eight17-eleventh-correlated-native-20261225';old=A['ancestors']['parent_commit'][2]['tree'];new=A['ancestors']['actual_commit'][2]['tree']
check('exact1184 additive paths',not any(r['path']==folder for r in old) and [r for r in new if r['path']!=folder]==old and next(r for r in new if r['path']==folder)['sha']==H[''])
for n,r in A['fresh_complete_bodies'].items():check('fresh full remote body '+n,r['content'].encode()==R[n] and r['git_blob_sha1']==blob(R[n]))

for key,prefix,count in [('baseline_tree','original42',1021),('source_tree','eleventh_source',77),('custody_tree','eight17_custody',36)]:
    t=A['trees'][key];xs={r['path']:r for r in t['tree'] if r['type']=='blob'};ys={n[len(prefix)+1:]:r for n,r in G.items() if n.startswith(prefix+'/')}
    check('complete historical subtree '+prefix,len(xs)==count and set(xs)==set(ys) and H[prefix]==t['sha'] and not t['truncated'])
    for n,r in xs.items():check('exact original '+prefix+'/'+n,all(r[k]==ys[n][k] for k in ['sha','mode','size']))
for key,prefix in [('source_review_commit','eleventh_review'),('parent_commit','eight17_acceptance'),('custody_readback_commit','eight17_custody_readback')]:
    for r in A['commits'][key]['files']:
        n=prefix+'/'+r['path'].rsplit('/',1)[1];check('genuine authority '+key+':'+n,n in R and blob(R[n])==r['sha'] and r['status']=='added')
pins=J('gate_pins.json');op=J('original42/gate_pins.json');req=J('CONTROL_REVIEW_REQUIREMENTS.json');scope=dict(accepted_inputs=43,new_modules=1,new_endpoints=1,native_stages=3)
limits=dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200,cpus=1,stack_bytes=67108864);code=['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py']
check('disabled exact scope',pins['enabled'] is False and pins['activation_blockers'] and pins['new_scope']==req['approved_scope']==scope)
check('all1183 pins and1182 approvals',set(pins['files'])==set(R)-{'gate_pins.json'} and len(pins['files'])==1183 and req['approved_immutable_input_count']==1182)
for n,h in pins['files'].items():check('operative pin '+n,sha(R[n])==h)
check('exact two-key review descriptor',pins['control_review']==dict(file='INDEPENDENT_CONTROL_REVIEW.json',sha256=pins['files']['INDEPENDENT_CONTROL_REVIEW.json']))
check('honest pending approval',J('INDEPENDENT_CONTROL_REVIEW.json')['approval_granted'] is False and J('INDEPENDENT_CONTROL_REVIEW.json')['status']=='PENDING_INDEPENDENT_CONTROL_REVIEW')
check('exact closure aliases',pins['closure']==req['operative_closure_spec']==dict(file='accepted_imports.json',sha256=sha(R['accepted_imports.json']),expected_import_count=43))
check('four code/workflow/handoff pins',req['approved_code_sha256']=={n:sha(R[n]) for n in code} and req['approved_workflow_sha256']==sha(R['WORKFLOW.yml']) and req['approved_input_handoff_sha256']==sha(R['ACCEPTED43_HANDOFF.json']))
check('unchanged runtime and limits',pins['runtime']==op['runtime'] and pins['limits']==op['limits']==req['approved_limits']==limits and all(R[n]==R['original42/'+n] for n in code[1:]+['runtime_manifest.json']))
for n in ['BODY_BINDINGS.json','SOURCE_MANIFEST.json']:
    m=J(n);check(n+' exact inventory',set(r['path'] for r in m['files'])==set(R)-set(m['excluded_recursive_and_mutable_metadata']) and m['file_count']==len(m['files']))
    for r in m['files']:check(n+' full row '+r['path'],matches(r,r['path']))
for r in J('BASELINE_PRESERVATION.json')['files']:check('baseline preservation '+r['path'],matches(r,'original42/'+r['path'],'git_mode') and r['expected_git_blob']==blob(R['original42/'+r['path']]))
priorreview=J('original42/INDEPENDENT_CONTROL_REVIEW.json')
check('genuine prior control review',priorreview['status']=='PASS_EIGHT17_42_SOURCE_CONTROL_REVIEW_INACTIVE' and priorreview['blocking_findings']==[] and blob(R['original42/INDEPENDENT_CONTROL_REVIEW.json']) in {r['sha'] for r in A['commits']['baseline_review_commit']['files']})
check('prior exact immutable approval',priorreview['approved_immutable_input_sha256']=={n:h for n,h in op['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'} and priorreview['approved_scope']==op['new_scope'])

for dn,n in [('CONTROLLER_DELTA.json','run_gate.py'),('WORKFLOW_DELTA.json','WORKFLOW.yml')]:
    d=J(dn);s=T('original42/'+n);v=s
    for g in d['groups']:
        check(dn+' before '+g['id'],sha(v.encode())==g['before_sha256'] and v.count(g['old'])==g['count'])
        v=v.replace(g['old'],g['new']);check(dn+' after '+g['id'],sha(v.encode())==g['after_sha256'])
    check(dn+' full forward',v.encode()==R[n] and len(d['groups'])==d['group_count'])
    for g in reversed(d['groups']):
        check(dn+' inverse count '+g['id'],v.count(g['new'])==g['count']);v=v.replace(g['new'],g['old'])
    check(dn+' full inverse',v==s and matches(d['baseline'],'original42/'+n) and matches(d['current'],n))
d=J('CONFIG_DELTA.json');changed={k for k in set(pins)|set(op) if pins.get(k)!=op.get(k) and k!='files'}
check('exact14 config fields',changed=={r['field'] for r in d['non_file_groups']} and len(changed)==14)
back=dict(pins)
for r in d['non_file_groups']:
    k=r['field'];check('config old/new '+k,(k in op)==r['old_present'] and (k in pins)==r['new_present'] and op.get(k)==r['old'] and pins.get(k)==r['new'])
    if r['old_present']:back[k]=r['old']
    else:back.pop(k,None)
back['files']=op['files'];back={k:back[k] for k in d['baseline_key_order']}
check('config byte inverse',(json.dumps(back,indent=2,ensure_ascii=True)+'\n').encode()==R['original42/gate_pins.json'])
check('config current serialization',list(pins)==d['current_key_order'] and (json.dumps(pins,indent=2,ensure_ascii=True)+'\n').encode()==R['gate_pins.json'])
text=T('run_gate.py');syntax=ast.parse(text);constants={}
for n in code:ast.parse(T(n),filename=n);check('syntax-only '+n,True)
for n in syntax.body:
    if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
        try:constants[n.targets[0].id]=ast.literal_eval(n.value)
        except (ValueError,TypeError):pass
check('schema task route scope limits',constants['SCHEMA']==pins['schema']=='p196-r64-eight17-eleventh-native-v1' and constants['TASK']=='p196-r64-eight17-eleventh-native-43-1-1' and constants['BRANCH']==pins['proposed_branch'] and constants['SCOPE']==scope and constants['LIMITS']==limits)
check('exact code and source authority constants',list(constants['CODE'])==code and constants['EXACT_HELPERS']=={n:sha(R[n]) for n in code[1:]} and constants['EXACT_SOURCE_AUTHORITIES']==pins['source_authorities'])
claim=J('ACTUAL_NATIVE_CLAIM.json')['task']
check('exact historical genuine consumerf1 snapshot',claim==req['current_task_snapshot']==J('READINESS_AND_FINALIZATION.json')['claim_issuance'] and claim['taskId']==constants['TASK'] and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['fence']==pins['native_task_fence']==1 and claim['status']=='active' and claim['resultEventId'] is None and claim['expiresAt']-claim['updatedAt']==900000)
check('strict fence comparisons', 'type(claim.get("fence")) is int and claim["fence"] == 1' in text and 'type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1' in text)
check('old metadata validator only','original.validate_original_authority(prior, prior_pins, helper, restore)' in text and 'original.main(' not in text and 'original.stage(' not in text)
check('archived main not executed by import',T('original42/run_gate.py').endswith('if __name__ == "__main__":\n    sys.exit(main())\n'))

nd=J('NATIVE_BODY_DELTA.json');pt=T('original42/run_gate.py')
stage=text[text.index('        def stage('):text.index('        flags = [')]
oldstage=pt[pt.index('        def stage('):pt.index('        flags = [')]
check('unchanged3921 byte native stage',stage==oldstage and len(stage.encode())==3921 and sha(stage.encode())==nd['stage']['sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
for label,start,end,groups in [('main','def main():',None,nd['only_main_groups']),('binder','def bind_restored(','\ndef main():',nd['binder_change'])]:
    old=pt[pt.index(start):];new=text[text.index(start):]
    if end:old=old[:old.index(end)];new=new[:new.index(end)]
    value=old
    for g in groups:
        check(label+' span '+g['id'],value.count(g['old'])==g['count']);value=value.replace(g['old'],g['new'])
    check(label+' full forward',value==new)
    for g in reversed(groups):value=value.replace(g['new'],g['old'])
    check(label+' full inverse',value==old)
check('fail-closed restored input mode runtime propagation',all(s in text for s in ['if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"','if result["mode_failures"]:\n            result["status"] = "failed"','if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"','need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")']))
check('one target three same-object stages',len(pins['targets'])==1 and all(text.count('stage(target, "'+s+'"')==1 for s in ['compile','official_replay','imported_audit']) and all(s in text for s in ['need(digest(obj) == same_hash, "Same-object replay identity changed")','need(digest(obj) == same_hash, "Same-object imported audit identity changed")','old_source_compilations": 0','old_replays": 0','canonical_key_updates": 0']))

workflow=T('WORKFLOW.yml');blocks=re.findall(r"          python3 - <<'PY'\n(.*?)\n          PY",workflow,re.S)
for i,b in enumerate(blocks):
    ast.parse('\n'.join(x[10:] if x.startswith('          ') else x for x in b.splitlines()));check('inline workflow Python syntax '+str(i),True)
literal=re.search(r"pins\.get\('schema'\)!='([^']+)'",workflow).group(1)
check('CRITICAL workflow bootstrap schema',literal==pins['schema']==constants['SCHEMA'],dict(workflow=literal,pins=pins['schema'],controller=constants['SCHEMA']))
check('exact push route and workflow','branches: ['+pins['proposed_branch']+']' in workflow and pins['proposed_workflow']=='.github/workflows/research-f86-eight17-eleventh-correlated-native-20261225.yml' and pins['proposed_workflow'] in workflow)
check('checks before runtime or proof',workflow.index("for name,expected in pins['files'].items():")<workflow.index(' --check')<workflow.index('gh api repos/')<workflow.index('- name: Verify exactly one'))
check('outer90 and read-only permissions',all(s in workflow for s in ['timeout-minutes: 90','contents: read\n  actions: read','persist-credentials: false','cancel-in-progress: false','fetch-depth: 1','LEAN_NUM_THREADS: "1"']))
check('archive sealed before projection',workflow.index("with zipfile.ZipFile(out,'w'")<workflow.index('# Read-only byte projection after the original archive has been sealed.'))
check('failure bootstrap log always preserved',workflow.count('if: always()')==2 and '"r64-eight17-eleventh-bootstrap.log":None' in workflow and "'projected_partial_objects_are_not_accepted':True" in workflow and "'native_acceptance_claimed':False" in workflow)
proj=ast.literal_eval(re.search(r'          text_targets=(\{.*?\n          \})',workflow,re.S).group(1))
check('bounded9file post-seal projection',len(proj)==J('EXPORT_SCOPE.json')['post_seal_projection_members']==9 and all(s in workflow for s in ['16*1024*1024','len(raw)+24575','i*24576:(i+1)*24576',"'missing_files':missing"]))
check('historical raw object omission explicit',len(J('EXPORT_SCOPE.json')['deliberately_omitted_bootstrap_objects'])==1 and "if path.suffix=='.olean' and name not in allowed_objects:" in workflow)

manifest=J('accepted_imports.json');om=J('original42/accepted_imports.json');ob={r['module']:r for r in om['imports']};nb={r['module']:r for r in manifest['imports']};added='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen'
check('sole accepted43 extension',len(ob)==42 and len(nb)==43 and manifest['imports'][:42]==om['imports'] and set(nb)-set(ob)=={added})
for n,r in ob.items():check('unchanged accepted source object provenance '+n,r==nb[n])
allow={'purpose','accepted_roots','imports','eight17_extension_authority'}
check('other input metadata unchanged',{k:v for k,v in manifest.items() if k not in allow}=={k:v for k,v in om.items() if k not in allow})
check('unchanged loader-entry schema satisfied',manifest['schema']=='p196-r71-global-accepted-provider-manifest-v1' and manifest['enabled'] is True and manifest['pending_roots']==manifest['pending_producers']==manifest['context_conflicts']==[] and len(manifest['imports'])==pins['closure']['expected_import_count'])
check('new accepted root exact',manifest['accepted_roots']==[added] and manifest['imports'][-1]==J('EIGHT17_REUSE_RECORD.json'))
d=J('INPUT43_DELTA.json');back=dict(manifest)
for r in d['replacements']:
    check('input replacement '+r['field'],om.get(r['field'])==r['old'] and manifest.get(r['field'])==r['new'])
    if r['old_present']:back[r['field']]=r['old']
    else:back.pop(r['field'],None)
back['imports']=back['imports'][:-1]
check('complete input inverse',back==om)
for n,r in nb.items():
    check('accepted record imports '+n,re.fullmatch(r'(P196|P196Research13)\.[A-Za-z_0-9.]+',n) is not None and len(r['imports'])==len(set(r['imports'])) and bool(r['original_acceptance']))
    for role in ['source','object']:
        v=r[role];check('provider pin '+n+':'+role,v['kind'] in ['archive_member','repository_file'] and isinstance(v['bytes'],int) and v['bytes']>=0 and re.fullmatch('[0-9a-f]{64}',v['sha256']) is not None)
        if v['kind']=='repository_file':check('immutable product '+n+':'+role,re.fullmatch('[0-9a-f]{40}',v['commit']) is not None and not v['path'].startswith('/') and '..' not in Path(v['path']).parts)
target=pins['targets'][0];sr=J(pins['source_authorities'][target['module']]['file']);cb=J('eleventh_review/INDEPENDENT_BINDINGS.json');ep=J('ENDPOINTS.json')['endpoints'][0]
check('genuine source review current pins',sr['schema']==1 and sr['status']=='PASS_UNCOMPILED' and sr['candidate']['commit']=='419ad0ddf84413b6c7adf128b5d80e12634d06a0' and sr['source']['sha256']==target['source_sha256']==sha(R[target['source_file']]) and sr['audit']['sha256']==target['audit_sha256']==sha(R[target['audit_file']]))
check('source genuine schema uncompiled scope',sr['exact_source_scope']==dict(new_modules=1,endpoints=1) and sr['original_binders']==17 and sr['original_premises']==14 and sr['new_premises']==0 and sr['native_acceptance'] is None and sr['new_object'] is None and sr['observed_current_axioms'] is None and sr['blocking_findings']==[])

check('source review actual2020/77 schema',sr['static_verification']['check_count']==sr['static_verification']['passed']==2020 and sr['static_verification']['failed']==[] and sr['static_verification']['complete_current_body_reads']==sr['static_verification']['actual_blob_rows']==77)
check('source companion exact original42 boundary',cb['accepted_input_manifest']['sha256']==sha(R['original42/accepted_imports.json']) and cb['verification']['checks']==cb['verification']['passed']==2020 and cb['verification']['failed']==[] and len(cb['current_files'])==77)
for r in cb['current_files']:check('reviewed source body '+r['path'],matches(r,'eleventh_source/'+r['path']))
source=T(target['source_file']);audit=T(target['audit_file']);marker='theorem '+target['endpoints'][0].rsplit('.',1)[1]
literal=source.split(marker,1)[1].split(' := by',1)[0];alit=audit.split('\nexample\n',1)[1].split(' :=',1)[0]
check('complete declaration and literal audit',source.count(marker)==1 and audit.count('\nexample\n')==1 and marker+literal==sr['full_type']==ep['full_declaration'] and alit==sr['full_literal_type']==ep['audit_literal_type'] and audit==sr['full_audit_text'])
check('literal endpoint hashes',literal==ep['literal_type'] and sha(literal.encode())==ep['literal_type_sha256'] and sha(alit.encode())==ep['audit_literal_type_sha256'] and target['module']==sr['module']==ep['module'] and target['endpoints']==[sr['endpoint']]==[ep['endpoint']])
check('original17/14 and33 correlated tuples',ep['public_telescope']==sr['public_telescope'] and (ep['original_binders'],ep['original_premises'])==(17,14) and ep['literal_support']==sr['literal_support']==cb['actual_type']['rows'] and len(ep['literal_support'])==33 and ep['tuple_coordinates']==['U10','Q9','Q10','carry Q(L-10)'])
check('exact selected source audit review copies',R[target['source_file']]==R['eleventh_source/draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt'] and R[target['audit_file']]==R['eleventh_source/draft/FullTypeAudit.lean.txt'] and R[pins['source_authorities'][target['module']]['file']]==R['eleventh_review/INDEPENDENT_SOURCE_REVIEW.json'])
check('single accepted import and literal axiom endpoint',re.findall(r'^import\s+(\S+)',source,re.M)==target['source_imports']==[added] and re.findall(r'^import\s+(\S+)',audit,re.M)==target['audit_imports']==[target['module']] and re.findall(r'^#print axioms\s+(\S+)',audit,re.M)==target['endpoints'])
check('projection source and audit exact',all(proj[n]==dict(bytes=target[role+'_bytes'],sha256=target[role+'_sha256']) for role,n in [('source',next(n for n in proj if '/lean/P196/' in n)),('audit',next(n for n in proj if '/lean/Audits/' in n))]))
closure=J('EXACT_SOURCE_CLOSURE.json');graph={n:r['imports'] for n,r in nb.items()};graph[target['module']]=target['source_imports']
check('current graph equals reviewed same source graph',closure['graph']==graph==J('eleventh_source/EXACT_SOURCE_CLOSURE.json')['graph']==cb['exact_import_graph'] and closure['accepted_graph']=={n:r['imports'] for n,r in nb.items()})
check('exact44 nodes80project5standard',closure['accepted_inputs']==43 and closure['pending_inputs']==0 and closure['total_nodes']==44 and closure['pending_graph']=={} and closure['pending_dependency_modules']==[] and sum(x in graph for ds in graph.values() for x in ds)==80 and sum(x=='Std' for ds in graph.values() for x in ds)==5 and all(x in graph or x=='Std' for ds in graph.values() for x in ds))
active=set();done=set();order=[]
def visit(n):
    if n=='Std' or n in done:return
    if n in active:raise ValueError('cycle')
    active.add(n)
    for x in graph[n]:visit(x)
    active.remove(n);done.add(n);order.append(n)
visit(target['module'])
check('entire closure reached',done==set(graph))
check('topological order valid',set(closure['topological_order'])==set(graph) and len(closure['topological_order'])==44 and all(closure['topological_order'].index(x)<closure['topological_order'].index(n) for n,ds in graph.items() for x in ds if x in graph))

ac=J('eight17_acceptance/ROOT_ACCEPTANCE.json');oc=J('eight17_custody/OUTCOME.json');run=J('eight17_custody/original/r64-eight17-native/evidence/run.json');row=nb[added];res=J('ADMISSION_RESOLUTION.json')
check('root accepted original status',ac['status']=='ACCEPTED_ORIGINAL_NATIVE_THEOREM' and ac['schema']=='p196-root64-eight17-original-acceptance-v1' and ac['root_actor']==64 and ac['P196_status']=='UNDECIDED' and ac['root_validation']['checks']==28 and ac['root_validation']['failed']==0)
check('old launch4 custody5 consumer1 distinct',ac['original_launch']['fence']==4 and ac['current_task']['fence']==5 and claim['fence']==1)
check('exact original native identity',ac['original_run']==51889756992 and ac['original_job']==160428173026 and ac['attempt']==1 and ac['head']=='4b9d9916e70f2fb30631dff2c3be52fe20f84852')
check('complete genuine custody admission',oc['status']=='PASS_COMPLETE_ORIGINAL_NATIVE_CUSTODY' and oc['verification']==dict(checks=16702,passed=16702,failed=[]) and ac['custody']['commit']=='29add9be4bbd1f3e779af2afae3cc2795922e2da' and ac['custody_readback_commit']=='80eb9df22693b73638dff1bfccb9418b6e118e45')
check('original nulls modes preserved',ac['original_trace'] is None and ac['canonical_replay_key'] is None and row['source']['original_mode']==row['object']['original_mode']==420 and row['original_acceptance']['trace_provider'] is None and row['original_acceptance']['original_provider_replay_key'] is None)
for role,directory,ext in [('source','lean','.lean'),('object','objects','.olean')]:
    n='eight17_custody/original/r64-eight17-native/'+directory+'/'+added.replace('.','/')+ext;v=row[role]
    check('genuine original '+role,v['bytes']==len(R[n])==ac[role]['bytes'] and v['sha256']==sha(R[n])==ac[role]['sha256'] and v['git_blob']==blob(R[n])==ac[role]['git_blob_sha1'] and v['commit']=='29add9be4bbd1f3e779af2afae3cc2795922e2da')
check('accepted raw object exact',row['object']['git_blob']=='4c103ab9088dd7412b5d0a35a235ff8898f3f008' and row['object']['sha256']=='a5ed353db17d07ffad963a758d4b343a448dd956afc371e21b8b977862a54b40' and row['object']['bytes']==2429256)
check('historical pending descriptor separately resolved',res['historical_pending_descriptor']==sr['pending_input_admission'] and res['current_reuse_record']==row and res['status']=='RESOLVED_BY_GENUINE_ORIGINAL_CUSTODY_AND_ROOT_ACCEPTANCE' and sr['pending_input_admission']['object_provider'] is None and sr['pending_input_admission']['new_acceptance'] is None)
check('run three successful stages same object',run['status']=='passed' and run['native_processes_started']==run['native_launch_attempts']==3 and run['scope']==op['new_scope'] and run['targets']==ac['targets']==oc['targets'] and run['stages']==ac['native_stages']==oc['native_stages'])
check('original42 and runtime exact',run['accepted_import_count']==42 and run['runtime']==pins['runtime']==op['runtime'] and run['accepted_import_snapshot']=={n.replace('.','/')+'.olean':r['object']['sha256'] for n,r in ob.items()})
for i,s in enumerate(run['stages']):
    pc=s['postcheck'];n='eight17_custody/original/r64-eight17-native/evidence/'+s['log']
    check('original stage '+str(i),s['module']==added and s['stage']==['compile','official_replay','imported_audit'][i] and s['status']=='passed' and s['returncode']==0 and sha(R[n])==s['log_sha256'])
    check('original unchanged42 modes/runtime '+str(i),pc['status']=='passed' and pc['accepted_import_count']==pc['actual_link_count']==42 and pc['restored_objects']==dict(status='passed',count=42) and pc['failures']==pc['mode_failures']==[] and pc['runtime']['status']=='passed' and pc['runtime']['actual_entries']==5151 and pc['new_object_hashes']=={added.replace('.','/')+'.olean':row['object']['sha256']})
check('original zero oldproof and key operations',all(run[k]==0 for k in ['old_source_compilations','old_replays','canonical_key_updates','version_probes']) and run['canonical_activation'] is False and run['original_compiler_binary_sha256'] is None and run['original_full_std_inventory'] is None)
failed=[r for r in C if not r['passed']]
summary=dict(schema=1,status='PASS' if not failed else 'BLOCKED',candidate=A['candidate'],checks=len(C),passed=len(C)-len(failed),failed=failed,actions=dict(controller=0,project_helper=0,Lean=0,checker=0,model=0,provider=0,ref_mutation=0))
write('BASELINE_CHECK_RESULT.json',{**summary,'all_checks':C})
write('BASELINE_BINDINGS.json',dict(schema=1,files=list(F.values()),actual_tree=tree,calculated_trees=H,source_type=sr['full_type'],literal_audit=sr['full_literal_type'],literal_support=sr['literal_support'],graph=graph,topological_order=order,summary=summary))
print(json.dumps(summary,indent=2));sys.exit(0 if not failed else 1)
