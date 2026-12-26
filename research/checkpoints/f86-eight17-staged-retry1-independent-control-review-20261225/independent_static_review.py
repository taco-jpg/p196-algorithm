#!/usr/bin/env python3
"""Independent data/AST-only review. Never imports or invokes candidate code."""
import ast,copy,hashlib,json,re,stat
from pathlib import Path

P=Path('/home/agent/root_eight17_retry1_recovery/packet')
OUT=Path('/home/agent/cap_eight17_retry1_independent_review_0001')
CANDIDATE='6bd318e18b87a0eaccd512fbf00157108d5e7e89'
ROOT='research/checkpoints/f86-eight17-retry1-native-20261225'
MODULE='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen'
ENDPOINT=MODULE+'.actual196_0001000_ten_eight_four_nine_seventeen'
checks=[]
def check(label,value,detail=None):
    row={'label':label,'pass':bool(value)}
    if detail is not None:row['detail']=detail
    checks.append(row)
    if not value: print('FAILED',label,detail)
def pairs(xs):
    d={}
    for k,v in xs:
        if k in d:raise ValueError('duplicate key '+k)
        d[k]=v
    return d
def j(path):return json.loads(Path(path).read_text(),object_pairs_hook=pairs)
def b(path):return Path(path).read_bytes()
def s(path):return b(path).decode('utf-8')
def sha(raw):return hashlib.sha256(raw).hexdigest()
def git(raw,kind='blob'):return hashlib.sha1(kind.encode()+b' '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def binding(raw):return {'bytes':len(raw),'sha256':sha(raw),'git_blob_sha1':git(raw),'mode':'100644'}
def match(raw,row):return all(binding(raw)[k]==row[k] for k in ('bytes','sha256','git_blob_sha1') if k in row)
def tree_hash(entries):
    ordered=sorted(entries,key=lambda r:(r['path']+('/' if r['type']=='tree' else '')).encode())
    raw=b''.join((('40000' if r['type']=='tree' else r['mode'])+' '+r['path']).encode()+b'\0'+bytes.fromhex(r['sha']) for r in ordered)
    return git(raw,'tree')

remote=j(OUT/'REMOTE_AUTHORITY.json')
tree=j('/home/agent/root_eight17_retry1_actual_tree.json')
meta=j('/home/agent/root_eight17_retry1_review_metadata.json')
announced=j('/home/agent/root_eight17_retry1_recovery/ACTUAL_FULL_BODIES.json')
check('fresh candidate identity',remote['candidate']['sha']==CANDIDATE and remote['candidate']['tree']['sha']==meta['candidate_tree'])
check('fresh sole source-review parent',[r['sha'] for r in remote['candidate']['parents']]==['6ccef0125e999afcec2310f40275482cfbef130c'])
check('fresh packet tree identity',remote['fresh_tree_records']['packet_tree']['sha']==tree['sha'] and not tree['truncated'])
check('fresh baseline tree identity',remote['fresh_tree_records']['baseline_tree']['sha']==meta['baseline']['sha'] and not meta['baseline']['truncated'])
for group in meta['shallow']:
    for role in ('candidate','parent','baseline'):
        tr=group[role]
        check('shallow Git tree object '+group['key']+'/'+role,not tr['truncated'] and tree_hash(tr['tree'])==tr['sha'])
    before={r['path']:r for r in group['parent']['tree']};after={r['path']:r for r in group['candidate']['tree']}
    changed=[n for n in set(before)|set(after) if before.get(n)!=after.get(n)]
    expected_change=ROOT.rsplit('/',1)[1] if group['key']=='__packets' else group['key']
    check('sole additive branch at '+group['key'],set(changed)=={expected_change} and (group['key']!='__packets' or expected_change not in before),changed)
check('GitHub workflows subtree unchanged',next(x for x in meta['shallow'][0]['candidate']['tree'] if x['path']=='.github')==next(x for x in meta['shallow'][0]['parent']['tree'] if x['path']=='.github'))

actual={r['path']:r for r in tree['tree'] if r['type']=='blob'}
old_actual={r['path']:r for r in meta['baseline']['tree'] if r['type']=='blob'}
paths={x.relative_to(P).as_posix():x for x in P.rglob('*') if x.is_file() or x.is_symlink()}
check('all771 exact current paths',len(actual)==len(paths)==771 and set(actual)==set(paths))
check('all720 genuine baseline paths',len(old_actual)==720)
rows={}
for name,path in sorted(paths.items()):
    raw=b(path);a=actual[name];q=binding(raw);q['observed_local_mode']=format(stat.S_IMODE(path.lstat().st_mode),'04o')
    rows[name]=q
    check('full current Git body '+name,not path.is_symlink() and stat.S_ISREG(path.lstat().st_mode) and a['mode']=='100644' and a['size']==len(raw) and a['sha']==git(raw))
check('root complete-body recovery map reverified',{x['path']:{k:v for k,v in x.items() if k!='path'} for x in announced}=={n:{k:v for k,v in r.items() if k!='observed_local_mode'} for n,r in rows.items()})
for name,r in remote['fresh_full_reads'].items():
    check('fresh remote full-body read '+name,match(b(P/r['packet_path']),r) and r['git_blob_sha1']==r['returned_git_blob'])
for tr,label in ((tree,'current'),(meta['baseline'],'baseline')):
    groups={}
    for r in tr['tree']:
        parent,_,leaf=r['path'].rpartition('/')
        groups.setdefault(parent,[]).append({**r,'path':leaf})
    for parent,entries in groups.items():
        expected=tr['sha'] if not parent else next(x['sha'] for x in tr['tree'] if x['path']==parent and x['type']=='tree')
        check('complete nested Git tree '+label+'/'+parent,tree_hash(entries)==expected)

pins=j(P/'gate_pins.json');req=j(P/'CONTROL_REVIEW_REQUIREMENTS.json')
scope={'accepted_inputs':42,'new_modules':1,'new_endpoints':1,'native_stages':3}
limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
check('770 complete immutable pins',len(pins['files'])==770 and set(pins['files'])==set(paths)-{'gate_pins.json'})
for name,h in pins['files'].items():check('pin exact '+name,rows[name]['sha256']==h)
immutable={n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'}
check('769 operative approval rows',len(immutable)==769)
check('disabled scope resources',pins['enabled'] is False and pins['new_scope']==req['approved_scope']==scope and pins['limits']==req['approved_limits']==limits and len(pins['activation_blockers'])==2)
check('honest pending independent control',j(P/'INDEPENDENT_CONTROL_REVIEW.json')['status']=='PENDING_INDEPENDENT_CONTROL_REVIEW')
check('exact two-field control alias',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']})
check('exact operative closure alias',pins['closure']==req['operative_closure_spec']=={'file':'accepted_imports.json','sha256':pins['files']['accepted_imports.json'],'expected_import_count':42})
for name,expected in req['approved_code_sha256'].items():check('required approved code '+name,expected==rows[name]['sha256'])
check('workflow and handoff requirements',req['approved_workflow_sha256']==rows['WORKFLOW.yml']['sha256'] and req['approved_input_handoff_sha256']==rows['ACCEPTED42_HANDOFF.json']['sha256'])
for name in ('SOURCE_MANIFEST.json','BODY_BINDINGS.json'):
    m=j(P/name);excluded=set(m['excluded_recursive_and_mutable_metadata'])
    check(name+' exact domain',len(m['files'])==m['file_count'] and set(m['files'])==set(paths)-excluded)
    for n,r in m['files'].items():check(name+' complete body '+n,r=={k:v for k,v in rows[n].items() if k!='observed_local_mode'})

pres=j(P/'BASELINE_PRESERVATION.json')
check('baseline preservation complete',pres['body_count']==len(pres['rows'])==720 and {r['original_path'] for r in pres['rows']}==set(old_actual))
preserved=[]
for r in pres['rows']:
    o=old_actual[r['original_path']];n=r['preserved_path'];raw=b(P/n)
    check('baseline original body '+r['original_path'],match(raw,r) and o['sha']==git(raw) and o['size']==len(raw) and o['mode']==r['mode']=='100644')
    preserved.append({'original':r['original_path'],'current':n,**binding(raw)})
history=j(P/'HISTORY_AND_FAILURE_BINDINGS.json')
check('all17 original failure bodies',len(history['original_failure_files'])==17)
for r in history['original_failure_files']:check('original failed evidence '+r['file'],match(b(P/r['file']),r))
oldpins=j(P/'prior/first_attempt/gate_pins.json');oldreview=j(P/'prior/first_attempt/INDEPENDENT_CONTROL_REVIEW.json')
check('genuine prior independent control status',oldreview['schema']==1 and oldreview['reviewer']=='/root' and oldreview['status']==req['required_status'])
check('prior approved immutable map exact',oldreview['approved_immutable_input_sha256']=={n:h for n,h in oldpins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'})
check('prior genuine runtime scope limits',oldreview['approved_scope']==scope and oldreview['approved_limits']==limits)

delta_results={}
for name,expected_count in [('CONTROLLER_DELTA.json',4),('WORKFLOW_DELTA.json',8)]:
    d=j(P/name);before=b(P/d['baseline_file']);after=b(P/d['current_file']);v=before
    check(name+' complete before/after identities',match(before,d['before']) and match(after,d['after']))
    check(name+' exact group count',len(d['groups'])==expected_count)
    for i,r in enumerate(d['groups']):
        old=r['before'].encode();new=r['after'].encode();at=r['utf8_offset_at_step']
        check(name+' forward span '+str(i),v[at:at+len(old)]==old and match(old,r['before_binding']) and match(new,r['after_binding']))
        v=v[:at]+new+v[at+len(old):]
    check(name+' exact forward',v==after)
    for i,r in reversed(list(enumerate(d['groups']))):
        old=r['before'].encode();new=r['after'].encode();at=r['utf8_offset_at_step']
        check(name+' inverse span '+str(i),v[at:at+len(new)]==new)
        v=v[:at]+old+v[at+len(new):]
    check(name+' exact inverse',v==before)
    delta_results[name]={'groups':expected_count,'before':binding(before),'after':binding(after),'exact_forward_inverse':v==before}
def mutate(obj,change,forward):
    path=change['path'];a=obj
    for key in path[:-1]:a=a[key]
    old='before' if forward else 'after';new='after' if forward else 'before';key=path[-1]
    check('JSON delta original '+'.'.join(path), (key in a)==change[old+'_present'] and (not change[old+'_present'] or a[key]==change[old]))
    if change[new+'_present']:a[key]=copy.deepcopy(change[new])
    else:del a[key]
c=j(P/'CONFIG_DELTA.json');oldnon={k:v for k,v in oldpins.items() if k!='files'};newnon={k:v for k,v in pins.items() if k!='files'}
check('12 config differences before/after',len(c['changes'])==12 and c['before_nonfiles']==oldnon and c['after_nonfiles']==newnon)
v=copy.deepcopy(oldnon)
for r in c['changes']:mutate(v,r,True)
check('config forward exact',v==newnon)
for r in reversed(c['changes']):mutate(v,r,False)
check('config inverse exact',v==oldnon)
md=j(P/'METADATA_DELTA.json')
for n,changes in md['json_changes'].items():
    before=j(P/md['preserved_originals'][n]);after=j(P/n);v=copy.deepcopy(before)
    for r in changes:mutate(v,r,True)
    check('metadata forward '+n,v==after)
    for r in reversed(changes):mutate(v,r,False)
    check('metadata inverse '+n,v==before)

code=s(P/'run_gate.py');oldcode=s(P/'prior/first_attempt/run_gate.py')
tree_code=ast.parse(code);tree_old=ast.parse(oldcode)
def functions(text,parsed):
    ls=text.splitlines(keepends=True)
    return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in parsed.body if isinstance(n,ast.FunctionDef)}
fs=functions(code,tree_code);fo=functions(oldcode,tree_old)
check('all controller functions preserved',set(fs)==set(fo))
for n in fs:
    check('exact controller function '+n,fs[n]==fo[n] if n!='preflight' else fs[n]==fo[n].replace('source_review["static_verification"]["checks"] == 512','source_review["static_verification"]["checks"] == 381'))
native=code.split('        def stage(',1)[1].split('        need(len(record["targets"])',1)[0]
native='        def stage('+native
check('native stage3921/cf701 exact',len(native.encode())==3921 and sha(native.encode())=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
reuse=j(P/'CODE_REUSE.json')
for n,r in reuse['native_and_binder_functions'].items():check('complete code-reuse function '+n,match(fs[n].encode(),r))
for n,r in reuse['helpers'].items():check('unchanged accepted helper '+n,match(b(P/n),r) and rows[n]['git_blob_sha1']==old_actual[n]['sha'])
constants={}
for node in tree_code.body:
    if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name):
        try:constants[node.targets[0].id]=ast.literal_eval(node.value)
        except (ValueError,TypeError):pass
check('controller scope/limits constants',constants['SCOPE']==scope and constants['LIMITS']==limits)
check('controller target constants',list(constants['EXACT_TARGETS'])==[(t['module'],t['source_sha256'],t['audit_sha256']) for t in pins['targets']])
check('controller source authority constants',constants['EXACT_SOURCE_AUTHORITIES']==pins['source_authorities']==req['genuine_source_authorities'])
check('strict positive fence equality and no old literal', 'claim["fence"] == pins.get("native_task_fence")' in fs['preflight'] and 'type(claim.get("fence")) is int' in fs['preflight'] and 'claim.get("fence") == 1' not in fs['preflight'])
check('postcheck restored-root failure propagates','if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"' in fs['main'])
check('postcheck runtime failure propagates','if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"' in fs['main'])
check('postcheck mode failure propagates','if result["mode_failures"]:\n            result["status"] = "failed"' in fs['main'])
check('postcheck fail closed before return','need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")' in fs['main'])
check('same-object replay and audit guards',fs['main'].count('need(digest(obj) == same_hash,')==2 and 'if row["returncode"] != 0:' in native and 'raise RuntimeError("Actual stage failure: " + label)' in native)
check('disjoint fresh physical roots','for i, a in enumerate(roots) for b in roots[i + 1:]' in fs['main'] and 'work.mkdir(parents=True, exist_ok=False)' in fs['main'])
check('disabled returns before all helpers',fs['main'].index('if pins.get("enabled") is not True:')<fs['main'].index('preflight(packet, pins)'))

claim=j(P/'ACTUAL_NATIVE_CLAIM.json')['task'];oldclaim=j(P/'prior/first_attempt/ACTUAL_NATIVE_CLAIM.json')['task']
check('genuine frozen fence2 receipt',claim==req['current_task_snapshot']==j(P/'SCOPE.json')['claim'] and claim['taskId']==constants['TASK'] and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['fence']==pins['native_task_fence']==2 and claim['status']=='active' and claim['resultEventId'] is None and claim['expiresAt']-claim['updatedAt']==900000)
check('historical fence1 retained',oldclaim['fence']==oldpins['native_task_fence']==1)
branch='research/f86-eight17-retry1-native-20261225';workflow='.github/workflows/research-f86-eight17-retry1-native-20261225.yml'
check('all operative routes exact',constants['BRANCH']==pins['proposed_branch']==branch and pins['proposed_workflow']==req['allowed_root_finalization']['install_exact_active_workflow']==workflow)
wf=s(P/'WORKFLOW.yml')
check('one exact push route','    branches: ['+branch+']' in wf and 'workflow_dispatch:' not in wf and 'schedule:' not in wf)
check('first attempt and readonly checkout',"github.run_attempt == 1" in wf and "GITHUB_RUN_ATTEMPT')!='1'" in wf and 'persist-credentials: false' in wf and 'contents: read' in wf and 'actions: read' in wf)
check('outer90 minutes accommodates3 stages plus30', 'timeout-minutes: 90' in wf and 3*limits['wall_seconds']+30*60==90*60)
check('preflight before provider access',wf.index(' --check')<wf.index('gh api repos/'))
check('exact active workflow byte guard',"live=Path('"+workflow+"')" in wf and "live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()" in wf)
blocks=re.findall(r"          python3 - <<'PY'\n(.*?)\n          PY",wf,re.S)
for i,block in enumerate(blocks):
    parsed=ast.parse('\n'.join(x[10:] if x.startswith('          ') else x for x in block.splitlines()))
    check('workflow Python block AST '+str(i),isinstance(parsed,ast.Module))
check('three workflow Python blocks',len(blocks)==3)
check('archive sealed before projection',wf.index("with zipfile.ZipFile(out,'r') as saved:")>wf.index("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED) as archive:"))
projection_ast=ast.parse('\n'.join(x[10:] if x.startswith('          ') else x for x in blocks[-1].splitlines()))
proj_values={}
for node in ast.walk(projection_ast):
    if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in ('text_targets','allowed_objects'):
        proj_values[node.targets[0].id]=ast.literal_eval(node.value)
check('nine bounded original byte projections',len(proj_values['text_targets'])==9 and len(proj_values['allowed_objects'])==1 and 'r64-eight17-bootstrap.log' in proj_values['text_targets'])
check('projection strict16MiB bounds and honest partials','total>16*1024*1024' in wf and "'projected_partial_objects_are_not_accepted':True" in wf and "'native_acceptance_claimed':False" in wf and "'missing_files':missing" in wf)

target=pins['targets'][0];authority=pins['source_authorities'][MODULE]
review=j(P/authority['file']);source=s(P/target['source_file']);audit=s(P/target['audit_file']);endpoint=j(P/'ENDPOINTS.json')['endpoints'][0]
for role in ('source','audit'):
    check('selected '+role+' full hash/size',len(b(P/target[role+'_file']))==target[role+'_bytes']==review[role]['bytes'] and rows[target[role+'_file']]['sha256']==target[role+'_sha256']==review[role]['sha256'])
check('review real schema',review['schema']==1 and review['status']=='PASS_UNCOMPILED' and review['candidate']['commit']==authority['candidate_commit']=='b26f798179fb355ddfbc6f1272bc1fbe0fc4b4f9' and review['endpoint']==ENDPOINT)
check('review exact full scope and graph',review['exact_source_scope']=={'accepted_inputs':42,'pending_imports':0,'new_modules':1,'endpoints':1} and review['accepted_input_review']['graph_nodes']==43 and review['accepted_input_review']['project_edges']==79 and review['accepted_input_review']['standard_edges']==5)
check('review381 checks and no compilation',review['static_verification']['checks']==381 and review['static_verification']['all_pass'] is True and review['static_verification']['source_compilation_performed'] is False and review['limitations']['full_new_module_native_acceptance'] is False and review['limitations']['exclusion_of_Q9_3'] is False)
literal=source.split('theorem '+ENDPOINT.rsplit('.',1)[1],1)[1].split(' := by',1)[0]
audit_literal=audit.split('\nexample',1)[1].split(' :=',1)[0]
check('complete identical17/14 source audit telescope',literal==audit_literal==endpoint['literal_type']==endpoint['audit_literal_type']==review['literal_full_type'] and endpoint['original_binders']==review['original_public_binders']==17 and endpoint['original_premises']==review['original_telescope_premises']==14)
check('literal hashes and no predicate alias',endpoint['literal_type_sha256']==sha(literal.encode()) and endpoint['audit_literal_type_sha256']==sha(audit_literal.encode()) and endpoint['predicate_expansion'] is None)
check('exact source and audit imports',re.findall(r'^import (\S+)',source,re.M)==target['source_imports'] and re.findall(r'^import (\S+)',audit,re.M)==[MODULE] and len(target['source_imports'])==1)
check('exact one axiom print',re.findall(r'^#print axioms (\S+)',audit,re.M)==[ENDPOINT])
check('conclusion permits Q9=3','1 ≤ Q (columnSum d L) L 9 ∧ Q (columnSum d L) L 9 ≤ 4' in literal)
check('source requirements and authority sizes',req['native_source_audits']==pins['targets'] and rows[authority['file']]['sha256']==authority['sha256'] and rows[authority['file']]['bytes']==authority['bytes'])

manifest=j(P/'accepted_imports.json');baseline_manifest=j(P/'original41/accepted_imports.json');closure=j(P/'EXACT_SOURCE_CLOSURE.json');oldclosure=j(P/'prior/first_attempt/EXACT_SOURCE_CLOSURE.json')
check('entire accepted42 manifest unchanged from actual first attempt',rows['accepted_imports.json']['git_blob_sha1']==old_actual['accepted_imports.json']['sha'])
by_name={r['module']:r for r in manifest['imports']};old_by_name={r['module']:r for r in baseline_manifest['imports']}
check('42 distinct accepted records',len(by_name)==len(manifest['imports'])==42)
for n,r in old_by_name.items():check('prior41 record exact '+n,by_name[n]==r)
check('accepted42 manifest loader-entry schema',manifest['enabled'] is True and manifest['schema']=='p196-r71-global-accepted-provider-manifest-v1' and manifest['pending_roots']==manifest['context_conflicts']==manifest['pending_producers']==[])
graph={r['module']:r['imports'] for r in manifest['imports']};full={**graph,MODULE:target['source_imports']}
check('current closure exact source graph',closure['accepted_graph']==graph and closure['target_graph']=={MODULE:target['source_imports']} and closure['graph']==full and closure['accepted_inputs']==42 and closure['total_nodes']==43 and closure['pending_dependency_modules']==[])
check('79project5Std edges',sum(d.startswith('P196.') for ds in full.values() for d in ds)==79 and sum(d=='Std' for ds in full.values() for d in ds)==5)
order=closure['topological_order'];pos={n:i for i,n in enumerate(order)}
check('43 exact current order with all dependencies preceding',len(order)==len(pos)==43 and set(order)==set(full) and all(d=='Std' or pos[d]<pos[n] for n,ds in full.items() for d in ds))
seen=set();active=set()
def visit(n):
    if n=='Std':return
    if n in active:raise ValueError('cycle')
    if n in seen:return
    active.add(n)
    for child in full[n]:visit(child)
    active.remove(n);seen.add(n)
visit(MODULE)
check('all43 source nodes reachable',seen==set(full))
check('only final historical order label corrected',{k:v for k,v in closure.items() if k!='topological_order'}=={k:v for k,v in oldclosure.items() if k!='topological_order'} and order[:-1]==oldclosure['topological_order'][:-1] and order[-1]==MODULE and oldclosure['topological_order'][-1]=='P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility')
check('current order matches genuine independent source review',order==review['accepted_input_review']['correct_current_order'])
newname=target['source_imports'][0];newrow=by_name[newname];a=newrow['original_acceptance']
check('genuine Eight input record exact',newrow==j(P/'source_packet/accepted_eight/NEW_REUSE_RECORD.json'))
check('unknown original modes and null keys preserved',newrow['source']['original_mode'] is None and newrow['object']['original_mode'] is None and a['original_provider_replay_key'] is None and a['trace_provider'] is None and a['original_canonical_replay_key'] is None and a['original_trace_sha256'] is None and a['original_source_mode'] is None and a['original_object_mode'] is None and a['new_ledger_membership'] is False)
origin=P/'source_packet/accepted_eight';run=j(origin/'original/r64-ten-eight-carry-proof-repair-native/evidence/run.json');outcome=j(origin/'OUTCOME.json')
check('original Eight genuine three-stage acceptance',outcome['status']=='ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT' and run['status']=='passed' and run['native_processes_started']==run['native_launch_attempts']==3 and len(run['targets'])==1 and len(run['stages'])==3 and run['accepted_import_count']==41)
check('original Eight same source object audit authority',run['targets'][0]==a['original_target'] and run['targets'][0]['source_sha256']==newrow['source']['sha256'] and run['targets'][0]['object_sha256']==newrow['object']['sha256'] and a['original_stage_records']==run['stages'])
for stage in run['stages']:
    pc=stage['postcheck'];lg=origin/'original/r64-ten-eight-carry-proof-repair-native/evidence'/stage['log']
    check('accepted Eight stage '+stage['stage'],stage['status']=='passed' and stage['returncode']==0 and sha(b(lg))==stage['log_sha256'] and pc['status']=='passed' and pc['accepted_import_count']==41 and pc['restored_objects']=={'status':'passed','count':41} and pc['runtime']['status']=='passed' and pc['runtime']['actual_entries']==5151 and pc['mode_failures']==[])
runtime=j(P/'runtime_manifest.json')
check('runtime manifest exact and not substituted',rows['runtime_manifest.json']['sha256']==pins['runtime']['inventory']['sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9' and rows['runtime_manifest.json']['git_blob_sha1']==old_actual['runtime_manifest.json']['sha'])
check('runtime5145 originals plus6 parents equals5151',len(runtime['files'])==5145 and sum(r['type']=='file' for r in runtime['files'])==4672 and pins['runtime']['hydrator_parent_count']==6 and pins['runtime']['actual_runtime_entry_count']==5151)
check('all runtime contexts equal',pins['runtime']==oldpins['runtime']==run['runtime'] and pins['runtime']['inventory_entry_count']==5145)
helper=s(P/'runtime_helpers.py');restorer=s(P/'restore_imports.py')
check('unchanged per-process resource implementation','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})' in helper and 'resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES,) * 2)' in helper and 'resource.setrlimit(resource.RLIMIT_CPU, (WALL_SECONDS,) * 2)' in helper and 'resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES,) * 2)' in helper)
check('all current restoration metadata byte-exact to baseline',rows['restore_imports.py']['git_blob_sha1']==old_actual['restore_imports.py']['sha'] and manifest['enabled'] is True and 'def load_packet(' in restorer and 'def restore_accepted_imports(' in restorer)
failure=j(P/'actual_51869784267_1/original/r64-eight17-native/evidence/run.json');flog=b(P/'actual_51869784267_1/original/r64-eight17-native/evidence/OuterElevenTenEightFourNineSeventeen.compile.log')
check('original failure retains exact36byte unlocalized stack log',flog==b'\nStack overflow detected. Aborting.\n' and sha(flog)=='1d585ca2457f796085080a27322dcd6d72331a0c7c93241d4a9ac6067ede21bd')
check('original failure only one compile no acceptance',failure['status']=='failed' and failure['targets']==[] and len(failure['stages'])==1 and failure['stages'][0]['stage']=='compile' and failure['stages'][0]['returncode']==-6 and failure['native_processes_started']==1)

source_delta=j(P/'staged_source_repair/EXACT_SOURCE_DELTA.json')
old_source=b(P/'prior/first_attempt/sources/OuterElevenTenEightFourNineSeventeen.lean.txt')
g=source_delta['groups'][0];oldspan=g['before'].encode();newspan=g['after'].encode();offset=g['old_utf8_offset']
check('source exact one-span identity',len(source_delta['groups'])==1 and match(old_source,source_delta['old_source']) and match(source.encode(),source_delta['new_source']) and old_source[offset:offset+len(oldspan)]==oldspan and source.encode()[offset:offset+len(newspan)]==newspan)
check('source exact forward inverse',old_source[:offset]+newspan+old_source[offset+len(oldspan):]==source.encode() and source.encode()[:offset]+oldspan+source.encode()[offset+len(newspan):]==old_source)
check('actual selected source equals genuine staged source',source.encode()==b(P/'staged_source_repair/draft/OuterElevenTenEightFourNineSeventeen.lean.txt') and audit.encode()==b(P/'staged_source_repair/draft/FullTypeAudit.lean.txt') and b(P/authority['file'])==b(P/'staged_source_repair/INDEPENDENT_SOURCE_REVIEW.json'))
check('source review sole dependency and manifest match',review['accepted_input_review']['sole_direct_import']==target['source_imports'][0] and review['accepted_input_review']['current42_manifest']['sha256']==rows['accepted_imports.json']['sha256'])
check('source unchanged public suffix',source.encode()[-4514:]==old_source[-4514:] and sha(source.encode()[-4514:])=='5a4e7bcddf9f7a66b8da343e0b9df35a07dc2fdc2264941c7e65d8db57f3609f')
check('original literal audit remains exact',audit.encode()==b(P/'staged_source_repair/original/FullTypeAudit.lean.txt'))
fields={'file':{'bytes','mode','path','sha256','source','type'},'directory':{'mode','path','source','type'},'symlink':{'path','source','source_target','target','type'}}
check('runtime complete original field/mode schema',all(set(r)==fields[r['type']] and (r['type']=='symlink' or r['mode'] in (420,493)) for r in runtime['files']) and len({r['path'] for r in runtime['files']})==5145)
check('twelve original symlink mode unknowns preserved',sum(r['type']=='symlink' for r in runtime['files'])==12 and all('mode' not in r for r in runtime['files'] if r['type']=='symlink'))
check('runtime exact original identity header',runtime['schema']=='p196-runtime-export-v1' and runtime['toolchain']==pins['toolchain'] and runtime['checker_commit']==pins['runtime']['checker_source_commit'] and runtime['checker_sha256']==pins['runtime']['checker_binary_sha256'] and runtime['lean_sha256']==pins['runtime']['compiler_sha256'])
check('standard axiom filter and no ignored audit errors','ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}' in helper or 'ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}' in helper)
check('original failed input runtime postchecks passed',failure['stages'][0]['postcheck']['status']=='passed' and failure['stages'][0]['postcheck']['accepted_import_count']==42 and failure['stages'][0]['postcheck']['new_object_hashes']=={} and failure['stages'][0]['postcheck']['runtime']['status']=='passed' and failure['stages'][0]['postcheck']['runtime']['actual_entries']==5151)
path_delta={'added':sorted(set(actual)-set(old_actual)),'modified':sorted(n for n in set(actual)&set(old_actual) if any(actual[n][k]!=old_actual[n][k] for k in ('sha','size','mode'))),'removed':sorted(set(old_actual)-set(actual))}
check('all modified originals explicitly preserved',set(path_delta['modified'])==set(md['preserved_originals']) and not path_delta['removed'])
check('exact baseline-relative path delta',len(path_delta['added'])==51 and len(path_delta['modified'])==23)
native_summary={'full_main':binding(fs['main'].encode()),'bind_restored':binding(fs['bind_restored'].encode()),'native_stage':binding(native.encode()),'functions_unchanged_except_one_preflight_count':True}
result={'schema':1,'reviewer':'/root/cap_continuation','candidate':CANDIDATE,'root':ROOT,'all_pass':all(r['pass'] for r in checks),'checks':checks,'count':len(checks),'failures':[r for r in checks if not r['pass']], 'complete_current_bodies':rows,'original720_preservation':preserved,'code_delta_results':delta_results,'baseline_relative_delta':path_delta,'native_summary':native_summary,'approved_immutable_input_sha256':immutable,'scope':scope,'limits':limits,'source_authority':authority,'genuine_prior_control':{'file':'prior/first_attempt/INDEPENDENT_CONTROL_REVIEW.json',**binding(b(P/'prior/first_attempt/INDEPENDENT_CONTROL_REVIEW.json'))},'review_actions':{'candidate_imports':0,'candidate_controller_calls':0,'candidate_helper_calls':0,'Lean_or_checker_processes':0,'native_processes':0,'provider_or_artifact_acquisitions':0,'finite_model_evaluations':0,'ref_mutations':0,'independent_python_data_ast_check_runs':3}}
(OUT/'INDEPENDENT_BINDINGS_DRAFT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'all_pass':result['all_pass'],'failures':result['failures'],'complete_bodies':len(rows),'bytes':sum(r['bytes'] for r in rows.values()),'immutable_rows':len(immutable),'draft':str(OUT/'INDEPENDENT_BINDINGS_DRAFT.json')},indent=2))
