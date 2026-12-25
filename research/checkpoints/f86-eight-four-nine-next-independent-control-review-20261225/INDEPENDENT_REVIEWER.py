from pathlib import Path
import ast, copy, hashlib, json, re, stat, sys, textwrap
W=Path('/home/agent/uniform_review_eight49_0001')
P=Path('/home/agent/root_eight49_gate_correction/packet')
OLD=Path('/home/agent/root_eight49_gate_preparation/packet')
checks=[]; records={}; parsed={}
def ck(label,ok,detail=None):
 r={'check':label,'passed':bool(ok)}
 if detail is not None:r['detail']=detail
 checks.append(r)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b,kind='blob'):return hashlib.sha1(kind.encode()+b' '+str(len(b)).encode()+b'\0'+b).hexdigest()
def pairs(ps):
 d={}
 for k,v in ps:
  if k in d:raise ValueError('Duplicate key '+k)
  d[k]=v
 return d
def obj(n):
 if n not in parsed:parsed[n]=json.loads((P/n).read_bytes(),object_pairs_hook=pairs)
 return parsed[n]
def txt(n):return (P/n).read_text()
def bind(b):return {'bytes':len(b),'sha256':sha(b),'git_blob':git(b),'mode':'100644'}
def tree_hash(rows):
 root={}
 for path,r in rows.items():
  at=root;parts=path.split('/')
  for name in parts[:-1]:at=at.setdefault(name,{})
  at[parts[-1]]=r
 def rec(d):
  items=[(n,'git_blob' not in r,r.get('mode','40000'),r['git_blob'] if 'git_blob' in r else rec(r)) for n,r in d.items()]
  items.sort(key=lambda r:(r[0]+('/' if r[1] else '')).encode())
  b=b''.join(mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(h) for name,_,mode,h in items)
  return git(b,'tree')
 return rec(root)
for f in sorted(P.rglob('*')):
 if f.is_symlink():ck('no linked entry '+str(f.relative_to(P)),False);continue
 if not f.is_file():continue
 n=f.relative_to(P).as_posix();records[n]=bind(f.read_bytes())
 ck('regular mode '+n,stat.S_IMODE(f.stat().st_mode)==0o644)
 if n.endswith('.json'):
  try:obj(n);ok=True
  except Exception as e:ok=False
  ck('strict JSON '+n,ok)
R=json.loads((W/'FINAL_REMOTE_IDENTITY.json').read_text())
remote={r['path']:r for r in R['packet_tree']['tree'] if r['type']=='blob'}
ck('exact702 paths',len(records)==702 and set(records)==set(remote))
for n,r in records.items():
 v=remote.get(n,{})
 ck('all bytes Git mode '+n,(r['git_blob'],r['bytes'],r['mode'])==(v.get('sha'),v.get('size'),v.get('mode')))
ck('whole packet Merkle hash',tree_hash(records)==R['packet_tree']['sha'])
ck('final exact parent',len(R['candidate']['parents'])==1 and R['candidate']['parents'][0]['sha']=='f59eab9ffe783f0b462539f657f547d155ac61ea')
pins=obj('gate_pins.json');req=obj('CONTROL_REVIEW_REQUIREMENTS.json')
ck('exact701 operative pins',len(pins['files'])==701 and set(pins['files'])==set(records)-{'gate_pins.json'})
for n,h in pins['files'].items():ck('operative pin '+n,records[n]['sha256']==h)
for name in ['SOURCE_MANIFEST.json','BODY_BINDINGS.json']:
 d=obj(name);exc=d['excluded_recursive_metadata']
 ck('map exclusions '+name,set(exc)=={'gate_pins.json','SOURCE_MANIFEST.json','BODY_BINDINGS.json'})
 ck('map completeness '+name,set(d['files'])==set(records)-set(exc))
 for n,r in d['files'].items():ck('full map '+name+' '+n,r==records[n])
 if 'file_count' in d:ck('map count '+name,d['file_count']==len(d['files']))
base={r['path']:r for r in json.loads((W/'BASELINE_TREE.json').read_text())['tree'] if r['type']=='blob'}
bp=obj('BASELINE_PRESERVATION.json')
ck('actual591 baseline',len(base)==bp['body_count']==len(bp['rows'])==591 and {r['original_file'] for r in bp['rows']}==set(base))
for r in bp['rows']:
 n=r['original_file'];d=r['preserved_file'];v=base[n]
 ck('baseline actual Git '+n,(r['git_blob'],r['bytes'],r['mode'])==(v['sha'],v['size'],v['mode']))
 ck('baseline exact preservation '+n,records[d]=={k:r[k] for k in ['bytes','sha256','git_blob','mode']})
src={r['path']:r for r in json.loads((W/'SOURCE_TREE.json').read_text())['tree'] if r['type']=='blob'}
ck('genuine85 source packet',len(src)==85)
for n,r in src.items():
 v=records['current_source_packet/'+n]
 ck('genuine source/review full bytes '+n,(v['git_blob'],v['bytes'],v['mode'])==(r['sha'],r['size'],r['mode']))
ctrl=txt('run_gate.py');prior=txt('prior_accepted42/run_gate.py');wf=txt('WORKFLOW.yml');oldwf=txt('prior_accepted42/WORKFLOW.yml')
for name,old,new in [('CONTROLLER_DELTA.json',prior,ctrl),('WORKFLOW_DELTA.json',oldwf,wf)]:
 d=obj(name);s=old
 ck('delta baseline '+name,d['baseline']==bind(old.encode()))
 ck('delta current '+name,d['current']==bind(new.encode()))
 for i,g in enumerate(d['groups']):
  ck('forward occurrence '+name+str(i),s.count(g['old'])==g.get('occurrences',1));s=s.replace(g['old'],g['new'])
 ck('complete forward '+name,s==new)
 for i,g in reversed(list(enumerate(d['groups']))):
  ck('inverse occurrence '+name+str(i),s.count(g['new'])==g.get('occurrences',1));s=s.replace(g['new'],g['old'])
 ck('complete inverse '+name,s==old)
ck('8 and6 exact groups',len(obj('CONTROLLER_DELTA.json')['groups'])==8 and len(obj('WORKFLOW_DELTA.json')['groups'])==6)
op=obj('prior_accepted42/gate_pins.json');cd=obj('CONFIG_DELTA.json')
x={k:v for k,v in op.items() if k!='files'};y={k:v for k,v in pins.items() if k!='files'}
changed={k for k in set(x)|set(y) if x.get(k)!=y.get(k) or (k in x)!=(k in y)}
ck('nine complete config differences',len(cd['changes'])==9 and changed=={r['key'] for r in cd['changes']})
for r in cd['changes']:
 k=r['key'];ck('config exact old '+k,(k in x)==r['old_present'] and x.get(k)==r['old']);ck('config exact new '+k,(k in y)==r['new_present'] and y.get(k)==r['new'])
 if r['new_present']:x[k]=r['new']
 else:x.pop(k,None)
ck('config whole forward',x==y)
for r in reversed(cd['changes']):
 if r['old_present']:x[r['key']]=r['old']
 else:x.pop(r['key'],None)
ck('config whole inverse',x=={k:v for k,v in op.items() if k!='files'})

def funcs(s):
 t=ast.parse(s);ls=s.splitlines(keepends=True)
 return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in t.body if isinstance(n,ast.FunctionDef)}
fs,ofs=funcs(ctrl),funcs(prior)
ck('same function inventory',set(fs)==set(ofs))
for n in fs:ck('unchanged function or declared preflight '+n,n=='preflight' or fs[n]==ofs[n])
ck('only preflight function differs',{n for n in fs if fs[n]!=ofs[n]}=={'preflight'})
native=ctrl[ctrl.index('        def stage('):ctrl.index('        need(len(record["targets"])')]
oldnative=prior[prior.index('        def stage('):prior.index('        need(len(record["targets"])')]
ck('exact3921 native implementation',len(native.encode())==3921 and sha(native.encode())=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4' and native==oldnative)
for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','accepted_imports.json','runtime_manifest.json','ACCEPTED42_HANDOFF.json']:
 ck('unchanged accepted baseline '+n,records[n]['git_blob']==base[n]['sha'])
 if n.endswith('.py'):ck('parse only '+n,isinstance(ast.parse(txt(n)),ast.Module))
C={}
for n in ast.parse(ctrl).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
  try:C[n.targets[0].id]=ast.literal_eval(n.value)
  except (ValueError,TypeError):pass
ck('disabled exact42 scope',pins['enabled'] is False and pins['new_scope']==C['SCOPE']==req['approved_scope']=={'accepted_inputs':42,'new_modules':1,'new_endpoints':1,'native_stages':3})
ck('exact process resource bounds',pins['limits']==C['LIMITS']==req['approved_limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864})
ck('four code contract',req['approved_code_sha256']=={n:records[n]['sha256'] for n in C['CODE']})
ck('three exact helper constants',C['EXACT_HELPERS']=={n:records[n]['sha256'] for n in C['CODE'] if n!='run_gate.py'})
ck('workflow and handoff contracts',req['approved_workflow_sha256']==records['WORKFLOW.yml']['sha256'] and req['approved_input_handoff_sha256']==records['ACCEPTED42_HANDOFF.json']['sha256'])
ck('source target constants',list(C['EXACT_TARGETS'])==[(r['module'],r['source_sha256'],r['audit_sha256']) for r in pins['targets']] and req['native_source_audits']==pins['targets'])
ck('genuine source authority constants',C['EXACT_SOURCE_AUTHORITIES']==pins['source_authorities']==req['genuine_source_authorities']==obj('SOURCE_AUTHORITIES.json')['authorities'])
ck('required approval status',req['required_status']=='PASS_EIGHT_FOUR_NINE_NEXT42_SOURCE_CONTROL_REVIEW_INACTIVE' and req['required_status'] in fs['preflight'])
ck('honest current pending review',obj('INDEPENDENT_CONTROL_REVIEW.json')=={'schema':1,'status':'PENDING_GENUINE_INDEPENDENT_CONTROL_REVIEW','author_is_not_approver':True,'native_execution_authorized':False})
ck('exact two-key review descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':records['INDEPENDENT_CONTROL_REVIEW.json']['sha256']})
ck('strict full immutable map required','review.get("approved_immutable_input_sha256") == immutable' in fs['preflight'] and 'if name != "INDEPENDENT_CONTROL_REVIEW.json"' in fs['preflight'])
ck('restored whole-root failure propagation','if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"' in fs['main'])
ck('all modes failure propagation','if result["mode_failures"]:\n            result["status"] = "failed"' in fs['main'])
ck('full runtime failure propagation','if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"' in fs['main'])
ck('exception makes overall failed','record["status"], record["failure"] = "failed", str(exc)' in fs['main'])
ck('disabled before any preflight',fs['main'].index('return 2')<fs['main'].index('preflight(packet, pins)'))
ck('check branch before restore',fs['main'].index('return 0')<fs['main'].index('restore.restore_accepted_imports('))
stage_calls=[n for n in ast.walk(ast.parse(ctrl)) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='stage']
ck('three staged new commands',len(stage_calls)==3 and '"official_replay", [str(checker), name]' in native and '"imported_audit", [str(compiler), *flags' in native)
ck('unchanged explicit native flags',all(v in native for v in ['"-j1"','"-s65536"','"-DElab.async=false"','"-DwarningAsError=true"','"-DautoImplicit=false"']))
claim=obj('ACTUAL_NATIVE_CLAIM.json')['task']
ck('genuine identical frozen task body',claim==req['current_task_snapshot']==obj('SCOPE.json')['claim']==obj('READINESS_AND_FINALIZATION.json')['claim_issuance'])
ck('owned positive fence1 snapshot',claim['taskId']==C['TASK']==obj('SCOPE.json')['task'] and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['fence']==pins['native_task_fence']==1 and claim['status']=='active' and claim['resultEventId'] is None and claim['expiresAt']-claim['updatedAt']==900000)
ck('strict fence equality in preflight','claim["fence"] == pins.get("native_task_fence")' in fs['preflight'] and 'claim.get("owner") == "bowen"' in fs['preflight'])
ck('three exact route literals',pins['proposed_branch']==C['BRANCH'] and f'branches: [{C["BRANCH"]}]' in wf and "'refs/heads/"+C['BRANCH']+"'" in wf and "live=Path('"+pins['proposed_workflow']+"')" in wf)
ck('read-only permissions and90min','contents: read\n  actions: read' in wf and 'timeout-minutes: 90' in wf and 'cancel-in-progress: false' in wf)
ck('single metadata check plus native invocation',wf.count('" --check')==1 and wf.count('native-controller.log" 2>&1')==1)
ck('preserve and upload always',wf.count('if: always()')==2 and 'if-no-files-found: error' in wf)
ck('original archive sealed before projection',wf.index("with zipfile.ZipFile(out,'w'")<wf.index("with zipfile.ZipFile(out,'r')"))
blocks=re.findall(r"python3 - <<'PY'\n(.*?)\n          PY",wf,re.S)
ck('three inline Python blocks',len(blocks)==3)
for i,b in enumerate(blocks):
 try:ast.parse(textwrap.dedent(b));ok=True
 except SyntaxError:ok=False
 ck('parse only workflow block '+str(i),ok)
transport=textwrap.dedent(blocks[-1]);targets=None
for n in ast.walk(ast.parse(transport)):
 if isinstance(n,ast.Assign) and any(isinstance(a,ast.Name) and a.id=='text_targets' for a in n.targets):targets=ast.literal_eval(n.value)
ck('exact nine transport members',isinstance(targets,dict) and len(targets)==9)
ck('finite byte transport guards','total>16*1024*1024' in transport and '24576' in transport and 'zlib.crc32(raw)' in transport and 'hashlib.sha256(raw)' in transport)
ck('transport partial status truthful',"'native_acceptance_claimed':False" in transport and "'projected_partial_objects_are_not_accepted':True" in transport and "'kind':'projection_error'" in transport)
ck('no accepted objects exported',"path.suffix=='.olean' and name not in allowed_objects" in transport and transport.count('allowed_objects={')==1)
ck('single specified new object','allowed_objects={"r64-eight-four-nine-next-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineNext.olean"}' in transport)

rawreview=(W/'GENUINE_SOURCE_REVIEW.json').read_bytes()
for t in pins['targets']:
 a=pins['source_authorities'][t['module']];r=obj(a['file']);s=txt(t['source_file']);audit=txt(t['audit_file'])
 ck('actual genuine source review byte match',rawreview==(P/a['file']).read_bytes() and len(rawreview)==a['bytes'] and sha(rawreview)==a['sha256'])
 ck('genuine review status identity',r['schema']==1 and r['status']=='PASS_UNCOMPILED' and r['candidate']['commit']==a['candidate_commit'] and r['endpoint']==t['endpoints'][0] and r['original_public_binders']==17 and r['original_telescope_premises']==14 and r['native_processes_started']==r['old_compiles']==r['old_replays']==0)
 ck('actual review scope graph schema',r['exact_source_scope']=={'accepted_inputs':42,'new_modules':1,'endpoints':1} and r['accepted_graph']=={'nodes':43,'project_edges':79,'standard_edges':5,'sole_direct_import':'P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation'})
 for role in ['source','audit']:
  v=records[t[role+'_file']];ck('exact reviewed '+role,r[role]['sha256']==t[role+'_sha256']==v['sha256'] and r[role]['bytes']==t[role+'_bytes']==v['bytes'] and r[role]['git_blob']==v['git_blob'])
 marker='theorem '+t['endpoints'][0].rsplit('.',1)[1]
 ck('unique source audit declarations',s.count(marker)==1 and audit.count('\nexample\n')==1)
 literal=s.split(marker,1)[1].split(' := by',1)[0];aliteral=audit.split('\nexample',1)[1].split(' :=',1)[0];e=obj('ENDPOINTS.json')['endpoints'][0]
 ck('literal source entire exact',literal==e['literal_type']==r['literal_full_public_type'] and sha(literal.encode())==e['literal_type_sha256']==r['literal_type_sha256'])
 ck('literal audit entire exact',aliteral==e['audit_literal_type']==r['literal_imported_example_type'] and sha(aliteral.encode())==e['audit_literal_type_sha256'])
 ck('one leading newline difference only',literal=='\n'+aliteral)
 telescope=literal.split(' :\n    columnSum',1)[0]
 ck('exact original17 and14',len(re.findall(r'\((\w+)\s*:',telescope))==17 and e['original_binders']==17 and e['original_premises']==14)
 ck('audit full exact endpoint',re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==t['endpoints'] and 't ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree' in audit)
 for role,suffix in [('source','/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineNext.lean'),('audit','/lean/Audits/OuterElevenTenEightFourNineNext.lean')]:
  ck('workflow exact projected '+role,targets['r64-eight-four-nine-next-native'+suffix]=={'bytes':t[role+'_bytes'],'sha256':t[role+'_sha256']})

manifest=obj('accepted_imports.json');om=obj('original41/accepted_imports.json')
ck('operative exact loader schema',manifest['schema']=='p196-r71-global-accepted-provider-manifest-v1' and manifest['enabled'] is True and manifest['pending_roots']==manifest['pending_producers']==manifest['context_conflicts']==[])
ck('exact42 closure descriptor',pins['closure']==req['operative_closure_spec']=={'file':'accepted_imports.json','sha256':records['accepted_imports.json']['sha256'],'expected_import_count':42})
ck('exact accepted42 original manifest',records['accepted_imports.json']['sha256']=='574e01385ba49752a9afb45d2289536c95af81090bfda93bb25be71cff2ad5bb')
rows={r['module']:r for r in manifest['imports']};oldrows={r['module']:r for r in om['imports']}
ck('42 unique and41 verbatim',len(rows)==len(manifest['imports'])==42 and len(oldrows)==41 and all(rows[n]==r for n,r in oldrows.items()))
ck('all old provider maps identical',manifest['providers']==om['providers'])
graph={n:r['imports'] for n,r in rows.items()};tg={t['module']:t['source_imports'] for t in pins['targets']};full={**graph,**tg};cl=obj('EXACT_SOURCE_CLOSURE.json')
ck('full43 node graph exact',len(full)==43 and cl['graph']==full and cl['accepted_graph']==graph and cl['target_graph']==tg)
ck('79 project and5 Std edges',sum(d.startswith('P196.') for ds in full.values() for d in ds)==79 and sum(d=='Std' for ds in full.values() for d in ds)==5)
seen=set();active=set()
def visit(n):
 if n=='Std':return
 if n in active:raise ValueError('cycle '+n)
 if n in seen:return
 if n not in full:raise ValueError('missing '+n)
 active.add(n)
 for d in full[n]:visit(d)
 active.remove(n);seen.add(n)
try:
 for n in tg:visit(n)
 ok=seen==set(full)
except ValueError:ok=False
ck('closed acyclic complete reachable closure',ok)
ck('one exact accepted direct root',manifest['accepted_roots']==cl['direct_imports']==list(dict.fromkeys(d for ds in tg.values() for d in ds))==['P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation'])
for n,r in rows.items():
 f='source_packet/reference/accepted_sources/'+n.replace('.','/')+'.lean.txt'
 ck('full accepted source binding '+n,records.get(f,{}).get('sha256')==r['source']['sha256'] and records.get(f,{}).get('bytes')==r['source']['bytes'])
 imports=re.findall(r'(?m)^import\s+([^\n]+)$',txt(f))
 ck('all declared actual imports '+n,[x for line in imports for x in line.split()]==r['imports'])
 ck('complete original acceptance '+n,isinstance(r['original_acceptance'],dict) and bool(r['original_acceptance']))
 for role in ['source','object']:
  v=r[role]
  ck('exact immutable product metadata '+n+' '+role,type(v['bytes']) is int and v['bytes']>0 and re.fullmatch('[0-9a-f]{64}',v['sha256']) is not None)
  ck('supported original provider '+n+' '+role,v['kind'] in {'repository_file','archive_member','nested_archive','artifact'})
  if v['kind']=='repository_file':ck('immutable Git provider '+n+' '+role,v['repository']=='taco-jpg/p196-algorithm' and re.fullmatch('[0-9a-f]{40}',v['commit']) is not None and '..' not in Path(v['path']).parts and not Path(v['path']).is_absolute())
  if v['kind']=='archive_member':ck('exact archive provider '+n+' '+role,v['archive'] in manifest['providers'] and '..' not in Path(v['member']).parts and not Path(v['member']).is_absolute())
newname='P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation';nr=rows[newname];au=nr['original_acceptance']
ck('only one accepted Eight addition',set(rows)-set(oldrows)=={newname})
ck('accepted Eight exact source/object',nr['source']['sha256']=='e33b2d7d4cdda96b29498a681d1adcdbc92109eb3e8e51d712e18037ada71081' and nr['object']['sha256']=='758b1f41873576c87ec7b6ea5adf21c9381d2b6dd2f0022f123308fafa7c6b2d' and nr['object']['bytes']==2805584 and nr['object']['git_blob']=='b37feee6ec1728aa0fdab22414eb35e4220c1165')
for role in ['source','object']:ck('actual published Eight provider '+role,nr[role]['kind']=='repository_file' and nr[role]['commit']=='af3220fe271042667bcbff42508af6da46e621b4' and nr[role]['original_mode'] is None)
ck('original mode trace and keys remain null',all(au[k] is None for k in ['original_provider_replay_key','trace_provider','original_canonical_replay_key','original_trace_sha256','original_source_mode','original_object_mode']))
ck('reuse adds no ledger credit',au['new_ledger_membership'] is False and au['current_reuse_only'] is True)
out=obj('source_packet/accepted_eight/OUTCOME.json');run=obj('source_packet/accepted_eight/original/r64-ten-eight-carry-proof-repair-native/evidence/run.json')
ck('genuine original three successful stages',out['status']=='ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT' and run['status']=='passed' and len(run['targets'])==1 and len(run['stages'])==3 and run['native_processes_started']==run['native_launch_attempts']==3)
ck('original accepted raw object match',run['targets'][0]['object_sha256']==nr['object']['sha256'] and run['targets'][0]['trace_sha256'] is None and run['targets'][0]['canonical_replay_key'] is None)
ck('original runtime compiler unknowns unchanged',run['original_compiler_binary_sha256'] is None and run['original_full_std_inventory'] is None and run['original_unknown_runtime_fields_preserved'] is True)
for st in run['stages']:
 log='source_packet/accepted_eight/original/r64-ten-eight-carry-proof-repair-native/evidence/'+st['log'];pc=st['postcheck']
 ck('actual successful preserved stage '+st['stage'],st['returncode']==0 and st['status']=='passed' and records[log]['sha256']==st['log_sha256'] and pc['status']=='passed' and pc['restored_objects']=={'status':'passed','count':41} and pc['runtime']['status']=='passed' and pc['runtime']['actual_entries']==5151)
ck('same exact runtime manifest',records['runtime_manifest.json']['sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9' and pins['runtime']==op['runtime']==obj('original41/gate_pins.json')['runtime'])
runtime=obj('runtime_manifest.json');rr=runtime['files'];counts={k:sum(r['type']==k for r in rr) for k in ['file','directory','symlink']}
ck('5145 records plus6 physical parents',len(rr)==len({r['path'] for r in rr})==5145 and counts=={'file':4672,'directory':461,'symlink':12})
canonical=json.dumps({r['path']:r for r in rr},sort_keys=True,separators=(',',':')).encode()
ck('exact runtime record identity',sha(canonical)=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229')

cor=obj('AUTHOR_CORRECTION.json');oldprojection=json.loads((OLD/'ORIGINAL_BYTE_PROJECTION.json').read_text());projection=obj('ORIGINAL_BYTE_PROJECTION.json')
x=copy.deepcopy(oldprojection)
for r in cor['changes']:
 at=x
 for k in r['path'][:-1]:at=at[k]
 ck('exact original blocker '+'.'.join(r['path']),at[r['path'][-1]]==r['old']);at[r['path'][-1]]=r['new']
ck('three-field projection correction only',len(cor['changes'])==3 and x==projection)
for r in reversed(cor['changes']):
 at=x
 for k in r['path'][:-1]:at=at[k]
 at[r['path'][-1]]=r['old']
ck('projection exact inverse',x==oldprojection)
ck('current descriptive workflow identity',projection['workflow_sha256']==records['WORKFLOW.yml']['sha256'])
ck('current descriptive source identity',projection['new_source']==records[pins['targets'][0]['source_file']])
ck('current descriptive audit identity',projection['new_audit']==records[pins['targets'][0]['audit_file']])
oldrecords={f.relative_to(OLD).as_posix():bind(f.read_bytes()) for f in OLD.rglob('*') if f.is_file()}
changed={n for n in set(oldrecords)&set(records) if oldrecords[n]!=records[n]}
ck('exact correction702 delta',set(records)-set(oldrecords)=={'AUTHOR_CORRECTION.json'} and not set(oldrecords)-set(records) and changed=={'ORIGINAL_BYTE_PROJECTION.json','BODY_BINDINGS.json','SOURCE_MANIFEST.json','gate_pins.json'})
oldpins=json.loads((OLD/'gate_pins.json').read_text())
ck('correction leaves all nonfile pins identical',{k:v for k,v in pins.items() if k!='files'}=={k:v for k,v in oldpins.items() if k!='files'})
ck('actual Git compare exact correction',R['compare']['ahead_by']==1 and R['compare']['behind_by']==0 and {f['filename'].split('/')[-1]:f['status'] for f in R['compare']['files']}=={'AUTHOR_CORRECTION.json':'added','BODY_BINDINGS.json':'modified','ORIGINAL_BYTE_PROJECTION.json':'modified','SOURCE_MANIFEST.json':'modified','gate_pins.json':'modified'})
anc=json.loads((W/'REMOTE_ANCESTRY.json').read_text())
ck('original whole repository additive scope',anc['independent_delta']=={'root':{'added':[],'deleted':[],'modified':['research']},'research':{'added':[],'deleted':[],'modified':['checkpoints']},'checkpoints':{'added':['f86-eight-four-nine-next-native-20261225'],'deleted':[],'modified':[]}})
failed=[r for r in checks if not r['passed']]
result={'schema':1,'status':'PASS_STATIC_CHECKS' if not failed else 'STATIC_CHECK_FAILURE','candidate_commit':R['candidate']['sha'],'candidate_tree':R['candidate']['tree']['sha'],'packet_tree':R['packet_tree']['sha'],'actual_files':len(records),'actual_bytes':sum(r['bytes'] for r in records.values()),'checks':checks,'failed':failed,'records':records,'reviewer_authored_checker_only':True,'controller_or_helper_imports':0,'controlled_code_execution':False,'native_processes':0,'provider_requests':0,'artifact_acquisitions':0,'ref_mutations':0}
(W/'STATIC_REVIEW.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':result['status'],'files':len(records),'bytes':result['actual_bytes'],'checks':len(checks),'failed':failed},indent=2))
