from pathlib import Path
import ast,hashlib,json,re,textwrap
P=Path('/home/agent/uniform_eight17_gate_0001/packet')
A=Path('/workspace/scratch/f86b97150128/root_eight42_activation')
O=Path('/home/agent/root_eight17_control_review_0001')
M=json.loads((O/'ACTUAL_GIT_METADATA.json').read_text())
REMOTE=json.loads((O/'FULL_REMOTE_BODIES.json').read_text())
checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def info(b):return {'bytes':len(b),'sha256':sha(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def need(x,label):
 checks.append({'check':label,'passed':bool(x)})
 if not x:
  (O/'REVIEW_FAILURE.json').write_text(json.dumps({'label':label,'checks':checks},indent=2)+'\n')
  raise AssertionError(label)
def raw(n):return (P/n).read_bytes()
def txt(n):return raw(n).decode()
def obj(n):return json.loads(raw(n))
def treemap(t):return {r['path']:r for r in t['tree'] if r['type']=='blob'}
candidate='a931d6e8fe711c10b5340c4fa1ab7f93e1cb1b4e';parent='f00806547265a472da7a4e6b3b25af3879234c23';prefix='research/checkpoints/f86-eight17-native-20261225'
actual={}
for p in sorted(P.rglob('*')):
 need(not p.is_symlink(),'regular body path '+p.relative_to(P).as_posix())
 if p.is_file():actual[p.relative_to(P).as_posix()]=info(p.read_bytes())
tree=treemap(M['candidate_packet']);need(len(actual)==len(tree)==703 and set(actual)==set(tree) and not M['candidate_packet']['truncated'],'entire703 candidate file inventory')
for n,r in actual.items():
 t=tree[n];need((r['git_blob_sha1'],r['bytes'],r['mode'])==(t['sha'],t['size'],t['mode']),'actual Git identity '+n)
need(M['candidate_commit']['sha']==candidate and [p['sha'] for p in M['candidate_commit']['parents']]==[parent],'actual single parent commit')
for level in M['shallow_delta']:
 a={r['path']:(r['sha'],r['mode'],r['type']) for r in level['candidate_tree']['tree']};b={r['path']:(r['sha'],r['mode'],r['type']) for r in level['parent_tree']['tree']}
 need(not level['candidate_tree']['truncated'] and not level['parent_tree']['truncated'] and {n for n in set(a)|set(b) if a.get(n)!=b.get(n)}=={level['key']},'whole repository sole subtree change '+level['key'])
need('f86-eight17-native-20261225' not in b and a['f86-eight17-native-20261225'][0]==M['candidate_packet']['sha'],'sole new checkpoint; all active workflows unchanged')
remote=[]
for r in REMOTE:
 n=r['path'];need(r['content'].encode()==raw(n) and r['sha']==actual[n]['git_blob_sha1'],'fresh complete critical read '+n);remote.append({'path':n,**actual[n]})
need(len(remote)==22,'22 complete critical remote reads')
pins=obj('gate_pins.json');req=obj('CONTROL_REVIEW_REQUIREMENTS.json');scope={'accepted_inputs':42,'new_modules':1,'new_endpoints':1,'native_stages':3};limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
placeholder=obj('INDEPENDENT_CONTROL_REVIEW.json')
need(pins['enabled'] is False and len(pins['activation_blockers'])==2 and placeholder['status']=='PENDING_GENUINE_INDEPENDENT_CONTROL_REVIEW' and placeholder['author_is_not_approver'] is True and placeholder['native_execution_authorized'] is False,'disabled honest pending review')
need(pins['new_scope']==req['approved_scope']==scope and pins['limits']==req['approved_limits']==limits,'exact42/1/1/3 and limits')
need(len(pins['files'])==702 and set(pins['files'])==set(actual)-{'gate_pins.json'},'702 complete operative pins')
for n,h in pins['files'].items():need(h==actual[n]['sha256'],'operative file pin '+n)
approved={n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'}
need(len(approved)==701 and pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']},'701 immutable approvals and exact review descriptor')
need(pins['closure']==req['operative_closure_spec']=={'file':'accepted_imports.json','sha256':pins['files']['accepted_imports.json'],'expected_import_count':42},'exact complete closure descriptor')
for fn,count in [('BODY_BINDINGS.json',700),('SOURCE_MANIFEST.json',699)]:
 d=obj(fn);need(len(d['files'])==count and set(d['files'])==set(actual)-set(d['excluded_recursive_and_mutable_metadata']),'exact metadata coverage '+fn)
 for n,r in d['files'].items():need(r==actual[n],'full metadata file binding '+fn+' '+n)
oldtree=treemap(M['baseline_packet']);pres=obj('BASELINE_PRESERVATION.json')['rows']
need(len(oldtree)==len(pres)==591 and not M['baseline_packet']['truncated'] and {r['original_file'] for r in pres}==set(oldtree),'all591 original accepted baseline bodies')
for r in pres:
 n=r['original_file'];b=(A/n).read_bytes();v=info(b);t=oldtree[n]
 need((v['git_blob_sha1'],v['bytes'],v['mode'])==(t['sha'],t['size'],t['mode']) and raw(r['preserved_file'])==b and all(v[k]==r[k] for k in v),'complete baseline body recovery '+n)
for role,folder,count in [('original_source','eight17_original_source',80),('repaired_source_and_review','eight17_source_repair',7)]:
 tr=M[role]['tree'];old=treemap(tr);need(len(old)==count and not tr['truncated'],'complete source authority inventory '+role)
 for n,t in old.items():
  v=actual[folder+'/'+n];need((v['git_blob_sha1'],v['bytes'],v['mode'])==(t['sha'],t['size'],t['mode']),'actual source authority full body '+role+'/'+n)
oldpins=json.loads((A/'gate_pins.json').read_text());oldreview=json.loads((A/'INDEPENDENT_CONTROL_REVIEW.json').read_text())
need(oldpins['enabled'] is True and oldreview['status']=='PASS_EIGHT_NINTH_COMPATIBILITY42_SOURCE_CONTROL_REVIEW_INACTIVE' and oldreview['approved_immutable_input_sha256']=={n:h for n,h in oldpins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'},'genuine prior complete independent controls')
for n in ['accepted_imports.json','ACCEPTED42_HANDOFF.json','INTAKE42_INTERFACE.json','runtime_manifest.json','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py']:
 need(raw(n)==(A/n).read_bytes(),'unchanged entire accepted/runtime/helper authority '+n)
need(pins['runtime']==oldpins['runtime'] and pins['limits']==oldpins['limits'],'original runtime and limits exactly retained')
def substitutions(fn,current,count):
 d=obj(fn);before=(A/current).read_text();after=txt(current)
 need(txt(d['baseline_file'])==before and all(d['before'][k]==info(before.encode())[k] and d['after'][k]==info(after.encode())[k] for k in info(b'')),'literal delta whole byte bindings '+fn)
 need(len(d['groups'])==count,'exact group count '+fn);s=before
 for i,g in enumerate(d['groups']):
  need(s.count(g['before'])==g['count'],'forward group count '+fn+str(i));s=s.replace(g['before'],g['after'])
 need(s==after,'complete exact forward '+fn)
 for i,g in reversed(list(enumerate(d['groups']))):
  need(s.count(g['after'])==g['count'],'inverse group count '+fn+str(i));s=s.replace(g['after'],g['before'])
 need(s==before,'complete exact inverse '+fn)
 return before,after
old,new=substitutions('CONTROLLER_DELTA.json','run_gate.py',9);wold,wnew=substitutions('WORKFLOW_DELTA.json','WORKFLOW.yml',6)
def fns(s):
 ls=s.splitlines(True);return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
of,nf=fns(old),fns(new);need(of.keys()==nf.keys(),'same complete function inventory')
for n in of:
 if n not in ['preflight','main']:need(of[n]==nf[n],'entire unchanged function '+n)
disclosure=obj('CONTROLLER_DELTA.json')['groups'][-1]
need(of['main'].replace(disclosure['before'],disclosure['after'])==nf['main'] and of['main'].count(disclosure['before'])==1,'entire main exact except truthful acceptance description')
native=lambda s:s[s.index('        def stage('):s.index('        need(len(record["targets"])')]
need(native(old)==native(new) and len(native(new).encode())==3921 and sha(native(new).encode())=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4','exact3921 native loop and every ordered stage')
cfg=obj('CONFIG_DELTA.json');before={k:v for k,v in oldpins.items() if k!='files'};after={k:v for k,v in pins.items() if k!='files'};c=dict(before)
need(len(cfg['changes'])==9,'nine exact nonfiles config groups')
for g in cfg['changes']:
 k=g['key'];need((k in c)==g['before_present'] and c.get(k)==g['before'],'config forward precondition '+k)
 if g['after_present']:c[k]=g['after']
 else:c.pop(k,None)
need(c==after,'whole nonfiles config forward')
for g in reversed(cfg['changes']):
 k=g['key'];need((k in c)==g['after_present'] and c.get(k)==g['after'],'config inverse precondition '+k)
 if g['before_present']:c[k]=g['before']
 else:c.pop(k,None)
need(c==before,'whole nonfiles config inverse')
claim=obj('ACTUAL_NATIVE_CLAIM.json')['task'];need(claim['taskId']=='p196-r64-eight17-native-42-1-1' and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['fence']==pins['native_task_fence']==1 and claim['status']=='active' and claim['resultEventId'] is None and claim['expiresAt']-claim['updatedAt']==900000,'genuine frozen first-fence issuance; live renewal separate')
need('claim["fence"] == pins.get("native_task_fence")' in nf['preflight'] and 'claim["fence"] > 0' in nf['preflight'],'strict positive equal task fence guards retained')
target=pins['targets'][0];source=txt(target['source_file']);audit=txt(target['audit_file']);sr=obj('source_reviews/OuterElevenTenEightFourNineSeventeen.json')
need(len(pins['targets'])==1 and target['source_sha256']==sha(source.encode())=='e8d51f1a0a5180f3f4c5b6aec24185c895e8154dc2d7fd55a6600aa63e6e5510' and target['source_bytes']==len(source.encode())==28878 and target['audit_sha256']==sha(audit.encode())=='31bc34c3559bbe8aeee1f8a925f86cb71db6855a279cec148b9c1652a831a236' and target['audit_bytes']==len(audit.encode())==1775,'one exact repaired source and original full audit')
need(sr['status']=='PASS_UNCOMPILED' and sr['candidate']['commit']=='8ac02abd41657a995548ec490b2ba0f665c06f1c' and sr['original_public_binders']==17 and sr['original_telescope_premises']==14 and sr['source']['sha256']==target['source_sha256'] and sr['audit']['sha256']==target['audit_sha256'],'genuine source authority schema')
need(sr['exact_source_scope']=={'accepted_inputs':42,'pending_imports':0,'new_modules':1,'endpoints':1} and sr['accepted_input_review']['current42_manifest']['sha256']==pins['files']['accepted_imports.json'] and sr['static_verification']['checks']==512 and sr['static_verification']['all_pass'] is True and sr['static_verification']['source_compilation_performed'] is False and sr['limitations']['full_new_module_native_acceptance'] is False and sr['limitations']['exclusion_of_Q9_3'] is False,'actual full schema with truthful source-only and Q9=3 qualifications')
ep=target['endpoints'][0];literal=source.split('theorem '+ep.rsplit('.',1)[1],1)[1].split(' := by',1)[0];al=audit.split('\nexample',1)[1].split(' :=',1)[0];ends=obj('ENDPOINTS.json')['endpoints']
need(len(ends)==1 and ends[0]['endpoint']==sr['endpoint']==ep and ends[0]['literal_type']==literal==sr['literal_full_type']==al==ends[0]['audit_literal_type'] and literal.startswith('\n\n') and not literal.startswith('\n\n\n'),'entire source/audit/review literal type including two newlines')
need(ends[0]['literal_type_sha256']==sha(literal.encode()) and ends[0]['audit_literal_type_sha256']==sha(al.encode()) and ends[0]['original_binders']==17 and ends[0]['original_premises']==14 and ends[0]['predicate_expansion'] is None,'both full17/14 type digest bindings')
need(re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==[ep] and target['source_imports']==['P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation'] and target['audit_imports']==[target['module']],'only accepted EightContinuation imported and one full audit endpoint')
need(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac',source),'no admissions or alternative native execution')
manifest=obj('accepted_imports.json');graph={r['module']:r['imports'] for r in manifest['imports']};full={**graph,target['module']:target['source_imports']};seen=set();active=set()
def visit(n):
 if n=='Std':return
 need(n in full and n not in active,'closed acyclic graph '+n)
 if n in seen:return
 active.add(n)
 for d in full[n]:visit(d)
 active.remove(n);seen.add(n)
visit(target['module']);closure=obj('EXACT_SOURCE_CLOSURE.json')
need(len(graph)==42 and len(full)==43 and seen==set(full) and closure['graph']==full and sum(d.startswith('P196.') for ds in full.values() for d in ds)==79 and sum(d=='Std' for ds in full.values() for d in ds)==5,'exact43nodes79project5Std closure')
need(not manifest['pending_roots'] and not manifest['context_conflicts'] and not closure['pending_dependency_modules'],'no pending49 or other producer enters accepted closure')
rr=obj('runtime_manifest.json')['files'];by={r['path']:r for r in rr}
need(len(by)==len(rr)==5145 and {k:sum(r['type']==k for r in rr) for k in ['file','directory','symlink']}=={'file':4672,'directory':461,'symlink':12} and pins['runtime']['actual_runtime_entry_count']==5151,'complete frozen5151 runtime')
need(sha(json.dumps(by,sort_keys=True,separators=(',',':')).encode())=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229' and all('mode' not in r for r in rr if r['type']=='symlink'),'actual runtime identity and twelve honest historical unknown symlink modes')
need(req['approved_code_sha256']=={n:actual[n]['sha256'] for n in req['approved_code_sha256']} and len(req['approved_code_sha256'])==4 and req['approved_workflow_sha256']==actual['WORKFLOW.yml']['sha256'] and req['approved_input_handoff_sha256']==actual['ACCEPTED42_HANDOFF.json']['sha256'],'all current executable and input approval digests')
parts=[];ls=wnew.splitlines();i=0
while i<len(ls):
 if "<<'PY'" in ls[i]:
  j=i+1
  while j<len(ls) and ls[j].strip()!='PY':j+=1
  body=textwrap.dedent('\n'.join(ls[i+1:j]))+'\n';ast.parse(body);parts.append(info(body.encode()));i=j
 i+=1
need(len(parts)==3,'all workflow Python heredocs parse; none executed')
need(wnew.index("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)")<wnew.index("with zipfile.ZipFile(out,'r') as saved:") and "'native_acceptance_claimed':False" in wnew and "'extractor_network_requests':0" in wnew,'original sealed before truthful lossless projection')
proj=obj('ORIGINAL_BYTE_PROJECTION.json');need(proj['members']==9 and proj['new_source']['sha256']==target['source_sha256'] and proj['new_source']['bytes']==target['source_bytes'] and proj['new_audit']['sha256']==target['audit_sha256'] and proj['accepted_objects_exported'] is False,'nine projection members and new object only')
constants={n.targets[0].id:ast.literal_eval(n.value) for n in ast.parse(new).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ['BRANCH','TASK','SCHEMA']}
need(constants['BRANCH']==pins['proposed_branch']=='research/f86-eight17-native-20261225' and constants['TASK']==claim['taskId'] and constants['SCHEMA']==pins['schema'] and pins['proposed_workflow']=='.github/workflows/research-f86-eight17-native-20261225.yml' and wnew.count(pins['proposed_branch'])==2 and wnew.count(pins['proposed_workflow'])==1,'exact unique owned route and workflow guards')
review={'schema':1,'status':req['required_status'],'reviewer':'/root','candidate':{'commit':candidate,'tree':M['candidate_commit']['tree']['sha'],'packet_root':prefix,'packet_tree':M['candidate_packet']['sha'],'sole_parent':parent},'independence':{'current_control_author':'/root/uniform_gluing','current_control_reviewer_authored_current_controls':False,'source_author':'/root/uniform_gluing','four_token_repair_author':'/root','genuine_source_reviewer':'/root/cap_continuation','qualification':'Root independently examines Uniform executable controls and relies on genuine Cap mathematical/source review of the root four-token repair.'},'approved_scope':scope,'approved_limits':limits,'approved_code_sha256':req['approved_code_sha256'],'approved_immutable_input_sha256':dict(sorted(approved.items())),'approved_workflow_sha256':actual['WORKFLOW.yml']['sha256'],'approved_input_handoff_sha256':actual['ACCEPTED42_HANDOFF.json']['sha256'],'approved_operative_closure':pins['closure'],'operative_control_review_descriptor':'Exactly {file,sha256}.','source_authorities':pins['source_authorities'],'full_contract':{'binders':17,'premises':14,'literal_source_type':literal,'literal_audit_type':al,'full_audit':audit,'two_leading_newlines_identical':True,'Q9_3_excluded':False,'pending49_imported':False},'preservation':{'accepted_baseline_bodies':591,'original_source_bodies':80,'corrected_source_bodies':5,'genuine_source_review_bodies':2,'all_bodies_match_actual_Git':True,'native_body':info(native(new).encode()),'controller_groups':9,'workflow_groups':6,'config_groups':9,'whole_main_unchanged_except_truthful_acceptance_description':True,'runtime_entries':5151,'historical_unknown_symlink_modes':12},'independent_evidence':{'checks':len(checks),'failed_checks':0,'actual_git_body_bindings':703,'fresh_complete_remote_reads':22,'whole_repository_delta':'Only new checkpoint packet; active workflows unchanged.'},'blocking_findings':[],'allowed_root_finalization':req['allowed_root_finalization'],'current_task_snapshot':claim,'pending_live_checks':['Actual root owner64/fence1 renewal','Fresh branch/head original run absence','Current default-branch handlers','Exact final metadata-only --check'],'actions':{'controller_imports':0,'controller_invocations':0,'Lean_processes':0,'checker_processes':0,'native_stages':0,'provider_artifact_acquisitions':0,'old_finite_model_reexecutions':0,'ref_mutations':0},'qualifications':['Static source/control approval only; the new full endpoint remains uncompiled.','The complete actual-source audit retains all17 binders/14 premises and Q9=3 remains allowed.','Default-main workflow_run handling is not excluded by this branch-local preservation proof.'],'acceptance_status':'SOURCE_CONTROL_REVIEW_ONLY_UNCOMPILED','P196_status':'UNDECIDED'}
bindings={'schema':1,'candidate':review['candidate'],'checks':checks,'actual_files':[{'path':n,**r} for n,r in actual.items()],'complete_remote_reads':remote,'actual_shallow_delta':[{'key':l['key'],'candidate_tree':l['candidate_tree']['sha'],'parent_tree':l['parent_tree']['sha'],'only_change':l['key']} for l in M['shallow_delta']],'actual_original_source_tree':M['original_source']['tree']['sha'],'actual_repaired_source_tree':M['repaired_source_and_review']['tree']['sha'],'actual_original_baseline_tree':M['baseline_packet']['sha'],'complete_source_review':sr,'workflow_python_heredocs':parts,'no_controlled_execution':True}
for n,v in [('INDEPENDENT_CONTROL_REVIEW.json',review),('INDEPENDENT_BINDINGS.json',bindings)]: (O/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'actual_files':len(actual),'full_remote':len(remote),'outputs':[{'file':n,**info((O/n).read_bytes())} for n in ['INDEPENDENT_CONTROL_REVIEW.json','INDEPENDENT_BINDINGS.json']]}))
