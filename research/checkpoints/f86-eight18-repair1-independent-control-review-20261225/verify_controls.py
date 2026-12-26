from pathlib import Path
import ast,copy,hashlib,json,re,stat,shutil
P=Path('/home/agent/cap_eight18_repair1_gate_f3_0001/packet')
B=Path('/home/agent/cap_eight18_repair1_gate_0001/baseline')
O=Path('/home/agent/root_eight18_repair1_control_review/packet')
I=Path('/home/agent/root_eight18_repair1_control_inputs')
C=[]
def ck(n,v):
 C.append({'name':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
def j(p):return json.loads(p.read_text())
def sp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,v):(O/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
def fs(p):
 s=p.read_text();ls=s.splitlines(keepends=True);return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def patch_json(value,groups,reverse=False,label='metadata'):
 x=copy.deepcopy(value)
 for i,g in enumerate(reversed(groups) if reverse else groups):
  keys=[z.replace('~1','/').replace('~0','~') for z in g['path'].split('/')[1:]];p=x
  for k in keys[:-1]:p=p[int(k)] if isinstance(p,list) else p[k]
  k=int(keys[-1]) if isinstance(p,list) else keys[-1];op=g['op']
  if reverse:op={'add':'remove','remove':'add','replace':'replace'}[op]
  before=g.get('after') if reverse else g.get('before');after=g.get('before') if reverse else g.get('after')
  if op in ['remove','replace']:ck(label+' exact old '+str(i),p[k]==before)
  if op=='remove':del p[k]
  elif op=='add' and isinstance(p,list):p.insert(k,copy.deepcopy(after))
  else:p[k]=copy.deepcopy(after)
 return x
def run():
 O.mkdir(parents=True,exist_ok=True);a=j(I/'AUTHORITY.json');tree=j(I/'CURRENT_TREE.json');oldtree=j(Path('/home/agent/root_eight18_repair1_baseline_tree.json'));reads=j(I/'CURRENT_READBACKS.json');delta=j(I/'ACTUAL_COMPARE.json')
 files={str(p.relative_to(P)):p for p in P.rglob('*') if p.is_file()};specs={n:sp(p.read_bytes()) for n,p in files.items()};blobs={x['path']:x for x in tree['tree'] if x['type']=='blob'};oldblobs={x['path']:x for x in oldtree['tree'] if x['type']=='blob'}
 ck('1034 complete current body domain',len(files)==len(blobs)==1034 and set(files)==set(blobs) and not tree['truncated'])
 for n,p in files.items():
  z=specs[n];g=blobs[n];ck('actual whole body '+n,z['bytes']==g['size'] and z['git_blob_sha1']==g['sha'] and g['mode']=='100644' and stat.S_ISREG(p.lstat().st_mode) and stat.S_IMODE(p.stat().st_mode)==0o644)
 ck('actual current commit and parent',a['current_commit']['sha']==a['commit'] and a['current_commit']['tree']['sha']==a['tree'] and [x['sha'] for x in a['current_commit']['parents']]==[a['parent']])
 ck('only declared checkpoint changes',delta['total_files']==len(delta['files']) and all(x['filename'].startswith(a['root']+'/') for x in delta['files']))
 for r in reads:
  ck('authenticated whole remote body '+r['path'],r['complete_actual_body_equal'] and all(specs[r['path']][k]==r[k] for k in ['bytes','sha256','git_blob_sha1']))
 preserve=j(P/'BASELINE_PRESERVATION.json');ck('all881 original bootstrap bindings',len(preserve['records'])==len(oldblobs)==881 and set(preserve['records'])==set(oldblobs) and not oldtree['truncated'])
 for n,r in preserve['records'].items():
  b=(B/n).read_bytes();current=(P/r['retained_path']).read_bytes();g=oldblobs[n];z=sp(b)
  ck('unchanged original body '+n,b==current and z['git_blob_sha1']==g['sha'] and z['bytes']==g['size'] and g['mode']=='100644' and all(r[k]==z[k] for k in z))
 pins=j(P/'gate_pins.json');oldpins=j(B/'gate_pins.json');req=j(P/'CONTROL_REVIEW_REQUIREMENTS.json');scope={'accepted_inputs':43,'new_modules':1,'new_endpoints':1,'native_stages':3};limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
 ck('disabled exact43/1/1/3 and original resource limits',pins['enabled'] is False and pins['new_scope']==req['approved_scope']==scope and pins['limits']==oldpins['limits']==req['approved_limits']==limits)
 ck('1033 exact pins',len(pins['files'])==1033 and set(pins['files'])==set(files)-{'gate_pins.json'})
 for n,h in pins['files'].items():ck('exact immutable pin '+n,specs[n]['sha256']==h)
 ck('pending genuine control review two fields',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':specs['INDEPENDENT_CONTROL_REVIEW.json']['sha256']} and j(P/'INDEPENDENT_CONTROL_REVIEW.json')['status']!=req['status_required'])
 for n in ['SOURCE_MANIFEST.json','BODY_BINDINGS.json']:
  m=j(P/n);ck('complete metadata map '+n,set(m['rows'])==set(files)-set(m['excludes']))
  for k,z in m['rows'].items():ck('exact metadata '+n+':'+k,z==specs[k])
 for name,dn,count in [('run_gate.py','CONTROLLER_DELTA.json',7),('WORKFLOW.yml','WORKFLOW_DELTA.json',3)]:
  d=j(P/dn);original=(B/name).read_bytes();x=original;ck('full delta identities '+name,d['baseline']==sp(original) and d['current']==specs[name] and len(d['groups'])==count)
  for g in d['groups']:
   old=g['before'].encode();new=g['after'].encode();ck('forward occurrences '+name+':'+g['name'],x.count(old)==g['occurrences']);x=x.replace(old,new)
  ck('complete forward '+name,x==(P/name).read_bytes())
  for g in reversed(d['groups']):
   old=g['before'].encode();new=g['after'].encode();ck('inverse occurrences '+name+':'+g['name'],x.count(new)==g['occurrences']);x=x.replace(new,old)
  ck('complete inverse '+name,x==original)
 cd=j(P/'CONFIG_DELTA.json');ck('sixteen configuration files',len(cd['files'])==16)
 for d in cd['files']:
  name=d['file'];old=j(B/name);new=j(P/name)
  if name=='gate_pins.json':old.pop('files');new.pop('files')
  ck('whole config forward '+name,patch_json(old,d['groups'],label=name)==new)
  ck('whole config inverse '+name,patch_json(new,d['groups'],True,name)==old)
 funcs0,funcs1=fs(B/'run_gate.py'),fs(P/'run_gate.py');ck('same controller functions, only preflight changes',set(funcs0)==set(funcs1) and {n for n in funcs0 if funcs0[n]!=funcs1[n]}=={'preflight'})
 for n in funcs0:
  if n!='preflight':ck('whole unchanged function '+n,funcs0[n]==funcs1[n])
 code=(P/'run_gate.py').read_text();bc=(B/'run_gate.py').read_text();nat=code[code.index('        def stage('):code.index('        need(len(record["targets"])')].encode();bn=bc[bc.index('        def stage('):bc.index('        need(len(record["targets"])')].encode()
 ck('exact3921 native body',nat==bn and len(nat)==3921 and sp(nat)['sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
 ck('complete restoration through main suffix unchanged',code[code.index('def bind_restored'):]==bc[bc.index('def bind_restored'):])
 for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json','accepted_imports.json','ACCEPTED43_HANDOFF.json']:
  ck('whole preserved authority '+n,(P/n).read_bytes()==(B/n).read_bytes())
 ck('four exact code approvals',req['approved_code_sha256']=={n:specs[n]['sha256'] for n in ['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py']})
 ck('exact workflow and43 handoff approvals',req['approved_workflow_sha256']==specs['WORKFLOW.yml']['sha256'] and req['approved_input_handoff_sha256']==specs['ACCEPTED43_HANDOFF.json']['sha256'])
 im=j(P/'accepted_imports.json');ck('same full43 records/providers',len(im['imports'])==43 and im==j(B/'accepted_imports.json'))
 target=pins['targets'][0];authority=pins['source_authorities'][target['module']];review=j(P/authority['file']);src=(P/target['source_file']).read_bytes();aud=(P/target['audit_file']).read_bytes()
 ck('genuine current source review exact body',authority['review_commit']=='6e1925da747010992adc74dd9a0f6b8230b8b71f' and authority['candidate_commit']==review['candidate']['commit']=='e41f92f2b07a34d0ef8e409a99c83ce5662af0d6' and specs[authority['file']]['sha256']==authority['sha256']=='05bf8855880a7e44de00a28d7193c0780b7feeec225a05efd663d9239e29a199' and specs[authority['file']]['bytes']==13794 and review['status']=='PASS_UNCOMPILED')
 ck('review415 full57 four repairs',review['static_verification']['check_count']==415 and review['static_verification']['all_pass'] is True and review['static_verification']['full_candidate_bodies']==57 and review['static_verification']['proof_inverse_groups']==4)
 ck('exact selected29824 source and3070 audit',len(src)==target['source_bytes']==review['source']['bytes']==29824 and sp(src)['sha256']==target['source_sha256']==review['source']['sha256']=='7a96feb3ea46ea6ef4126844148af058d49dfbb087b16f26dc44a1a0594e6191' and len(aud)==target['audit_bytes']==review['audit']['bytes']==3070 and sp(aud)['sha256']==target['audit_sha256']==review['audit']['sha256']=='96e05ca88e33941d585dcb5b0e4cfe64a48e2b8a0bf62c9920621a21043e61cf')
 endpoint=target['endpoints'][0];literal=src.decode().split('theorem '+endpoint.rsplit('.',1)[1],1)[1].split(' := by',1)[0];at=aud.decode().split('\nexample',1)[1].split(' :=',1)[0]
 ck('same original17/14 full literal type',literal==at==review['literal_full_type']['text'] and review['original_public_binders']==17 and review['original_telescope_premises']==14 and aud==(B/target['audit_file']).read_bytes())
 ck('no admitted proof and unchanged options',not re.search(r'\b(?:sorry|admit|native_decide)\b',src.decode()+aud.decode()) and re.findall(r'(?m)^(?:import|set_option) .+$',src.decode())==re.findall(r'(?m)^(?:import|set_option) .+$',(B/target['source_file']).read_text()))
 pd=j(P/'repair_source/PROOF_DELTA.json');ck('root proof repair metadata retained',pd['source']=={k:sp(src)[k] for k in ['bytes','sha256','git_blob_sha1']} and len(pd['exact_groups'])==4)
 repaired=(B/target['source_file']).read_text()
 for g in pd['exact_groups']:
  ck('exact proof forward '+g['name'],repaired.count(g['before'])==1);repaired=repaired.replace(g['before'],g['after'],1)
 ck('complete four proof spans',repaired.encode()==src)
 for g in reversed(pd['exact_groups']):
  ck('exact proof inverse '+g['name'],repaired.count(g['after'])==1);repaired=repaired.replace(g['after'],g['before'],1)
 ck('original failed proof exactly restored',repaired==(B/target['source_file']).read_text())
 cl=j(P/'EXACT_SOURCE_CLOSURE.json');ck('closed44/80/5 graph no pending inputs',cl['total_nodes']==44 and cl['project_edges']==80 and cl['standard_edges']==5 and cl['pending_dependency_modules']==[])
 claim=j(P/'ACTUAL_NATIVE_CLAIM.json')['task'];ck('actual root fence3 snapshot',claim==req['current_task_snapshot'] and claim['taskId']=='p196-r64-eight18-native-43-1-1' and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['fence']==pins['native_task_fence']==3 and claim['updatedAt']==1798251626073 and claim['expiresAt']==1798252526073)
 ck('controller exact positive claim-pins equality retained','claim["fence"] == pins.get("native_task_fence")' in code and 'type(claim.get("fence")) is int and claim["fence"] > 0' in code)
 workflow=(P/'WORKFLOW.yml').read_text();ck('only first push with unchanged90min bound','branches: [research/f86-eight18-proof-repair1-native-20261225]' in workflow and 'timeout-minutes: 90' in workflow and 'github.run_attempt == 1' in workflow and 'contents: read' in workflow and 'actions: read' in workflow and 'cancel-in-progress: false' in workflow)
 sc=j(P/'SCOPE.json');ck('no old native stages or wrong43rd dependency',sc['old_input_compiles']==sc['old_input_replays']==sc['old_input_audits']==0 and sc['Eight49_imported'] is True and sc['Eight42_compatibility_imported'] is False and sc['Eight31_imported'] is False)
 report={'schema':1,'status':req['status_required'],'reviewer':'root64','candidate':{k:a[k] for k in ['commit','tree','parent','root','packet_tree']},'approved_scope':scope,'approved_limits':limits,'approved_code_sha256':req['approved_code_sha256'],'approved_immutable_input_sha256':{k:v for k,v in pins['files'].items() if k!='INDEPENDENT_CONTROL_REVIEW.json'},'approved_workflow_sha256':specs['WORKFLOW.yml']['sha256'],'approved_input_handoff_sha256':specs['ACCEPTED43_HANDOFF.json']['sha256'],'source_review_commit':'6e1925da747010992adc74dd9a0f6b8230b8b71f','source':sp(src),'audit':sp(aud),'literal_full_type':literal,'static_verification':{'check_count':len(C),'all_pass':True,'actual_files':len(files),'fresh_current_whole_reads':sum(not r['method'].startswith('reuse') for r in reads),'authenticated_exact_prior_body_reuse':sum(r['method'].startswith('reuse') for r in reads),'original_baseline_bodies':881,'immutable_approval_rows':1032,'native_processes':0},'independence':'Cap authored controls and reviewed the root-authored proof repair. Root independently reviewed the frozen controls without editing them. This is independent control review, not independent discovery of the repaired proof. The genuine independent source review is separately frozen at6e1925.','findings':['All1034 current complete file bodies match actual hosted Git mode,blob,size. All881 original bootstrap bodies are preserved.','Seven controller,three workflow and sixteen configuration file deltas reconstruct complete originals and current bodies.','Original3921 native body and full restoration-through-main suffix, all helpers/runtime,43 accepted input records/providers and3070 audit remain exact.','Actual supplied fence3 is bound throughout; expired f2 candidate9c037 remains preserved and inactive.','The full original17/14 contract and current source hashes match genuine415-check source review. No proof/source/native acceptance is inferred from controls.'],'limitations':{'controller_or_helper_invocations':0,'Lean_or_checker_invocations':0,'model_reruns':0,'provider_or_original_acquisitions':0,'current_physical_restoration':False,'new_native_acceptance':False,'fresh_lease_check_pending':True},'blocking_findings':[],'P196_status':'UNDECIDED'}
 put('INDEPENDENT_CONTROL_REVIEW.json',report);put('INDEPENDENT_BINDINGS.json',{'schema':1,'checks':C,'actual_tree':tree,'actual_original_tree':oldtree,'actual_compare':delta,'current_readbacks':reads,'full_current_bindings':specs,'source_review':review,'candidate':a});shutil.copy2(__file__,O/'verify_controls.py')
 for p in O.iterdir():p.chmod(0o644)
 payload=[{'path':'research/checkpoints/f86-eight18-repair1-independent-control-review-20261225/'+str(p.relative_to(O)),'mode':'100644','type':'blob','content':p.read_text()} for p in sorted(O.rglob('*')) if p.is_file()];fp=O.parent/'GIT_PAYLOAD.json';fp.write_text(json.dumps(payload,ensure_ascii=False));print(json.dumps({'status':'PASS','checks':len(C),'files':len(payload),'payload_chars':len(fp.read_text()),'review':sp((O/'INDEPENDENT_CONTROL_REVIEW.json').read_bytes())}))
try:run()
except Exception as e:
 O.mkdir(parents=True,exist_ok=True);put('REVIEW_ATTEMPT_FAILURE.json',{'error':str(e),'checks':C,'candidate_changed':False,'native_processes':0});raise
