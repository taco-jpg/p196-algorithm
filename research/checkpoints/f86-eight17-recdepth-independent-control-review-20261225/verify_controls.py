from pathlib import Path
import ast,copy,hashlib,json,re,stat,shutil
P=Path('/home/agent/cap_eight17_recursion_diagnostic_gate_0001/packet')
B=Path('/home/agent/root_eight17_retry1_activation/packet')
O=Path('/home/agent/root_eight17_recdepth_control_review/packet')
C=[]
def ck(n,v):
 C.append({'name':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
def sha(b):return hashlib.sha256(b).hexdigest()
def sp(b):return {'bytes':len(b),'sha256':sha(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def j(p):return json.loads(p.read_text())
def out(n,d):(O/n).write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def funcs(p):
 s=p.read_text();ls=s.splitlines(keepends=True)
 return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def apply_changes(value,changes,reverse=False,label='config'):
 x=copy.deepcopy(value)
 for idx,r in enumerate(reversed(changes) if reverse else changes):
  before,after=('after','before') if reverse else ('before','after');p=x
  for k in r['path'][:-1]:p=p[k]
  k=r['path'][-1];present=(0<=k<len(p)) if isinstance(p,list) else k in p
  ck(label+' field '+str(idx)+' presence',present==r[before+'_present'])
  if present:ck(label+' field '+str(idx)+' original',p[k]==r[before])
  if r[after+'_present']:p[k]=copy.deepcopy(r[after])
  else:del p[k]
 return x
def run():
 O.mkdir(parents=True,exist_ok=True)
 tree=j(Path('/home/agent/root_eight17_recdepth_control_actual_tree.json'));oldtree=j(Path('/home/agent/root_eight17_recdepth_control_baseline_tree.json'));delta=j(Path('/home/agent/root_eight17_recdepth_control_exact_delta.json'));reads=j(Path('/home/agent/root_eight17_recdepth_control_current_readbacks.json'))
 files={str(f.relative_to(P)):f for f in P.rglob('*') if f.is_file()};specs={n:sp(f.read_bytes()) for n,f in files.items()};blobs={r['path']:r for r in tree['tree'] if r['type']=='blob'};oldblobs={r['path']:r for r in oldtree['tree'] if r['type']=='blob'}
 ck('complete858 current body domain',len(files)==len(blobs)==858 and set(files)==set(blobs) and not tree['truncated'])
 for n,f in files.items():
  z=specs[n];g=blobs[n];ck('actual complete body '+n,z['bytes']==g['size'] and z['git_blob_sha1']==g['sha'] and g['mode']=='100644' and stat.S_ISREG(f.lstat().st_mode) and stat.S_IMODE(f.stat().st_mode)==0o644)
 ck('only new858 packet added',len(delta)==3 and all(r['all_other_entries_exact'] for r in delta) and delta[-1]['old_child'] is None and delta[-1]['new_child']=='4e7c7c87936e6e110c69179229158bae3761179d')
 ck('25 new whole current remote bodies',len(reads['rows'])==25)
 for r in reads['rows']:ck('fresh whole readback '+r['path'],r['complete_actual_body_equal'] and all(specs[r['path']][k]==r[k] for k in ['bytes','sha256','git_blob_sha1']))
 preserve=j(P/'BASELINE_PRESERVATION.json');ck('771 original bodies preserved',len(preserve['rows'])==len(oldblobs)==771 and {r['original_path'] for r in preserve['rows']}==set(oldblobs) and not oldtree['truncated'])
 for r in preserve['rows']:
  f=B/r['original_path'];g=oldblobs[r['original_path']];z=specs[r['preserved_path']]
  ck('actual original preserved '+r['original_path'],f.read_bytes()==(P/r['preserved_path']).read_bytes() and z['git_blob_sha1']==g['sha'] and z['bytes']==g['size'] and g['mode']=='100644' and all(z[k]==r[k] for k in z))
 pins=j(P/'gate_pins.json');oldpins=j(B/'gate_pins.json');req=j(P/'CONTROL_REVIEW_REQUIREMENTS.json');scope={'accepted_inputs':42,'new_modules':1,'new_endpoints':1,'native_stages':3};limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
 ck('disabled exact scope limits',pins['enabled'] is False and pins['new_scope']==req['approved_scope']==scope and pins['limits']==oldpins['limits']==req['approved_limits']==limits and len(pins['activation_blockers'])==2)
 ck('857 exact pin domain',len(pins['files'])==857 and set(pins['files'])==set(files)-{'gate_pins.json'})
 for n,h in pins['files'].items():ck('whole pin '+n,specs[n]['sha256']==h)
 ck('honest pending two-field review descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':specs['INDEPENDENT_CONTROL_REVIEW.json']['sha256']} and j(P/'INDEPENDENT_CONTROL_REVIEW.json')['status']!=req['required_status'])
 for n in ['SOURCE_MANIFEST.json','BODY_BINDINGS.json']:
  m=j(P/n);ck('complete manifest domain '+n,len(m['files'])==m['file_count'] and set(m['files'])==set(files)-set(m['excluded_recursive_and_mutable_metadata']))
  for k,v in m['files'].items():ck('whole manifest row '+n+':'+k,v==specs[k])
 for name,dn,count in [('run_gate.py','CONTROLLER_DELTA.json',4),('WORKFLOW.yml','WORKFLOW_DELTA.json',3)]:
  d=j(P/dn);x=(B/name).read_bytes();original=x;ck('delta groups '+name,len(d['groups'])==count)
  for g in d['groups']:
   old=g.get('before',g.get('old')).encode();new=g.get('after',g.get('new')).encode();ck('forward start '+name+':'+g['label'],sha(x)==g['before_sha256'] and x.count(old)==g['occurrences'])
   if 'utf8_offset_at_step' in g:ck('exact UTF8 offset '+g['label'],x.index(old)==g['utf8_offset_at_step'])
   x=x.replace(old,new);ck('forward end '+name+':'+g['label'],sha(x)==g['after_sha256'])
  ck('whole forward '+name,x==(P/name).read_bytes())
  for g in reversed(d['groups']):
   old=g.get('before',g.get('old')).encode();new=g.get('after',g.get('new')).encode();ck('inverse start '+name+':'+g['label'],x.count(new)==g['occurrences'] and sha(x)==g['after_sha256']);x=x.replace(new,old);ck('inverse end '+name+':'+g['label'],sha(x)==g['before_sha256'])
  ck('whole inverse '+name,x==original)
 cd=j(P/'CONFIG_DELTA.json');old={k:v for k,v in oldpins.items() if k!='files'};new={k:v for k,v in pins.items() if k!='files'};ck('12 config groups forward inverse',len(cd['changes'])==12 and apply_changes(old,cd['changes'])==new and apply_changes(new,cd['changes'],True)==old)
 md=j(P/'METADATA_DELTA.json');ck('12 metadata deltas24 originals',len(md['json_changes'])==12 and len(md['preserved_originals'])==24)
 for n,changes in md['json_changes'].items():
  a=j(B/n);b=j(P/n);ck('metadata forward '+n,apply_changes(a,changes,label=n)==b);ck('metadata inverse '+n,apply_changes(b,changes,True,label=n)==a)
 a=funcs(B/'run_gate.py');b=funcs(P/'run_gate.py');ck('only preflight function changed',set(a)==set(b) and len(a)==15 and {n for n in a if a[n]!=b[n]}=={'preflight'})
 for n in a:
  if n!='preflight':ck('whole inherited function '+n,a[n]==b[n])
 code=(P/'run_gate.py').read_text();oldcode=(B/'run_gate.py').read_text();native=code[code.index('        def stage('):code.index('        need(len(record["targets"])')].encode();oldnative=oldcode[oldcode.index('        def stage('):oldcode.index('        need(len(record["targets"])')].encode();ck('3921 native loop unchanged',native==oldnative and len(native)==3921 and sha(native)=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4');ck('entire main suffix unchanged',code[code.index('def main('):]==oldcode[oldcode.index('def main('):])
 for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json','accepted_imports.json','EXACT_SOURCE_CLOSURE.json','ACCEPTED42_HANDOFF.json','ENDPOINTS.json']:ck('whole inherited authority '+n,(P/n).read_bytes()==(B/n).read_bytes())
 ck('exact code workflow handoff approval',req['approved_code_sha256']=={n:specs[n]['sha256'] for n in ['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py']} and req['approved_workflow_sha256']==specs['WORKFLOW.yml']['sha256'] and req['approved_input_handoff_sha256']==specs['ACCEPTED42_HANDOFF.json']['sha256'])
 manifest=j(P/'accepted_imports.json');ck('42 full original records unchanged',len(manifest['imports'])==42 and manifest==j(B/'accepted_imports.json'));ck('exact operative closure',pins['closure']==req['operative_closure_spec']=={'file':'accepted_imports.json','sha256':'574e01385ba49752a9afb45d2289536c95af81090bfda93bb25be71cff2ad5bb','expected_import_count':42})
 target=pins['targets'][0];authority=pins['source_authorities'][target['module']];review=j(P/authority['file']);src=(P/target['source_file']).read_bytes();aud=(P/target['audit_file']).read_bytes();oldsrc=(B/target['source_file']).read_bytes();endpoint=j(P/'ENDPOINTS.json')['endpoints'][0]
 ck('actual genuine current source review',authority['review_commit']=='ee2912be674aaecfc95f161d3477467824c84b56' and authority['candidate_commit']==review['candidate']['commit']=='b7652a45688365a78a2b7dd223f81ebeeae28c0f' and authority['sha256']==specs[authority['file']]['sha256']=='665ef90816d079612a4cde37eb8cfdad09f176f2b57c84c5b37e77dd6360eedf' and review['status']=='PASS_UNCOMPILED' and review['static_verification']['check_count']==266 and review['static_verification']['whole_git_bodies']==29)
 ck('only source recursion option change',oldsrc.count(b'set_option maxRecDepth 100000')==1 and src==oldsrc.replace(b'set_option maxRecDepth 100000',b'set_option maxRecDepth 1024') and src.replace(b'set_option maxRecDepth 1024',b'set_option maxRecDepth 100000')==oldsrc and aud==(B/target['audit_file']).read_bytes())
 ck('exact source30380 audit1775',len(src)==target['source_bytes']==review['source']['bytes']==30380 and sha(src)==target['source_sha256']==review['source']['sha256']=='f03bafd3f8f52780665b85c94494adab39010ed45644fc91d1b21a4e09ba4fa2' and len(aud)==target['audit_bytes']==1775 and sha(aud)==target['audit_sha256']==review['audit']['sha256']=='31bc34c3559bbe8aeee1f8a925f86cb71db6855a279cec148b9c1652a831a236')
 literal=src.decode().split('theorem '+endpoint['endpoint'].rsplit('.',1)[1],1)[1].split(' := by',1)[0];al=aud.decode().split('\nexample',1)[1].split(' :=',1)[0];ck('original17/14 full literal type',literal==al==endpoint['literal_type']==endpoint['audit_literal_type']==review['literal_full_type'] and endpoint['original_binders']==review['original_public_binders']==17 and endpoint['original_premises']==review['original_telescope_premises']==14)
 ck('no admitted selected proof',not re.search(r'\b(?:sorry|admit|native_decide)\b',src.decode()+aud.decode()));ck('option-only source review unchanged42',review['option_delta']=={'before':100000,'after':1024,'proof_bodies_changed':0,'complete_inverse':True} and review['accepted_input_review']['all42_original_records_unchanged'] and review['accepted_input_review']['no_pending_dependency'])
 closure=j(P/'EXACT_SOURCE_CLOSURE.json');ck('closed43/79/5 graph',closure['total_nodes']==43 and closure['project_edges']==79 and closure['standard_edges']==5 and closure['pending_dependency_modules']==[])
 claim=j(P/'ACTUAL_NATIVE_CLAIM.json')['task'];ck('genuine owned fence3 issuance',claim==req['current_task_snapshot'] and claim['taskId']=='p196-r64-eight17-native-42-1-1' and claim['fence']==pins['native_task_fence']==3 and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['updatedAt']==1798248289868 and claim['expiresAt']-claim['updatedAt']==900000)
 workflow=(P/'WORKFLOW.yml').read_text();ck('first diagnostic push read-only90min',"branches: [research/f86-eight17-recursion-diagnostic-native-20261225]" in workflow and 'timeout-minutes: 90' in workflow and 'github.run_attempt == 1' in workflow and 'contents: read' in workflow and 'actions: read' in workflow and 'cancel-in-progress: false' in workflow);ck('same scope zero old stages',j(P/'SCOPE.json')['scope']==scope and j(P/'SCOPE.json')['old_native_stages']==0)
 if (O.parent/'REVIEW_ATTEMPT_FAILURE.json').exists():
  f=O.parent/'REVIEW_ATTEMPT_FAILURE.json';shutil.copy2(f,O/('REVIEWER_ATTEMPT_'+sha(f.read_bytes())[:16]+'.json'))
 report={'schema':1,'status':req['required_status'],'reviewer':'root64','candidate':{'commit':'5736b0841b0a40f7b300f0de4e79dadd7abba364','tree':'a8e5448355958d670f0cebdade03f008fec8c60b','sole_parent':'b7652a45688365a78a2b7dd223f81ebeeae28c0f','root':'research/checkpoints/f86-eight17-recursion-diagnostic-native-20261225','packet_tree':'4e7c7c87936e6e110c69179229158bae3761179d'},'approved_scope':scope,'approved_limits':limits,'approved_code_sha256':req['approved_code_sha256'],'approved_immutable_input_sha256':{k:v for k,v in pins['files'].items() if k!='INDEPENDENT_CONTROL_REVIEW.json'},'approved_workflow_sha256':specs['WORKFLOW.yml']['sha256'],'approved_input_handoff_sha256':specs['ACCEPTED42_HANDOFF.json']['sha256'],'source_review_commit':'ee2912be674aaecfc95f161d3477467824c84b56','source':sp(src),'audit':sp(aud),'literal_full_type':literal,'static_verification':{'check_count':len(C),'all_pass':True,'actual_files':858,'complete_fresh_current_readbacks':25,'complete_original_body_reuses':833,'whole_original_baseline_preserved':771,'immutable_approval_rows':856,'native_processes':0},'independence':'Cap authored current controls and diagnostic source. Root independently checked controls without editing the candidate. Root previously suggested the stricter1024 diagnostic and authored its genuine source review. This is independent current control review, not independent discovery or native acceptance.','findings':['All858 complete local bodies match actual Git mode,blob,size. Only the new checkpoint subtree is added.','All771 original bootstrap bodies remain exact, including24 replaced bodies under prior/retry1. Four controller,three workflow,twelve configuration and twelve JSON metadata deltas reconstruct whole originals both ways.','All controller functions except preflight, full main suffix,3921 native loop,helpers,accepted42 manifest,runtime,closure and literal endpoint metadata are unchanged.','Current controller uses genuine ee2912 fields directly. Only source maxRecDepth100000 becomes1024; full original17/14 audit and Q9=3 permission remain.','The packet stays disabled until exact genuine review/pins/workflow substitution, fresh root lease/route checks and metadata-only preflight.'],'limitations':{'controller_or_helper_invocations':0,'Lean_or_checker_invocations':0,'model_reruns':0,'provider_or_artifact_acquisitions':0,'current_physical_restoration':False,'new_native_acceptance':False,'stack_failure_localized':False,'fresh_lease_check_pending':True},'blocking_findings':[],'P196_status':'UNDECIDED'}
 out('INDEPENDENT_CONTROL_REVIEW.json',report);out('INDEPENDENT_BINDINGS.json',{'schema':1,'checks':C,'actual_current_tree':tree,'actual_original_tree':oldtree,'exact_only_new_packet_delta':delta,'complete25_remote_readbacks':reads,'full_current_bindings':specs,'config_delta':cd,'source_review':review});shutil.copy2(__file__,O/'verify_controls.py');out('PUBLICATION_BINDINGS.json',{'schema':1,'files':{str(f.relative_to(O)):sp(f.read_bytes()) for f in O.rglob('*') if f.is_file() and f.name!='PUBLICATION_BINDINGS.json'},'self_excluded':True})
 root='research/checkpoints/f86-eight17-recdepth-independent-control-review-20261225';payload=[{'path':root+'/'+str(f.relative_to(O)),'mode':'100644','type':'blob','content':f.read_text()} for f in sorted(O.rglob('*')) if f.is_file()];p=Path('/home/agent/root_eight17_recdepth_control_review_payload.json');p.write_text(json.dumps(payload,ensure_ascii=False));print(json.dumps({'status':'PASS','checks':len(C),'files':len(payload),'review':sp((O/'INDEPENDENT_CONTROL_REVIEW.json').read_bytes()),'payload_chars':len(p.read_text())}))
try:run()
except Exception as e:
 O.mkdir(parents=True,exist_ok=True);(O.parent/'REVIEW_ATTEMPT_FAILURE.json').write_text(json.dumps({'error':str(e),'checks':C,'candidate_unchanged':True,'native_processes':0},indent=2)+'\n');raise
