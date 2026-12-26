from pathlib import Path
import ast,hashlib,json,re,stat,shutil
P=Path('/home/agent/uniform_eight18_gate_0001/packet');B=P.parent/'baseline';O=Path('/home/agent/root_eight18_control_review/packet');C=[]
def ck(n,v):
 C.append({'name':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
def sha(b):return hashlib.sha256(b).hexdigest()
def sp(b):return {'bytes':len(b),'sha256':sha(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def j(p):return json.loads(p.read_text())
def out(n,d):(O/n).write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def functions(p):
 s=p.read_text();ls=s.splitlines(keepends=True);return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def run():
 O.mkdir(parents=True,exist_ok=True)
 tree=j(Path('/home/agent/root_eight18_control_actual_tree.json'));oldtree=j(Path('/home/agent/root_eight18_control_baseline_tree.json'));delta=j(Path('/home/agent/root_eight18_control_exact_delta.json'));reads=j(Path('/home/agent/root_eight18_control_current_readbacks.json'))
 blobs={x['path']:x for x in tree['tree'] if x['type']=='blob'};oldblobs={x['path']:x for x in oldtree['tree'] if x['type']=='blob'};files={str(f.relative_to(P)):f for f in P.rglob('*') if f.is_file()};specs={n:sp(f.read_bytes()) for n,f in files.items()}
 ck('exact881 complete current local/Git bodies',len(files)==len(blobs)==881 and set(files)==set(blobs) and not tree['truncated'])
 for n,f in files.items():
  v=specs[n];g=blobs[n];ck('full actual current body '+n,v['git_blob']==g['sha'] and v['bytes']==g['size'] and g['mode']=='100644' and stat.S_ISREG(f.lstat().st_mode) and stat.S_IMODE(f.stat().st_mode)==0o644)
 ck('only new packet881 added',len(delta)==3 and all(r['all_other_entries_exact'] for r in delta) and delta[-1]['new_child']=='303adbc161f6e13f9e0a7eb708025384da4a1c34')
 preserved=j(P/'BASELINE_PRESERVATION.json');local_names={r['original_path'] for r in preserved['rows']}
 ck('787 operative local baseline and830 immutable parent-tree bodies',len(local_names)==787 and len(oldblobs)==830 and local_names<=set(oldblobs))
 for n in local_names:
  g=oldblobs[n];f=B/n;ck('complete original operative baseline body '+n,f.is_file() and sp(f.read_bytes())['git_blob']==g['sha'] and f.stat().st_size==g['size'] and g['mode']=='100644')
 if (O.parent/'REVIEW_ATTEMPT_FAILURE.json').exists():
  prior_failure=O.parent/'REVIEW_ATTEMPT_FAILURE.json'
  shutil.copy2(prior_failure,O/('REVIEWER_ATTEMPT_'+sha(prior_failure.read_bytes())[:16]+'.json'))
 ck('37 complete current body readbacks',len(reads['rows'])==37)
 for r in reads['rows']:ck('complete current readback '+r['path'],r['complete_actual_body_equal'] and all(specs[r['path']][k]==r[k] for k in ['bytes','sha256','git_blob']))
 pins=j(P/'gate_pins.json');oldpins=j(B/'gate_pins.json');req=j(P/'CONTROL_REVIEW_REQUIREMENTS.json');scope={'accepted_inputs':43,'new_modules':1,'new_endpoints':1,'native_stages':3};limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
 ck('disabled exact scope limits',pins['enabled'] is False and pins['new_scope']==req['approved_scope']==scope and pins['limits']==oldpins['limits']==req['approved_limits']==limits and len(pins['activation_blockers'])==2)
 ck('all880 operative pins exact domain',len(pins['files'])==880 and set(pins['files'])==set(files)-{'gate_pins.json'})
 for n,h in pins['files'].items():ck('complete frozen input pin '+n,specs[n]['sha256']==h)
 ck('pending descriptor exact two fields',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':specs['INDEPENDENT_CONTROL_REVIEW.json']['sha256']} and set(pins['control_review'])=={'file','sha256'})
 ck('genuine review not prefilled',j(P/'INDEPENDENT_CONTROL_REVIEW.json')['status']!=req['status_required'])
 for n in ['SOURCE_MANIFEST.json','BODY_BINDINGS.json']:
  m=j(P/n);ck('complete manifest domain '+n,{x['path'] for x in m['rows']}==set(files)-set(m['excludes']))
  for row in m['rows']:ck('all manifest fields '+n+':'+row['path'],all(row[k]==v for k,v in specs[row['path']].items()))
 preservation=j(P/'BASELINE_PRESERVATION.json');ck('787 operative baseline preserved',len(preservation['rows'])==787)
 for r in preservation['rows']:ck('whole preserved baseline '+r['original_path'],(B/r['original_path']).read_bytes()==(P/r['current_path']).read_bytes() and all(specs[r['current_path']][k]==r[k] for k in ['bytes','sha256','git_blob','mode']))
 for filename,deltafile,count in [('run_gate.py','CONTROLLER_DELTA.json',15),('WORKFLOW.yml','WORKFLOW_DELTA.json',7)]:
  d=j(P/deltafile);x=(B/filename).read_text();original=x
  ck('exact declared delta count '+filename,len(d['groups'])==d['group_count']==count)
  for g in d['groups']:
   ck('forward occurrence '+filename+':'+g['label'],x.count(g['before'])==g['count']);x=x.replace(g['before'],g['after'])
  ck('complete forward '+filename,x==(P/filename).read_text())
  for g in reversed(d['groups']):
   ck('inverse exact offset count '+filename+':'+g['label'],len(g['after_offsets'])==g['count'])
   for offset in reversed(g['after_offsets']):
    ck('inverse exact span '+filename+':'+g['label']+':'+str(offset),x[offset:offset+len(g['after'])]==g['after'])
    x=x[:offset]+g['before']+x[offset+len(g['after']):]
  ck('complete inverse '+filename,x==original)
 cd=j(P/'CONFIG_DELTA.json');x={k:v for k,v in oldpins.items() if k!='files'}
 for r in cd['nonfiles_replacements']:ck('config old field '+r['key'],x[r['key']]==r['before']);x[r['key']]=r['after']
 ck('all14 config changes exact',len(cd['nonfiles_replacements'])==14 and x=={k:v for k,v in pins.items() if k!='files'})
 for r in reversed(cd['nonfiles_replacements']):ck('config inverse field '+r['key'],x[r['key']]==r['after']);x[r['key']]=r['before']
 ck('complete config inverse',x=={k:v for k,v in oldpins.items() if k!='files'})
 code=(P/'run_gate.py').read_text();a=functions(B/'run_gate.py');b=functions(P/'run_gate.py');ck('unchanged function domain',set(a)==set(b) and len(a)==15)
 changed={n for n in a if a[n]!=b[n]};ck('only four scoped functions changed',changed=={'validate_original_authority','preflight','bind_restored','main'})
 for n in set(a)-changed:ck('whole inherited function '+n,a[n]==b[n])
 for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json']:ck('whole helper/runtime unchanged '+n,(P/n).read_bytes()==(B/n).read_bytes())
 reuse=j(P/'CODE_REUSE.json');oldcode=(B/'run_gate.py').read_text()
 native=code[code.index('        def stage('):code.index('        need(len(record["targets"])')].encode()
 oldnative=oldcode[oldcode.index('        def stage('):oldcode.index('        need(len(record["targets"])')].encode()
 ck('exact3921 stage function and launch loop retained',native==oldnative and len(native)==3921 and sha(native)==reuse['native_stage']['sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
 expected_main=a['main'].replace('accepted_eight_compatibility_count=1','accepted_eight49_count=1').replace('Only one full-type same-history Eight31 support consumer; forty-three accepted inputs unchanged, no canonical ledger/key or main publication.','Only one full-type same-history Eight18 tail consumer; forty-three accepted inputs unchanged, no canonical ledger/key or main publication.')
 ck('entire native main unchanged except receipt labels',expected_main==b['main'])
 ck('four code hashes and workflow handoff bound',req['approved_code_sha256']=={n:specs[n]['sha256'] for n in ['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py']} and req['approved_workflow_sha256']==specs['WORKFLOW.yml']['sha256'] and req['approved_input_handoff_sha256']==specs['ACCEPTED43_HANDOFF.json']['sha256'])
 original42=j(P/'original42/accepted_imports.json');current=j(P/'accepted_imports.json');historical43=j(B/'accepted_imports.json');source43=j(P/'eight18_source/ACCEPTED_INPUTS43.json')
 ck('same42 earlier ordered identities',len(original42['imports'])==42 and current['imports'][:-1]==original42['imports']==historical43['imports'][:-1])
 ck('same providers and all original authority data',current['providers']==original42['providers'] and current['pending_roots']==current['pending_producers']==current['context_conflicts']==[])
 ck('source43 preserved with only resolver enabled purpose changes',{k:v for k,v in current.items() if k not in ['enabled','purpose']}=={k:v for k,v in source43.items() if k not in ['enabled','purpose']} and current['enabled'] is True and source43['enabled'] is False)
 name='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext';row=current['imports'][-1];accepted=j(P/'accepted_eight49/OUTCOME.json');run=j(P/'accepted_eight49/run.json');authority=row['original_acceptance'];handoff=j(P/'ACCEPTED43_HANDOFF.json')
 ck('actual different43rd accepted49',len(current['imports'])==43 and row['module']==name and historical43['imports'][-1]['module']=='P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility' and row==j(P/'accepted_eight49/NEW_REUSE_RECORD.json')==j(P/'eight18_source/ADMISSION_BINDING.json')['row'])
 ck('original accepted49 genuine identity',accepted['status']=='ACCEPTED_EXACT_ONE_ENDPOINT' and accepted['original']['run_id']==51867739175 and accepted['original']['head_sha']=='9fbf5f04d5240de544b3b0cfd13bf0cfc69050bd' and authority['original_evidence_commit']=='d7493b9d9a69416f562034db819e02e266ce8e36' and run['status']=='passed' and run['native_processes_started']==3)
 ck('same original target object/nulls',run['targets'][0]==authority['original_target']==handoff['original_target_record'] and run['targets'][0]['object_sha256']==row['object']['sha256']==accepted['object']['sha256'] and authority['original_trace_sha256'] is None and authority['original_canonical_replay_key'] is None and authority['original_source_mode'] is None and authority['original_object_mode']==420)
 ck('genuine already hosted raw object',row['object']['kind']=='repository_file' and row['object']['git_blob']==accepted['object']['hosted_git_blob']==accepted['object']['git_blob_sha1']=='6edffc249ee3dcc08c22ceae32cd0acc81fff5e7' and row['object']['commit']=='d7493b9d9a69416f562034db819e02e266ce8e36')
 for r in run['stages']:
  log=P/'accepted_eight49'/r['log'];ck('actual accepted stage/log '+r['stage'],r['status']=='passed' and r['returncode']==0 and sha(log.read_bytes())==r['log_sha256'] and r['postcheck']['status']=='passed' and r['postcheck']['runtime']['actual_entries']==5151)
 ck('all original3 stage records and axioms preserved',len(run['stages'])==3 and authority['original_stage_records']==run['stages'] and run['targets'][0]['endpoint_axioms']==accepted['axioms'])
 target=pins['targets'][0];review=j(P/pins['source_authorities'][target['module']]['file']);src=(P/target['source_file']).read_bytes();aud=(P/target['audit_file']).read_bytes();e=j(P/'ENDPOINTS.json')['endpoints'][0];public=j(P/'eight18_source/PUBLIC_TYPES.json')
 ck('genuine exact current source review',specs[pins['source_authorities'][target['module']]['file']]['sha256']=='8576e82ca9a1ca738d080712b905832bd79d0415f27cdad519cbdfbcbc64c365' and review['candidate']['commit']=='f5f690dde616a2e0e3c5c79eab2193ff7b2961ac' and review['status']=='PASS_UNCOMPILED')
 ck('exact current source29646 audit3070',len(src)==29646 and sha(src)==target['source_sha256']==review['source']['sha256']=='4534aea9b5c8a6195bb835d0cfe438214710a882c21fb8aeea05233158b7a816' and len(aud)==3070 and sha(aud)==target['audit_sha256']==review['audit']['sha256']=='96e05ca88e33941d585dcb5b0e4cfe64a48e2b8a0bf62c9920621a21043e61cf')
 ck('operative source/audit match frozen source originals',src==(P/'eight18_source/draft/OuterElevenTenEightFourNineEighteen.lean.txt').read_bytes() and aud==(P/'eight18_source/draft/ImportedAudit.lean.txt').read_bytes())
 literal=src.decode().split('theorem '+e['endpoint'].rsplit('.',1)[1],1)[1].split(' := by',1)[0];al=aud.decode().split('\nexample',1)[1].split(' :=',1)[0]
 ck('full original17/14 exact source audit type',literal==al==e['literal_type']==e['audit_literal_type']==public['literal_full_type']==public['literal_audit_type'] and e['original_binders']==public['original_binders']==17 and e['original_premises']==public['original_premises']==14 and public['additional_history_age_growth_premises']==0)
 ck('genuine type identity direct schema',review['public_type_shape']['full_type']=={'bytes':len(literal.encode()),'sha256':sha(literal.encode()),'git_blob_sha1':sp(literal.encode())['git_blob']} and review['accepted_input_context']['accepted_inputs']==43 and review['accepted_input_context']['pending_inputs']==0)
 ck('no sorry/admit/native_decide in new source',not re.search(r'\b(?:sorry|admit|native_decide)\b',src.decode()+aud.decode()))
 closure=j(P/'EXACT_SOURCE_CLOSURE.json');ck('exact44/80/5 full closure',closure['accepted_inputs']==43 and closure['total_nodes']==44 and closure['project_edges']==80 and closure['standard_edges']==5 and closure['direct_imports']==[name] and closure['pending_dependency_modules']==[])
 claim=j(P/'ACTUAL_NATIVE_CLAIM.json')['task'];ck('genuine root64fence1 issuance snapshot',claim['taskId']=='p196-r64-eight18-native-43-1-1' and claim['fence']==pins['native_task_fence']==1 and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['updatedAt']==1798247125530)
 workflow=(P/'WORKFLOW.yml').read_text();ck('first push exact90min read-only route',"branches: [research/f86-eight18-native-20261225]" in workflow and 'timeout-minutes: 90' in workflow and "github.run_attempt == 1" in workflow and 'contents: read' in workflow and 'actions: read' in workflow and 'cancel-in-progress: false' in workflow)
 ck('only new exact endpoint three stages in scope',j(P/'SCOPE.json')['scope']==scope and j(P/'SCOPE.json')['old_input_compiles']==j(P/'SCOPE.json')['old_input_replays']==j(P/'SCOPE.json')['old_input_audits']==0)
 report={'schema':1,'status':req['status_required'],'reviewer':'root64','candidate':{'commit':'d53669073df28b1537dd0e4ba6f2a2b41b43dbad','tree':'d6fee5e02755fb1fa595453188531905f7c23490','sole_parent':'ce35469cccdab556e9bd38ee1f9bd947e821cb2a','root':'research/checkpoints/f86-eight18-native-20261225','packet_tree':'303adbc161f6e13f9e0a7eb708025384da4a1c34'},'approved_scope':scope,'approved_limits':limits,'approved_code_sha256':req['approved_code_sha256'],'approved_immutable_input_sha256':{k:v for k,v in pins['files'].items() if k!='INDEPENDENT_CONTROL_REVIEW.json'},'approved_workflow_sha256':specs['WORKFLOW.yml']['sha256'],'approved_input_handoff_sha256':specs['ACCEPTED43_HANDOFF.json']['sha256'],'source_review_commit':'f88f264c48c263729040577126fa49077c311ed5','source':sp(src),'audit':sp(aud),'literal_full_type':literal,'static_verification':{'check_count':len(C),'all_pass':True,'actual_files':881,'current_complete_remote_bodies':37,'whole_parent_preserved':830,'operative_baseline_preserved':787,'immutable_approval_rows':879,'native_processes':0},'independence':'Uniform authored these controls. Root did not edit them; root collected and previously accepted Eight49 original and uses that genuine historical receipt. This is independent current control review, not new native acceptance.','findings':['The current43 inputs are original42 plus accepted Eight49, with the historical different43rd Compatibility manifest retained separately.','Complete current source/audit retain original17/14 and same canonical histories; genuine Cap review is consumed through its actual fields.','All15 controller/7workflow/14config changes have complete inverses. Three helpers, runtime manifest and3921 native body are unchanged; entire main differs only in two receipt labels.','No old input compile/replay/audit is selected. Exact original object/null trace/key/mode provenance and runtime guards remain enforced.','The packet remains disabled; only exact final review/pins/workflow substitution and fresh root ownership/route checks may precede the first attempt.'],'limitations':{'controller_or_helper_invocations':0,'Lean_or_checker_invocations':0,'finite_model_reruns':0,'provider_or_artifact_acquisitions':0,'current_physical_restoration':False,'native_acceptance':False,'fresh_lease_check_pending':True},'blocking_findings':[],'P196_status':'UNDECIDED'}
 report['reviewer_protocol_corrections']=['Initial reviewer incorrectly expected all830 historical parent files locally;787operative bodies are materialized, while43accepted-original evidence files are authenticated as unchanged by the complete parent subtree.','Initial inverse checker counted overlapping replacement strings; corrected it to use exact recorded offsets and full final inverse identity.','Initial native-span checker looked for one AST function; the historically pinned3921-byte body is the stage function plus bounded launch loop. Candidate source/controls were never changed.']
 out('INDEPENDENT_CONTROL_REVIEW.json',report);out('INDEPENDENT_BINDINGS.json',{'schema':1,'checks':C,'actual_current_tree':tree,'actual_parent_tree':oldtree,'exact_only_new_packet_delta':delta,'current37_complete_readbacks':reads,'full_current_files':specs,'config_delta':cd,'original_input_handoff':handoff,'closure':closure})
 shutil.copy2(__file__,O/'verify_controls.py');out('PUBLICATION_BINDINGS.json',{'schema':1,'files':{str(f.relative_to(O)):sp(f.read_bytes()) for f in O.rglob('*') if f.is_file() and f.name!='PUBLICATION_BINDINGS.json'},'self_excluded':True})
 root='research/checkpoints/f86-eight18-independent-control-review-20261225';payload=[{'path':root+'/'+str(f.relative_to(O)),'mode':'100644','type':'blob','content':f.read_text()} for f in sorted(O.rglob('*')) if f.is_file()];p=Path('/home/agent/root_eight18_control_review_payload.json');p.write_text(json.dumps(payload,ensure_ascii=False));print(json.dumps({'status':'PASS','checks':len(C),'files':len(payload),'review':sp((O/'INDEPENDENT_CONTROL_REVIEW.json').read_bytes()),'payload_chars':len(p.read_text())}))
try:run()
except Exception as e:
 O.mkdir(parents=True,exist_ok=True);(O.parent/'REVIEW_ATTEMPT_FAILURE.json').write_text(json.dumps({'error':str(e),'checks':C,'candidate_unchanged':True,'native_processes':0},indent=2)+'\n');raise
