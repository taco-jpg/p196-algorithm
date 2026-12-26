from pathlib import Path
import json,hashlib,ast,re,textwrap
P=Path('/home/agent/audit_nine71_gate_0001/packet');O=Path('/home/agent/root_nine71_control_review_0001');O.mkdir(exist_ok=True);M=json.loads(Path('/home/agent/root_nine71_control_review_metadata_v2.json').read_text());REMOTE=json.loads(Path('/home/agent/root_nine71_control_review_remote.json').read_text());checks=[]
def need(v,s):
 checks.append({'check':s,'passed':bool(v)})
 if not v:raise AssertionError(s)
def sha(b):return hashlib.sha256(b).hexdigest()
def info(b):return {'bytes':len(b),'sha256':sha(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def raw(n):return (P/n).read_bytes()
def txt(n):return raw(n).decode()
def obj(n):return json.loads(raw(n))
def fmap(s):
 ls=s.splitlines(True);return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
actual={str(p.relative_to(P)):info(p.read_bytes()) for p in P.rglob('*') if p.is_file()};tr={r['path']:r for r in M['packet']['tree'] if r['type']=='blob'}
need(not M['packet']['truncated'] and len(actual)==len(tr)==1048 and set(actual)==set(tr),'complete1048 actual candidate bodies')
for n,v in actual.items():need((v['git_blob_sha1'],v['bytes'],v['mode'])==(tr[n]['sha'],tr[n]['size'],tr[n]['mode']),'actual entire Git body '+n)
need(M['commit']['sha']=='e4736968cbf97483116a357b247e11c2b2907db6' and M['commit']['tree']['sha']=='e64ee943a7b1ae356ee794a0dc9cc778cf6dbe30' and [x['sha'] for x in M['commit']['parents']]==['6e732bdf97cf2c0b0138d2c2b850131e4efb715f'],'exact candidate commit and genuine-review sole parent')
for level in M['shallow_delta']:
 a={r['path']:(r['sha'],r['mode'],r['type']) for r in level['candidate']['tree']};b={r['path']:(r['sha'],r['mode'],r['type']) for r in level['parent']['tree']};need(not level['candidate']['truncated'] and not level['parent']['truncated'] and {n for n in set(a)|set(b) if a.get(n)!=b.get(n)}=={level['key']},'whole repository sole subtree change '+level['key'])
need('f86-nine71-native-20261225' not in b and a['f86-nine71-native-20261225'][0]==M['packet']['sha'],'only new inactive packet; active workflows unchanged')
for r in REMOTE:need(r['content'].encode()==raw(r['path']) and r['sha']==actual[r['path']]['git_blob_sha1'],'fresh complete critical body '+r['path'])
need(len(REMOTE)==28,'28 complete current critical source/control reads')
pins=obj('gate_pins.json');req=obj('CONTROL_REVIEW_REQUIREMENTS.json');expected=req['required_fields'];oldpins=obj('prior/actual59_before_nine71/gate_pins.json');scope={'accepted_inputs':59,'new_modules':2,'new_endpoints':2,'native_stages':6};limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
pending=obj('INDEPENDENT_CONTROL_REVIEW.json');need(pins['enabled'] is False and len(pins['activation_blockers'])==2 and pending['status']=='PENDING_INDEPENDENT_CONTROL_REVIEW' and pending['approved'] is False and pending['candidate_enabled'] is False,'honest inactive pending current controls')
need(pins['new_scope']==scope==expected['approved_scope'] and pins['limits']==oldpins['limits']==limits==expected['approved_limits'],'exact59/2/2/6 and unchanged individual process limits')
need(len(pins['files'])==1047 and set(pins['files'])==set(actual)-{'gate_pins.json'},'complete1047 operative pins')
for n,h in pins['files'].items():need(h==actual[n]['sha256'],'current operative pin '+n)
approved={n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'};need(len(approved)==1046 and pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']},'1046 immutable approvals and exact two-field review descriptor')
for fn,count in [('SOURCE_MANIFEST.json',1044),('BODY_BINDINGS.json',1045)]:
 d=obj(fn);need(d['row_count']==len(d['files'])==count and {r['path'] for r in d['files']}==set(actual)-set(d['excluded']),'complete exact inventory '+fn)
 for r in d['files']:need({k:r[k] for k in ['bytes','sha256','git_blob_sha1','mode']}==actual[r['path']],'full inventory body '+fn+' '+r['path'])
oldtree={r['path']:r for r in M['baseline']['tree'] if r['type']=='blob'};pres=obj('BASELINE_PRESERVATION.json');need(not M['baseline']['truncated'] and pres['original_count']==len(oldtree)==len(pres['rows'])==915 and {r['original_path'] for r in pres['rows']}==set(oldtree),'all915 original controls and histories preserved')
for r in pres['rows']:
 t=oldtree[r['original_path']];v=actual[r['current_original_locator']];need((v['bytes'],v['git_blob_sha1'],v['mode'])==(t['size'],t['sha'],t['mode']) and all(v[k]==r[k] for k in v),'complete baseline identity '+r['original_path'])
oldreview=obj('prior/actual59_control_review/INDEPENDENT_CONTROL_REVIEW.json');need(oldreview['status']=='PASS_NINE76_ACTUAL59_SOURCE_CONTROL_REVIEW_INACTIVE' and oldreview['approved_immutable_input_sha256']=={n:h for n,h in oldpins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'} and actual['prior/actual59_control_review/INDEPENDENT_CONTROL_REVIEW.json']['sha256']=='5863ada7c720b991d2c23277954b79239ed44a368efe3597a06fc0587079b87d','genuine complete baseline independent approval')
def inverse(fn,count):
 d=obj(fn);before=txt(d['baseline_file']);after=txt(d['current_file']);need(len(d['groups'])==count and {k:d['original'][k] for k in ['bytes','sha256','git_blob_sha1']}=={k:info(before.encode())[k] for k in ['bytes','sha256','git_blob_sha1']} and {k:d['current'][k] for k in ['bytes','sha256','git_blob_sha1']}=={k:info(after.encode())[k] for k in ['bytes','sha256','git_blob_sha1']},'complete delta identities '+fn);s=before
 for g in d['groups']:need(s.count(g['before'])==g['occurrences'],'forward exact '+fn+' '+g['label']);s=s.replace(g['before'],g['after'])
 need(s==after,'whole forward exact '+fn)
 for g in reversed(d['groups']):need(s.count(g['after'])==g['occurrences'],'reverse exact '+fn+' '+g['label']);s=s.replace(g['after'],g['before'])
 need(s==before,'whole inverse exact '+fn)
 return before,after
oc,nc=inverse('CONTROLLER_DELTA.json',23);oi,ni=inverse('INPUT71_DELTA.json',10);ow,nw=inverse('WORKFLOW_DELTA.json',7)
of,nf=fmap(oc),fmap(nc);need(of.keys()==nf.keys() and {n for n in of if of[n]!=nf[n]}=={'selected_module_path','preflight','main'},'only explicit target/path/preflight/main changes')
for n in of:
 if n not in {'selected_module_path','preflight','main'}:need(of[n]==nf[n],'entire unchanged controller function '+n)
af,bf=fmap(oi),fmap(ni);need(af.keys()==bf.keys() and {n for n in af if af[n]!=bf[n]}=={'validate'},'only source graph validation changes in input adapter')
for n in af:
 if n!='validate':need(af[n]==bf[n],'entire unchanged59 admission/restoration function '+n)
need(txt('input59.py')==oi,'original input59 adapter retained whole')
native=lambda s:s[s.index('        def stage('):s.index('        need(len(record[\"targets\"])')]
need(native(oc)==native(nc) and len(native(nc).encode())==3941 and sha(native(nc).encode())=='38dadde156a2050a9dea3c4527b8eaa490e85edbaf7f425ee761e3887007851f','entire3941 native stage and ordered selected loop unchanged')
bd=obj('NATIVE_BODY_BINDING.json')
for n,v in bd['accepted59_restoration_and_admission_functions_unchanged'].items():need(sha(bf[n].encode())==v['sha256'] and len(bf[n].encode())==v['bytes'],'declared whole original function binding '+n)
cfg=obj('CONFIG_DELTA.json');c={k:v for k,v in oldpins.items() if k!='files'};need(len(cfg['non_files_replacements'])==8,'exact eight nonfiles config changes')
for g in cfg['non_files_replacements']:
 k=g['key'];need((k in c)==g['before_present'] and c.get(k)==g['before'],'config forward '+k)
 if g['after_present']:c[k]=g['after']
 else:c.pop(k,None)
need(c=={k:v for k,v in pins.items() if k!='files'},'entire nonfiles config forward')
for g in reversed(cfg['non_files_replacements']):
 k=g['key'];need((k in c)==g['after_present'] and c.get(k)==g['after'],'config inverse '+k)
 if g['before_present']:c[k]=g['before']
 else:c.pop(k,None)
need(c=={k:v for k,v in oldpins.items() if k!='files'},'entire nonfiles config inverse')
for r in obj('METADATA_DELTA.json')['complete_body_replacements']:
 need({k:actual[r['before_file']][k] for k in r['before']}==r['before'] and {k:actual[r['path']][k] for k in r['after']}==r['after'],'complete recoverable metadata replacement '+r['path'])
claim=obj('ACTUAL_NATIVE_CLAIM.json');claim=claim['task'] if 'task' in claim else claim;need(claim['taskId']=='p196-r64-nine71-native-59-2-2' and claim['fence']==pins['native_task_fence']==1 and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['status']=='active' and claim['resultEventId'] is None and claim['expiresAt']-claim['updatedAt']==900000,'genuine exact frozen first-fence issuance')
need('type(claim.get("fence")) is int and claim["fence"] == 1' in nf['preflight'] and 'type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1' in nf['preflight'],'strict actual integer first-fence equality guard')
authority=obj('SOURCE_AUTHORITIES.json');sr=obj('source_reviews/INDEPENDENT_SOURCE_REVIEW.json');need(actual['source_reviews/INDEPENDENT_SOURCE_REVIEW.json']['sha256']==req['source_review_sha256']=='582c67e39f26ae2d68e4c3eba521140740de0b5e1aff7aa4510f024435dbc5e2' and sr['status']=='PASS_UNCOMPILED' and sr['candidate']['commit']=='7fd5547264a20735b0e813cdad5b5c8188a55f1a' and sr['verification']['total_static_checks']==792 and sr['verification']['failed_checks']==0,'complete genuine current source review')
need(sr['exact_source_scope']=={'new_modules':2,'endpoints':2} and sr['decision']['source_review_passed'] is True and sr['decision']['compiled'] is False and sr['decision']['native_accepted'] is False and sr['decision']['blocking_findings_remaining']==[],'actual current source-only review schema')
fc=sr['complete_source_review']['finite_certificate_review'];need(fc['rows']==62 and fc['independent_fixed_guards']==74670 and fc['violations']==0 and fc['unchanged_after_repair'] is True and fc['duplicate_finite_evaluation_for_repair'] is False,'all62 original certificate bodies and74670 historical checks retained; no reexecution')
ends=obj('ENDPOINTS.json')['endpoints'];api=obj('PUBLIC_TYPES.json');need(api==sr['complete_source_review']['original_public_context']['public_types'] and len(ends)==len(pins['targets'])==len(sr['endpoints'])==2,'both complete reviewed public contracts')
for i,(target,row,approved_endpoint) in enumerate(zip(pins['targets'],ends,sr['endpoints'])):
 source=txt(target['source_file']);audit=txt(target['audit_file']);ep=target['endpoints'][0];lit=source.split('theorem '+ep.rsplit('.',1)[1],1)[1].split(' := by',1)[0];alit=audit.split('\nexample',1)[1].split(' :=',1)[0]
 need(len(target['endpoints'])==1 and target['module']==row['module']==approved_endpoint['module'] and ep==row['endpoint']==approved_endpoint['endpoint'],'exact ordered target endpoint '+str(i))
 for role,body in [('source',source),('audit',audit)]:need(sha(body.encode())==target[role+'_sha256']==row[role+'_sha256']==approved_endpoint[role]['sha256'] and len(body.encode())==target[role+'_bytes']==approved_endpoint[role]['bytes'],'complete genuine '+role+' '+str(i))
 need(lit==row['literal_type'] and alit==row['audit_literal_type'] and sha(lit.encode())==row['literal_type_sha256'] and sha(alit.encode())==row['audit_literal_type_sha256'],'whole literal source and audit bindings '+str(i))
 need(re.findall(r'(?m)^import\s+(\S+)\s*$',source)==target['source_imports'] and re.findall(r'(?m)^import\s+(\S+)\s*$',audit)==target['audit_imports'] and re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==[ep],'exact imports and full qualified audit endpoint '+str(i))
 need(not re.search(r'\b(sorry|admit|native_decide|unsafe|axiom)\b|#eval|run_cmd|run_tac',source),'no source admissions/unsafe alternate execution '+str(i))
 if i==0:need(row['definition_expanded_audit'] is True and row['original_binders'] is None and api['finite']['literal_audit']==audit and api['finite']['audit_expands']==['Prefix','SmallTen','Small','triple','jointSupport','support71'],'complete definition-expanded finite71 audit')
 else:need(row['definition_expanded_audit'] is False and row['original_binders']==17 and row['original_telescope_premises']==14 and lit==alit and api['actual']['original_premise_count']==14 and api['actual']['added_premises']==0 and api['actual']['additional_antecedents']==['columnSum d L 4 = 9','columnSum d L 5 = 9'],'literal complete actual17/14 with original conditional antecedents')
spec=obj('INPUT_SPEC59.json');oldspec=obj('prior/actual59_before_nine71/INPUT_SPEC59.json');closure=obj('EXACT_SOURCE_CLOSURE.json');need(spec['inputs']==oldspec['inputs'] and len(spec['inputs'])==59 and spec['accepted_inputs']==59,'entire59 accepted records unchanged')
graph={r['module']:r['imports'] for r in spec['inputs']};full={**graph,**{r['module']:r['source_imports'] for r in pins['targets']}};need(len(full)==61 and full==closure['imports'] and {r['module']:r['imports'] for r in spec['nodes']}==full and sum(d!='Std' for ds in full.values() for d in ds)==109 and sum(d=='Std' for ds in full.values() for d in ds)==8,'complete61-node109-project8-Std closure')
finite_source_record=next(r['source'] for r in spec['inputs'] if r['module']=='ThirdGrowthNinthSupport')
finite_source_names=[n for n,v in actual.items() if v['sha256']==finite_source_record['sha256']]
need(bool(finite_source_names) and all(re.findall(r'(?m)^import\s+(\S+)\s*$',txt(n))==graph['ThirdGrowthNinthSupport'] for n in finite_source_names),'entire original finite76 source imports bind exact dependency')
need('P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNinthThirdGrowthSupport' not in full and 'P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthSixteenSupport' not in full and graph['ThirdGrowthNinthSupport']==['ThirdGrowthZeroSupport'],'no actual76/Sixteen dependency; original finite76 remains an accepted input')
seen=set();active=set()
def visit(n):
 if n=='Std':return
 need(n in full and n not in active,'closed acyclic dependency '+n)
 if n in seen:return
 active.add(n)
 for d in full[n]:visit(d)
 active.remove(n);seen.add(n)
visit(pins['targets'][1]['module']);need(seen==set(full),'whole current closure reachable')
finite=obj('finite_component/FINITE_COMPONENT_ADMISSION.json');need(finite['status']=='ACCEPTED_ORIGINAL_FINITE_COMPONENT' and finite['original']['run_id']==51861439237 and finite['component_stage_count']==3 and [x['stage'] for x in finite['component_stages']]==['compile','official_replay','imported_audit'] and all(x['status']=='passed' and x['returncode']==0 for x in finite['component_stages']),'only genuinely accepted original finite component reused')
fo=finite['object'];rawfinite=raw('finite_component/'+fo['file']);need(len(rawfinite)==fo['bytes']==1091728 and sha(rawfinite)==fo['sha256']=='c67462ed8a90fa8d65169e39705fc2dc15f2be167728183c00ca77994b366194' and info(rawfinite)['git_blob_sha1']==fo['git_blob_sha1']=='3e72a2b92cc0e9585d79fede99ac337b6abded46' and fo['archive_mode']==420,'entire original finite object bytes and original0644')
need(finite['endpoint_axioms']=={'ThirdGrowthNinthSupport.joint_support':['propext','Quot.sound']} and finite['trace_sha256'] is None and finite['canonical_replay_key'] is None,'exact finite original axiom subset and original nulls')
need(authority['finite_component_admission_commit']=='1eff98f9bd9f7eef0aee120cbf0399cd7a4f1cd0' and actual['finite_component/FINITE_COMPONENT_ADMISSION.json']['sha256']==authority['finite_component_admission_sha256'] and authority['accepted_finite_native_stages']==0 and bd['accepted_finite76_compile_replay_audit_allowed'] is False,'separate admitted finite custody supersedes historical pending record without rewriting it')
need(pins['runtime']==oldpins['runtime'] and pins['closure']==oldpins['closure'] and pins['closure']['expected_import_count']==56 and pins['complete_input_boundary']==oldpins['complete_input_boundary'],'unchanged56 global manifest versus full59 boundary; runtime exact')
rr=obj('runtime_manifest.json')['files'];by={r['path']:r for r in rr};need(len(rr)==len(by)==5145 and pins['runtime']['actual_runtime_entry_count']==5151 and sha(json.dumps(by,sort_keys=True,separators=(',',':')).encode())=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229' and sum(r['type']=='symlink' for r in rr)==12 and all('mode' not in r for r in rr if r['type']=='symlink'),'exact5151 runtime with12 historical unknown symlink modes')
need(expected['approved_code_sha256']=={n:actual[n]['sha256'] for n in expected['approved_code_sha256']} and len(expected['approved_code_sha256'])==6 and expected['approved_workflow_sha256']==actual['WORKFLOW.yml']['sha256'] and expected['approved_input_handoff_sha256']==actual['INPUTS59_HANDOFF.json']['sha256'],'all six executable code, workflow and full input handoff pins')
need(expected['approved_stage_order']==bd['stage_order']==[[t['module'],s] for t in pins['targets'] for s in ['compile','official_replay','imported_audit']] and bd['native_launches_allowed']==6 and 'timeout-minutes: 150' in nw and bd['outer_job_minutes']==150,'exact six new stages and outer envelope for unchanged20-minute per-stage bounds')
parts=[];ls=nw.splitlines();i=0
while i<len(ls):
 if "<<'PY'" in ls[i]:
  j=i+1
  while j<len(ls) and ls[j].strip()!='PY':j+=1
  body=textwrap.dedent('\n'.join(ls[i+1:j]))+'\n';ast.parse(body);parts.append(info(body.encode()));i=j
 i+=1
need(len(parts)==3 and nw.index("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)")<nw.index("with zipfile.ZipFile(out,'r') as saved:") and "'native_acceptance_claimed':False" in nw,'all three workflow heredocs parse; transport follows original sealing and never asserts acceptance')
notes=obj('NINE71_AUTHOR_PREPARATION_OBSERVATIONS.json');companion=obj('source_reviews/INDEPENDENT_BINDINGS.json')
for path,pointer in notes['projection_json_pointers'].items():
 value=companion
 for key in pointer.strip('/').split('/'):value=value[key]
 need(obj(path)==value,'explicit reconstructed historical data projection '+path)
need(notes['candidate_code_or_helper_execution']==notes['native_processes']==notes['provider_original_reacquisitions']==0 and len(notes['observed_preparation_failures'])==3,'author preparation failures preserved; no hidden execution')
review={'schema':1,'status':req['required_status'],'reviewer':'/root','candidate':{'commit':M['commit']['sha'],'tree':M['commit']['tree']['sha'],'packet_tree':M['packet']['sha'],'packet_root':'research/checkpoints/f86-nine71-native-20261225','sole_parent':M['commit']['parents'][0]['sha']},'independence':{'current_controls_author':'/root/audit_existing','current_reviewer_authored_current_controls':False,'new_source_author':'/root/cap_continuation','genuine_source_review':'073ca702408cedcf580fdddf893873cb5781c884','baseline_genuine_control_review':'6e732bdf97cf2c0b0138d2c2b850131e4efb715f'},**expected,'approved_immutable_input_sha256':dict(sorted(approved.items())),'operative_control_review_descriptor':'Exactly {file,sha256}.','full_source_contracts':ends,'genuine_source_authority':authority,'preservation':{'actual_candidate_bodies':1048,'complete_original_baseline_bodies':915,'controller_inverse_groups':23,'input_adapter_inverse_groups':10,'workflow_inverse_groups':7,'nonfiles_config_inverse_groups':8,'native_body':info(native(nc).encode()),'all59_admission_and_restoration_functions_unchanged':True,'accepted_finite_object':fo,'accepted_finite_stage_repetitions':0,'runtime_entries':5151,'historical_unknown_symlink_modes':12,'original0644_not_conflated_with_current0444':True},'verification':{'checks':len(checks),'failed_checks':0,'fresh_complete_body_reads':28,'actual_Git_bindings':1048,'whole_repository_delta':'Only new inactive checkpoint; all active workflows and existing files unchanged.'},'current_frozen_claim':claim,'allowed_root_finalization':req['allowed_root_finalization'],'pending_live_checks':['Fresh live root64/f1 renewal','Fresh new route404 and zero prior original push runs','Fresh current main/default workflow_run handler','Exact final enabled metadata-only --check'],'blocking_findings':[],'execution':{'controller':0,'input_adapter':0,'Lean':0,'checker':0,'native':0,'finite_model':0,'provider_original_requests':0,'ref_mutations':0},'limitations':['Source/control review only: both current endpoints remain uncompiled.','The complete genuine source review historical pending finite record remains unchanged; separate accepted original finite admission supplies the exact59th input.','No accepted finite or actual source/object is recompiled or replayed.','Default-main workflow_run effects are not excluded by the branch-local preservation check.'],'P196_status':'UNDECIDED'}
bindings={'schema':1,'candidate':review['candidate'],'checks':checks,'actual_files':[{'path':n,**v} for n,v in actual.items()],'fresh_complete_reads':[{'path':r['path'],'git_blob_sha1':r['sha'],'chars':len(r['content'])} for r in REMOTE],'shallow_delta':[{'key':x['key'],'candidate':x['candidate']['sha'],'parent':x['parent']['sha']} for x in M['shallow_delta']],'complete_current_source_review':sr,'complete_input_source_graph':full,'whole_unchanged_admission_functions':bd['accepted59_restoration_and_admission_functions_unchanged'],'workflow_heredoc_bindings':parts,'all_candidate_scripts_treated_as_data':True}
for n,v in [('INDEPENDENT_CONTROL_REVIEW.json',review),('INDEPENDENT_BINDINGS.json',bindings)]: (O/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'outputs':[{'name':n,**info((O/n).read_bytes())} for n in ['INDEPENDENT_CONTROL_REVIEW.json','INDEPENDENT_BINDINGS.json']]}))
