#!/usr/bin/env python3
"""Independent whole-current DATA review. No candidate or helper code is executed."""
import hashlib,json,re

def fingerprint(value):
 b=value.encode("utf8") if isinstance(value,str) else value
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"mode":"100644"}

def hash_entries(entries):
 entries=sorted(entries,key=lambda e:(e["path"]+("/" if e["type"]=="tree" else "")).encode())
 b=b"".join(("40000" if e["type"]=="tree" else e["mode"]).encode()+b" "+e["path"].encode()+b"\0"+bytes.fromhex(e["sha"]) for e in entries)
 return hashlib.sha1(b"tree "+str(len(b)).encode()+b"\0"+b).hexdigest()

def tree_hash(rows):
 nodes={"":[]}
 for r in rows:
  parts=r["path"].split("/");parent="/".join(parts[:-1])
  nodes.setdefault(parent,[]).append({"path":parts[-1],"mode":r["mode"],"type":"blob","sha":r["git_blob_sha1"]})
  for i in range(1,len(parts)):
   nodes.setdefault("/".join(parts[:i]),[])
 for path in sorted((p for p in nodes if p),key=lambda p:p.count("/"),reverse=True):
  parent,_,name=path.rpartition("/")
  nodes.setdefault(parent,[]).append({"path":name,"mode":"040000","type":"tree","sha":hash_entries(nodes[path])})
 return hash_entries(nodes[""])

def verify(data):
 F,G=data['files'],data['git']; checks=[]; names=set()
 def ck(n,v):
  if n in names:raise ValueError('Duplicate check '+n)
  names.add(n);checks.append({'check':n,'passed':bool(v)})
 def eq(n,a,b):ck(n,a==b)
 def j(n):return json.loads(F[n])
 def pin(n,b,r):eq(n,fingerprint(b),{k:r[k] for k in ('bytes','sha256','git_blob_sha1','mode')})
 def subset(r):return {k:r[k] for k in ('bytes','sha256','git_blob_sha1','mode')}
 def imports(t):return re.findall(r'^import\s+(\S+)\s*$',t,re.M)
 scope={'accepted_inputs':54,'new_modules':2,'new_endpoints':2,'native_stages':6}
 limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
 status='PASS_FOURTEEN_FIRST_DEPARTURE_ZERO_EXCLUSION54_SOURCE_CONTROL_REVIEW_INACTIVE'
 candidate='fcc3f7bec77b576160a325b6bb81131437ad66fd';parent='7eba07a590e6dcf19890edfc1b4631cb06f7d73a'
 packet='37fb94be67b0965a56ac266407481db5703c482a';rootname='f86-fourteen-first-departure-zero-exclusion-native-20261225'
 prior='original53/';pins=j('gate_pins.json');old=j(prior+'gate_pins.json');req=j('CONTROL_REVIEW_REQUIREMENTS.json')
 maps=j('BODY_BINDINGS.json');rows=maps['rows']+[{'path':n,**fingerprint(F[n])} for n in maps['excluded']]
 rows=sorted(rows,key=lambda r:r['path']);idx={r['path']:r for r in rows}
 eq('candidate_sha',G['current_commit']['sha'],candidate);eq('sole_preserved_f1_parent',[x['sha'] for x in G['current_commit']['parents']],[parent])
 eq('current_root_tree',G['current_commit']['tree']['sha'],'6ff1049f2cff7d0acb063eef803ee128d473d670')
 eq('current_2870_unique_rows',len(idx),2870);eq('current_packet_reconstruction',tree_hash(rows),packet)
 raw={r['path']:r for r in G['current_packet']['tree'] if r['type']=='blob'}
 eq('raw_current_domain',set(raw),set(idx));eq('current_raw_packet',G['current_packet']['sha'],packet)
 for n,r in sorted(idx.items()):
  eq('actual_git:'+n,(r['mode'],r['bytes'],r['git_blob_sha1']),(raw[n]['mode'],raw[n]['size'],raw[n]['sha']))
  ck('safe_identity:'+n,r['mode']=='100644' and not n.startswith('/') and all(x not in ('','.','..') and x.upper()!='TRANSFER_PRIVATE.JSON' for x in n.split('/')) and re.fullmatch('[0-9a-f]{64}',r['sha256']))
  eq('operative_pin:'+n,r['sha256'],fingerprint(F[n])['sha256'] if n=='gate_pins.json' else pins['files'][n])
 eq('pins_exact_domain',set(pins['files']),set(idx)-{'gate_pins.json'})
 eq('maps_whole_equality',F['BODY_BINDINGS.json'],F['SOURCE_MANIFEST.json'])
 eq('map_exclusions',maps['excluded'],['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json'])
 eq('map_current_count',maps['current_total_files'],2870)
 recipe=j('AUTHOR_DATA_INPUT_RECIPE.json');eq('ordered_complete_recipe',list(F),recipe['paths']);eq('323_complete_texts',len(F),323)
 for n,b in F.items():pin('whole_text:'+n,b,idx[n])
 for key in ('current_packet','parent_packet'):
  d=G[key];eq('untruncated:'+key,d['truncated'],False);wanted={'':d['sha']};children={'':[]}
  for e in d['tree']:
   par,_,name=e['path'].rpartition('/');children.setdefault(par,[]).append({**e,'path':name})
   if e['type']=='tree':wanted[e['path']]=e['sha'];children.setdefault(e['path'],[])
  for n,es in sorted(children.items()):eq('recursive_tree:'+key+':'+n,hash_entries(es),wanted[n])
 for k in ('current_root','parent_root','current_research','parent_research','current_checkpoints','parent_checkpoints'):
  eq('spine_tree:'+k,hash_entries(G[k]['tree']),G[k]['sha']);eq('spine_complete:'+k,G[k]['truncated'],False)
 for a,b,x in [('current_root','parent_root','research'),('current_research','parent_research','checkpoints'),('current_checkpoints','parent_checkpoints',rootname)]:
  trim=lambda d:[{k:r[k] for k in ('path','mode','type','sha')} for r in G[d]['tree'] if r['path']!=x]
  eq('outside_packet:'+a,trim(a),trim(b))
 eq('current_spine_endpoint',[r['sha'] for r in G['current_checkpoints']['tree'] if r['path']==rootname],[packet])
 previous={r['path']:r for r in G['parent_packet']['tree'] if r['type']=='blob'}
 added=sorted(set(raw)-set(previous));deleted=sorted(set(previous)-set(raw));modified=sorted(n for n in set(raw)&set(previous) if (raw[n]['sha'],raw[n]['mode'])!=(previous[n]['sha'],previous[n]['mode']))
 eq('exact_parent_delta_counts',(len(added),len(modified),len(deleted)),(18,13,0))
 compare=G['compare'];eq('compare_one_commit',compare['total_commits'],1)
 actual_diff={(r['filename'],r['status']) for r in compare['files']};prefix='research/checkpoints/'+rootname+'/'
 eq('compare_exact_path_status',actual_diff,{(prefix+n,'added') for n in added}|{(prefix+n,'modified') for n in modified})
 amendment=j('AUTHORITY_FENCE2_AMENDMENT.json');eq('exact_amended_paths',modified,sorted(amendment['changed_existing_paths']))
 for r in amendment['preserved_overwrites']:
  pin('whole_f1_overwrite:'+r['original_path'],F[r['file']],r)
  eq('f1_overwrite_original_git:'+r['original_path'],(r['mode'],r['bytes'],r['git_blob_sha1']),(previous[r['original_path']]['mode'],previous[r['original_path']]['size'],previous[r['original_path']]['sha']))
 eq('all_13_overwrites',len(amendment['preserved_overwrites']),13)
 eq('preserved_f1_scope',j('authority_history/fence1/gate_pins.json')['new_scope'],scope)
 claim={'taskId':'p196-r64-fourteen-first-departure-zero-exclusion-native-54-2-2','agentNumber':64,'owner':'bowen','fence':2,'expiresAt':1798331259663,'status':'active','resultEventId':None,'updatedAt':1798330359663}
 eq('actual_f2_claim',j('ACTUAL_NATIVE_CLAIM.json')['task'],claim);eq('claim_amendment',amendment['current_claim'],claim)
 eq('claim_requirements',req['current_claim'],claim);eq('claim_frozen_not_live',amendment['current_claim_is_frozen_issuance_not_live_check'],True)
 eq('disabled_current',(pins['enabled'],pins['native_task_fence']),(False,2));eq('exact_scope',pins['new_scope'],scope);eq('exact_limits',pins['limits'],limits)
 eq('strict_toolchain',pins['toolchain'],'leanprover/lean4:v4.19.0');eq('two_blockers',len(pins['activation_blockers']),2)
 eq('review_pending',j('INDEPENDENT_CONTROL_REVIEW.json')['status'],'PENDING_INDEPENDENT_SOURCE_CONTROL_REVIEW')
 eq('no_prefilled_approval',j('INDEPENDENT_CONTROL_REVIEW.json')['approved_immutable_input_sha256'],None)
 eq('requirements_status',req['required_status'],status);eq('requirements_scope',req['approved_scope'],scope);eq('requirements_limits',req['limits'],limits)
 eq('current_counts',[req['current_file_count'],req['pin_count'],req['immutable_approval_count']],[2870,2869,2868])
 eq('review_descriptor',pins['control_review'],{'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']})
 eq('closure_descriptor',pins['closure'],{'file':'accepted_imports.json','sha256':pins['files']['accepted_imports.json'],'expected_import_count':54})
 eq('seven_code_count',len(req['code_files']),7);eq('code_map',req['approved_code_sha256'],{n:fingerprint(F[n])['sha256'] for n in req['code_files']})
 eq('dedicated_branch',pins['proposed_branch'],'research/'+rootname);eq('dedicated_workflow',pins['proposed_workflow'],'.github/workflows/research-'+rootname+'.yml')
 final=j('FINALIZATION_CONTRACT.json');eq('root_only_finalization',final['root_only_dispatch_and_intake'],True);eq('finalization_claim',final['current_claim_snapshot'],claim)
 eq('strict_authority_successor',final['claim_recovery_requires_explicit_current_authority_amendment'],True)
 eq('current_native_null',j('READINESS.json')['new_target_native_acceptance'],None)
 ctl,wf=F['run_gate.py'],F['WORKFLOW.yml'];baseline=j('BASELINE53_PRESERVATION.json');oldreview=j(prior+'INDEPENDENT_CONTROL_REVIEW.json')
 basegit=j('ACTUAL_GIT_INPUTS.json');oldraw={r['path']:r for r in basegit['baseline_packet']['tree'] if r['type']=='blob'}
 eq('baseline_actual_commit',basegit['baseline_commit']['sha'],'96b18a6568c7eb9bda98c561ee67f2b3c73d7a28')
 eq('baseline_packet_id',basegit['baseline_packet']['sha'],'5bea42199bd07c65db947415b21ce9718d01e5a6')
 eq('baseline_2558_domain',len(oldraw),2558);eq('baseline_2558_preservation',len(baseline['files']),2558)
 br=[]
 for r in baseline['files']:
  n=r['original_path'];cur=r['current_path'];br.append({'path':n,**subset(r)})
  eq('baseline_actual_identity:'+n,(r['mode'],r['bytes'],r['git_blob_sha1']),(oldraw[n]['mode'],oldraw[n]['size'],oldraw[n]['sha']))
  eq('baseline_current_copy:'+n,subset(idx[cur]),subset(r));eq('baseline_exact_path:'+n,cur,prior+n)
  eq('baseline_pinned_hash:'+n,r['sha256'],fingerprint(F[prior+n])['sha256'] if n=='gate_pins.json' else old['files'][n])
 eq('baseline_whole_tree',tree_hash(br),basegit['baseline_packet']['sha'])
 eq('baseline_complete_pin_domain',{r['path'] for r in br},set(old['files'])|{'gate_pins.json'})
 eq('baseline_genuine_review_hash',fingerprint(F[prior+'INDEPENDENT_CONTROL_REVIEW.json'])['sha256'],'2a937c35bc0e64cd629862d28adf838c26937bf1c464e5f0e8fa0a93a48d91ef')
 eq('baseline_genuine_status',oldreview['status'],'PASS_FOURTEEN_FOUR_FIFTEENTH53_SOURCE_CONTROL_REVIEW_INACTIVE')
 eq('baseline_review_candidate',oldreview['candidate']['commit'],'f379a7083db425d3fb9b78fed4ae48238c77914f')
 eq('baseline_whole_immutable',oldreview['approved_immutable_input_sha256'],{n:h for n,h in old['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'})
 eq('baseline_full_code',oldreview['approved_code_sha256'],{n:old['files'][n] for n in oldreview['approved_code_sha256']})
 eq('baseline_limits',oldreview['approved_limits'],limits);eq('baseline_scope',oldreview['approved_scope'],{'accepted_inputs':53,'new_modules':1,'new_endpoints':1,'native_stages':3})
 eq('baseline_workflow',oldreview['approved_workflow_sha256'],old['files']['WORKFLOW.yml'])
 eq('baseline_handoff',oldreview['approved_input_handoff_sha256'],old['files']['ACCEPTED53_HANDOFF.json'])
 eq('actual_baseline_enabled',old['enabled'],True)
 for n in ('runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json'):
  eq('unchanged_whole_helper_runtime:'+n,F[n],F[prior+n])
 eq('runtime_exact_old',pins['runtime'],old['runtime'])
 eq('exact_runtime_manifest',fingerprint(F['runtime_manifest.json'])['sha256'],'7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9')
 for delta_name,cur,base,count in [('CONTROLLER_DELTA.json','run_gate.py',prior+'run_gate.py',9),('WORKFLOW_DELTA.json','WORKFLOW.yml',prior+'WORKFLOW.yml',8),('AUTHORITY_FENCE_DELTA.json','run_gate.py','authority_history/fence1/run_gate.py',1)]:
  d=j(delta_name);eq('inverse_count:'+delta_name,len(d['groups']),count);pin('delta_before:'+delta_name,F[base],d['before']);pin('delta_after:'+delta_name,F[cur],d['after']);s=F[base]
  for i,g in enumerate(d['groups']):
   eq('forward_count:'+delta_name+':'+str(i),s.count(g['before']),g['occurrences']);pin('forward_before_pin:'+delta_name+':'+str(i),g['before'],g['before_identity']);pin('forward_after_pin:'+delta_name+':'+str(i),g['after'],g['after_identity']);s=s.replace(g['before'],g['after'])
  eq('whole_forward:'+delta_name,s,F[cur])
  for i,g in reversed(list(enumerate(d['groups']))):eq('inverse_count:'+delta_name+':'+str(i),s.count(g['after']),g['occurrences']);s=s.replace(g['after'],g['before'])
  eq('whole_inverse:'+delta_name,s,F[base])
 cfg=j('CONFIG_DELTA.json');eq('16_config_groups',len(cfg['groups']),16);strip=lambda x:{k:v for k,v in x.items() if k!='files'};c=strip(old)
 for g in cfg['groups']:
  eq('config_before_presence:'+g['key'],g['key'] in c,g['had_before']);eq('config_before_value:'+g['key'],c.get(g['key']),g['before'])
  if g['had_after']:c[g['key']]=g['after']
  else:c.pop(g['key'],None)
 eq('whole_config_forward',c,strip(pins))
 for g in reversed(cfg['groups']):
  if g['had_before']:c[g['key']]=g['before']
  else:c.pop(g['key'],None)
 eq('whole_config_inverse',c,strip(old))
 body=lambda x:x[x.index('        def stage('):x.index('        need(len(record["targets"])')]
 eq('unchanged_complete_native_unit',body(ctl),body(F[prior+'run_gate.py']))
 eq('native3921_identity',(len(body(ctl).encode()),fingerprint(body(ctl))['sha256']),(3921,'cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4'))
 pin('native_unit_metadata',body(ctl),j('NATIVE_BODY_BINDING.json')['identity'])
 for marker in ['type(claim.get("fence")) is int and claim["fence"] == 2','type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 2','review.get("approved_immutable_input_sha256") == immutable','set(files)|{"gate_pins.json"}','"expected_import_count":54','len(record["targets"]) == 2 and len(record["stages"]) == 6','record["native_processes_started"] == 6 and record["native_launch_attempts"] == 6']:
  ck('current_strict_control:'+marker,marker in ctl)
 native=body(ctl)
 for marker in ['proc.wait(timeout=WALL_SECONDS)','os.killpg(proc.pid, signal.SIGKILL)','raise RuntimeError("Actual stage failure: " + label)','Same-object replay identity changed','Same-object imported audit identity changed','"trace_sha256": None, "canonical_replay_key": None','postcheck(new_object if row["returncode"] != 0 else None)']:
  ck('native_semantic_guard:'+marker,marker in native)
 ck('ordered_three_stages',native.index('stage(target, "compile"')<native.index('stage(target, "official_replay"')<native.index('stage(target, "imported_audit"'))
 for marker in ['work.mkdir(parents=True, exist_ok=False)','Input/runtime/work roots must be disjoint','frozen_modes.update','Full runtime inventory failed before any native process','helper.check_state(object_root, plan, objects, frozen)','record["failure_runtime_postcheck"]','0o444','Original trace differs','Absent original key was fabricated']:
  ck('restoration_preservation_guard:'+marker,marker in ctl)
 manifest=j('accepted_imports.json');oldmanifest=j(prior+'accepted_imports.json');component=j('FIFTEENTH_ACCEPTED_COMPONENT.json');ad=j('admitted_fifteenth/ROOT_NATIVE_ACCEPTANCE.json');run=j('admitted_fifteenth/run.json');a=ad['targets'][0];r=component['row']
 eq('original53_exact_rows',manifest['imports'][:53],oldmanifest['imports']);eq('54th_exact_row',manifest['imports'][53:], [r])
 eq('provider_catalog_unchanged',manifest['providers'],oldmanifest['providers']);eq('provider_records_unchanged',manifest['records'],oldmanifest['records'])
 changed={'purpose','accepted_roots','imports','authority','fifteenth_extension_authority'}
 eq('all_other_provider_fields',{k:v for k,v in manifest.items() if k not in changed},{k:v for k,v in oldmanifest.items() if k not in changed})
 eq('admission_full_body',ad,component['root_acceptance']);eq('admission_immutable_hash',fingerprint(F['admitted_fifteenth/ROOT_NATIVE_ACCEPTANCE.json'])['sha256'],'195118c7514caff5d1f03b89ee585fa4b61afae9c5091feb02c432810f42300c')
 eq('admission_commit',component['root_acceptance_commit'],'1977277128bb8d9d11e9682f1daced59f68da2ab')
 eq('admission_status',ad['status'],'GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION');eq('admission_actual_counts',(ad['accepted_modules'],ad['accepted_endpoints'],ad['accepted_inputs_before'],ad['branch_closure_count_after']),(1,1,53,54))
 eq('admission_original_identity',(ad['original_run']['head'],ad['original_run']['run'],ad['original_run']['job'],ad['original_run']['attempt']),('96b18a6568c7eb9bda98c561ee67f2b3c73d7a28',52022362060,160849428518,1))
 eq('admission_custody','5482d2455fd98e4dbd9f5b659ed499ec297c2883',ad['original_selected_custody']['commit'])
 eq('accepted_module_source',r['source'],a['source']);eq('accepted_module_object',r['object'],a['object'])
 eq('accepted_object_identity',(a['object']['bytes'],a['object']['sha256'],a['object']['git_blob_sha1']),(2092800,'aa6c91bda0a71e4c3d84cb0a398277cad3d229bd903ebbe08a9e1bdf01625558','c6eb60a9cd374256fd690390757bebaa290f99af'))
 for role in ('source','audit','object'):
  provider=a[role];eq('admitted_mode:'+role,(provider['kind'],provider['mode'],provider['original_zip_mode'],provider['original_permission_mode']),('repository_file','100644',33188,420));eq('admitted_provider:'+role,provider['commit'],ad['original_selected_custody']['commit'])
 for role in ('source','audit'):pin('whole_admitted_'+role,F['admitted_fifteenth/'+role+'.lean.txt'],a[role])
 eq('accepted_trace_key',(a['trace_sha256'],a['canonical_replay_key']),(None,None));eq('original_unknown_runtime',(ad['original_compiler_binary_sha256'],ad['original_full_std_inventory']),(None,None))
 eq('preserved_original_qualifications',r['original_acceptance']['original_evidence_qualifications'],ad['original_evidence_qualifications'])
 eq('full_admitted_provenance',r['original_acceptance']['full_public_type'],a['complete_source_type']);eq('full_admitted_audit',r['original_acceptance']['full_audit_type'],a['complete_literal_audit_type'])
 eq('saved_original_receipt',fingerprint(F['admitted_fifteenth/run.json'])['sha256'],ad['native_receipt']['sha256'])
 eq('saved_original_stages',a['stages'],run['stages']);eq('original_three_passes',(run['status'],run['native_launch_attempts'],run['native_processes_started'],len(run['targets']),len(run['stages'])),('passed',3,3,1,3))
 for i,s in enumerate(run['stages']):
  pc=s['postcheck'];log=F['admitted_fifteenth/logs/'+s['log']]
  eq('original_stage_order:'+str(i),(s['module'],s['stage'],s['status'],s['returncode']),(r['module'],['compile','official_replay','imported_audit'][i],'passed',0));eq('original_exact_command:'+str(i),{k:s[k] for k in ad['exact_native_commands'][i]},ad['exact_native_commands'][i])
  eq('whole_original_log:'+str(i),fingerprint(log)['sha256'],s['log_sha256']);eq('original53_postguard:'+str(i),(pc['status'],pc['accepted_import_count'],pc['actual_link_count'],pc['failures'],pc['mode_failures']),('passed',53,53,[],[]))
  eq('original_same_object:'+str(i),pc['new_object_hashes'],{r['module'].replace('.','/')+'.olean':a['object']['sha256']})
  rt=pc['runtime'];eq('original_runtime_guard:'+str(i),(rt['status'],rt['actual_entries'],rt['declared_records'],rt['expected_records_sha256'],rt['actual_records_sha256'],rt['missing'],rt['extra'],rt['changed']),('passed',5151,5145,'8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229','8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229',[],[],[]))
  if i==1:eq('original_empty_replay',log,'')
  else:
   matches=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log,re.S);eq('original_full_axioms:'+str(i),[(n,[x.strip() for x in z.split(',')]) for n,z in matches],[(a['endpoints'][0],['propext','Classical.choice','Quot.sound'])]);ck('no_sorry_original:'+str(i),'sorryAx' not in log)
 targets=pins['targets'];bound=j('SOURCE_CURRENT_BINDINGS.json');endpoints=j('ENDPOINTS.json')['endpoints'];graph={x['module']:x['imports'] for x in manifest['imports']};tg={x['module']:x['source_imports'] for x in targets};full={**graph,**tg};closure=j('EXACT_SOURCE_CLOSURE.json')
 eq('source_closure_accepted',closure['accepted_graph'],graph);eq('source_closure_targets',closure['target_graph'],tg);eq('source_closure_all',closure['graph'],full)
 eq('closure56_92_5',(len(graph),len(full),sum(d.startswith('P196.') for ds in full.values() for d in ds),sum(d=='Std' for ds in full.values() for d in ds)),(54,56,92,5))
 ck('distinct54_cone',not any('FourteenFifthColumnSupport' in n or 'ThreeZeroCut' in n for n in full))
 eq('no_pending_accepted_inputs',(closure['pending_inputs'],closure['pending_admission_inputs']),(0,0))
 seen=set();active=set();order=[]
 def visit(n):
  if n=='Std':return
  if n in active or n not in full:raise ValueError('Cyclic or unavailable '+n)
  if n in seen:return
  active.add(n)
  for d in full[n]:visit(d)
  active.remove(n);seen.add(n);order.append(n)
 available=set(graph)
 for t in targets:
  ck('target_only_new:'+t['module'],t['module'] not in available);ck('target_imports_ready:'+t['module'],set(t['source_imports'])<=available);available.add(t['module']);visit(t['module'])
 eq('full_reachable_cone',seen,set(full));eq('full_topological_order',order,closure['topological_order'])
 prefix='P196.Actual196NongrowthAdjacency.'
 mods=[prefix+'OuterElevenTenEightSeventeenFourteenNineFirstDeparture',prefix+'OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion']
 eq('exact_target_order',[t['module'] for t in targets],mods);eq('selected_target_file',j('SELECTED_TARGETS.json'),targets)
 eq('source_authorities',pins['source_authorities'],bound['authorities']);eq('current_source_group_count',len(bound['groups']),5)
 eq('whole_source_group_counts',[len(g['files']) for g in bound['groups']],[99,18,83,11,16])
 for group in bound['groups']:
  eq('source_origin_tree:'+group['prefix'],tree_hash(group['files']),group['packet_tree'])
  eq('source_group_domain:'+group['prefix'],{n for n in idx if n.startswith(group['prefix']+'/')},{r['current_path'] for r in group['files']})
  for r in group['files']:
   pin('source_whole_origin:'+r['current_path'],F[r['current_path']],r);eq('source_actual_blob:'+r['current_path'],subset(idx[r['current_path']]),subset(r))
 genuine=[('4494a723f36c218fbd2cea8fe4afb872a3564f74','86bfd375d17df6295aea2c01f46fb1957249c530','1ddda132c3ebb2b866a7a02f6fae93dcb291224a765e1c17ca54fb03db314620'),('6caf9f4208373ddc0690077e4d3e632161782a2f','86cf384f9b1d826dc91af1c67f653a6ce0380ab8','15c286bdfbd6d5321da54838483341322365757d011e719d600448de0e23f6b3')]
 for i,t in enumerate(targets):
  n=t['module'];spec=bound['authorities'][n];review=j(spec['file']);ep=endpoints[i];source=F[t['source_file']];audit=F[t['audit_file']];short=t['endpoints'][0].rsplit('.',1)[1];marker='theorem '+short
  eq('real_source_authority:'+n,(spec['review_commit'],spec['candidate_commit'],fingerprint(F[spec['file']])['sha256']),genuine[i]);pin('whole_genuine_source_review:'+n,F[spec['file']],spec)
  eq('source_review_schema:'+n,(review['schema'],review['status'],review['candidate']['commit'],review['module'],review['endpoint'],review['exact_source_scope']),(1,'PASS_UNCOMPILED',genuine[i][1],n,t['endpoints'][0],{'new_modules':1,'endpoints':1}))
  eq('source_review_scope:'+n,(review['original_binders'],review['original_premises'],review['conclusion_implications'],review['new_public_premises']),(17,14,5,0));eq('source_not_accepted:'+n,review['native_acceptance'],None)
  eq('source_review_actual_checks:'+n,review['static_verification'],spec['static_verification']);eq('source_retained_prior:'+n,review[spec['retention_field']],True)
  eq('whole_source_pin:'+n,(len(source.encode()),fingerprint(source)['sha256']),(t['source_bytes'],t['source_sha256']));eq('whole_audit_pin:'+n,(len(audit.encode()),fingerprint(audit)['sha256']),(t['audit_bytes'],t['audit_sha256']))
  eq('source_imports:'+n,imports(source),t['source_imports']);eq('audit_imports:'+n,imports(audit),[n]);eq('source_print_names:'+n,re.findall(r'^#print axioms\s+(\S+)\s*$',source,re.M),[short]);eq('audit_print_names:'+n,re.findall(r'^#print axioms\s+(\S+)\s*$',audit,re.M),t['endpoints'])
  eq('unique_theorem_marker:'+n,source.count(marker),1);eq('unique_literal_audit:'+n,audit.count('\nexample\n'),1)
  st=source.split(marker,1)[1].split(' := by',1)[0];at=audit.split('\nexample',1)[1].split(' :=',1)[0]
  eq('complete_source_type:'+n,st,ep['literal_type']);eq('complete_literal_audit_type:'+n,at,ep['audit_literal_type']);eq('genuine_source_type:'+n,st,review['complete_source_type']);eq('genuine_literal_type:'+n,at,review['complete_literal_audit_type'])
  eq('complete_contract:'+n,ep,j(spec['contract_file']));eq('source_type_hash:'+n,fingerprint(st)['sha256'],ep['literal_type_sha256']);eq('audit_type_hash:'+n,fingerprint(at)['sha256'],ep['audit_literal_type_sha256'])
  tel=ep['public_telescope'];eq('telescope_genuine:'+n,tel,review['public_telescope']);ck('telescope_exact_both:'+n,st.startswith(tel) and at.startswith(tel) and st.startswith('\n') and at.startswith('\n'))
  eq('17_binders:'+n,len(re.findall(r'\([A-Za-z][A-Za-z0-9_]* :',tel)),17);eq('14_premises:'+n,len(re.findall(r'\(h[A-Za-z0-9_]* :',tel)),14)
  eq('source_audit_fullscope:'+n,(ep['original_binders'],ep['original_premises'],ep['conclusion_implications'],ep['additional_public_premises'],ep['native_acceptance']),(17,14,5,0,None))
  eq('original12_rows:'+n,ep['literal_support'],j(prior+'CURRENT_ENDPOINT_CONTRACT.json')['literal_support'])
  auth=j(spec['root_authentication_file']);pin('root_source_auth_identity:'+n,F[spec['root_authentication_file']],spec['root_authentication_identity']);eq('root_auth_review:'+n,auth['review_commit'],spec['review_commit']);eq('root_auth_candidate:'+n,auth['candidate']['commit'],spec['candidate_commit']);eq('root_auth_not_native_control:'+n,(auth['native_acceptance'],auth['control_approval']),(False,False))
 historical_first=j('source_first_departure/EXACT_SOURCE_CLOSURE.json');historical_zero=j('source_zero_exclusion/base/EXACT_SOURCE_CLOSURE.json');resolution=j('DEPENDENCY_ADMISSION_RESOLUTION.json')
 eq('historical_pending_preserved',(historical_first['accepted_inputs'],historical_first['pending_inputs'],historical_zero['accepted_inputs'],historical_zero['pending_inputs']),(51,2,51,3))
 eq('historical_zero_exact_inheritance',j('source_zero_exclusion/current/INHERITED_SOURCE_CLOSURE.json'),historical_zero)
 eq('historical_whole_graph_union',{**historical_first['graph'],**historical_zero['graph']},full)
 eq('separate_current_admission',resolution['current_fifteenth_admission']['commit'],'1977277128bb8d9d11e9682f1daced59f68da2ab');eq('frozen_labels_unchanged',resolution['historical_source_freeze_labels_unchanged'],True)
 eq('no_new_target_acceptance',resolution['native_acceptance_of_new_targets'],None)
 policy=j('OUTPUT_AND_PRESERVATION_POLICY.json');expected_objects=['r64-fourteen-first-departure-zero-exclusion-native/objects/'+n.replace('.','/')+'.olean' for n in mods]
 eq('two_exported_new_objects',policy['exact_new_object_paths'],expected_objects)
 eq('four_historical_export_omissions',len(policy['old_objects_omitted_only_from_future_export']),4)
 eq('old2558_still_preflight_required',policy['old_packet_files_still_required_at_checkout_and_preflight'],2558)
 eq('no_original_or_native_actions',(policy['new_native_attempts'],policy['new_original_log_acquisitions'],policy['new_original_artifact_acquisitions']),(0,0,0))
 for t in targets:
  path='r64-fourteen-first-departure-zero-exclusion-native/lean/'+t['module'].replace('.','/')+'.lean';ap='r64-fourteen-first-departure-zero-exclusion-native/lean/Audits/'+t['module'].split('.')[-1]+'.lean'
  eq('source_projection_identity:'+t['module'],policy['post_seal_projection_expectations'][path],{'bytes':t['source_bytes'],'sha256':t['source_sha256']});eq('audit_projection_identity:'+t['module'],policy['post_seal_projection_expectations'][ap],{'bytes':t['audit_bytes'],'sha256':t['audit_sha256']})
  ck('workflow_actual_source_projection:'+t['module'],json.dumps({'bytes':t['source_bytes'],'sha256':t['source_sha256']},separators=(',',':')) in wf)
  ck('workflow_actual_audit_projection:'+t['module'],json.dumps({'bytes':t['audit_bytes'],'sha256':t['audit_sha256']},separators=(',',':')) in wf)
 for token in ['contents: read','actions: read','cancel-in-progress: false','timeout-minutes: 150','persist-credentials: false','github.run_attempt == 1','if: always()','retention-days: 30','not_the_new_object','POST_PRESERVATION_BYTE_PROJECTION','total>16*1024*1024','original_provider_acquisition_requests','projected_partial_objects_are_not_accepted']:
  ck('workflow_boundary:'+token,token in wf)
 ck('projection_after_seal',wf.index('with zipfile.ZipFile(out,\'w\'')<wf.index('# Read-only byte projection'))
 ck('projection_failure_retains_archive',"except Exception as exc:" in wf and "'projection_error'" in wf and "Projection failure never changes the sealed artifact" in wf)
 ck('workflow_no_dispatch', 'workflow_dispatch:' not in wf and 'schedule:' not in wf)
 ck('only_saved_runtime_archive_route','actions/artifacts/17786433755/zip' in wf and wf.count('gh api ')==1)
 eq('source_review_not_full_gate_authority',bound['target_native_acceptance'],None)
 eq('current_data_execution_only',data['author_reproduction']['exact_saved_report'],True)
 eq('author_current_count',data['author_reproduction']['check_count'],11540)
 eq('author_report_sha',data['author_reproduction']['sha256'],'a7e17f3a380dccb9679b29d265c75ba13625313fe9f01855764b2fbf961212c2')
 failed=[x for x in checks if not x['passed']]
 return {'schema':1,'status':'PASS_INDEPENDENT_DEPARTURE_ZERO54_CURRENT_DATA' if not failed else 'FAIL_INDEPENDENT_DEPARTURE_ZERO54_CURRENT_DATA','candidate':candidate,'scope':scope,'check_count':len(checks),'checks':checks,'failed':failed,'execution':{'controller':0,'project_helpers':0,'AST':0,'Lean':0,'models':0,'original_endpoints':0,'refs':0},'qualification':'Whole current DATA and manual control review. Existing source approvals and complete old control findings are explicitly reused. No native acceptance or live-lease assertion.'}
