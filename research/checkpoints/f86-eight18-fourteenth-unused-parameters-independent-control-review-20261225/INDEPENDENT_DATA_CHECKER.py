#!/usr/bin/env python3
"""Independent saved-data review. No project/controller/helper/AST/native execution."""
import hashlib,json,pathlib,re,sys
CANDIDATE='9b4a8f095f144cafbe3d0d0f99a51451ed5b571f'
TREE='6ed5dba0754b8f6166c49413f1249b9d0bbe7209'
PACKET_TREE='49b019baeace7f1c7dae44fcb6d294aaf429cc52'
PARENT='36191c85ce07698184ea3541448901687983b7a1'
PARENT_TREE='47b41e536a49b5f4259588ce65aa2e210bc69730'
BASELINE='95bcbef832f8d75b6e41ce50956346c382ade14a'
BASELINE_TREE='dc29b7f98b7c5ad59b95ab7bbca7b9383d52676c'
ROOT='research/checkpoints/f86-eight18-fourteenth-unused-parameters-native-20261225'
BASE_ROOT='research/checkpoints/f86-eight18-fourteenth-equalities-native-20261225'
TARGET='P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport'
SCOPE={'accepted_inputs':51,'new_modules':1,'new_endpoints':1,'native_stages':3}
LIMITS={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
STATUS='PASS_EIGHT18_FOURTEENTH_UNUSED_PARAMETERS51_SOURCE_CONTROL_REVIEW_INACTIVE'

def pairs(rows):
 d={}
 for k,v in rows:
  if k in d:raise ValueError('duplicate JSON key '+k)
  d[k]=v
 return d

def parse(b):return json.loads(b,object_pairs_hook=pairs)
def canon(x):return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'))
def pretty(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def same(a,b):return all(a.get(k)==b.get(k) for k in ['mode','bytes','sha256','git_blob_sha1'])
def imports(s):return re.findall(r'^import\s+(\S+)\s*$',s,re.M)
def tree_hash(rows):
 root={};all_trees={}
 for r in rows:
  parts=r['path'].split('/');d=root
  for part in parts[:-1]:d=d.setdefault(part,{})
  if parts[-1] in d:raise ValueError('duplicate tree path')
  d[parts[-1]]=r
 def visit(node,prefix):
  entries=[]
  for name,d in node.items():
   if 'git_blob_sha1' in d:entries.append((name,d['mode'],d['git_blob_sha1'],'blob'))
   else:entries.append((name,'40000',visit(d,prefix+name+'/'),'tree'))
  entries.sort(key=lambda e:(e[0]+('/' if e[3]=='tree' else '')).encode())
  raw=b''.join(mode.encode()+b' '+n.encode()+b'\0'+bytes.fromhex(sha) for n,mode,sha,_ in entries)
  sha=hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest();all_trees[prefix.rstrip('/')]=sha;return sha
 return visit(root,''),all_trees

def verify(P,E):
 checks=[];cache={}
 def ck(n,v):checks.append({'id':n,'passed':bool(v)})
 def raw(n):
  if n not in cache:
   p=P/n
   if p.is_symlink() or not p.is_file():raise ValueError('not a regular local review input '+n)
   cache[n]=p.read_bytes()
  return cache[n]
 def txt(n):return raw(n).decode('utf-8')
 def J(n):return parse(raw(n))
 def ev(n):return parse((E/n).read_bytes())
 rows=ev('CURRENT_CORRECTED_GIT_ROWS.json');ix={r['path']:r for r in rows};actual=ev('CURRENT_ACTUAL_GIT_INPUTS.json');spine=ev('CURRENT_ACTUAL_GIT_SPINE.json');pins=J('gate_pins.json');req=J('CONTROL_REVIEW_REQUIREMENTS.json')
 packet=actual['current_packet'];grows={r['path']:r for r in packet['tree'] if r['type']=='blob'}
 ck('actual_current_commit',actual['current_commit']['sha']==CANDIDATE and actual['current_commit']['tree']['sha']==TREE and [p['sha'] for p in actual['current_commit']['parents']]==[PARENT])
 ck('3409_sorted_unique_rows',len(rows)==len(ix)==3409 and list(ix)==sorted(ix))
 ck('whole_current_raw_tree',packet['sha']==PACKET_TREE and packet['truncated'] is False and len(packet['tree'])==4091 and set(grows)==set(ix))
 for n,r in ix.items():
  g=grows[n]
  ck('raw_Git_identity:'+n,(r['mode'],r['bytes'],r['git_blob_sha1'])==(g['mode'],g['size'],g['sha']))
  ck('safe_identity:'+n,r['mode']=='100644' and not n.startswith('/') and all(x not in ('','.','..') for x in n.split('/')) and type(r['bytes']) is int and r['bytes']>=0 and re.fullmatch('[a-f0-9]{64}',r['sha256']) is not None)
  ck('operative_file_pin:'+n,n=='gate_pins.json' or pins['files'].get(n)==r['sha256'])
 tsha,subtrees=tree_hash(rows);ck('independent_whole_tree_reconstruction',tsha==PACKET_TREE)
 for g in packet['tree']:
  if g['type']=='tree':ck('actual_nested_tree:'+g['path'],g['mode']=='040000' and subtrees[g['path']]==g['sha'])
 ck('3408_pins_exact',len(pins['files'])==3408 and set(pins['files'])==set(ix)-{'gate_pins.json'})
 ck('3407_immutable_approval_scope',req['immutable_approval_count']==3407 and len(pins['files'])-1==3407 and req['immutable_rule']=='gate_pins.files excluding only INDEPENDENT_CONTROL_REVIEW.json')
 ck('current_inactive_scope_limits',pins['enabled'] is False and len(pins['activation_blockers'])==2 and pins['new_scope']==req['scope']==SCOPE and pins['limits']==req['limits']==LIMITS)
 ck('operative_review_descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']})
 ck('operative_closure_descriptor',pins['closure']=={'file':'accepted_imports.json','sha256':pins['files']['accepted_imports.json'],'expected_import_count':51})
 pending=J('INDEPENDENT_CONTROL_REVIEW.json');ck('no_author_self_approval',pending['status']=='PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW' and pending['approved_scope'] is None and pending['roles']['current_controls_reviewer']=='root/uniform_gluing')
 exclusions=['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json'];material=J('BODY_BINDINGS.json')
 ck('four_exact_manifest_seals',set(material['self_exclusions'])==set(exclusions) and len(material['rows'])==3405 and {r['path'] for r in material['rows']}==set(ix)-set(exclusions))
 ck('whole_source_manifest_equals_body_map',J('SOURCE_MANIFEST.json')['files']==material['rows'])
 for r in material['rows']:ck('complete_current_body_map:'+r['path'],r==ix[r['path']])
 recipe=J('HISTORICAL_SCOPE_DATA_INPUTS.json');whole=ev('CURRENT_WHOLE_INPUTS.json');wi={r['path']:r for r in whole['rows']}
 ck('exact356_current_whole_text_recipe',recipe['whole_local_count']==len(recipe['whole_local_paths'])==len(set(recipe['whole_local_paths']))==356 and set(recipe['whole_local_paths'])==set(wi) and whole['complete_texts']==356 and whole['fresh_binary_reads']==0 and recipe['nonlocal_unchanged_baseline_files']==3053)
 for n in recipe['whole_local_paths']:
  f=fp(raw(n));txt(n);ck('independent_whole_text:'+n,same(f,ix[n]) and same(f,wi[n]))
  if n.endswith('.json'):J(n)
 ar=J('HISTORICAL_SCOPE_AUTHOR_DATA_CHECKS.json');previous=J('UNUSED_AUTHOR_DATA_CHECKS.json')
 ck('current7217_author_records_byte_exact',raw('HISTORICAL_SCOPE_AUTHOR_DATA_CHECKS.json')==(E/'REPRODUCED_CURRENT_AUTHOR_DATA.json').read_bytes() and ar['check_count']==len(ar['checks'])==7217 and ar['failed']==0 and all(r['passed'] is True for r in ar['checks']))
 ck('historical17462_author_records_byte_exact',raw('UNUSED_AUTHOR_DATA_CHECKS.json')==(E/'REPRODUCED_PRIOR_AUTHOR_DATA.json').read_bytes() and previous['check_count']==len(previous['checks'])==17462 and previous['failed']==0 and all(r['passed'] is True for r in previous['checks']))
 for result,label,key in [(ar,'current','name'),(previous,'prior','name')]:
  ck('unique_author_records:'+label,len({r.get(key,r.get('id')) for r in result['checks']})==len(result['checks']))
 mapping=J('HISTORICAL_SCOPE_OLD_FILE_MAPPING.json');arch=mapping['preserved_overwritten']
 oldraw=lambda n:raw(arch.get(n,n));oldtxt=lambda n:oldraw(n).decode();oldj=lambda n:parse(oldraw(n))
 prior_rows={r['path']:r for r in ev('CURRENT_GIT_ROWS.json')};prior=actual['prior_packet'];prior_git={r['path']:r for r in prior['tree'] if r['type']=='blob'}
 ck('actual3390_parent_binding',actual['prior_commit']['sha']==PARENT and actual['prior_commit']['tree']['sha']==spine['prior_root']['sha'] and prior['sha']==PARENT_TREE and prior['truncated'] is False and len(prior_rows)==len(prior_git)==3390 and set(prior_rows)==set(prior_git))
 changed={n for n in prior_rows if n in ix and not same(prior_rows[n],ix[n])};added=set(ix)-set(prior_rows)
 ck('exact7changes19additions',len(changed)==7 and changed==set(mapping['overwritten'])==set(arch) and len(added)==19 and not(set(prior_rows)-set(ix)))
 for n,r in prior_rows.items():
  g=prior_git[n];chosen=arch.get(n,n)
  ck('parent_actual_Git:'+n,(r['mode'],r['bytes'],r['git_blob_sha1'])==(g['mode'],g['size'],g['sha']))
  ck('entire3390_parent_retained:'+n,chosen in ix and same(r,ix[chosen]))
 for n,chosen in arch.items():ck('whole_overwritten_original:'+n,same(fp(raw(chosen)),prior_rows[n]))
 ck('original_unused_data_not_relabeled',all(n not in changed for n in prior_rows if n.startswith('UNUSED_')) and J('HISTORICAL_SCOPE_REPAIR.json')['historical_unused_metadata'].startswith('Existing UNUSED_* files remain exact historical'))
 controller=txt('run_gate.py');priorcontroller=oldtxt('run_gate.py');basecontroller=txt('prior/equalities51_actual/run_gate.py');workflow=txt('WORKFLOW.yml');baseworkflow=txt('prior/equalities51_actual/WORKFLOW.yml')
 for name,before,after,count in [('HISTORICAL_SCOPE_CONTROLLER_DELTA.json',priorcontroller,controller,4),('UNUSED_CONTROLLER_DELTA.json',basecontroller,priorcontroller,13),('UNUSED_WORKFLOW_DELTA.json',baseworkflow,workflow,4)]:
  d=J(name);ck('whole_delta_inputs:'+name,d['group_count']==len(d['groups'])==count and same(fp(before),d['before']) and same(fp(after),d['after']))
  s=before
  for i,g in enumerate(d['groups']):ck('forward_extent:'+name+':'+str(i),s.count(g['before'])==g['occurrences']);s=s.replace(g['before'],g['after'])
  ck('complete_forward:'+name,s==after)
  for i,g in enumerate(reversed(d['groups'])):ck('inverse_extent:'+name+':'+str(i),s.count(g['after'])==g['occurrences']);s=s.replace(g['after'],g['before'])
  ck('complete_inverse:'+name,s==before)
 oldpins=oldj('gate_pins.json');basepins=J('prior/equalities51_actual/gate_pins.json');basereview=J('prior/equalities51_actual/INDEPENDENT_CONTROL_REVIEW.json');basereq=J('prior/equalities51_actual/CONTROL_REVIEW_REQUIREMENTS.json')
 d=J('UNUSED_CONFIG_DELTA.json');before={k:v for k,v in basepins.items() if k!='files'};after={k:v for k,v in oldpins.items() if k!='files'}
 ck('eleven_exact_nonfile_config_inputs',d['group_count']==len(d['groups'])==11 and d['before']==before and d['after']==after)
 v=dict(before)
 for i,g in enumerate(d['groups']):
  ck('config_forward_input:'+str(i),(g['field'] in v)==g['before_present'] and v.get(g['field'])==g.get('before'))
  if g['after_present']:v[g['field']]=g['after']
  else:v.pop(g['field'],None)
 ck('complete_config_forward',v==after)
 for i,g in enumerate(reversed(d['groups'])):
  ck('config_inverse_input:'+str(i),(g['field'] in v)==g['after_present'] and v.get(g['field'])==g.get('after'))
  if g['before_present']:v[g['field']]=g['before']
  else:v.pop(g['field'],None)
 ck('complete_config_inverse',v==before)
 hd=J('HISTORICAL_SCOPE_CONFIG_DELTA.json');currentprojection={k:v for k,v in pins.items() if k!='files'}
 ck('exact_current_one_descriptor_change',hd['before']==after and hd['after']==currentprojection and hd['changed_fields']==['control_review'] and hd['group_count']==1 and {k:v for k,v in currentprojection.items() if k!='control_review'}=={k:v for k,v in after.items() if k!='control_review'})
 code=json.loads(re.search(r'^CODE = (.+)$',controller,re.M).group(1));oldcode=json.loads(re.search(r'^CODE = (.+)$',priorcontroller,re.M).group(1))
 ck('current19_CODE_complete_unchanged',len(code)==len(set(code))==19 and code==oldcode==req['approved_code_files'] and re.search(r'^CODE = .+$',controller,re.M).group(0)==re.search(r'^CODE = .+$',priorcontroller,re.M).group(0))
 ck('current19_guard_remains_strict','review.get("approved_code_sha256") == {name: files[name] for name in CODE}' in controller)
 for n in code:ck('current_code_identity:'+n,ix[n]['sha256']==req['approved_code_sha256'][n]==pins['files'][n])
 for n in ['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py']:ck('whole_operative_code:'+n,fp(raw(n))['sha256']==req['approved_code_sha256'][n]==pins['files'][n])
 histories=J('HISTORICAL_CODE_LISTS.json')['authorities']
 code_origins=ev('HISTORICAL_CODE_AUTHORITY_READS.json');pin_origins=ev('HISTORICAL_PIN_ORIGIN_READS.json')
 for label,h in histories.items():
  names=json.loads(re.search(r'^'+label+r' = (.+)$',controller,re.M).group(1));r=J(h['review_path']);hp=J(h['pins_path']);expected_count=17 if label=='HISTORICAL47_CODE' else 18
  ck('genuine_whole_historical_review:'+label,txt(h['review_path'])==code_origins[h['review_path']]['body'] and same(fp(raw(h['review_path'])),h['review']))
  ck('genuine_whole_historical_pins:'+label,txt(h['pins_path'])==pin_origins[h['pins_path']]['body'] and same(fp(raw(h['pins_path'])),h['pins']))
  ck('exact_frozen_code_list:'+label,len(names)==len(set(names))==expected_count and names==h['ordered_code']==list(r['approved_code_sha256']))
  ck('historical_full_approval_scope:'+label,{n:hp['files'][n] for n in names}==r['approved_code_sha256']==h['approved_code_sha256'])
  wrong=[n for n in oldcode if label!='HISTORICAL47_CODE' or n!='prior/five_actual/run_gate.py']
  ck('real_old_KeyError_path:'+label,[n for n in wrong if n not in hp['files']]==['prior/equalities51_actual/run_gate.py'])
  ck('current_selector_has_no_missing_key:'+label,all(n in hp['files'] for n in names))
 for label,expr in [('HISTORICAL47_CODE','{name: prior_pins["files"][name] for name in HISTORICAL47_CODE}'),('HISTORICAL48_CODE','{n: prior_pins["files"][n] for n in HISTORICAL48_CODE}'),('HISTORICAL49_CODE','{n: old_pins["files"][n] for n in HISTORICAL49_CODE}')]:ck('exact_historical_comprehension:'+label,controller.count(expr)==1)
 ck('no_old_expanding_historical_comprehensions','{n: old_pins["files"][n] for n in CODE}' not in controller and '{n: prior_pins["files"][n] for n in CODE}' not in controller and 'for name in CODE if name != "prior/five_actual/run_gate.py"' not in controller)
 baseline=J('UNUSED_BASELINE_ROWS.json');preserve=J('UNUSED_BASELINE_PRESERVATION.json');br={r['path']:r for r in baseline['rows']};bg={r['path']:r for r in actual['baseline_packet']['tree'] if r['type']=='blob'};mapping95={r['path']:r['current_path'] for r in preserve['mapping']}
 ck('actual_failed95b_baseline_complete',baseline['commit']==preserve['commit']==BASELINE and baseline['packet_tree']==preserve['packet_tree']==actual['baseline_packet']['sha']==BASELINE_TREE and actual['baseline_packet']['truncated'] is False and len(br)==len(bg)==len(mapping95)==3281 and set(br)==set(bg)==set(mapping95))
 ck('independent_baseline_tree',tree_hash(baseline['rows'])[0]==BASELINE_TREE)
 for n,r in br.items():
  g=bg[n];chosen=mapping95[n]
  ck('old95_actual_identity:'+n,(r['mode'],r['bytes'],r['git_blob_sha1'])==(g['mode'],g['size'],g['sha']))
  ck('old95_entire_body_retained:'+n,same(ix[chosen],r))
  ck('old95_operative_pin:'+n,r['sha256']==(fp(raw('prior/equalities51_actual/gate_pins.json'))['sha256'] if n=='gate_pins.json' else basepins['files'][n]))
 ck('genuine_baseline_full_review_identity',fp(raw('prior/equalities51_actual/INDEPENDENT_CONTROL_REVIEW.json'))['sha256']=='a0be5fc8994b07c021be5474b212069a688934953a26218fe5ecfeac9d6e6b09' and fp(raw('prior/equalities51_actual/gate_pins.json'))['sha256']=='0eb1bf5eff300c9e48d1f538c281548b346b31e36cc2e112093dfc2086bc1128')
 ck('baseline_current_approved_scope',basereview['status']=='PASS_EIGHT18_FOURTEENTH_EQUALITIES51_SOURCE_CONTROL_REVIEW_INACTIVE' and basereview['schema']==1 and basereview['approved_scope']==basepins['new_scope']==SCOPE and basereview['approved_limits']==LIMITS and basepins['enabled'] is True and basepins['native_task_fence']==2)
 ck('baseline_full_immutable_approval',basereview['approved_immutable_input_sha256']=={n:h for n,h in basepins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'})
 ck('baseline_18_approved_codes',len(basereq['approved_code_files'])==18 and basereview['approved_code_sha256']=={n:basepins['files'][n] for n in basereq['approved_code_files']})
 ck('baseline_workflow_handoff_closure',basereview['approved_workflow_sha256']==basepins['files']['WORKFLOW.yml'] and basereview['approved_input_handoff_sha256']==basepins['files']['ACCEPTED51_HANDOFF.json'] and basereview['approved_operative_closure']==basepins['closure'])
 ck('unchanged_entire_51_accepted_manifest',mapping95['accepted_imports.json']=='accepted_imports.json' and mapping95['ACCEPTED51_HANDOFF.json']=='ACCEPTED51_HANDOFF.json' and fp(raw('accepted_imports.json'))['sha256']==basepins['files']['accepted_imports.json'] and fp(raw('ACCEPTED51_HANDOFF.json'))['sha256']==basepins['files']['ACCEPTED51_HANDOFF.json'])
 for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py']:ck('whole_unchanged_runtime_helper:'+n,mapping95[n]==n and fp(raw(n))['sha256']==basepins['files'][n])
 ck('unchanged_runtime_manifest_identity',mapping95['runtime_manifest.json']=='runtime_manifest.json' and ix['runtime_manifest.json']['sha256']==basepins['files']['runtime_manifest.json'])
 ck('whole_runtime_limits_toolchain_unchanged',pins['runtime']==basepins['runtime'] and pins['limits']==basepins['limits']==LIMITS and pins['toolchain']==basepins['toolchain']=='leanprover/lean4:v4.19.0' and pins['runtime']['actual_runtime_entry_count']==5151)
 return finish(P,E,checks,cache,ck,raw,txt,J,ev,ix,pins,req,basepins,controller,basecontroller,workflow,spine,actual,subtrees)

def finish(P,E,checks,cache,ck,raw,txt,J,ev,ix,pins,req,basepins,c,bc,w,spine,actual,subtrees):
 target=pins['targets'][0];endpoint=J('ENDPOINTS.json')['endpoints'][0];contract=J('TARGET_CONTRACTS.json')['targets'][0]
 review=J('unused_review/INDEPENDENT_SOURCE_REVIEW.json');public=J('unused_review/INDEPENDENT_PUBLIC_TYPES.json');auth=J('unused_root_authentication/ROOT_SOURCE_AUTHENTICATION.json')
 source=txt(target['source_file']);audit=txt(target['audit_file']);ep=target['endpoints'][0]
 source_type=source.split('theorem '+ep.rsplit('.',1)[1],1)[1].split(' := by',1)[0];audit_type=audit.split('\nexample',1)[1].split(' :=',1)[0];telescope=source_type.split(' :\n',1)[0]
 ck('one_current_source_target',len(pins['targets'])==len(J('ENDPOINTS.json')['endpoints'])==len(J('TARGET_CONTRACTS.json')['targets'])==1 and target['module']==endpoint['module']==review['module']==public['module']==TARGET and review['endpoint']==endpoint['endpoint']==public['endpoint']==ep)
 ck('actual_genuine33408_schema',review['schema']==1 and review['status']=='PASS_UNCOMPILED' and review['candidate']['commit']=='68734c56359dfce5433e1661fba8cf7e5e65661b' and review['exact_source_scope']=={'new_modules':1,'endpoints':1} and review['static_verification']['check_count']==422)
 ck('genuine_current51_source_boundary',review['current_source_scope']=={'accepted_inputs':51,'pending_inputs':0,'new_modules':1,'endpoints':1,'prospective_native_stages':3} and review['exact_closure']=={'accepted_inputs':51,'new_modules':1,'total_nodes':52,'project_edges':88,'standard_edges':5})
 ck('source77780_exact_identity',same(fp(source),review['source']) and same(fp(source),contract['source']) and target['source_sha256']==fp(source)['sha256']=='22877a0c76c987ad380f5ec53f6231640312e53ff5552376200f1764d6f89a14' and target['source_bytes']==len(source.encode())==77780)
 ck('audit8441_exact_identity',same(fp(audit),review['audit']) and same(fp(audit),contract['audit']) and target['audit_sha256']==fp(audit)['sha256']=='fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9' and target['audit_bytes']==len(audit.encode())==8441)
 ck('complete_source_type_with_LF',source_type.startswith('\n') and not source_type.startswith('\n\n') and source_type==review['complete_source_type']==review['full_type']==public['complete_source_type']==endpoint['literal_type']==auth['complete_source_type'])
 ck('complete_literal_audit_type_with_LF',audit_type.startswith('\n') and not audit_type.startswith('\n\n') and audit_type==review['complete_literal_audit_type']==review['full_literal_type']==public['complete_literal_audit_type']==endpoint['audit_literal_type']==auth['complete_literal_audit_type'])
 ck('whole17_14_five_telescope',(review['original_binders'],review['original_premises'],review['conclusion_implications'],review['new_public_premises'])==(17,14,5,0) and (public['original_binders'],public['original_premises'],public['conclusion_implications'])==(17,14,5) and telescope==review['public_telescope']==public['public_telescope']==endpoint['public_telescope']==audit_type.split(' :\n',1)[0])
 ck('exact_type_hashes',fp(source_type)['sha256']==endpoint['literal_type_sha256'] and fp(audit_type)['sha256']==endpoint['audit_literal_type_sha256'])
 ck('source_audit_imports_unchanged',imports(source)==target['source_imports']==review['source_imports']==contract['source_imports']==[TARGET.replace('FourteenthSupport','FourteenExclusion')] and imports(audit)==target['audit_imports']==review['audit_imports']==[TARGET])
 ck('source_and_audit_stdout_contract',len(re.findall(r'^#print axioms\s+(\S+)\s*$',source,re.M))==contract['compile_print_axioms']==1 and re.findall(r'^#print axioms\s+(\S+)\s*$',audit,re.M)==[target['audit_print_names'][ep]] and contract['audit_print_axioms']==1)
 ck('current_not_native_accepted',review['native_acceptance'] is False and review['control_approval'] is False and review['object'] is None and auth['native_acceptance'] is False and auth['native_execution']==0)
 origin=ev('AUTHORITY_ORIGIN_BINDINGS.json');ck('three_genuine_whole_origin_reads',len(origin['reads'])==3)
 for r in origin['reads']:ck('genuine_origin_body:'+r['local_file'],r['complete_body_read'] is True and same(fp(raw(r['local_file'])),r['expected']) and same(r['observed'],r['expected']))
 ck('whole_genuine_root341d_authentication',auth['status']=='PASS_ROOT_GENUINE_FOURTEENTH_UNUSED_PARAMETER_SOURCE_AUTHENTICATION' and auth['root_owner']==64 and auth['source_commit']==review['candidate']['commit'] and auth['genuine_review']['commit']=='33408c72f4e448ed09b5b16be001fa1895bb5bfd' and auth['genuine_review']['sha256']==fp(raw('unused_review/INDEPENDENT_SOURCE_REVIEW.json'))['sha256'] and auth['source']==review['source'] and auth['audit']==review['audit'])
 ck('actual_root_source_verification',auth['actual_root_reproduction']['independent_checks']==422 and auth['actual_root_reproduction']['exact_author_records']==44 and auth['actual_root_reproduction']['operative_schema_checks']==19 and auth['actual_root_reproduction']['whole_report_byte_identical'] is True)
 failed_source=txt('unused_source/prior/FailedSource.lean.txt');ops=J('unused_source/REPAIR_OPERATIONS.json');expected=[('raw_first_fourteen_scalar','hr','_hr',19985),('raw_second_fourteen_scalar','hu','_hu',22785),('eighteen_after_eight','hc','_hc',26360),('third_u15_nine_scalar','hp','_hp',28993),('third_u15_nine_scalar','hP','_hP',29008)]
 ck('exact_five_private_name_operations',[(r['theorem'],r['old'],r['new'],r['offset']) for r in ops['operations']]==expected and ops['whole_inverse'] is True and len(source.encode())==len(failed_source.encode())+5)
 s=source
 for i,g in enumerate(reversed(ops['operations'])):
  k=g['offset'];ck('source_inverse_private_token:'+str(i),s[k:k+len(g['new'])]==g['new']);s=s[:k]+g['old']+s[k+len(g['new']):]
 ck('complete_five_name_source_inverse',s==failed_source and fp(failed_source)['sha256']==basepins['targets'][0]['source_sha256'])
 marker='theorem '+ep.rsplit('.',1)[1]
 ck('complete_public_suffix_unchanged',source[source.index(marker):]==failed_source[failed_source.index(marker):])
 ck('full_audit_original_unchanged',target['audit_sha256']==basepins['targets'][0]['audit_sha256'])
 for binds,graft,prefix,count,tree in [
  ('UNUSED_SOURCE_BINDINGS.json','UNUSED_SOURCE_GRAFT.json','unused_source',12,'248e5e221c6397287688bcf35e1aeba42f209fcd'),
  ('UNUSED_REVIEW_BINDINGS.json','UNUSED_REVIEW_GRAFT.json','unused_review',35,'7d1260f19f77ab87f81c1ece63b30676d77acb7f'),
  ('UNUSED_ROOT_AUTH_BINDINGS.json','UNUSED_ROOT_AUTH_GRAFT.json','unused_root_authentication',3,'6764bd83e554b86cb186d1604a05de078ab23444'),
  ('UNUSED_FAILURE_BINDINGS.json','UNUSED_FAILURE_GRAFT.json','actual_equalities51_failure',11,'12effc08869e59f10a4e90a662c9bc3df7fe3747'),
  ('PREFIX_ADMISSION_BODY_BINDINGS.json','PREFIX_ADMISSION_GRAFT.json','accepted_prefix',4,'2348f6bf84c5c35183315dfc9d346c3f3993ec88'),
  ('ACTUAL49_ATTEMPT_BODY_BINDINGS.json','ACTUAL49_ATTEMPT_GRAFT.json','actual49_attempt',38,'1e9e1f03a5a28ccf502d8983eff2729aad70a187')]:
  b=J(binds);g=J(graft);rs=b['rows']
  ck('whole_graft_tree:'+prefix,len(rs)==g['files']==count and b['current_prefix']==prefix+'/' and tree_hash(rs)[0]==g['packet_tree']==subtrees[prefix]==tree)
  for row in rs:ck('graft_exact_current_identity:'+prefix+'/'+row['path'],same(row,ix[prefix+'/'+row['path']]))
 admission=J('accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json');binding=J('CURRENT_NATIVE_ADMISSION_BINDING.json');manifest=J('accepted_imports.json');old49=J('prior/thirteenth49_actual/accepted_imports.json');components=J('PREFIX_ACCEPTED_COMPONENTS.json');adapter=J('PREFIX_PROVIDER_ADAPTER.json')
 ck('genuine_two_prefix_original_native_admission',admission['status']=='GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION' and type(admission['accepted_modules']) is int and admission['accepted_modules']==admission['accepted_endpoints']==2 and admission['accepted_inputs_before']==49 and admission['branch_closure_count_after']==51 and admission['global_union_count_claimed'] is False and len(admission['targets'])==2)
 ck('exact_native_admission_binding',binding['commit']=='80cb2942d676005f5e678a35b413d922b9d90b7a' and same(fp(raw('accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json')),binding) and review['current_accepted_boundary']==binding and components['root_acceptance']==admission)
 ck('old49_plus_two_originals',len(manifest['imports'])==51 and manifest['imports'][:49]==old49['imports'] and [r['row'] for r in components['components']]==manifest['imports'][49:] and len(adapter['records'])==2)
 for i,r in enumerate(manifest['imports']):ck('51_same_actual_provider_record:'+str(i),r==manifest['imports'][i] and fp(raw('accepted_imports.json'))['sha256']==basepins['files']['accepted_imports.json'])
 for i,(t,comp,adapt) in enumerate(zip(admission['targets'],components['components'],adapter['records'])):
  row=manifest['imports'][49+i];original=adapt['original_record'];operative=adapt['operative_record']
  ck('prefix_exact_original_and_operative_record:'+str(i),original==comp['raw_source_record'] and operative==comp['row']==row and row['module']==t['module'] and row['imports']==t['source_imports'])
  ck('prefix_complete17_14_five_type:'+str(i),(t['original_binders'],t['original_premises'],t['conclusion_implications'],t['additional_public_premises'])==(17,14,5,0) and t['trace_sha256'] is None and t['canonical_replay_key'] is None and t['endpoint_axioms']=={t['endpoints'][0]:['propext','Classical.choice','Quot.sound']})
  for role in ('source','object'):
   spec=t[role];orig=original[role];oper=operative[role]
   ck('prefix_provider_alias_only:'+str(i)+':'+role,orig==spec and oper==dict(orig,git_blob=orig['git_blob_sha1'],original_mode=orig['original_permission_mode']))
   ck('prefix_original_full_and_permission_mode:'+str(i)+':'+role,oper['mode']=='100644' and oper['original_zip_mode']==33188 and oper['original_permission_mode']==oper['original_mode']==420)
   local='actual49_attempt/'+spec['path'].split('research/checkpoints/f86-eight18-thirteenth-exclusion-original-selected-custody-20261225/',1)[1]
   ck('prefix_source_object_current_Git_binding:'+str(i)+':'+role,same(ix[local],spec))
   if role=='source':ck('prefix_source_full_type:'+str(i),txt(local).split('theorem '+t['endpoints'][0].rsplit('.',1)[1],1)[1].split(' := by',1)[0]==t['complete_source_type'])
  a=t['audit'];local='actual49_attempt/'+a['path'].split('research/checkpoints/f86-eight18-thirteenth-exclusion-original-selected-custody-20261225/',1)[1]
  ck('prefix_full_literal_audit:'+str(i),same(fp(raw(local)),a) and txt(local).split('\nexample',1)[1].split(' :=',1)[0]==t['complete_literal_audit_type'])
  ck('prefix_three_actual_completed_stages:'+str(i),[(s['stage'],s['returncode']) for s in t['stages']]==[('compile',0),('official_replay',0),('imported_audit',0)])
 ck('past_failed_aggregate_not_current_success',admission['original_run']['aggregate']=='failure' and admission['failed_next']['module']==TARGET and admission['failed_next']['object'] is None)
 ck('root16330_original_DATA_preserved',admission['root_data_review']['checks']==16330 and admission['root_data_review']['root_actual_reproduction_exact'] is True and admission['original_run']['artifact_attempts']==1 and admission['original_run']['artifact_closed'] is True and admission['original_run']['log_attempts']==0)
 failed_prefix='actual_equalities51_failure/original/r64-eight18-fourteenth-equalities-native/'
 failure=J(failed_prefix+'evidence/run.json');stage=failure['stages'][0];log=raw(failed_prefix+'evidence/'+stage['log']);ft=txt(failed_prefix+'lean/'+TARGET.replace('.','/')+'.lean')
 ck('actual95b_compile_failure_preserved',failure['source_commit']==BASELINE and failure['status']=='failed' and failure['targets']==[] and len(failure['stages'])==failure['native_processes_started']==failure['native_launch_attempts']==1 and stage['module']==TARGET and stage['stage']=='compile' and stage['returncode']==1 and fp(log)['sha256']==stage['log_sha256'])
 ck('exact_five_unused_diagnostics',log.count(b': error: unused variable ')==log.count(b': error:')==5 and b'sorryAx' not in log and all(("unused variable `"+name+"`").encode() in log for name in ['hr','hu','hc','hp','hP']))
 ck('exact_failed_source_not_reconstructed',ft==failed_source and failure['pins_sha256']==fp(raw('prior/equalities51_actual/gate_pins.json'))['sha256'])
 snap={r['module'].replace('.','/')+'.olean':r['object']['sha256'] for r in manifest['imports']}
 ck('all51_failed_original_snapshot',failure['accepted_import_count']==51 and failure['accepted_import_snapshot']==snap and failure['runtime']==pins['runtime'])
 pc=stage['postcheck'];rt=pc['runtime']
 ck('failed_original_modes_and_objects',pc['status']=='passed' and pc['accepted_import_count']==pc['actual_link_count']==51 and pc['new_object_hashes']=={} and pc['failures']==pc['mode_failures']==[] and pc['restored_objects']=={'status':'passed','count':51})
 ck('failed_original_full_runtime',rt['status']=='passed' and rt['actual_entries']==5151 and rt['declared_records']==5145 and rt['declared_regular_files']==4672 and rt['missing']==rt['extra']==rt['changed']==[] and rt['expected_records_sha256']==rt['actual_records_sha256'] and rt['manifest_sha256']==pins['runtime']['inventory']['sha256'])
 ck('failure_guards_all_preserved',failure['failure_postcheck']['status']==failure['failure_import_modes']['status']==failure['failure_runtime_postcheck']['status']=='passed' and failure['failure_postcheck']['new_object_hashes']=={})
 ck('no_accepted_native_rerun_in_original',all(failure[k]==0 for k in ['old_source_compilations','old_replays','version_probes','canonical_key_updates']) and failure['canonical_activation'] is False and failure['original_compiler_binary_sha256'] is failure['original_full_std_inventory'] is None)
 graph={r['module']:r['imports'] for r in manifest['imports']};full=dict(graph);full[TARGET]=target['source_imports'];closure=J('EXACT_SOURCE_CLOSURE.json')
 ck('exact52node88project5Std_cone',graph==closure['accepted_graph'] and full==closure['graph'] and closure['target_graph']=={TARGET:target['source_imports']} and len(full)==closure['total_nodes']==52 and sum(n not in ('Std','Init') for v in full.values() for n in v)==closure['project_edges']==88 and sum(n in ('Std','Init') for v in full.values() for n in v)==closure['standard_edges']==5)
 seen=set();active=set();bad=[]
 def walk(n):
  if n in ('Std','Init') or n in seen:return
  if n in active:bad.append(('cycle',n));return
  if n not in full:bad.append(('missing',n));return
  active.add(n)
  for m in full[n]:walk(m)
  active.remove(n);seen.add(n)
 walk(TARGET);ck('whole_reachable_acyclic_graph',not bad and seen==set(full))
 order=[];done=set()
 def topo(n):
  if n in ('Std','Init') or n in done:return
  for dep in full[n]:topo(dep)
  done.add(n);order.append(n)
 topo(TARGET);rank={n:i for i,n in enumerate(order)}
 ck('independently_derived_topological_order',len(order)==len(rank)==52 and set(rank)==set(full) and all(n in ('Std','Init') or rank[n]<rank[m] for m,ns in full.items() for n in ns))
 ck('no_pending_accepted_inputs',closure['accepted_inputs']==51 and closure['pending_inputs']==0 and closure['new_modules']==closure['endpoints']==1 and closure['native_stages']==3)
 return operations(P,E,checks,cache,ck,raw,txt,J,ev,ix,pins,req,basepins,c,bc,w,spine,actual,manifest,target)

def operations(P,E,checks,cache,ck,raw,txt,J,ev,ix,pins,req,basepins,c,bc,w,spine,actual,manifest,target):
 claim=J('ACTUAL_NATIVE_CLAIM.json');task=claim['task'];final=J('FINALIZATION_CONTRACT.json')
 ck('exact_frozen_task_snapshot',task=={'taskId':'p196-r64-fourteenth-unused-native-51-1-1','agentNumber':64,'owner':'bowen','fence':1,'expiresAt':1798337133086,'status':'active','resultEventId':None,'updatedAt':1798336233086})
 ck('frozen_claim_is_not_live_authority',claim['snapshot_not_live_lease_assertion'] is True and claim['native_authorization'] is claim['activation_delegated'] is False and claim['scope']==SCOPE and pins['native_task_fence']==1)
 ck('whole_current_claim_unchanged',fp(raw('ACTUAL_NATIVE_CLAIM.json'))['sha256']==ev('CURRENT_GIT_ROWS.json')[[r['path'] for r in ev('CURRENT_GIT_ROWS.json')].index('ACTUAL_NATIVE_CLAIM.json')]['sha256'])
 ck('required_status_schema_fields',req['required_approval_status']==STATUS and req['operative_review_descriptor_exact_keys']==['file','sha256'] and req['required_approval_fields']==['schema','status','approved_scope','approved_limits','approved_code_sha256','approved_immutable_input_sha256','approved_workflow_sha256','approved_input_handoff_sha256','approved_operative_closure'])
 ck('finalization_unchanged_scope_limits',final['scope']==SCOPE and final['limits']==LIMITS and final['operative_review_descriptor_exact_keys']==['file','sha256'] and final['old_accepted_proof_processes']==0 and final['prefix_restore_only'] is final['twelfth_restore_only'] is final['seven_restore_only'] is True)
 allowed=final['allowed_root_finalization']
 ck('root_exact_finalization_contract',set(allowed)=={'control_review','gate_pins','active_workflow'} and 'Change only enabled false to true, activation_blockers to [], control_review.sha256 and files.INDEPENDENT_CONTROL_REVIEW.json.' in allowed['gate_pins'] and 'live same-task owner64/bowen/fence1 and unused-route checks' in allowed['active_workflow'])
 ck('independent_roles_and_zero_author_execution',final['roles']['current_correction_author']=='root' and final['roles']['current_original_gate_author']=='root/audit_existing' and final['roles']['current_controls_reviewer']=='root/uniform_gluing' and final['roles']['finalizer_activator_original_collector']=='root' and all(v==0 for v in final['author_execution_counts'].values()))
 start='        def stage(';end='        need(len(record["targets"])'
 native=c[c.index(start):c.index(end)];oldnative=bc[bc.index(start):bc.index(end)]
 ck('complete_3921_native_body_exact',native==oldnative and fp(native)['bytes']==3921 and fp(native)['sha256']==final['native_body_sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
 tail='\ndef bind_restored('
 ck('entire_restoration_through_main_unchanged',c[c.index(tail):]==bc[bc.index(tail):])
 snippets={
  'disabled_before_preflight':'if pins.get("enabled") is not True:\n        print(json.dumps({"status": "disabled", "native_processes_started": 0}), flush=True)\n        return 2',
  'preflight_no_native':'print(json.dumps({"status": "preflight_passed", "scope": SCOPE, "native_processes_started": 0}), flush=True)',
  'first_push_attempt':'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"',
  'owned_route':'os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH',
  'all_pinned_current_files':'actual_files == set(files) | {"gate_pins.json"}',
  'no_linked_packet':'not any(p.is_symlink() for p in packet.rglob("*"))',
  'full_immutable_approval':'review.get("approved_immutable_input_sha256") == immutable',
  'exact_descriptor':'pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",',
  'current_fence_strict':'claim["fence"] == pins.get("native_task_fence") == 1',
  'expiry_interval':'claim["expiresAt"] - claim["updatedAt"] == 900000',
  'physical_roots':'Input/runtime/work roots must be disjoint',
  'same_object_replay':'need(digest(obj) == same_hash, "Same-object replay identity changed")',
  'same_object_full_audit':'need(digest(obj) == same_hash, "Same-object imported audit identity changed")',
  'one_full_audit':'need(len(axioms) == 1, "Exact one-endpoint target audit differs")',
  'failure_stop':'raise RuntimeError("Actual stage failure: " + label)',
  'original_object_required':'Compiler succeeded without the required regular object',
  'one_object_three_stages':'len(record["targets"]) == 1 and len(record["stages"]) == 3',
  'three_max_starts':'record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3',
  'no_accepted_recompile':'"old_source_compilations": 0, "old_replays": 0, "canonical_key_updates": 0',
  'null_trace_key':'"trace_sha256": None, "canonical_replay_key": None',
  'failure_postcheck':'record["failure_postcheck"] = helper.check_state(object_root, plan, objects, frozen)',
  'failure_accepted_modes':'restore.verify_unchanged(import_root, snapshot)',
  'failure_runtime':'record["failure_runtime_postcheck"] = helper.verify_runtime_inventory(*runtime_context)',
  'strict_lean_flags':'flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]'}
 for n,s in snippets.items():ck('read_control_semantics:'+n,s in c)
 ck('disabled_before_any_preflight_call',c.index(snippets['disabled_before_preflight'])<c.index('helper, restore, targets, handoff, manifest, modules, graph, frozen = preflight(packet, pins)'))
 ck('compile_replay_audit_order',native.index('stage(target, "compile"')<native.index('stage(target, "official_replay"')<native.index('stage(target, "imported_audit"'))
 ck('exact_target_module_is_new',target['module']==TARGET and TARGET not in {r['module'] for r in manifest['imports']})
 helper=txt('runtime_helpers.py');restore=txt('restore_imports.py');hydrate=txt('consumer_runtime_hydrate.py')
 for n,h in [('runtime_helpers.py','9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429'),('restore_imports.py','0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802'),('consumer_runtime_hydrate.py','801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867')]:
  ck('unchanged_resource_helper:'+n,fp(raw(n))['sha256']==h)
 ck('unchanged_restore_helper',fp(raw('restore_imports.py'))['sha256']==basepins['files']['restore_imports.py']=='0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802')
 ck('full_runtime_inventory_bound',ix['runtime_manifest.json']['sha256']==pins['runtime']['inventory']['sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9' and pins['runtime']['actual_runtime_entry_count']==5151)
 route='research/f86-eight18-fourteenth-unused-parameters-native-20261225';workflow='.github/workflows/research-f86-eight18-fourteenth-unused-parameters-native-20261225.yml'
 ck('exact_unused_route',pins['proposed_branch']==route and pins['proposed_workflow']==workflow and route in w and workflow in w)
 ws={
  'read_only_permissions':'permissions:\n  contents: read\n  actions: read',
  'first_attempt':'github.run_attempt == 1',
  'outer360_minutes':'timeout-minutes: 360',
  'no_persisted_checkout_credentials':'persist-credentials: false',
  'future_exact_workflow_readback':"live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()",
  'future_AST_preflight':"ast.parse((packet/name).read_text(),filename=str(packet/name))",
  'future_complete_metadata_check':'"$RUNNER_TEMP/r64-eight18-fourteenth-equalities-native" --check',
  'original_runtime_artifact':'actions/artifacts/17786433755/zip',
  'no_cache_overwrite':'os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW',
  'readonly_cache':'0o444',
  'literal_new_object_only':'not_the_new_object',
  'sealed_before_projection':"with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED) as archive:",
  'read_saved_projection':"with zipfile.ZipFile(out,'r') as saved:",
  'projection_no_acceptance':"'native_acceptance_claimed':False",
  'projection_no_partial_acceptance':"'projected_partial_objects_are_not_accepted':True",
  'projection_error_preserves_zip':'Projection failure never changes the sealed artifact or native acceptance.',
  'upload_always':'uses: actions/upload-artifact@v4',
  'retained_actual_upload_label':'name: f86-eight18-zero-tail-${{ github.run_id }}-${{ github.run_attempt }}',
  'retention30':'retention-days: 30'}
 for n,s in ws.items():ck('read_workflow_semantics:'+n,s in w)
 ck('preflight_before_restore_and_native',w.index(ws['future_AST_preflight'])<w.index(ws['future_complete_metadata_check'])<w.index('TENTH_EXPECTED')<w.index(ws['original_runtime_artifact']))
 ck('seal_before_byte_projection',w.index(ws['sealed_before_projection'])<w.index('text_targets=')<w.index(ws['read_saved_projection'])<w.index(ws['upload_always']))
 literals={n:parse(s) for n,s in re.findall(r"(\w+) = json.loads\(r'''(.*?)'''\)",w,re.S)}
 m={r['module']:r for r in manifest['imports']}
 for n in ['TENTH','QFIVE','ZEROTAIL','SEVEN','TWELFTH']:
  module=json.loads(re.search(r'^\s*'+n+r'_MODULE = ("[^"\n]+")',w,re.M).group(1));spec=literals[n+'_EXPECTED']
  ck('literal_authenticated_cache_group:'+n,module in m and spec=={r:m[module][r] for r in ['source','object']})
  for role in ['source','object']:ck('cache_exact_hash_and_identity:'+n+':'+role,spec[role]['sha256']==m[module][role]['sha256'] and spec[role]['bytes']==m[module][role]['bytes'] and spec[role]['git_blob']==m[module][role]['git_blob'])
 eight49='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext'
 ck('retained_Eight49_source_object_cache',literals['expected']==literals['SOURCE_EXPECTED']==m[eight49]['source'] and literals['OBJECT_EXPECTED']==m[eight49]['object'])
 pr=literals['PREFIX_ROWS'];ck('two_prefix_cache_rows',len(pr)==2 and [r['module'] for r in pr]==[r['module'] for r in manifest['imports'][-2:]])
 for i,r in enumerate(pr):
  ck('prefix_complete_cache_descriptors:'+str(i),r['expected']=={role:m[r['module']][role] for role in ['source','object']})
  for role,spec in r['expected'].items():ck('prefix_cache_original_identity:'+str(i)+':'+role,same(ix[r['files'][role]],spec))
 projection=J('UNUSED_PROJECTION_CONTRACT.json');ps=w.split('text_targets=',1)[1].split('\n          try:',1)[0].strip();ps=re.sub(r',\s*}', '}',ps);projected=parse(ps.replace(':None',':null'))
 ck('all_nine_current_projection_paths',projected==projection['paths'] and len(projected)==projection['member_count']==9)
 ck('bounded_post_preservation_projection',projection['max_member_bytes']==projection['max_aggregate_bytes']==16777216 and projection['sealed_zip_before_projection'] is projection['projection_failure_preserves_complete_zip'] is True and projection['old_accepted_objects_exported'] is False and projection['original_intake_attempts']==0)
 src=[v for n,v in projected.items() if '/lean/P196/' in n];aud=[v for n,v in projected.items() if '/lean/Audits/' in n]
 ck('exact_actual_source_audit_projection',src==[{'bytes':target['source_bytes'],'sha256':target['source_sha256']}] and aud==[{'bytes':target['audit_bytes'],'sha256':target['audit_sha256']}])
 def identity(t):return {r['path']:(r['mode'],r['type'],r['sha']) for r in t['tree']}
 current='f86-eight18-fourteenth-unused-parameters-native-20261225'
 for depth,child in [('root','research'),('research','checkpoints'),('checkpoints',current)]:
  a=spine['current_'+depth];b=spine['prior_'+depth];aa=identity(a);bb=identity(b)
  ck('actual_outside_scope_unchanged:'+depth,{n:v for n,v in aa.items() if n!=child}=={n:v for n,v in bb.items() if n!=child} and aa[child][0:2]==bb[child][0:2]==('040000','tree'))
 ck('current_raw_path_spine',spine['current_root']['sha']==TREE and identity(spine['current_root'])['research'][2]==spine['current_research']['sha'] and identity(spine['current_research'])['checkpoints'][2]==spine['current_checkpoints']['sha'] and identity(spine['current_checkpoints'])[current][2]==PACKET_TREE)
 ck('parent_raw_path_spine',spine['prior_root']['sha']==actual['prior_commit']['tree']['sha'] and identity(spine['prior_root'])['research'][2]==spine['prior_research']['sha'] and identity(spine['prior_research'])['checkpoints'][2]==spine['prior_checkpoints']['sha'] and identity(spine['prior_checkpoints'])[current][2]==PARENT_TREE)
 baseline_short=BASE_ROOT.rsplit('/',1)[1]
 ck('actual_failed_baseline_spine',spine['baseline_commit']['sha']==BASELINE and spine['baseline_commit']['tree']['sha']==spine['baseline_root']['sha'] and identity(spine['baseline_root'])['research'][2]==spine['baseline_research']['sha'] and identity(spine['baseline_research'])['checkpoints'][2]==spine['baseline_checkpoints']['sha'] and identity(spine['baseline_checkpoints'])[baseline_short][2]==BASELINE_TREE)
 ids=[r['id'] for r in checks];ck('unique_independent_predicate_ids',len(ids)==len(set(ids)))
 failed=[r for r in checks if not r['passed']]
 return {'schema':1,'status':'PASS_INDEPENDENT_SAVED_DATA_REVIEW' if not failed else 'FAIL_INDEPENDENT_SAVED_DATA_REVIEW','candidate':CANDIDATE,'tree':TREE,'packet_root':ROOT,'packet_tree':PACKET_TREE,'check_count':len(checks),'failed':len(failed),'failed_checks':failed,'scope':SCOPE,'limits':LIMITS,'coverage':{'actual_Git_files':len(ix),'whole_text_inputs':356,'whole_text_bytes':sum(ix[n]['bytes'] for n in J('HISTORICAL_SCOPE_DATA_INPUTS.json')['whole_local_paths']),'unchanged_nonlocal_Git_rows':3053,'new_original_binary_reads':0,'current_author_records_reproduced':7217,'historical_author_records_reproduced':17462},'execution':{'own_pure_DATA':True,'controller':0,'project_helpers':0,'Python_AST':0,'Lean':0,'replay':0,'model':0,'provider_original_endpoint':0,'ref':0},'checks':checks}

if __name__=='__main__':
 if len(sys.argv)!=4:raise SystemExit('Usage: INDEPENDENT_DATA_CHECKER.py PACKET EVIDENCE REPORT')
 packet,evidence,report=map(pathlib.Path,sys.argv[1:]);result=verify(packet,evidence);report.parent.mkdir(parents=True,exist_ok=True);report.write_text(pretty(result))
 print(json.dumps({'status':result['status'],'checks':result['check_count'],'failed':result['failed'],'report':str(report),'fingerprint':fp(report.read_bytes()),'failures':result['failed_checks'][:30]}))
 raise SystemExit(0 if result['failed']==0 else 1)
