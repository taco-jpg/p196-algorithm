from pathlib import Path
import hashlib,json,re,sys

def fp(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def verify(P):
 checks=[]
 def ck(name,ok):
  checks.append({'name':name,'passed':bool(ok)})
  if not ok:raise AssertionError(name)
 def read(n):return (P/n).read_bytes()
 def txt(n):return read(n).decode()
 def obj(n):return json.loads(read(n))
 def identity(r):return {k:r[k] for k in ('bytes','sha256','git_blob_sha1','mode')}
 excluded=['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json']
 material=obj('BODY_BINDINGS.json')['rows'];rows={r['path']:r for r in material}
 ck('unique_material',len(rows)==len(material))
 for n in excluded:rows[n]={'path':n,**fp(read(n))}
 pins=obj('gate_pins.json');req=obj('CONTROL_REVIEW_REQUIREMENTS.json')
 recipe=obj('HISTORICAL_SCOPE_DATA_INPUTS.json');local=recipe['whole_local_paths']
 ck('local_recipe_unique',len(local)==len(set(local)))
 for n in local:ck('whole_current_body:'+n,n in rows and fp(read(n))==identity(rows[n]))
 ck('manifest_rows_exact',obj('SOURCE_MANIFEST.json')['files']==material)
 ck('self_exclusions_exact',set(obj('BODY_BINDINGS.json')['self_exclusions'])==set(excluded))
 ck('pin_set_exact',set(pins['files'])==set(rows)-{'gate_pins.json'})
 for n,h in pins['files'].items():ck('pin_identity:'+n,h==rows[n]['sha256'])
 ck('disabled',pins['enabled'] is False and bool(pins['activation_blockers']))
 ck('current51_scope',pins['new_scope']=={'accepted_inputs':51,'new_modules':1,'new_endpoints':1,'native_stages':3})
 ck('current_native_fence',pins['native_task_fence']==1)
 mapping=obj('HISTORICAL_SCOPE_OLD_FILE_MAPPING.json');arch=mapping['preserved_overwritten']
 ck('seven_overwritten_paths',len(arch)==7 and set(arch)==set(mapping['overwritten']))
 old=lambda n:read(arch.get(n,n))
 oldobj=lambda n:json.loads(old(n))
 oldmaterial=oldobj('BODY_BINDINGS.json')['rows'];base={r['path']:r for r in oldmaterial}
 for n in excluded:base[n]={'path':n,**fp(old(n))}
 ck('baseline3390_unique',len(base)==3390 and len(oldmaterial)==3386)
 fresh=obj('HISTORICAL_SCOPE_FRESH_GIT_BINDING.json')
 canonical=json.dumps([[n,r['mode'],r['git_blob_sha1'],r['bytes']] for n,r in sorted(base.items())],separators=(',',':'))
 ck('actual_git_baseline_full',fp(canonical)==fresh['canonical_blob_rows'] and fresh['packet_tree']=='47b41e536a49b5f4259588ce65aa2e210bc69730' and fresh['truncated'] is False)
 for n,r in base.items():
  target=arch.get(n,n);ck('complete_baseline_retained:'+n,target in rows and identity(rows[target])==identity(r))
 ck('baseline_preservation_claim',mapping['original_files']==3390 and mapping['all_other_original_paths_unchanged'] is True)
 oldpins=oldobj('gate_pins.json')
 ck('all_other_pin_fields_unchanged',{k:v for k,v in pins.items() if k not in ['files','control_review']}=={k:v for k,v in oldpins.items() if k not in ['files','control_review']})
 controller=txt('run_gate.py');before=old('run_gate.py').decode();delta=obj('HISTORICAL_SCOPE_CONTROLLER_DELTA.json')
 ck('four_exact_groups',delta['group_count']==len(delta['groups'])==4)
 ck('controller_before_after',fp(before)==delta['before'] and fp(controller)==delta['after'])
 s=before
 for op in delta['groups']:
  ck('forward_unique:'+op['label'],s.count(op['before'])==1);s=s.replace(op['before'],op['after'])
 ck('whole_forward',s==controller)
 s=controller
 for op in reversed(delta['groups']):
  ck('inverse_unique:'+op['label'],s.count(op['after'])==1);s=s.replace(op['after'],op['before'])
 ck('whole_inverse',s==before)
 current_code=json.loads(re.search(r'^CODE = (.+)$',controller,re.M).group(1))
 old_code=json.loads(re.search(r'^CODE = (.+)$',before,re.M).group(1))
 ck('current19_CODE_byte_exact',current_code==old_code and len(current_code)==19 and re.search(r'^CODE = .+$',controller,re.M).group(0)==re.search(r'^CODE = .+$',before,re.M).group(0))
 exact_current_guard='review.get("approved_code_sha256") == {name: files[name] for name in CODE}'
 ck('current19_guard_unchanged',exact_current_guard in before and exact_current_guard in controller)
 ck('current19_requirement_exact',req['approved_code_files']==current_code and req['approved_code_sha256']=={n:rows[n]['sha256'] for n in current_code})
 for label,v in obj('HISTORICAL_CODE_LISTS.json')['authorities'].items():
  review=obj(v['review_path']);hpins=obj(v['pins_path']);names=json.loads(re.search(r'^'+label+r' = (.+)$',controller,re.M).group(1))
  ck('historical_review_whole:'+label,fp(read(v['review_path']))==v['review'])
  ck('historical_pins_whole:'+label,fp(read(v['pins_path']))==v['pins'])
  ck('exact_historical_code_count:'+label,len(names)==(17 if label=='HISTORICAL47_CODE' else 18))
  ck('exact_frozen_historical_keys:'+label,names==v['ordered_code']==list(review['approved_code_sha256']) and len(set(names))==len(names))
  ck('exact_historical_approval:'+label,{n:hpins['files'][n] for n in names}==review['approved_code_sha256']==v['approved_code_sha256'])
  erroneous=[n for n in current_code if label!='HISTORICAL47_CODE' or n!='prior/five_actual/run_gate.py']
  ck('prior_guard_missing_exact_new_path:'+label,[n for n in erroneous if n not in hpins['files']]==['prior/equalities51_actual/run_gate.py'])
  ck('corrected_guard_no_missing_path:'+label,all(n in hpins['files'] for n in names))
 for label,expr in [('HISTORICAL47_CODE','{name: prior_pins["files"][name] for name in HISTORICAL47_CODE}'),('HISTORICAL48_CODE','{n: prior_pins["files"][n] for n in HISTORICAL48_CODE}'),('HISTORICAL49_CODE','{n: old_pins["files"][n] for n in HISTORICAL49_CODE}')]:
  ck('exact_current_comprehension:'+label,controller.count(expr)==1)
 tail='\ndef bind_restored('
 ck('entire_bind_restored_and_main_tail_unchanged',tail in controller and before[before.index(tail):]==controller[controller.index(tail):])
 ck('workflow_bytes_unchanged',read('WORKFLOW.yml')==old('WORKFLOW.yml'))
 ck('full_old_source_closure_unchanged',read('EXACT_SOURCE_CLOSURE.json')==old('EXACT_SOURCE_CLOSURE.json'))
 ck('all_historical_unused_metadata_unchanged',all(n not in arch for n in base if n.startswith('UNUSED_')))
 ck('exact_current_counts',req['current_file_count']==len(rows) and req['pin_count']==len(rows)-1 and req['immutable_approval_count']==len(rows)-2)
 pending=obj('INDEPENDENT_CONTROL_REVIEW.json')
 ck('no_self_approval',pending['status']=='PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW' and pending['approved_scope'] is None and pending['roles']['current_correction_author']=='root' and pending['roles']['current_controls_reviewer']=='root/uniform_gluing')
 ck('pending_review_descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':fp(read('INDEPENDENT_CONTROL_REVIEW.json'))['sha256']})
 final=obj('FINALIZATION_CONTRACT.json');oldfinal=oldobj('FINALIZATION_CONTRACT.json')
 ck('finalization_permissions_unchanged',final['allowed_root_finalization']==oldfinal['allowed_root_finalization'])
 ck('runtime_resources_full_type_unmodified',pins['runtime']==oldpins['runtime'] and pins['limits']==oldpins['limits'] and pins['targets']==oldpins['targets'] and pins['exact_new_endpoint_contract']==oldpins['exact_new_endpoint_contract'])
 prev=obj('HISTORICAL_SCOPE_PREVIOUS_REPRODUCTION.json');priorreport=oldobj('UNUSED_AUTHOR_DATA_CHECKS.json')
 ck('previous17462_actual_reproduction',prev['checks']==17462 and prev['failed']==0 and prev['byte_exact'] is True and prev['report']==fp(old('UNUSED_AUTHOR_DATA_CHECKS.json')) and priorreport['check_count']==17462 and priorreport['failed']==0)
 ck('current_author_count_declared',req['author_data_check_count']==obj('HISTORICAL_SCOPE_AUTHOR_DATA_CHECKS.json')['check_count'])
 return {'schema':1,'status':'PASS_AUTHOR_DATA_HISTORICAL_CODE_SCOPE_CORRECTION_ONLY','check_count':len(checks),'failed':0,'checks':checks,'baseline_files':3390,'current_files':len(rows),'pins':len(rows)-1,'immutable_approval_files':len(rows)-2,'current_code_count':19,'historical_code_counts':[17,18,18],'controller':fp(controller),'controller_groups':4,'workflow_changes':0,'source_changes':0,'audit_changes':0,'native_execution':False,'independent_approval':False}

if __name__=='__main__':
 result=verify(Path(sys.argv[1]));out=(json.dumps(result,indent=2,ensure_ascii=False)+'\n').encode();Path(sys.argv[2]).write_bytes(out)
 print(json.dumps({k:v for k,v in result.items() if k!='checks'}))
