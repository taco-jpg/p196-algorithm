#!/usr/bin/env python3
"""Pure text/data constructor for a new FiniteTrace compile/official packet.

It never imports, invokes, parses with Lean, or evaluates any donor program.
Genuine Root FULL inputs are mandatory. All frozen programs remain uninvoked.
"""
from pathlib import Path
import copy
import difflib
import hashlib
import json
import re

ROOT=Path('/workspace/scratch/41adaf5a294f')
WORK=ROOT/'finite_trace_label_first_compile_preparation'
IN=WORK/'input'
DONOR=ROOT/'finite_label_first_compile_preparation/corrected_gate_packet/packet'
PACKET=WORK/'packet'
MODULE='P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement'
NAME='NativeFiniteTraceLabelAgreement'
NAMESPACE='Agent104.DFASafety.NativeCNF.'+NAME
PREFIX='reproduction/actual196_native_finite_trace_label_agreement_41ada/hosted_first_compile'
BRANCH='research/41ada-native-finite-trace-label-agreement-first-compile'
WF='.github/workflows/research-41ada-native-finite-trace-label-agreement-first-compile.yml'
RUNTIME='native_finite_trace_label_agreement/first_compile'
SOURCE_COMMIT='889c3003bc3da224aec6933136e1485c6e22f0f5'
SOURCE_API_COMMIT='7b40c337f3a0be2262bc1d386b0423fd2bc8459f'
OPERATIONS_PARENT='cf5dfdfe5e9e3bc33b91c1c438d3573250739558'
OPERATIONS_PARENT_TREE='4d2d25d6160558ac7c08cca7624257e188f364aa'
SOURCE_PREFIX='reproduction/actual196_native_finite_trace_label_agreement_41ada/source_0001'
DIRECT=['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace',
        'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement']
ENDPOINTS=[NAMESPACE+'.checked_trace_label_agreement',NAMESPACE+'.checked_labeled_cache_trace']
SOURCE_PIN={'bytes':6464,'sha256':'3f00a13643f15de9d3d6496f5e0a00dfb44e00889091c408caaed7a09a4a77a1','git_blob':'e443bc047e240ea85968af52e98e242f538fa534'}
API_PIN={'bytes':7377,'sha256':'f9152524305728da704a04a3d944e950dc0d9255ba98f3396928ebadd58033b5','git_blob':'334f9942d50d49a58569ca084f84516aa1194b71'}
REPLACEMENTS=[
 ('NativeFiniteLabelAgreement','NativeFiniteTraceLabelAgreement'),
 ('native_finite_label_agreement','native_finite_trace_label_agreement'),
 ('native-finite-label-agreement','native-finite-trace-label-agreement'),
 ('native-finite-label','native-finite-trace-label'),
 ('NATIVE_FINITE_LABEL_AGREEMENT','NATIVE_FINITE_TRACE_LABEL_AGREEMENT'),
 ('checked_acceptance_label_agreement','checked_trace_label_agreement'),
 ('checked_capture_preserves_same_assignment','checked_labeled_cache_trace'),
 ('d4fc9273b4193451e5aa65655e07a505766e4288cfc525ad03a8689fcb548832',SOURCE_PIN['sha256']),
 ('be723b885aad98489227e823fa35af2630032c432b3452cd12bcb5aaf8129263',API_PIN['sha256']),
 ('032ddde338027fcf11298b26cd98f67d0b8621d0',SOURCE_PIN['git_blob']),
 ('1ab274bd6b8995ce3f7776934eaee4c72f20d536',SOURCE_COMMIT),
 ('39865f6fd8e917c44ef152a1ace7dc56dea51845',SOURCE_API_COMMIT),
 ('finite_label_current_accepted_dependencies','finite_trace_label_current_accepted_dependencies'),
 ('finite-label','finite-trace-label'),
]
checks=[]
mapping={}
new_raw={}
derivations=[]

def raw(path):return Path(path).read_bytes()
def js(path):return json.loads(raw(path))
def encode(value):return (json.dumps(value,indent=2,ensure_ascii=False)+'\n').encode()
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def same_pin(b,p):return all(pin(b)[k]==p[k] for k in ['bytes','sha256','git_blob'])
def need(ok,name):
 checks.append({'index':len(checks)+1,'name':name,'status':'PASS' if ok else 'FAIL'})
 (WORK/'construction_checks.json').write_bytes(encode(checks))
 if not ok:raise AssertionError(name)
def put(path,b):
 if isinstance(b,str):b=b.encode()
 p=PACKET/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 descriptor={'path':path,'mode':'100644',**pin(b)}
 mapping[path]=descriptor;new_raw[path]=str(p)
 return descriptor
def putj(path,obj):return put(path,encode(obj))
def alias(path,descriptor):
 mapping[path]={'path':path,'mode':'100644',**{k:descriptor[k] for k in ['bytes','sha256','git_blob']}}
 return mapping[path]
def historical(path):
 if path in donor_mapping:alias('history/accepted_native_finite_label_operations/'+path,donor_mapping[path])
def transformed(obj):
 if isinstance(obj,str):
  for old,new in REPLACEMENTS:obj=obj.replace(old,new)
  return obj
 if isinstance(obj,list):return [transformed(x) for x in obj]
 if isinstance(obj,dict):return {transformed(k):transformed(v) for k,v in obj.items()}
 return obj
def text_base(path):
 s=(DONOR/path).read_text()
 for old,new in REPLACEMENTS:s=s.replace(old,new)
 return s
def replace_exact(s,old,new,count=None):
 observed=s.count(old)
 if count is not None:need(observed==count,'literal_count/'+old[:70])
 else:need(observed>0,'literal_present/'+old[:70])
 return s.replace(old,new)
def numeric(s,pairs):
 for old,new in pairs:
  s=re.sub(r'(?<![A-Za-z0-9_])'+str(old)+r'(?![A-Za-z0-9_])',str(new),s)
 return s
def derived(path,new):
 old=raw(DONOR/path)
 if isinstance(new,str):new=new.encode()
 historical(path)
 name=path.replace('/','__')
 op=[]
 matcher=difflib.SequenceMatcher(None,old,new,autojunk=False)
 for tag,a,b,c,d in matcher.get_opcodes():
  if tag!='equal':op.append({'old_start':a,'old_end':b,'new_start':c,'new_end':d,'old_utf8':old[a:b].decode(),'new_utf8':new[c:d].decode()})
 forward=old
 for row in reversed(op):forward=forward[:row['old_start']]+row['new_utf8'].encode()+forward[row['old_end']:]
 inverse=new
 for row in reversed(op):inverse=inverse[:row['new_start']]+row['old_utf8'].encode()+inverse[row['new_end']:]
 need(forward==new and inverse==old,'exact_forward_inverse/'+path)
 artifact={'schema':'p196-finite-trace-exact-source-derivative-v1','path':path,'donor':pin(old),'current':pin(new),'operations':op,'exact_forward':True,'exact_inverse':True,'program_evaluations':0}
 putj('derivations/finite_trace/'+name+'.json',artifact)
 derivations.append({'path':path,'old':pin(old),'new':pin(new),'operations':len(op),'derivation':'derivations/finite_trace/'+name+'.json'})
 return put(path,new)
def tree_hash(entries):
 body=b''.join(b'100644 '+r['sha256'].encode()+b'\0'+bytes.fromhex(r['git_blob']) for r in sorted(entries,key=lambda r:r['sha256']))
 return hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()

# Refuse an absent or synthetic FULL record before producing a ready packet.
if not (IN/'cache_full_acceptance.json').is_file() or not (IN/'cache_full_descriptor.json').is_file():
 state=js(WORK/'checkpoint.json');state['state']='SOURCE_CONSTRUCTOR_SAVED_PENDING_EXACT_CACHE_FULL';state['builder_source_saved']=True
 (WORK/'checkpoint.json').write_bytes(encode(state))
 raise SystemExit('No ready packet written: genuine Cache FULL raw and its exact descriptor are pending.')
need(not PACKET.exists(),'distinct_new_packet_directory')
PACKET.mkdir()
donor_manifest=js(DONOR/'source_manifest.json')
donor_mapping={r['path']:copy.deepcopy(r) for r in donor_manifest['files']}
for path in ['source_manifest.json','review_request.json','owned_decoder/review_request.json']:
 donor_mapping[path]={'path':path,'mode':'100644',**pin(raw(DONOR/path))}
mapping.update(copy.deepcopy(donor_mapping))
old_plan=js(DONOR/'plan.json');old_req=js(DONOR/'requirements.json');old_index=js(DONOR/'checkout_payload_index.json');old_inv=js(DONOR/'compile_source/harness/import_inventory.json')
need(pin(raw(DONOR/'source_manifest.json'))['sha256']=='827f03612c4cea85ead1d3f66d2626bca75b895dc28cadf980446addd676da34','exact_accepted_donor_manifest')
need(same_pin(raw(IN/'finite_trace_source.lean'),SOURCE_PIN) and same_pin(raw(IN/'finite_trace_source_API_review.json'),API_PIN),'exact_new_source_and_API')
fulls=[]
for kind in ['cache','native']:
 descriptor=js(IN/(kind+'_full_descriptor.json'));body=raw(IN/(kind+'_full_acceptance.json'))
 need(same_pin(body,descriptor),'exact_genuine_'+kind+'_FULL_body')
 record=json.loads(body)
 for expect in descriptor['required_fields']:
  value=record
  for key in expect['field']:value=value[key]
  need(type(value) is type(expect['value']) and value==expect['value'],'FULL_field/'+kind+'/'+'/'.join(expect['field']))
 need(descriptor['genuine_full'] is True and descriptor['module']==DIRECT[len(fulls)],'genuine_FULL_status/'+kind)
 fulls.append(descriptor);put(descriptor['path'],body)
locators=js(IN/'inherited_locator_inventory.json')
loc_pin=pin(raw(IN/'inherited_locator_inventory.json'))
need(loc_pin['sha256']=='cb1611cdf7d92f07644b62c632759ea361d800de640ff38ff93ac2640bee5e8c','accepted_union_locator_receipt')
put('reference/inherited_locator_inventory.json',raw(IN/'inherited_locator_inventory.json'))
donor_descriptors={}
for name,src,dest in [
 ('plan',DONOR/'plan.json','reference/accepted_native_finite_label_metadata/plan.json'),
 ('review',IN/'donor_operations_review.json','reference/accepted_native_finite_label_metadata/operations_review.json'),
 ('inventory',DONOR/'compile_source/harness/import_inventory.json','reference/accepted_native_finite_label_metadata/import_inventory.json'),
 ('requirements',DONOR/'requirements.json','reference/accepted_native_finite_label_metadata/requirements.json'),
 ('checkout_index',DONOR/'checkout_payload_index.json','reference/accepted_native_finite_label_metadata/checkout_payload_index.json'),
 ('source_manifest',DONOR/'source_manifest.json','reference/accepted_native_finite_label_metadata/source_manifest.json'),
]:donor_descriptors[name]=put(dest,raw(src))
# These eight package_path values are provenance relative to the original donor
# package. Explicit aliases retain that historical interpretation without edits.
for content in old_req['contents'].values():
 if content.get('package_path'):
  alias('reference/accepted_native_finite_label_origin/'+content['package_path'],{'bytes':content['bytes'],'sha256':content['sha256'],'git_blob':content['blob']})

modules=copy.deepcopy(old_inv['modules']);old_names={r['module'] for r in modules}
extra_inherited=[copy.deepcopy(r) for r in locators['modules'] if r['module'] not in old_names]
need(len(extra_inherited)==3,'exact_three_new_inherited_imports')
modules.extend(extra_inherited)
for descriptor in fulls:
 identity=descriptor['module_identity'];name=descriptor['module']
 own={'module':name,'direct_p196_imports':descriptor['direct_p196_imports'],'source':'anchored_successor_normalization/native/lean/'+name.replace('.','/')+'.lean','object':'anchored_successor_normalization/native/lean/'+name.replace('.','/')+'.olean',**identity,'full_acceptance_commit':descriptor['commit'],'full_acceptance':{k:descriptor[k] for k in ['bytes','sha256','git_blob']},'full_kernel_acceptance':True,'source_recompile':False,'object_recompiled':False,'old_proof_replay':False}
 modules.append(own)
need(len(modules)==len({r['module'] for r in modules})==38,'current_38_distinct_imports')
need(modules[:33]==old_inv['modules'],'all_33_donor_inventory_rows_exact')
inventory={'schema':'p196-native-finite-trace-label-agreement-source-import-inventory-v1','status':'ALL_38_P196_IMPORTS_FULL_ACCEPTED_NEW_TARGET_UNCOMPILED','module':MODULE,'direct_p196_imports':DIRECT,'direct_standard_imports':[],'accepted_dependency_modules':38,'required_dependency_modules':38,'pending_full_dependency_modules':0,'prospective_total_module_closure':39,'modules':modules,'inherited_inventory':{'source_commit':'860b1eed147e334a09a1ffa50c453ab3b90932f4',**pin(raw(DONOR/'compile_source/harness/import_inventory.json')),'modules_preserved_exactly':33},'accepted_union_locator_receipt':loc_pin,'source_only':True,'execution_authorized':False,'old_import_compiles':0,'old_import_replays':0,'actual_source_commit':None,'actual_run_id':None,'actual_job_id':None,'actual_object':None,'actual_compile_receipt':None,'actual_official_receipt':None}
historical('compile_source/harness/import_inventory.json');inv_pin=putj('compile_source/harness/import_inventory.json',inventory)
source=raw(IN/'finite_trace_source.lean');put('compile_source/'+NAME+'.lean.txt',source)
historical('compile_source/independent_source_API_review.json');put('compile_source/independent_source_API_review.json',raw(IN/'finite_trace_source_API_review.json'))
statements=[]
for endpoint in ENDPOINTS:
 short=endpoint.rsplit('.',1)[1];start=source.decode().index('theorem '+short);end=source.decode().index(' := by',start)
 statements.append({'name':short,'qualified_name':endpoint,'full_statement':source.decode()[start:end],'compiled':False,'official_audited':False})
endpoint_plan={'schema':'p196-native-finite-trace-label-agreement-endpoint-plan-v1','status':'UNCOMPILED_SOURCE_ONLY','module':MODULE,'namespace':NAMESPACE,'endpoint_count':2,'endpoints':statements,'expected_axioms_policy':['propext','Classical.choice','Quot.sound'],'actual_axioms':None,'actual_object':None,'actual_compile_receipt':None,'actual_official_receipt':None,'source':SOURCE_PIN,'execution_authorized':False}
historical('compile_source/harness/endpoint_plan.json');ep_pin=putj('compile_source/harness/endpoint_plan.json',endpoint_plan)
imports=[]
for row in modules:
 for kind in ['source','object']:imports.append({'path':str(ROOT/row[kind]),'sha256':row[kind+'_sha256'],'bytes':row[kind+'_bytes']})
imports.sort(key=lambda r:r['path'])
accepted={'schema':'p196-native-finite-trace-label-agreement-accepted-imports-v1','status':'FROZEN_38_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS','accepted_dependency_modules':38,'required_dependency_modules':38,'pending_full_dependency_modules':0,'target_closure_modules':39,'protected_files':imports,'direct_full_acceptances':[{k:d[k] for k in ['module','commit','path','bytes','sha256','git_blob']} for d in fulls],'source_only':True,'execution_authorized':False,'old_import_compiles':0,'old_proof_replays':0}
historical('accepted_imports.json');accepted_pin=putj('accepted_imports.json',accepted)
requirements=copy.deepcopy(old_req)
requirements['inherited_donor_history']={k:requirements.pop(k) for k in list(requirements) if k.startswith(('lookup_','pool_')) or k in ['prepared_import_scope','prepared_import_rows_unchanged','inherited_pool_requirements_sha256','original_86_rows_and_85_payload_locators_unchanged']}
requirements.update(schema='p196-native-finite-trace-label-agreement-restoration-requirements-v1',accepted_dependencies=38,required_dependencies=38,target_closure=39,compile_preparation_commit=SOURCE_COMMIT,new_runtime_destination=str(ROOT/RUNTIME/'hosted_runtime'),pending_full_dependencies=0,source_api_review_pending=False,direct_full_acceptance_pending=False,inherited_native_finite_label_requirements=pin(raw(DONOR/'requirements.json')),all_original_94_destinations_and_93_payload_locators_unchanged=True)
additions=[]
def add(destination,descriptor,package_path,commit=None):
 key=descriptor['sha256'];row={'path':destination,'sha256':key,'bytes':descriptor['bytes'],'content_key':key}
 if key in requirements['contents']:content=copy.deepcopy(requirements['contents'][key])
 else:
  content={'kind':'git_blob','repository':'taco-jpg/p196-algorithm','blob':descriptor['git_blob'],'sha256':key,'bytes':descriptor['bytes'],'origin':'EXACT_CURRENT_ACCEPTED_OR_NEW_OWNED_METADATA','package_path':package_path}
  if commit:content['commit']=commit
  requirements['contents'][key]=content
 need(destination not in {r['path'] for r in requirements['destinations']},'new_destination/'+destination)
 requirements['destinations'].append(row);additions.append({'destination':destination,'row':row,'content':content,'package_path':package_path,'inherited_content_locator_reused':key in old_req['contents']})
 alias(package_path,descriptor)
for row in modules[33:]:
 for kind,ext in [('source','.lean.txt'),('object','.olean')]:
  descriptor={'bytes':row[kind+'_bytes'],'sha256':row[kind+'_sha256'],'git_blob':row[kind+'_git_blob']}
  add(str(ROOT/row[kind]),descriptor,'reference/imports/'+row['module'].rsplit('.',1)[1]+ext,row.get('full_acceptance_commit'))
add(str(ROOT/RUNTIME/'prepared_source'/ (NAME+'.lean.txt')),SOURCE_PIN,'compile_source/'+NAME+'.lean.txt',SOURCE_COMMIT)
add(str(ROOT/RUNTIME/'source_api_review.json'),API_PIN,'compile_source/independent_source_API_review.json',SOURCE_API_COMMIT)
add(str(ROOT/RUNTIME/'accepted_dependencies/import_inventory.json'),inv_pin,'compile_source/harness/import_inventory.json')
add(str(ROOT/RUNTIME/'accepted_dependencies/endpoint_plan.json'),ep_pin,'compile_source/harness/endpoint_plan.json')
for descriptor in fulls:add(str(ROOT/RUNTIME/'accepted_dependencies'/Path(descriptor['path']).name),descriptor,descriptor['path'],descriptor['commit'])
add(str(ROOT/RUNTIME/'accepted_imports.json'),accepted_pin,'accepted_imports.json')
requirements['destinations'].sort(key=lambda r:r['path'])
requirements['required_paths']=len(requirements['destinations']);requirements['distinct_payloads']=len(requirements['contents']);requirements['required_bytes']=sum(r['bytes'] for r in requirements['destinations']);requirements['unique_bytes']=sum(r['bytes'] for r in requirements['contents'].values())
historical('requirements.json');req_pin=putj('requirements.json',requirements)
restoration_additions={'schema':'p196-native-finite-trace-label-additive-restoration-v1','inherited':{'paths':94,'payloads':93,'requirements':pin(raw(DONOR/'requirements.json')),'provenance_package_paths_resolve_under':'reference/accepted_native_finite_label_origin'},'additions':additions,'total_paths':requirements['required_paths'],'total_payloads':requirements['distinct_payloads'],'all_original_rows_and_locators_preserved':True}
historical('restoration_additions.json');add_pin=putj('restoration_additions.json',restoration_additions)
index_entries={}
for c in requirements['contents'].values():
 row=c if c['kind']=='git_blob' else c.get('carrier')
 if row:
  value={'bytes':row['bytes'],'git_blob':row['blob'],'sha256':row['sha256']}
  need(value['sha256'] not in index_entries or index_entries[value['sha256']]==value,'checkout_alias_consistency/'+value['sha256'])
  index_entries[value['sha256']]=value
entries=sorted(index_entries.values(),key=lambda r:r['sha256'])
index={'schema':'p196-native-finite-trace-label-agreement-checkout-payload-index-v1','repository':'taco-jpg/p196-algorithm','relative_directory':'checkout_payloads','entry_count':len(entries),'git_tree':tree_hash(entries),'entries':entries,'total_payload_bytes':sum(r['bytes'] for r in entries),'maximum_payload_bytes':max(r['bytes'] for r in entries),'origin_requirements':{k:req_pin[k] for k in ['bytes','sha256','git_blob']},'inherited_checkout_entries':63,'original_63_entries_unchanged':True,'actual_network_payload_reads':0,'actual_restoration_calls':0,'direct_full_pending':False}
historical('checkout_payload_index.json');index_pin=putj('checkout_payload_index.json',index)
for row in entries:alias('checkout_payloads/'+row['sha256'],row)
counts={'imports':38,'closure':39,'protected_paths':requirements['required_paths'],'distinct_payloads':requirements['distinct_payloads'],'new_destinations':len(additions),'compile_protections':requirements['required_paths']+1,'official_protections':requirements['required_paths']+23,'checkout_payloads':len(entries),'checkout_bytes':index['total_payload_bytes'],'checkout_maximum':index['maximum_payload_bytes']}
need(all(any(r==old for r in entries) for old in old_index['entries']),'all_63_donor_checkout_rows_exact')
need(all(requirements['contents'][k]==v for k,v in old_req['contents'].items()),'all_93_donor_locators_exact')
need(all(next(r for r in requirements['destinations'] if r['path']==old['path'])==old for old in old_req['destinations']),'all_94_donor_destinations_exact')
inputs={'schema':'p196-native-finite-trace-label-agreement-execution-inputs-v1','status':'FROZEN_FULL_IMPORTS_AND_SAME_LABEL_SOURCE','module':MODULE,'source_sha256':SOURCE_PIN['sha256'],'source_bytes':6464,'dependency_count':38,'complete_closure_count':39,'protected_files':[{k:r[k] for k in ['path','sha256','bytes']} for r in requirements['destinations']],'inherited_protected_path_count':94,'inherited_requirements_sha256':pin(raw(DONOR/'requirements.json'))['sha256'],'source_only':True,'execution_authorized':False,'old_import_compiles':0,'old_proof_replays':0}
historical('compile_source/harness/execution_inputs.json');inputs_pin=putj('compile_source/harness/execution_inputs.json',inputs)

# Source changes are recorded as exact reversible byte deltas. None is invoked.
number_pairs=[(9623,6464),(3928,7377),(117,counts['official_protections']),
              (95,counts['compile_protections']),(94,counts['protected_paths']),
              (93,counts['distinct_payloads']),(66,76),(33,38),(34,39)]
common=lambda path:numeric(text_base(path),number_pairs)
harness=common('compile_source/harness/compile_new_module.py')
harness=replace_exact(harness,old_plan['accepted_import_receipt_sha256'],accepted_pin['sha256'])
harness=replace_exact(harness,old_plan['execution_inputs_sha256'],inputs_pin['sha256'])
harness=harness.replace('FROZEN_33_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS','FROZEN_38_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS')
harness_pin=derived('compile_source/harness/compile_new_module.py',harness)
contract=transformed(js(DONOR/'compile_source/first_compile_contract.json'))
contract['historical_donor_full_fields']={k:contract.pop(k) for k in list(contract) if k.startswith(('lookup_','pool_'))}
contract.update(status='FROZEN_REVIEWED_FINITE_TRACE_LABEL_SOURCE_ALL_IMPORTS_FULL',source_review_status='PASS_NATIVE_FINITE_TRACE_LABEL_SOURCE_API_REVIEW',source_boundary_commit=SOURCE_COMMIT,source_bytes=6464,accepted_dependencies=38,required_dependencies=38,target_closure=39,protected_paths=counts['protected_paths'],prospective_compile_protection_entries=counts['compile_protections'],accepted_import_receipt_sha256=accepted_pin['sha256'],requirements_sha256=req_pin['sha256'],execution_inputs_sha256=inputs_pin['sha256'],harness_sha256=harness_pin['sha256'],inventory_sha256=inv_pin['sha256'],endpoint_plan_sha256=ep_pin['sha256'],direct_full_acceptance_pending=False)
for d in fulls:contract[d['plan_sha_field']]=d['sha256']
historical('compile_source/first_compile_contract.json');contract_pin=putj('compile_source/first_compile_contract.json',contract)
installer=common('install_new_source.py')
installer=replace_exact(installer,old_plan['compile_contract_sha256'],contract_pin['sha256'])
installer=installer.replace('FROZEN_REVIEWED_FINITE_LABEL_SOURCE_ALL_IMPORTS_FULL','FROZEN_REVIEWED_FINITE_TRACE_LABEL_SOURCE_ALL_IMPORTS_FULL')
installer=installer.replace('PASS_NATIVE_FINITE_TRACE_LABEL_AGREEMENT_SOURCE_API','PASS_NATIVE_FINITE_TRACE_LABEL_SOURCE_API_REVIEW')
installer_pin=derived('install_new_source.py',installer)
transport=transformed(js(DONOR/'checkout_transport_contract.json'))
transport.update(requirements_sha256=req_pin['sha256'],index_sha256=index_pin['sha256'],index_bytes=index_pin['bytes'],git_tree=index['git_tree'],payload_count=counts['checkout_payloads'],total_payload_bytes=counts['checkout_bytes'],maximum_payload_bytes=counts['checkout_maximum'],inherited_paths=94,inherited_locators=93,inherited_checkout_records=63)
historical('checkout_transport_contract.json');transport_pin=putj('checkout_transport_contract.json',transport)
restorer=common('restore_inputs.py')
restorer=replace_exact(restorer,old_plan['requirements_sha256'],req_pin['sha256'])
restorer=replace_exact(restorer,old_plan['checkout_payload_index_sha256'],index_pin['sha256'])
restorer=replace_exact(restorer,old_index['git_tree'],index['git_tree'])
restorer=numeric(restorer,[(pin(raw(DONOR/'checkout_payload_index.json'))['bytes'],index_pin['bytes']),(63,counts['checkout_payloads']),(old_index['total_payload_bytes'],counts['checkout_bytes']),(old_index['maximum_payload_bytes'],counts['checkout_maximum'])])
restorer_pin=derived('restore_inputs.py',restorer)
guard=(WORK/'dependency_guard.py.template').read_text()
for key,value in [('__DONOR_DESCRIPTORS__',donor_descriptors),('__FULL_DESCRIPTORS__',fulls),('__LOCATOR_DESCRIPTOR__',{'path':'reference/inherited_locator_inventory.json',**loc_pin}),('__CURRENT_COUNTS__',counts)]:
 guard=replace_exact(guard,key,repr(value),1)
guard_pin=derived('require_actual_dependencies.py',guard)
official_helper_pin=donor_mapping['official/replay_owned_module.py']
official_wrapper=common('official/run_same_object.py')
official_wrapper_pin=derived('official/run_same_object.py',official_wrapper)
producer=common('print_retained_diagnostics.py');producer_pin=derived('print_retained_diagnostics.py',producer)
decoder=text_base('owned_decoder/decode_owned_original.js');decoder_pin=derived('owned_decoder/decode_owned_original.js',decoder)
workflow=text_base('workflow.yml.draft')
workflow=workflow.replace('reproduction/actual196_native_finite_trace_label_agreement_41ada/source_preparation',SOURCE_PREFIX)
workflow_pin=derived('workflow.yml.draft',workflow)

# Seven exact existing Root source paths remain outside this operations package.
source_inputs=js(ROOT/'finite_trace_label_source_independent/source_input_manifest.json')['files']
parent_inventory={'schema':'p196-native-finite-trace-label-original-source-inventory-v1','commit':SOURCE_COMMIT,'prefix':SOURCE_PREFIX,'files':source_inputs,'source_bytes_unchanged':True,'source_only':True}
historical('history/parent_source_inventory.json');parent_pin=putj('history/parent_source_inventory.json',parent_inventory)
need(len(source_inputs)==7,'exact_seven_external_parent_source_paths')
shape=transformed(js(DONOR/'expected_official_protection_shape.json'))
shape.update(original_fixed_files=inputs['protected_files'],original_fixed_count=counts['protected_paths'],newly_bound_count=23,expected_complete_count=counts['official_protections'])
historical('expected_official_protection_shape.json');shape_pin=putj('expected_official_protection_shape.json',shape)
stdout=transformed(js(DONOR/'stdout_export_contract.json'))
stdout['producer']={**stdout['producer'],**{k:producer_pin[k] for k in ['bytes','sha256','git_blob']}}
historical('stdout_export_contract.json');stdout_pin=putj('stdout_export_contract.json',stdout)
decoder_contract=transformed(js(DONOR/'owned_decoder/binding_contract.json'))
decoder_contract['decoder']={**decoder_contract['decoder'],**{k:decoder_pin[k] for k in ['bytes','sha256','git_blob']}}
decoder_contract['producer']={**decoder_contract['producer'],**{k:producer_pin[k] for k in ['bytes','sha256','git_blob']}}
decoder_contract['scope']={'module':MODULE,'source':SOURCE_PIN,'endpoint_count':2,'endpoints':ENDPOINTS,'accepted_dependencies':38,'total_closure':39}
decoder_contract['parent_decoder']={'commit':'860b1eed147e334a09a1ffa50c453ab3b90932f4','source':{k:donor_mapping['owned_decoder/decode_owned_original.js'][k] for k in ['bytes','sha256','git_blob']},'contract':{k:donor_mapping['owned_decoder/binding_contract.json'][k] for k in ['bytes','sha256','git_blob']},'original_accepted_source_review':'982b6c0d830a24c82348332090e8033624291e5e','source_retained_without_evaluation':True}
decoder_contract['current_operations_commit']=None
decoder_contract['current_operations_binding_rule']='The exact current operations commit, plan, source manifest and immutable decoder review must agree before Root activation. Historical donor pins are not current activation pins.'
historical('owned_decoder/binding_contract.json');decoder_contract_pin=putj('owned_decoder/binding_contract.json',decoder_contract)
intake=transformed(js(DONOR/'original_intake_contract.json'))
intake['decoder']={**intake['decoder'],**{k:decoder_pin[k] for k in ['bytes','sha256','git_blob']}}
intake['producer']={**intake['producer'],**{k:producer_pin[k] for k in ['bytes','sha256','git_blob']}}
historical('original_intake_contract.json');putj('original_intake_contract.json',intake)
budget=transformed(js(DONOR/'stdout_budget.json'));historical('stdout_budget.json');putj('stdout_budget.json',budget)
scope=transformed(js(DONOR/'scope_and_acceptance_contract.json'))
scope.update(source_commit=SOURCE_COMMIT,source=SOURCE_PIN,source_api={'commit':SOURCE_API_COMMIT,**API_PIN},dependency_count=38,closure_count=39,physical_import_paths=76,prior_paths=counts['protected_paths'],distinct_payloads=counts['distinct_payloads'],prospective_compile_protections=counts['compile_protections'],prospective_official_protections=counts['official_protections'],original_prior_rows_preserved=94,original_payloads_preserved=93)
scope['actual_receipt_requirements']=[
 'Genuine provider source/run/job/attempt and exact workspace binding.',
 'One strict first compile of the unchanged 6464-byte reviewed source, exact raw source snapshot and object.',
 f"All {counts['protected_paths']} prior inputs plus target source unchanged in the {counts['compile_protections']}-entry compile map.",
 'Exactly 38 accepted imported pairs and the identical new object in the 39-module closure.',
 'One original checker command for the new target and one fresh two-endpoint imported axiom audit.',
 'Separate original kernel and fresh-audit receipts bound to the original compile/helper receipt.',
 'Only propext, Classical.choice and Quot.sound in exact ordered endpoint output.',
 f"All {counts['official_protections']} original/source verification protections unchanged.",
 'Complete raw original diagnostic custody and independent actual acceptance followed by Root adoption.',
]
scope['semantic_limits']=js(IN/'finite_trace_source_API_review.json')['remaining_external_premises']+['No complete native encoder equivalence, native enablement or P196 result is claimed.']
historical('scope_and_acceptance_contract.json');putj('scope_and_acceptance_contract.json',scope)

plan=transformed(old_plan)
historical_keys=[k for k in list(plan) if k.startswith('pool_full_')]
plan['historical_donor_pool_fields']={k:plan.pop(k) for k in historical_keys}
plan['donor_operations']={'commit':'860b1eed147e334a09a1ffa50c453ab3b90932f4','tree':'ce22b624d5aab45803bf20dc5e4d74f80088a325','owned_tree':'5fa95bb6b29c4af5f185ca708b67c18bd6d6772d','prefix':old_plan['package'],'manifest':pin(raw(DONOR/'source_manifest.json')),'review':pin(raw(IN/'donor_operations_review.json')),'original_imports':33,'original_paths':94,'original_payloads':93,'prior_source_comparisons_adopted_without_replay':1810}
plan.update(status='BOUND_38_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION',package=PREFIX,branch=BRANCH,workflow_path=WF,module=MODULE,source_bytes=6464,source_sha256=SOURCE_PIN['sha256'],source_git_blob=SOURCE_PIN['git_blob'],compile_preparation_commit=SOURCE_COMMIT,source_api_review_commit=SOURCE_API_COMMIT,source_api_review_sha256=API_PIN['sha256'],source_preparation_review_sha256=API_PIN['sha256'],accepted_dependencies=38,required_dependencies=38,pending_full_dependencies=0,target_closure=39,physical_import_paths=76,protected_paths=counts['protected_paths'],distinct_payloads=counts['distinct_payloads'],prospective_compile_protection_entries=counts['compile_protections'],prospective_official_protection_entries=counts['official_protections'],inherited_protected_paths=94,inherited_payload_locators=93,inherited_checkout_payloads=63,parent_source_files=7,parent_source_prefix=SOURCE_PREFIX,parent_source_inventory_sha256=parent_pin['sha256'],checkout_payload_count=counts['checkout_payloads'],checkout_payload_bytes=counts['checkout_bytes'],checkout_maximum_payload_bytes=counts['checkout_maximum'],checkout_payload_tree=index['git_tree'],direct_full_acceptance_pending=False)
plan['source_API_Root_adoption']={'commit':OPERATIONS_PARENT,'bytes':1833,'sha256':'1bc6ca0fce0edc28ea790f86725de1aec256dcd5a58597b364f45c91879083d6','git_blob':'97ef13f48b38f956ab6648c0f835d532eab32dd3'}
for d in fulls:plan[d['plan_sha_field']]=d['sha256']
bindings={
 'accepted_import_receipt_sha256':accepted_pin,'compile_contract_sha256':contract_pin,'endpoint_plan_sha256':ep_pin,
 'execution_inputs_sha256':inputs_pin,'harness_sha256':harness_pin,'inventory_sha256':inv_pin,
 'requirements_sha256':req_pin,'restoration_additions_sha256':add_pin,'checkout_payload_index_sha256':index_pin,
 'checkout_transport_contract_sha256':transport_pin,'dependency_guard_sha256':guard_pin,
 'installer_sha256':installer_pin,'restorer_sha256':restorer_pin,'official_wrapper_sha256':official_wrapper_pin,
 'official_helper_sha256':official_helper_pin,'stdout_producer_sha256':producer_pin,
 'owned_decoder_source_sha256':decoder_pin,'owned_decoder_contract_sha256':decoder_contract_pin,
 'expected_official_protection_shape_sha256':shape_pin,'workflow_sha256':workflow_pin,
}
for field,desc in bindings.items():plan[field]=desc['sha256']
compile_paths=['first_compile_contract.json','harness/compile_new_module.py','harness/endpoint_plan.json','harness/execution_inputs.json','harness/import_inventory.json','independent_source_API_review.json',NAME+'.lean.txt']
plan['compile_source_files']=[{'path':r,**{k:mapping['compile_source/'+r][k] for k in ['bytes','sha256']}} for r in compile_paths]
historical('plan.json');plan_pin=putj('plan.json',plan)
coordinator=common('run_first_compile.py')
coordinator=replace_exact(coordinator,"['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport']",repr(DIRECT),1)
coordinator=coordinator.replace('pool_full_acceptance_pending','direct_full_acceptance_pending')
coordinator=replace_exact(coordinator,"'pool_full_acceptance_sha256': plan['pool_full_acceptance_sha256'],","'native_finite_label_full_acceptance_sha256': plan['native_finite_label_full_acceptance_sha256'],\n        'native_cache_trace_full_acceptance_sha256': plan['native_cache_trace_full_acceptance_sha256'],",1)
coordinator=coordinator.replace('PASS_EXACT_ACCEPTED_POOL_FULL_FINITE_LABEL_IMPORT_BINDING','PASS_EXACT_ACCEPTED_NATIVE_LABEL_AND_CACHE_FULL_FINITE_TRACE_IMPORT_BINDING')
coordinator=coordinator.replace('BOUND_33_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION','BOUND_38_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION')
coordinator=coordinator.replace("len(parent_inventory['files']) == 30","len(parent_inventory['files']) == 7")
coordinator=coordinator.replace('All thirty reviewed finite-trace-label source-preparation files and retained history','All seven exact Root finite-trace source and reference paths')
coordinator=coordinator.replace('Actual 38-pair inventory with genuine PoolTransport FULL gate','Actual 38-pair inventory with genuine NativeFiniteLabel and CacheTrace FULL records')
coordinator=replace_exact(coordinator,pin(raw(DONOR/'plan.json'))['sha256'],plan_pin['sha256'],1)
coordinator_pin=derived('run_first_compile.py',coordinator)
derived('run_first_compile.py.template',coordinator.replace(plan_pin['sha256'],'__PLAN_SHA256__'))

# Current contracts come from the actual consumer keys; future slots stay null.
dispatch=transformed(js(DONOR/'activation_dispatch_contract.json'))
dispatch.update(branch=BRANCH,workflow=WF,package=PREFIX)
current_digest_bindings={'plan_sha256':plan_pin['sha256'],'coordinator_sha256':coordinator_pin['sha256'],'source_manifest_sha256':None}
for key in re.findall(r"'([^']+_sha256)': plan\['[^']+'\]",coordinator):current_digest_bindings[key]=plan[key]
dispatch['digest_bindings']=current_digest_bindings;dispatch['digest_key_count']=len(current_digest_bindings)
dispatch['independent_review_consumers']=list(dict.fromkeys(re.findall(r"review\['([^']+)'\]",coordinator)+list(current_digest_bindings)))
dispatch['source_manifest_sha256_binding']='Exact final immutable source_manifest.json digest is supplied at Root candidate construction; no self-hash cycle.'
historical('activation_dispatch_contract.json');putj('activation_dispatch_contract.json',dispatch)

putj('metadata/finite_trace_program_derivations.json',{'schema':'p196-finite-trace-donor-source-derivation-summary-v1','donor_commit':'860b1eed147e334a09a1ffa50c453ab3b90932f4','programs':derivations,'unchanged_helper_programs':['official/replay_owned_module.py']+sorted(k for k in donor_mapping if k.startswith('helpers/')),'all_subject_program_invocations':0,'all_old_validator_invocations':0})
putj('metadata/finite_trace_derived_counts.json',{'schema':'p196-finite-trace-exact-current-counts-v1',**counts,'old_paths':94,'old_payloads':93,'old_checkout_entries':63,'original_paths_and_locators_preserved':True,'all_counts_and_byte_totals_derived_from_actual_current_rows':True})
putj('metadata/finite_trace_no_execution_checkpoint.json',{'schema':'p196-finite-trace-construction-checkpoint-v1','source_only':True,'compiled':False,'execution_authorized':False,'actual_source_commit':None,'actual_run_id':None,'actual_job_id':None,'actual_object':None,'all_subject_original_decoder_runtime_compiler_ref_calls':0,'P196':'UNRESOLVED'})
historical('README.md');put('README.md',f'''# NativeFiniteTraceLabelAgreement first compilation preparation\n\nCurrent source: 6464 bytes. Imports: 38; target closure: 39. The genuine Root NativeFiniteLabel 和 CacheTrace FULL records are pinned. The new target has not been compiled.\n\nThe accepted NativeFiniteLabel donor is retained by immutable aliases 和 exact reversible source deltas. All 94 prior destinations, 93 payload locators 和 63 checkout entries remain unchanged. Current protections: {counts['protected_paths']} restoration, {counts['compile_protections']} compile, {counts['official_protections']} official. Checkout payloads: {counts['checkout_payloads']}; bytes: {counts['checkout_bytes']}; maximum: {counts['checkout_maximum']}.\n\nOne strict new target compilation, one same-object kernel replay 和 one fresh two-endpoint imported audit are proposed. Limits remain 60 seconds per stage, 8 GiB, one Lean thread, stack 262144 KiB 和 fatal warnings. Root owns activation 和 original intake. No source, decoder, compiler, subject, old validator, original or runtime was executed during construction.\n\nThe new theorem retains the same pool, label 和 old assignment. Actual native capture, pool authenticity, Closed M 和 old-CNF satisfiability remain explicit premises. Native enablement 和 full encoder equivalence are not claimed. P196 is UNRESOLVED.\n''')

# Literal and dynamic current consumers resolve to real pinned aliases.
known_runtime={'dispatch.json','independent_hosted_review.json','source_manifest.json'}
consumed=[]
for path in ['run_first_compile.py','require_actual_dependencies.py','restore_inputs.py','official/run_same_object.py']:
 s=(PACKET/path).read_text()
 for match in re.finditer(r"(?:package\s*/\s*|(?:read|load_json|checked)\(package\s*,\s*)['\"]([^'\"]+)['\"]",s):
  rel=match.group(1)
  if rel in known_runtime:kind='ROOT_ACTIVATION_OR_MANIFEST_CONTROL'
  elif rel in mapping:kind='EXACT_SOURCE_PATH'
  elif any(k.startswith(rel.rstrip('/')+'/') for k in mapping):kind='EXACT_SOURCE_DIRECTORY'
  else:kind='MISSING'
  consumed.append({'program':path,'path':rel,'kind':kind})
need(all(r['kind']!='MISSING' for r in consumed),'every_literal_package_consumer_has_real_path_or_explicit_runtime_control')
for desc in list(donor_descriptors.values())+fulls+[{'path':'reference/inherited_locator_inventory.json',**loc_pin}]:
 need(desc['path'] in mapping and all(mapping[desc['path']][k]==desc[k] for k in ['bytes','sha256','git_blob']),'every_dynamic_guard_descriptor_is_exact/'+desc['path'])
for path in compile_paths:need('compile_source/'+path in mapping,'every_current_compile_source_path/'+path)
for row in entries:need(mapping['checkout_payloads/'+row['sha256']]['git_blob']==row['git_blob'],'every_checkout_payload_alias/'+row['sha256'])
putj('metadata/finite_trace_consumer_path_coverage.json',{'schema':'p196-finite-trace-current-consumer-path-coverage-v1','literal_consumers':consumed,'dynamic_guard_descriptors':list(donor_descriptors.values())+fulls,'external_parent_source_paths':source_inputs,'current_missing_paths':[],'activation_added_package_paths':['dispatch.json','independent_hosted_review.json'],'external_workflow':{'path':WF,'from_package_path':'workflow.yml.draft',**{k:workflow_pin[k] for k in ['bytes','sha256','git_blob']}},'actual_runtime_paths_are_not_fabricated':True})
need(len(current_digest_bindings)==25,'current_25_dispatch_digest_fields')
need(all(plan[k] is None for k in ['actual_source_commit','actual_run_id','actual_job_id','actual_attempt','actual_object','actual_compile_receipt','actual_kernel_receipt','actual_imported_axiom_receipt']),'all_current_actual_slots_null')
need(plan['first_timeout_seconds']==plan['official_timeout_per_step']==60 and plan['address_space_limit_bytes']==8589934592 and plan['lean_threads']==1 and plan['stack_kib']==262144 and plan['warning_as_error'] is True,'resource_limits_retained')
putj('metadata/finite_trace_author_checks.json',checks)
for path in ['source_manifest.json','review_request.json','owned_decoder/review_request.json']:historical(path)
exclusions={'source_manifest.json','review_request.json','owned_decoder/review_request.json'}
source_manifest={'schema':'p196-hosted-native-finite-trace-label-agreement-source-manifest-v1','source_only':True,'execution_authorized':False,'module':MODULE,'source':SOURCE_PIN,'source_api':{'commit':SOURCE_API_COMMIT,**API_PIN},'accepted_dependencies':38,'target_closure':39,'original_paths_preserved':94,'original_payloads_preserved':93,'current_restored_paths':counts['protected_paths'],'current_payloads':counts['distinct_payloads'],'checkout_payloads':counts['checkout_payloads'],'checkout_payload_tree':index['git_tree'],'prospective_compile_protections':counts['compile_protections'],'prospective_official_protections':counts['official_protections'],'files':[mapping[k] for k in sorted(mapping) if k not in exclusions],'control_files_excluded_to_avoid_self_hash_cycle':sorted(exclusions),'all_subject_calls':0,'all_actual_bindings_unbound':True,'historical_donor_paths':'All unchanged donor metadata, derivations and reviews remain historical; overwritten accepted paths have exact history/accepted_native_finite_label_operations aliases. Only explicit current plan and consumer fields govern activation.','source_derivations':mapping['metadata/finite_trace_program_derivations.json'],'current_counts':mapping['metadata/finite_trace_derived_counts.json'],'consumer_path_coverage':mapping['metadata/finite_trace_consumer_path_coverage.json'],'current_author_checks':mapping['metadata/finite_trace_author_checks.json']}
manifest_pin=putj('source_manifest.json',source_manifest)
review_fields=transformed(js(DONOR/'review_request.json')['required_review_fields'])
review_fields.pop('pool_full_acceptance_commit',None);review_fields.pop('pool_full_acceptance_sha256',None)
review_fields.update(module=MODULE,endpoints=ENDPOINTS,accepted_dependencies=38,required_dependencies=38,target_closure=39,physical_import_paths=76,protected_paths=counts['protected_paths'],distinct_payloads=counts['distinct_payloads'],prospective_compile_protection_entries=counts['compile_protections'],prospective_official_protection_entries=counts['official_protections'],checkout_payload_count=counts['checkout_payloads'],checkout_payload_bytes=counts['checkout_bytes'],source_bytes=6464,source_sha256=SOURCE_PIN['sha256'],source_git_blob=SOURCE_PIN['git_blob'],source_api_review_commit=SOURCE_API_COMMIT,source_api_review_sha256=API_PIN['sha256'],plan_sha256=plan_pin['sha256'],coordinator_sha256=coordinator_pin['sha256'],source_manifest_sha256=manifest_pin['sha256'])
for field in current_digest_bindings:
 if field not in ['plan_sha256','coordinator_sha256','source_manifest_sha256']:review_fields[field]=plan[field]
review={'schema':'p196-native-finite-trace-label-first-compile-official-review-request-v1','status':'AWAITING_INDEPENDENT_SOURCE_ONLY_OPERATIONS_AND_DECODER_REVIEW','parent_commit':OPERATIONS_PARENT,'parent_tree':OPERATIONS_PARENT_TREE,'package':PREFIX,'module':MODULE,'source':SOURCE_PIN,'source_api':{'commit':SOURCE_API_COMMIT,**API_PIN},'accepted_direct_FULLs':fulls,'required_review_status':plan['required_review_status'],'required_compile_status':plan['required_compile_status'],'required_decoder_status':plan['required_decoder_status'],'required_review_fields':review_fields,'required_review_field_count':len(review_fields),'required_dynamic_fields':{'reviewed_commit':'Exact current immutable operations publication commit','reviewed_tree':'Exact current immutable operations root tree'},'source_manifest':manifest_pin,'review_scope':['Review new finite-trace source derivatives and current data bindings; retain accepted donor comparisons without replay.','All 94 prior destinations, 93 payload locators and 63 checkout entries retained; five imported pairs and exact new source/current metadata appended.','Verify all 25 actual coordinator dispatch consumers and every source path, including seven external Root source paths and the exact new workflow.','Separate current operations and decoder acceptance required before activation; no source-only receipt grants activation.'],'forbidden_in_this_review':['No target/compiler/checker/Lean/runtime/fixture/producer/decoder/old-validator execution.','No original log or artifact acquisition; Root owns activation and original intake.'],'new_metadata_validation_summary':mapping['metadata/finite_trace_author_checks.json'],'actual_source_commit':None,'actual_run_id':None,'actual_job_id':None,'actual_attempt':None,'actual_compile_receipt':None,'actual_object':None,'actual_kernel_receipt':None,'actual_axiom_receipt':None,'full_kernel_acceptance':False,'activation_owner':'Root','P196':'UNRESOLVED'}
request_pin=putj('review_request.json',review)
decoder_request=transformed(js(DONOR/'owned_decoder/review_request.json'))
decoder_request['package']=PREFIX;decoder_request['source_manifest']=manifest_pin
decoder_request['parent']={'commit':'860b1eed147e334a09a1ffa50c453ab3b90932f4','decoder':decoder_contract['parent_decoder']}
decoder_request['new_derivation']=mapping['derivations/finite_trace/owned_decoder__decode_owned_original.js.json']
decoder_request['current_operations_binding']='Current finite-trace module, protocol and owned path substitutions are explicit source changes. The five byte helpers, complete UTF8 gate, 37 role structure and limits remain unchanged. A current immutable operations commit/plan/manifest and separate decoder source acceptance are required.'
fields=decoder_request['required_review_fields']
fields.update(decoder_sha256=decoder_pin['sha256'],decoder_git_blob=decoder_pin['git_blob'],decoder_bytes=decoder_pin['bytes'],producer_sha256=producer_pin['sha256'],producer_git_blob=producer_pin['git_blob'],producer_bytes=producer_pin['bytes'],contract_sha256=decoder_contract_pin['sha256'],contract_git_blob=decoder_contract_pin['git_blob'],contract_bytes=decoder_contract_pin['bytes'],source_manifest_sha256=manifest_pin['sha256'],plan_sha256=plan_pin['sha256'])
decoder_request['required_review_field_count']=len(fields)
decoder_request_pin=putj('owned_decoder/review_request.json',decoder_request)

publication={'schema':'p196-finite-trace-source-only-publication-plan-v1','parent_commit':OPERATIONS_PARENT,'base_root_tree':OPERATIONS_PARENT_TREE,'prefix':PREFIX,'donor_owned_tree':'5fa95bb6b29c4af5f185ca708b67c18bd6d6772d','files':[mapping[k] for k in sorted(mapping)],'raw_new_or_existing_local':new_raw,'current_source_only':True,'publication_complete':False,'ref_mutations':0,'actual_compiler_calls':0}
(WORK/'publication_plan.json').write_bytes(encode(publication))
(WORK/'derived_counts.json').write_bytes(encode(counts))
(WORK/'program_derivations.json').write_bytes(encode(derivations))
state=js(WORK/'checkpoint.json');state.update(state='SOURCE_PACKET_CONSTRUCTED_REQUIRES_NEW_INDEPENDENT_OPS_AND_DECODER_REVIEW',cache_full_commit=fulls[0]['commit'],cache_full_pin={k:fulls[0][k] for k in ['bytes','sha256','git_blob']},counts=counts,packet_paths=len(mapping),source_manifest=manifest_pin,request=request_pin,decoder_request=decoder_request_pin,new_author_checks=len(checks),new_author_failures=0)
(WORK/'checkpoint.json').write_bytes(encode(state))
print(json.dumps({'state':state['state'],'paths':len(mapping),'counts':counts,'author_checks':len(checks),'plan':plan_pin,'manifest':manifest_pin,'request':request_pin,'decoder_request':decoder_request_pin}))
