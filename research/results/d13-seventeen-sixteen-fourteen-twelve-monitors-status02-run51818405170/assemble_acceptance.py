#!/usr/bin/env python3
"""Assemble exact accepted metadata after completed original receipt/byte checks."""
from pathlib import Path
import copy
import hashlib
import json
import re

ROOT=Path(__file__).resolve().parent
ORIGINAL=ROOT/'original'
BASIS=Path('/workspace/scratch/d13-local-recovery/frontier/new17_monitor4_bound')
PINS=Path('/workspace/scratch/d13-local-recovery/frontier/new17_monitor4_caller_status02/source_pins_chain.json')
def load(p):return json.loads(p.read_text())
def binding(p):
 b=p.read_bytes()
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
made={}
def write(name,value):
 p=ROOT/name;p.write_text(json.dumps(value,indent=2)+'\n');made[name]=binding(p);return made[name]

meta=load(ROOT/'BINDINGS.json');master=load(ORIGINAL/'strict-object-verification.json');pins=load(PINS)
pub=load(ORIGINAL/'accepted-objects/manifest.json');validation=load(ROOT/'RECEIPT_VALIDATION.json')
byte=load(ROOT/'BYTE_INTAKE.json');basis=load(BASIS/'accepted_context270.json');action=load(ROOT/'ACTION.json')
assert binding(ROOT/'BYTE_INTAKE.json')==meta['byte_intake']
assert binding(ROOT/'RECEIPT_VALIDATION.json')==meta['validation']
assert master['status']=='passed' and validation['status']=='PASS' and all(c['pass'] for c in validation['checks'])
assert byte['status']=='PASS' and byte['new_object_decodes']==4 and byte['old_object_decodes']==0
assert action['run_conclusion']=='success' and master['completed_targets']==pins['target_order']
assert len(pins['target_order'])==4 and len(byte['objects'])==4
assert binding(BASIS/'accepted_context270.json')=={k:v for k,v in meta['accepted_basis'].items() if k in ['blob','sha256','bytes']}
bybyte={r['module']:r for r in byte['objects']}
records=load(ROOT/'ORIGINAL_RECORDS.json')
for name,r in records.items():
 r['path']=meta['archive_directory']+'/original/'+name
 r['verification']='original-encoded-gzip-object-byte-hashes-verified-once' if name.endswith('.olean.gz.b64') else 'original-blob-text-rehashed'
write('ORIGINAL_RECORDS_ARCHIVED.json',records)
coremeta=load(BASIS/'QUERY17_ACTUAL_CORE_LITERAL_ENTRIES.json')
assert coremeta['program']==meta['program'] and coremeta['plan']==meta['plan']

intake={
 'schema':'p196-monitor4-status02-complete-original-intake-v1','status':'ACTUAL_ORIGINAL_FOUR_TARGETS_ACCEPTED_BYTES_VERIFIED_ONCE','all_pass':True,
 'repository':'taco-jpg/p196-algorithm','source_commit':meta['source_commit'],'receipt_commit':meta['receipt_commit'],
 'source_tree':meta['source_tree'],'receipt_tree':meta['receipt_tree'],'run_id':meta['run_id'],'run_attempt':1,'job_id':meta['job_id'],
 'branch':master['branch'],'original_report_prefix':'reports/research/SeventeenSixteenFourteenTwelveMonitors/51818405170_1_chain',
 'original_master':records['strict-object-verification.json'],'original_source_pins':records['source_pins.json'],
 'original_receipt_manifest':records['receipt_manifest.json'],'original_publication_manifest':records['accepted-objects/manifest.json'],
 'original_action':meta['metadata']['ACTION.json'],'original_job_log':meta['metadata']['JOB.log'],'original_guard':records['EXECUTION_GUARD.json'],
 'original_master_status':master['status'],'completed_targets':master['completed_targets'],
 'accepted_basis':{**meta['accepted_basis'],'all_records_and_files_unchanged':True},
 'proof_runtime':{k:master[k] for k in ['compiler','compiler_sha256','compiler_version','checker','checker_sha256','checker_commit','LEAN_NUM_THREADS','single_complete_import_root']},
 'actions':master['actions'],'targets':master['targets'],'publication':pub['published'],'raw_records':records,
 'receipt_validation':meta['validation'],'checks':validation['checks'],'check_count':validation['check_count'],
 'byte_intake':meta['byte_intake'],'byte_guard_consumed':meta['byte_guard'],'byte_guard_returned':meta['byte_returned'],'byte_objects':byte['objects'],
 'counts':{'passed_targets':4,'imported_endpoint_audits':29,'original_action_count':12,'original_raw_records':77,'new_original_object_decodes':4,'old_object_decodes':0,'new_compiler_calls':0,'new_replay_calls':0,'new_query_calls':0,'new_formatter_calls':0,'native_redispatches':0,'ref_updates':0},
 'original_failed_native01':action['original_failed_native01'],
 'status02_scope':'Only the caller status and its workflow hash changed. All controller/proof/source bytes and the accepted270 basis remain exact. The previous failed run and its unstarted targets are retained.',
 'historical_unknown_attempts':pins['interrupted_native_attempts'],
 'scope':pins['scope'],
 'storage_note':'Original carrier files are preserved in uniquely owned /dev/shm/d13-frontier-monitor4-status02-intake after /workspace exhausted free space. Every archived raw file retains its original Git blob, SHA256 and byte count.'}
intake_binding=write('INTAKE.json',intake)

context=copy.deepcopy(basis);entries=[];pairs={}
for index,module in enumerate(pins['target_order']):
 t=master['targets'][module];p=pub['published'][module];s=pins['targets'][module];b=bybyte[module]
 assert module not in context['modules'] and s['source'] not in context['files'] and s['object'] not in context['files']
 assert b['status']=='PASS' and b['local_new_object_decode_count']==1 and b['object_sha256']==t['object_sha256']==p['object_sha256']
 side=records['accepted-objects/objects/'+module+'.json'];encoded=records['accepted-objects/'+p['encoded_object_file']];src=records['accepted-objects/'+p['source_file']]
 target_record=records['target-'+str(index)+'.json']
 prov={'run_id':meta['run_id'],'run_attempt':1,'job_id':meta['job_id'],'source_commit':meta['source_commit'],'receipt_commit':meta['receipt_commit'],
  'master_status':'passed','selector':['targets',module],'source_blob':s['source_blob'],'completed_predecessors':t['completed_predecessors'],'predecessor_objects':t['predecessor_objects'],
  'strict_object_and_replayed_object_identical':True,'build_exit_code':0,'replay_exit_code':0,'endpoint_audit_exit_code':0,
  'build_seconds':t['build']['seconds'],'replay_seconds':t['replay']['seconds'],'audit_seconds':t['endpoint_audit']['seconds'],
  'axioms':t['axioms'],'endpoints':s['endpoints'],'object_bytes_locally_rehashed':True,'local_byte_intake':b['receipt'],'full_original_byte_intake':meta['byte_intake'],
  'gzip_sha256':p['gzip_sha256'],'gzip_bytes':p['gzip_bytes'],'encoded_object_sha256':p['base64_sha256'],'encoded_object_bytes':p['base64_bytes'],
  'encoded_object_file':encoded['original_path'],'encoded_object_blob':encoded['blob'],'sidecar_file':side['original_path'],'sidecar_blob':side['blob'],'sidecar_sha256':side['sha256'],
  'full_intake':intake_binding,'master_file':records['strict-object-verification.json']['original_path'],'master_blob':records['strict-object-verification.json']['blob'],'master_sha256':records['strict-object-verification.json']['sha256'],
  'target_file':target_record['original_path'],'target_blob':target_record['blob'],'target_sha256':target_record['sha256'],
  'source_pins_file':records['source_pins.json']['original_path'],'source_pins_blob':records['source_pins.json']['blob'],'source_pins_sha256':records['source_pins.json']['sha256'],
  'publication_manifest_file':records['accepted-objects/manifest.json']['original_path'],'publication_manifest_blob':records['accepted-objects/manifest.json']['blob'],'publication_manifest_sha256':records['accepted-objects/manifest.json']['sha256'],
  'publication_helper_sha256':pub['publication_helper_sha256']}
 context['modules'][module]={'source':s['source'],'source_blob':s['source_blob'],'source_sha256':s['source_sha256'],'source_bytes':s['source_bytes'],'object':s['object'],'object_sha256':p['object_sha256'],'object_bytes':p['object_bytes'],'imports':s['imports'],'status':'ACTUAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS_REUSABLE','new_compilation':False,'provenance':prov}
 context['files'][s['source']]={'sha256':s['source_sha256'],'bytes':s['source_bytes']}
 context['files'][s['object']]={'sha256':p['object_sha256'],'bytes':p['object_bytes']}
 entry={'module':module,'status':'passed','source_blob':s['source_blob'],'source_sha256':s['source_sha256'],'source_bytes':s['source_bytes'],'source_commit':meta['source_commit'],'receipt_commit':meta['receipt_commit'],'run_id':meta['run_id'],'run_attempt':1,'job_id':meta['job_id'],'original_master_status':'passed','strict_exit':0,'replay_exit':0,'audit_exit':0,'same_object':True,'object_sha256':p['object_sha256'],'object_bytes':p['object_bytes'],'audited_endpoints':len(s['endpoints']),'axioms':t['axioms'],'compiler_sha256':master['compiler_sha256'],'checker_sha256':master['checker_sha256'],'checker_commit':master['checker_commit'],'master_blob':records['strict-object-verification.json']['blob'],'master_sha256':records['strict-object-verification.json']['sha256'],'target_blob':target_record['blob'],'target_receipt_sha256':target_record['sha256'],'full_intake':intake_binding,'byte_intake':b['receipt'],'source_pins_blob':records['source_pins.json']['blob'],'source_pins_sha256':records['source_pins.json']['sha256'],'publication_manifest_blob':records['accepted-objects/manifest.json']['blob'],'publication_manifest_sha256':records['accepted-objects/manifest.json']['sha256']}
 entries.append(entry)
 pairs[module]={'source':src,'encoded_object':encoded,'object_sha256':p['object_sha256'],'object_bytes':p['object_bytes'],'gzip_sha256':p['gzip_sha256'],'gzip_bytes':p['gzip_bytes']}
context['module_count']=len(context['modules']);context['file_count']=len(context['files']);assert(context['module_count'],context['file_count'])==(274,728)
context['basis_context270']=meta['accepted_basis']
context['seventeen_sixteen_fourteen_monitors_status02_addition']={'original_run':meta['run_id'],'original_source_commit':meta['source_commit'],'original_receipt_commit':meta['receipt_commit'],'modules':pins['target_order'],'full_intake':intake_binding,'byte_intake':meta['byte_intake'],'master_status':'passed','audited_endpoints':29,'old_module_records_and_files_unchanged':True,'original_failed_native01_preserved':action['original_failed_native01']}
preservation=[]
for module,row in basis['modules'].items():preservation.append({'name':'old module exact '+module,'pass':context['modules'][module]==row})
for name,row in basis['files'].items():preservation.append({'name':'old input exact '+name,'pass':context['files'][name]==row})
assert all(c['pass'] for c in preservation)
preserved=write('CONTEXT_PRESERVATION.json',{'schema':'p196-monitor4-status02-context-preservation.v1','status':'PASS','basis':meta['accepted_basis'],'added_modules':pins['target_order'],'result_modules':274,'result_files':728,'checks':preservation,'check_count':len(preservation),'old_object_decodes':0,'proof_calls':0})
context_binding=write('CONTEXT274.json',context)
entry_binding=write('ACCEPTED_ENTRIES.json',{'schema':'p196-original-accepted-target-entries-v1','status':'ACTUAL_FOUR_ORIGINAL_TARGETS_ACCEPTED','entries':entries,'full_intake':intake_binding,'byte_intake':meta['byte_intake']})

program=Path('/workspace/scratch/d13-local-recovery/QUERY17_SOURCE02.js')
assert binding(program)==meta['program']
sources=json.loads(re.search(r'^const SOURCES=(\[.*\]);$',program.read_text(),re.M).group(1))
available={e['module']:e for e in coremeta['entries']+entries};selected=[];bundle_checks=[]
for s in sources:
 e=available[s['module']];selected.append(copy.deepcopy(e))
 for key in ['source_blob','source_sha256','source_bytes']:
  assert e[key]==s[key];bundle_checks.append({'name':s['module']+' exact '+key,'pass':True})
 assert e['status']=='passed' and e['strict_exit']==e['replay_exit']==e['audit_exit']==0 and e['same_object'] is True
 assert set(e['axioms'])==set(s['endpoints']) and e['audited_endpoints']==len(s['endpoints'])
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in e['axioms'].values())
 assert e['compiler_sha256']==master['compiler_sha256'] and e['checker_sha256']==master['checker_sha256'] and e['checker_commit']==master['checker_commit']
 row=context['modules'][s['module']];assert row['source_sha256']==e['source_sha256'] and row['object_sha256']==e['object_sha256'] and row['object_bytes']==e['object_bytes']
 bundle_checks.extend([{'name':s['module']+' actual three stages and same object','pass':True},{'name':s['module']+' exact audited endpoints and allowed axioms','pass':True},{'name':s['module']+' actual runtime identities','pass':True},{'name':s['module']+' selected context source/object exact','pass':True}])
assert len(selected)==5 and sum(e['audited_endpoints'] for e in selected)==42
assert 'P196.UniformSixRelaxationProbe.SeventeenTwelveLowOnePhysicalExclusion' not in [e['module'] for e in selected]
bundle={'schema':'d13-query17-actual-five-source-acceptance-v1','status':'ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED','program':meta['program'],'plan':meta['plan'],'entries':selected,'context':context_binding,'new_monitor_full_intake':intake_binding,'new_monitor_byte_intake':meta['byte_intake'],'binding_checks':bundle_checks,'actions':{'query':0,'factory':0,'monitor':0,'formatter':0,'native':0,'checker':0,'old_object_decodes':0,'new_original_monitor_object_decodes':4},'root_review_and_sole_guard_activation_remain_required':True,'qualification':'Five exact SOURCE02 descriptors and all42 actual original imported audits are bound. Core03 and Literal16 reuse their existing original receipts and byte custody. Only three monitors are query prerequisites; the fourth accepted physical exclusion remains in context274. All finite margins, fixed rotation and original failed native01 history remain unchanged. No physical realization, unrestricted Entry/closure or hidden-period claim is added.'}
bundle_binding=write('QUERY17_ACTUAL_FIVE_SOURCE_BUNDLE.json',bundle)

evidence=[{'path':meta['archive_directory']+'/'+name,**b} for name,b in [('INTAKE.json',intake_binding),('BYTE_INTAKE.json',meta['byte_intake']),('CONTEXT274.json',context_binding),('RECEIPT_VALIDATION.json',meta['validation']),('ACCEPTED_ENTRIES.json',entry_binding),('ACTION.json',meta['metadata']['ACTION.json']),('BYTE_GUARD_CONSUMED.json',meta['byte_guard']),('BYTE_GUARD_RETURNED.json',meta['byte_returned']),('CONTEXT_PRESERVATION.json',preserved),('QUERY17_ACTUAL_FIVE_SOURCE_BUNDLE.json',bundle_binding)]]
group={'label':'seventeen_sixteen_fourteen_monitors_status02_run51818405170','original_output':str(Path(master['targets'][pins['target_order'][0]]['build']['log']).parent),'original_master_status':'passed','original_source_commit':meta['source_commit'],'original_receipt_commit':meta['receipt_commit'],'original_dependency_count':270,'master_sha256':records['strict-object-verification.json']['sha256'],'modules':pins['target_order'],'records':records,'pairs':pairs,'evidence':evidence}
write('COPY_GROUP.json',group)
write('ASSEMBLY_INDEX.json',{'schema':'p196-monitor4-status02-local-assembly-index-v1','status':'ORIGINAL_ACCEPTANCE_ASSEMBLED_PENDING_GIT_PUBLICATION_READBACK','files':made.copy(),'actual_counts':{'accepted_context_modules':274,'accepted_context_files':728,'new_targets':4,'new_audits':29,'query_sources':5,'query_audits':42},'no_additional_decode_or_proof':True})
print(json.dumps({'files':made,'query_sources':5,'query_audits':42,'new_object_decodes_already_completed':4,'additional_decodes':0},indent=2))
