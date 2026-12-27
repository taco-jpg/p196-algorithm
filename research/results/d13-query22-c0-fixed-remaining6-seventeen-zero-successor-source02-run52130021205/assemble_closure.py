import copy, hashlib, json, os
from pathlib import Path
ROOT=Path('/tmp/d13-packet-remaining6-hosted-intake')
SAVED=Path('/tmp/d13-packet-remaining6-hosted-recovery/source01')
OUT=ROOT/'closure';OUT.mkdir(exist_ok=True)
I=json.loads((ROOT/'ASSEMBLY_INPUT02.json').read_text())
P=I['current']['plan'];S=I['current']['state'];BASE=I['closure_root']
rows=[];artifacts={};checks=[]
def rd(p):return json.loads(Path(p).read_text())
def digest(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def check(name,ok):
    checks.append({'name':name,'pass':bool(ok)})
    if not ok:raise AssertionError(name)
def alias(rel,pin,local=None,original_path=None):
    v={'path':BASE+'/'+rel,**{k:pin[k] for k in ('blob','sha256','bytes')}}
    if original_path is not None:v['original_path']=original_path
    rows.append({'path':v['path'],'blob':v['blob'],'sha256':v['sha256'],'bytes':v['bytes'],'mode':'100644','type':'blob','local_path':str(local) if local else None})
    return v
def put(name,obj):
    text=obj if isinstance(obj,str) else json.dumps(obj,indent=2,ensure_ascii=False)+'\n'
    b=text.encode();p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('wb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    v=alias(name,digest(b),p);artifacts[name]=v;return v
def own(name,pin,local=None):return alias(name,pin,local)
check('hosted.state.closed',S['closed'] and S['counts']=={'transport_log':1,'recovered_carrier':6,'decode':6})
check('six.byte.closed',len(S['accepted_targets'])==6 and all(t['carrier']['closed'] and t['decode']['closed'] for t in S['targets']))
check('old.native.counts.unchanged',S['original_counts']=={'log':1,'carrier':0,'decode':0})
selected=P['selected_objects'];names=[x['module'] for x in selected]
check('exact.six.order',S['accepted_targets']==names)
records={};orig_index=rd(ROOT/'ORIGINAL_PATH_INDEX.json');orig_by_name={r['relative']:r for r in orig_index['files']}
check('original.sole.parent',orig_index['receipt']['parents'][0]['sha']==P['original']['candidate'] and len(orig_index['receipt']['parents'])==1)
for name,r in orig_by_name.items():
    p=SAVED/'inputs/native'/name;ident=digest(p.read_bytes())
    check('original.record.'+name,ident['blob']==r['blob'] and ident['bytes']==r['bytes'])
    records[name]=alias('original/'+name,ident,p,orig_index['report']+'/'+name)
check('original.records.complete',len(records)==80)
master=rd(SAVED/'inputs/native/strict-object-verification.json');caller=rd(SAVED/'inputs/native/source_pins.json')
manifest=rd(ROOT/'report/recovered-objects/manifest.json')
reportpinmap={x['path']:x for x in rd(ROOT/'report/REPORT_FILES.json')['files']}
reportpinmap['REPORT_FILES.json']=next(x['pin'] for x in I['metadata'] if x['path']=='REPORT_FILES.json')
recovery={}
for r in I['report_rows']:
    name=r['relative'];pin=reportpinmap[name]
    check('recovery.report.tree.'+name,pin['blob']==r['blob'] and pin['bytes']==r['bytes'])
    local=ROOT/'report'/name
    if name.endswith('.olean.gz.b64'):
        n=next(x['index'] for x in selected if name.endswith(x['module']+'.olean.gz.b64'));local=ROOT/'carriers'/('TARGET'+str(n)+'.olean.gz.b64')
    elif name.endswith('.lean'):
        n=next(x['index'] for x in selected if name.endswith(x['module']+'.lean'));local=SAVED/'inputs/sources'/(str(n)+'.lean')
    check('recovery.saved.identity.'+name,digest(local.read_bytes())=={k:pin[k] for k in ('blob','sha256','bytes')})
    recovery[name]=alias('recovery/'+name,pin,local,r['path'])
planpin=own('HOSTED_INTAKE_PLAN01.json',I['current']['planPin'],ROOT/'PLAN01.json')
statepin=own('HOSTED_INTAKE_STATE22_CLOSED.json',I['current']['statePin'],ROOT/'STATE22.json')
decoderpin=own('ORIGINAL_BYTE_DECODER.js',I['decoder'],Path('/tmp/d13-packet-remaining6-intake/ORIGINAL_BYTE_DECODER.js'))
native_log=own('ORIGINAL_JOBLOG.txt',I['original_log']);transport_log=own('TRANSPORT_JOBLOG.txt',I['transport_log'],ROOT/'TRANSPORT_JOBLOG.txt')
terminalpin=own('HOSTED_TERMINAL_METADATA.json',I['hosted_terminal'],ROOT/'TERMINAL_METADATA.json')
transferpin=own('ROOT_HOSTED_TRANSFER.json',I['hosted_transfer']);pathindexpin=own('ORIGINAL_PATH_INDEX.json',I['original_path_index'],ROOT/'ORIGINAL_PATH_INDEX.json')
metadata_pins={n:own('metadata-review/'+n,pin,ROOT/n if (ROOT/n).exists() else None) for n,pin in I['metadata_check'].items()}
objectpub=own('DECODED_OBJECT_PUBLICATIONS.json',I['object_publication_pin'])
byte_entries=[]
for x in I['byte_targets']:
    n=x['index'];check('byte.result.'+str(n),x['report']['status']=='PASS_BYTE_IDENTITY')
    bpin=own('BYTE_TARGET'+str(n)+'.json',x['pin'],ROOT/('BYTE_TARGET'+str(n)+'.json'))
    byte_entries.append({'index':n,'module':names[n],'report':bpin,'result':x['report'],'decoded_object_publication':I['object_publications'][n]})
    own('decoded/'+names[n]+'.olean',x['report']['object'],ROOT/'decoded'/('OBJECT'+str(n)+'.olean'))
native_state=rd('/tmp/d13-packet-remaining6-recovery/source01/ORIGINAL_INTAKE_STATE06.json');native_state_old=copy.deepcopy(native_state)
check('native.state06.pin',digest(Path('/tmp/d13-packet-remaining6-recovery/source01/ORIGINAL_INTAKE_STATE06.json').read_bytes())==P['original']['state06'])
native_state['sequence']=7;native_state['previous_state']=P['original']['state06'];native_state['status']='CLOSED_NATIVE_SIX_PASS_PUBLICATION_FAILED_SEPARATE_HOSTED_BYTES_VERIFIED'
native_state['closed']=True;native_state['context_extended']=False;native_state['native_outcome']['byte_custody_closed']=True;native_state['accepted_targets']=names
for name,t in native_state['targets'].items():
    t['eligibility']='ORIGINAL_NATIVE_PROOF_PASS_SEPARATE_HOSTED_BYTES_CLOSED_ROOT_ADMISSION_PENDING';t['accepted']=True
    for kind in ('carrier','decode'):
        t[kind]['status']='CLOSED_UNUSED_NO_ORIGINAL_NATIVE_CARRIER_EXISTED';t[kind]['budget']=0;t[kind]['closed']=True
        check('native.unused.slot.'+name+'.'+kind,t[kind]['actual_requests']==0 and not t[kind]['dispatch_entered'])
native_state['separate_hosted_byte_custody']={'state':statepin,'transport_run':P['run'],'transport_job':P['job'],'counts':S['counts'],'root_admission_pending':True,'original_publication_exit_code':1,'native_hosted_manifest_synthesized':False}
nativestatepin=put('NATIVE_INTAKE_STATE07_CLOSED.json',native_state)
local_failure=copy.deepcopy(P['spent_local_recovery'])
qualification='Six original strict-build, official same-object replay, and imported endpoint-audit results passed. Original native publication exited 1 because the exact 8,403,803-byte caller exceeded the metadata cap; no original accepted-objects manifest exists. A failed local cache transfer remains permanently closed with provider 1, materialization 1, members 0, bytes 0. A separately guarded hosted transport authenticated the original ZIP and opened precisely these six members. Intake read six newly recovered carriers and ran the unchanged bounded decoder once for each. No proof, original log, or previous carrier was repeated. Context proposals require independent Root admission.'
byte={'schema':'p196.remaining6.recovered-original-byte-intake.v1','status':'CLOSED_ALL_SIX_BYTE_IDENTITIES_PASS_ROOT_ADMISSION_PENDING','original_run':P['original']['run'],'original_job':P['original']['job'],'original_receipt':P['original']['receipt'],'original_publication_exit_code':1,'hosted_recovery_run':P['run'],'hosted_recovery_job':P['job'],'hosted_recovery_receipt':I['recovery_receipt'],'artifact':P['required_fresh_hosted_provenance']['artifact'],'original_native_counts':S['original_counts'],'prior_failed_local_route':local_failure,'hosted_transport_counts':{'archive_download':1,'member_open':6,'inherited_member_bodies_opened':0,'proof_calls':0},'hosted_intake_counts':S['counts'],'all_slots_closed':True,'original_manifest_synthesized':False,'decoder':decoderpin,'state':statepin,'entries':byte_entries,'objects_publication':objectpub,'original_zip_reads_by_intake':0,'new_proof_actions':0,'context_extended':False,'root_admission_pending':True,'qualification':qualification}
bytepin=put('BYTE_INTAKE.json',byte)
target_results=[]
for x in selected:
    i=x['index'];name=x['module'];t=rd(SAVED/x['target_record']['path'])
    target_results.append({'index':i,'module':name,'original_target':records['target-'+str(i)+'.json'],'target':t,'recovered_sidecar':recovery['recovered-objects/objects/'+name+'.json'],'object':I['byte_targets'][i]['report']['object'],'source':x['source'],'endpoints':x['endpoints'],'literal_imported_audit':(SAVED/'inputs/native'/('audit-imported-endpoints-'+str(i)+'.log')).read_text(),'byte_report':byte_entries[i]['report']})
transport={'candidate':P['candidate'],'tree':P['tree'],'run':P['run'],'job':P['job'],'attempt':1,'receipt':I['recovery_receipt'],'receipt_tree':I['recovery_tree'],'receipt_sole_parent':P['candidate'],'status':'success','intake_plan':planpin,'closed_state':statepin,'transfer':transferpin,'terminal_metadata':terminalpin,'transport_log':transport_log,'transport_plan':P['required_fresh_hosted_provenance']['plan'],'guard':P['hosted_guard'],'operation':P['operation_id'],'manifest':recovery['recovered-objects/manifest.json'],'archive_verified':recovery['ARCHIVE_VERIFIED.json'],'archive_retention':recovery['ARCHIVE_RETENTION.json'],'zip_index':recovery['ZIP_INDEX.json'],'recovery_state':recovery['RECOVERY_STATE.json'],'publication_api_result':recovery['PUBLICATION_API_QUALIFICATION.json'],'metadata_check':metadata_pins['METADATA_CHECK.json'],'metadata_checker':metadata_pins['verify_recovery_metadata.py'],'metadata_format_qualification':metadata_pins['REVIEW_FORMAT_QUALIFICATION.json'],'archive_downloads':1,'selected_member_opens':6,'inherited_member_body_opens':0,'compiler_calls':0,'checker_calls':0,'audit_calls':0,'restoration_calls':0,'new_target_metadata_api_calls':6,'helper_main_calls':0,'intake_counts':S['counts']}
full={'schema':'p196.remaining6.original-native-and-hosted-recovery-intake.v1','status':'CLOSED_SIX_ORIGINAL_PAIRS_METADATA_AND_BYTES_PASS_ROOT_ADMISSION_PENDING','owner':'/root/packet_core','repository':P['repository'],'source_commit':P['original']['candidate'],'original_run':P['original']['run'],'original_job':P['original']['job'],'original_attempt':1,'original_receipt':P['original']['receipt'],'original_receipt_tree':orig_index['receipt']['tree']['sha'],'original_receipt_sole_parent':orig_index['receipt']['parents'][0]['sha'],'native_master_status':master['status'],'original_publication_exit_code':1,'original_publication_manifest':None,'original_records':records,'original_master':records['strict-object-verification.json'],'original_caller':records['source_pins.json'],'original_log':native_log,'original_state':nativestatepin,'original_path_index':pathindexpin,'original_completed_targets':names,'targets':target_results,'native_actions':18,'endpoint_audits':15,'failed_targets':[],'blocked_targets':[],'runtime':{'compiler_sha256':master['compiler_sha256'],'checker_sha256':master['checker_sha256'],'checker_commit':master['checker_commit'],'compiler_version':master['compiler_version']},'original_dependency_context':I['bases']['selected398'],'canonical_registry_basis':I['bases']['canonical396'],'original_dependency_count':398,'original_file_count':976,'preserved_local_original_warning_flag_qualification':True,'preserved_prior_recovered_five_qualification':True,'original_native_ledger':S['original_counts'],'failed_local_recovery':local_failure,'hosted_recovery':transport,'byte_intake':bytepin,'new_original_endpoint_or_proof_calls_after_closure':0,'context_extended':False,'root_admission_pending':True,'qualification':qualification}
fullpin=put('FULL_INTAKE.json',full)
entries={};pairs={}
for x in selected:
    i=x['index'];name=x['module'];t=target_results[i]['target'];side=manifest['recovered'][name];ct=caller['targets'][name]
    check('target.source.hash.'+name,ct['source_blob']==x['source']['blob'] and ct['source_sha256']==x['source']['sha256'])
    sourcepin=recovery[side['source_file']['path']];carrierpin=recovery[side['encoded_object_file']['path']];sidepin=recovery['recovered-objects/objects/'+name+'.json']
    prov={'run_id':P['original']['run'],'run_attempt':1,'job_id':P['original']['job'],'source_commit':P['original']['candidate'],'receipt_commit':P['original']['receipt'],'master_status':master['status'],'selector':['targets',name],'original_target_index':i,'source_blob':x['source']['blob'],'completed_predecessors':t['completed_predecessors'],'predecessor_objects':t['predecessor_objects'],'strict_object_and_replayed_object_identical':True,'build_exit_code':t['build']['exit_code'],'replay_exit_code':t['replay']['exit_code'],'endpoint_audit_exit_code':t['endpoint_audit']['exit_code'],'build_seconds':t['build']['seconds'],'replay_seconds':t['replay']['seconds'],'audit_seconds':t['endpoint_audit']['seconds'],'axioms':t['axioms'],'object_bytes_locally_rehashed':True,'byte_verification_method':'Unchanged original pure-JS decoder; one recovered carrier read and one bounded decode, original SHA256/Git/CRC/extent checked.','local_byte_intake':bytepin,'local_byte_intake_selector':['entries',i],'individual_byte_receipt':byte_entries[i]['report'],'gzip_sha256':side['gzip_sha256'],'gzip_bytes':side['gzip_bytes'],'encoded_object_sha256':carrierpin['sha256'],'encoded_object_bytes':carrierpin['bytes'],'encoded_object_file':carrierpin['path'],'encoded_object_blob':carrierpin['blob'],'sidecar_file':sidepin['path'],'sidecar_blob':sidepin['blob'],'sidecar_sha256':sidepin['sha256'],'compiler_sha256':master['compiler_sha256'],'checker_sha256':master['checker_sha256'],'checker_commit':master['checker_commit'],'audit_source':records['AuditTarget'+str(i)+'.lean'],'declared_audit_template':ct['audit'],'actual_audit_construction':'Original gate import plus exact fully qualified selectors.','action_records':{a:records[n+'-'+str(i)+'.json'] for a,n in [('build','strict-build'),('replay','official-same-object-replay'),('audit','audit-imported-endpoints')]},'build_log':records['strict-build-'+str(i)+'.log'],'replay_log':records['official-same-object-replay-'+str(i)+'.log'],'audit_log':records['audit-imported-endpoints-'+str(i)+'.log'],'full_intake':fullpin,'original_input_context':I['bases']['selected398'],'publication_manifest_file':None,'publication_manifest_blob':None,'publication_manifest_sha256':None,'original_native_publication':{'status':'failed','exit_code':1,'status_pin':records['publication-helper-status.json'],'log_pin':records['publication-helper.log'],'hosted_manifest':None},'transport_recovery':transport,'decoded_object_git_blob':side['object_blob'],'decoded_object_publication':I['object_publications'][i],'root_admission_pending':True}
    for label,key in [('master','strict-object-verification.json'),('target','target-'+str(i)+'.json'),('source_pins','source_pins.json')]:
        prov[label+'_file']=records[key]['path'];prov[label+'_blob']=records[key]['blob'];prov[label+'_sha256']=records[key]['sha256']
    entries[name]={'source':ct['source'],'source_sha256':ct['source_sha256'],'source_bytes':ct['source_bytes'],'object':ct['object'],'object_sha256':side['object_sha256'],'object_bytes':side['object_bytes'],'imports':ct['imports'],'status':'ACTUAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS_REUSABLE','new_compilation':False,'provenance':prov}
    pairs[name]={'source':sourcepin,'encoded_object':carrierpin,'object_sha256':side['object_sha256'],'object_bytes':side['object_bytes'],'gzip_sha256':side['gzip_sha256'],'gzip_bytes':side['gzip_bytes'],'object_blob':side['object_blob'],'zip_member':side['original_member'],'zip_crc32':side['zip_crc32']}
entriespin=put('ACCEPTED_ENTRIES_PROPOSED.json',{'schema':'p196.remaining6.closed-original-entries.root-admission-pending.v1','status':'ROOT_ADMISSION_PENDING','module_order':names,'entries':entries,'full_intake':fullpin,'byte_intake':bytepin})
old_selected=rd('/tmp/d13-frontier-selective-adjacent-source-peer/raw/CONTEXT398.json')
old_canonical=rd('/tmp/d13-frontier-selective-adjacent-source-peer/raw/CANONICAL396_REGISTRY.json')
check('selected398.full.identity',digest(Path('/tmp/d13-frontier-selective-adjacent-source-peer/raw/CONTEXT398.json').read_bytes())=={k:I['bases']['selected398'][k] for k in ('blob','sha256','bytes')})
check('canonical396.full.identity',digest(Path('/tmp/d13-frontier-selective-adjacent-source-peer/raw/CANONICAL396_REGISTRY.json').read_bytes())=={k:I['bases']['canonical396'][k] for k in ('blob','sha256','bytes')})
def extend(old,kind,count,files):
    d=copy.deepcopy(old)
    for name,e in entries.items():
        check(kind+'.fresh.module.'+name,name not in d['modules'])
        d['modules'][name]=copy.deepcopy(e)
        for field in ('source','object'):
            check(kind+'.fresh.file.'+e[field],e[field] not in d['files'])
            d['files'][e[field]]={'sha256':e[field+'_sha256'],'bytes':e[field+'_bytes']}
    d['module_count']=count;d['file_count']=files;d['status']='PROPOSED'+str(count)+'_CLOSED_ORIGINAL_BYTES_ROOT_ADMISSION_PENDING'
    d['remaining6_basis']={'context':I['bases']['selected398' if kind=='selected' else 'canonical396'],'status':old['status'],'module_count':old['module_count'],'file_count':old['file_count']}
    d['query22_c0_fixed_remaining6_hosted_recovery_addition']={'full_intake':fullpin,'byte_intake':bytepin,'entries':entriespin,'modules':names,'audits':15,'original_run':P['original']['run'],'original_receipt':P['original']['receipt'],'original_master_status':'passed','original_publication_exit_code':1,'hosted_recovery_run':P['run'],'hosted_recovery_receipt':I['recovery_receipt'],'native_state':nativestatepin,'recovery_state':statepin,'proofs_repeated':False,'all_previous_records_preserved':True,'root_admission_pending':True,'qualification':qualification}
    d['context_role']='PROPOSED_ONLY_NOT_ADMITTED';d['root_admission_pending']=True
    check(kind+'.counts',len(d['modules'])==count and len(d['files'])==files)
    for k,v in old['modules'].items():check(kind+'.preserve.module.'+k,d['modules'][k]==v)
    for k,v in old['files'].items():check(kind+'.preserve.file.'+k,d['files'][k]==v)
    for k,v in old.items():
        if k not in {'status','module_count','file_count','modules','files'}:check(kind+'.preserve.history.'+k,d[k]==v)
    return d
selected404=extend(old_selected,'selected',404,988);available=set(old_selected['modules'])
for name in names:
    for dep in entries[name]['imports']:
        if dep.startswith('P196.'):check('new.topological.dependency.'+name+'->'+dep,dep in available)
    available.add(name)
check('selected404.all.project.imports',all(dep in selected404['modules'] for e in selected404['modules'].values() for dep in e.get('imports',[]) if dep.startswith('P196.')))
selectedpin=put('CONTEXT404_SELECTED_PROPOSED.json',selected404)
canonical402=extend(old_canonical,'canonical',402,984)
external=sorted({dep for e in canonical402['modules'].values() for dep in e.get('imports',[]) if dep.startswith('P196.') and dep not in canonical402['modules']})
check('canonical.external.supplied.by.selected',all(dep in selected404['modules'] for dep in external))
canonical402['remaining6_current_dependency_qualification']={'self_contained':False,'external_project_imports':external,'complete_restoration_context_proposal':selectedpin,'qualification':'Canonical402 is an actual-result registry proposal, not an independent restoration closure. All old qualifications remain; the selected404 proposal supplies the separately accepted Dual dependencies. Neither proposal is admitted yet.'}
canonicalpin=put('CONTEXT402_ACTUAL_REGISTRY_PROPOSED.json',canonical402)
group={'schema':'p196.remaining6.recovered-original-six.copy-group.v1','status':'CLOSED_BYTES_AND_METADATA_ROOT_ADMISSION_PENDING','label':'query22_c0_remaining6_original_six_recovered_from_actions_artifact','original_output':str(Path(master['targets'][names[0]]['build']['log']).parent),'original_master_status':'passed','original_source_commit':P['original']['candidate'],'original_receipt_commit':P['original']['receipt'],'original_dependency_count':398,'master_sha256':records['strict-object-verification.json']['sha256'],'original_target_order':names,'original_completed_targets':names,'modules':names,'failed_target':None,'blocked_targets':[],'records':records,'pairs':pairs,'original_native_publication':{'status':'failed','exit_code':1,'status_pin':records['publication-helper-status.json'],'log_pin':records['publication-helper.log'],'hosted_manifest':None},'recovered_transport':transport,'unchanged_validation':{'publication_helper_exact_caller_exception':I['caller_exception_api'],'proof_validator_entrypoint':'new_target','native_validation_evidence':recovery['PUBLICATION_API_QUALIFICATION.json'],'full_8534_validator_unchanged':True,'all_ten_gate_proof_routines_unchanged':True,'proof_calls':0,'algorithm':'Reuse original exact master/target/action/audit records and verified recovered source/carrier pairs; preserve the failed original publication and the separate transport provenance.'},'proposed_selected_context':selectedpin,'proposed_canonical_registry':canonicalpin,'root_admission_pending':True,'original_byte_intake':bytepin,'original_terminal_metadata':{'run':native_state_old['terminal_run_metadata'],'jobs':native_state_old['terminal_job_metadata']},'original_object_acquisitions_closed':True,'original_native_counts':S['original_counts'],'recovered_intake_counts':S['counts'],'failed_local_route':local_failure,'proof_calls':0,'selection_qualification':qualification,'evidence':[fullpin,bytepin,entriespin,selectedpin,canonicalpin,nativestatepin,planpin,statepin,native_log,transport_log,terminalpin,transferpin,pathindexpin,decoderpin,objectpub,*metadata_pins.values(),*[x['report'] for x in byte_entries],*recovery.values()]}
for n,e in enumerate(group['evidence']):check('group.evidence.shape.'+str(n),all(k in e for k in ('path','blob','sha256','bytes')))
grouppin=put('COPY_GROUP.json',group);check('archive.unique.paths',len({r['path'] for r in rows})==len(rows))
report={'schema':'p196.remaining6.closure-assembly-verification.v1','status':'PASS_PROPOSED_CONTEXTS_ROOT_ADMISSION_PENDING','checks':len(checks),'failures':[],'metadata_checks_reused':932,'all_old_module_and_file_records_preserved':True,'counts':{'canonical_before':[396,972],'canonical_proposed':[402,984],'selected_before':[398,976],'selected_proposed':[404,988]},'canonical_external_imports':external,'new_modules':names,'new_proof_calls':0,'original_reacquisitions':0,'closed_ledgers':{'native':S['original_counts'],'hosted':S['counts'],'failed_local':{'provider':1,'materialization':1,'members':0,'bytes':0}},'details':checks}
put('ASSEMBLY_CHECK.json',report);put('assemble_closure.py',Path(__file__).read_text())
index={'schema':'p196.remaining6.closure-local-artifact-index.v1','artifacts':artifacts,'rows':rows,'local_root':str(OUT),'closure_root':BASE,'parent_for_documentary_archive':I['recovery_receipt'],'base_tree':I['recovery_tree'],'native_original_receipt':P['original']['receipt'],'selected_proposal':selectedpin,'canonical_proposal':canonicalpin,'full':fullpin,'byte':bytepin,'group':grouppin,'checks':len(checks)}
(OUT/'ARTIFACT_INDEX.json').write_text(json.dumps(index,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'paths':len(rows),'artifacts':{k:v for k,v in artifacts.items() if k in ['FULL_INTAKE.json','BYTE_INTAKE.json','COPY_GROUP.json','CONTEXT404_SELECTED_PROPOSED.json','CONTEXT402_ACTUAL_REGISTRY_PROPOSED.json','ACCEPTED_ENTRIES_PROPOSED.json','ASSEMBLY_CHECK.json']},'canonical_external_imports':external}))
