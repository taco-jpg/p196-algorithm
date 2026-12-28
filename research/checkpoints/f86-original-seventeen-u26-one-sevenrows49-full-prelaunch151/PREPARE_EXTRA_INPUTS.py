from pathlib import Path
import copy, errno, hashlib, json, os, re, shutil

# DATA-only incremental restoration. This script launches no native process.
B = Path(__file__).resolve().parent
O = Path('/workspace/scratch/root468-original-u26-one-forward48-full149')
H = Path('/home/agent/audit-original-seventeen-u26-one-sevenrows49-consumer-publication-0001/SEVENROWS49_CHECKED_OBJECT_INCREMENT.json')
PRIOR_PUBLICATION = '809dcac383372e25e3d8a150fca1855392a8b118'
EXPECTED_OLD = {'bytes':744463,'sha256':'617a1c335e402b4eba4fe9b7e4715661c65a47fb679bdc3b956b4653b141a481','git_blob_sha1':'e508730b5840ba588790e01c5baab5aecaa7eccb','mode':'100644'}
EXPECTED_RUN = {'bytes':55941,'sha256':'f2ad1c4dccc0aa1609a67c2f46e0747f80034e6065f8d504df6c6c58ccecf7de'}
EXPECTED_HANDOFF = {'bytes':211078,'sha256':'bd5a9db0c68098bd2ab456da5908469585786260e184d660200fa7a9eb5a7114','git_blob_sha1':'27a218bcd588d197edb31dd6806da1f241eb1eda'}
EXPECTED_NEW = ['ThreeTwelveFutureFrame','Return40SevenRows49Normalized','SeventeenOneU26OneReturn40SevenRows49']
STAGES = ['compile','official_replay','imported_audit']
RESOURCE = {'affinity':[3],'cpu':[60,60],'memory':[8589934592,8589934592],'stack':[67108864,67108864]}
checks=[]
def read(p): return json.loads(Path(p).read_text())
def fp(p):
    d=Path(p).read_bytes()
    return {'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest(),'mode':'100644'}
def match(actual,pin): return all(actual[k]==v for k,v in pin.items() if k in ['bytes','sha256','git_blob_sha1','mode'])
def ck(name,value):
    checks.append({'check':name,'pass':bool(value)})
    assert value,name

def save_exact(src,rel,pin=None):
    src=Path(src);actual=fp(src)
    if pin is not None: ck('saved_body.'+rel,match(actual,pin))
    dst=B/rel;dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists(): ck('existing_copy.'+rel,dst.read_bytes()==src.read_bytes())
    else: shutil.copyfile(src,dst)
    ck('copied.'+rel,fp(dst)==actual)
    return {'file':rel,**actual}

ck('handoff_exact',match(fp(H),EXPECTED_HANDOFF))
h=read(H);ck('handoff_status',h['status']=='RESTORE_ONLY_CHECKED_SUPPLIER_INCREMENT_COMPLETE' and h['native_reruns']==0 and h['source_checker_reruns']==0)
ck('exact_three_increment_modules',[x['module'] for x in h['additional_objects']]==EXPECTED_NEW)
ck('previous_run_exact',match(fp(O/'target_10/RUN.json'),EXPECTED_RUN))
previous=read(O/'target_10/RUN.json');authority=read(O/'FIVE_LOCAL_AUTHORITY.json')
ck('previous_full149_threepass',previous['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(previous['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] and x['object']==previous['object'] for x in previous['stages']))
ck('previous_authority_exact',fp(O/'FIVE_LOCAL_AUTHORITY.json')==previous['authority'])
ck('previous_registry_exact',fp(O/'EXTRA_CHECKED_OBJECTS.json')==EXPECTED_OLD==authority['extra_checked_objects'])
old=read(O/'EXTRA_CHECKED_OBJECTS.json')
ck('previous_registry_admission',old['status']=='PASS_EXACT_CHECKED_SUPPLIER_OBJECT_REUSE' and old['failed']==0 and old['supplier_count']==95 and old['saved_successful_stages']==285 and old['native_reruns']==0)
ck('previous_run_input_scope',previous['input_scope']['total_input_objects']==172 and previous['input_scope']['checked_standalone_supplier_objects']==95 and all(s['postcheck']==previous['input_scope'] for s in previous['stages']))
base=dict(previous['input_objects']);base[previous['module'].replace('.','/')+'.olean']=previous['object']
ck('base173',len(base)==173)
ck('same_runtime_foundation',h['runtime']==old['runtime'] and h['foundation']==old['foundation'])
found={k:v for k,v in h['foundation'].items() if k!='path'}
runtime={k:v for k,v in h['runtime'].items() if k!='root'}
ck('accepted_foundation',match(found,base['P196/Foundations/LychrelDigitSums.olean']))
ck('all95_previously_checked_objects_in_full149',len(old['objects'])==95 and all(rel in base and match(v['binding'],base[rel]) for rel,v in old['objects'].items()))

# Retain inherited relative evidence paths through same-inode links. No inherited
# source, receipt, log or resource checker is rerun. EXDEV uses byte-exact copies.
reused_files=[]
for src in sorted((O/'supplier_evidence').rglob('*')):
    if src.is_dir(): continue
    assert src.is_file() and not src.is_symlink(),str(src)
    rel=src.relative_to(O);dst=B/rel;dst.parent.mkdir(parents=True,exist_ok=True)
    method='hardlink'
    if dst.exists():
        if not os.path.samefile(src,dst):
            assert dst.read_bytes()==src.read_bytes(),str(rel)
            method='existing_byte_exact_alias'
    else:
        try: os.link(src,dst)
        except OSError as e:
            if e.errno!=errno.EXDEV: raise
            shutil.copyfile(src,dst)
            assert dst.read_bytes()==src.read_bytes(),str(rel)
            method='EXDEV_byte_exact_copy'
    a=src.stat();d=dst.stat()
    assert a.st_size==d.st_size,str(rel)
    if method=='hardlink': assert a.st_dev==d.st_dev and a.st_ino==d.st_ino,str(rel)
    reused_files.append({'file':str(rel),'bytes':a.st_size,'method':method})
ck('inherited891_saved_evidence_aliases',len(reused_files)==891)
prior_admission=save_exact(O/'EXTRA_CHECKED_OBJECTS.json','supplier_evidence/PREVIOUS_FORWARD48_ADMISSION.json',EXPECTED_OLD)
prior_run=save_exact(O/'target_10/RUN.json','supplier_evidence/PREVIOUS_FORWARD48_RUN.json',EXPECTED_RUN)
prior_authority=save_exact(O/'FIVE_LOCAL_AUTHORITY.json','supplier_evidence/PREVIOUS_FORWARD48_AUTHORITY.json',previous['authority'])
handoff=save_exact(H,'supplier_evidence/SEVENROWS49_INCREMENT_HANDOFF.json',EXPECTED_HANDOFF)
objects=copy.deepcopy(old['objects']);imports=copy.deepcopy(old['imports']);evidence=copy.deepcopy(old['evidence'])
new_stages=0;new_qualifications=[];new_recoveries=[]
for row in h['additional_objects']:
    name=row['module'];rel=name.replace('.','/')+'.olean'
    pin={k:row[k] for k in ['bytes','sha256','git_blob_sha1']};pin['mode']='100644'
    ck('new_unique.'+name,rel not in objects and rel not in base)
    ck('new_object.'+name,fp(row['object_path'])==pin)
    ck('new_receipt_identity.'+name,match(fp(row['receipt_path']),row['receipt_identity']))
    rec=read(row['receipt_path'])
    ck('new_receipt_whole.'+name,rec==row['saved_receipt'])
    ck('new_receipt_status.'+name,rec['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and rec['object']==pin)
    ck('new_receipt_basis.'+name,set(rec['axioms'])<={'propext','Classical.choice','Quot.sound'} and rec['foundation']==found and rec['runtime']==runtime)
    ck('three_saved_stages.'+name,len(rec['stages'])==len(row['stages'])==3 and [x['stage'] for x in rec['stages']]==STAGES)
    ck('strict_recorded_limits.'+name,rec['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
    prefix='supplier_evidence/'+name+'/'
    ev={'receipt':save_exact(row['receipt_path'],prefix+'LEAN_VERIFICATION.json',row['receipt_identity']),'stages':[],'dependency_evidence':[],'qualification_evidence':[]}
    for role in ['source','audit']:
        material=row[role]
        ck('receipt_source_binding.'+name+'.'+role,material['receipt_identity']==rec[role])
        ck('no_new_materialization_recovery.'+name+'.'+role,material['receipt_body_exact'] is True and material['original_local_path']==material['exact_pinned_body_path'])
        ev[role]=save_exact(material['exact_pinned_body_path'],prefix+role+'.lean',rec[role])
        if role=='source': imports[name]=[t for line in re.findall(r'^import (.+)$',Path(material['exact_pinned_body_path']).read_text(),re.M) for t in line.split()]
    for i,s in enumerate(rec['stages']):
        enriched=row['stages'][i]
        ck('complete_saved_stage.'+name+'.'+s['stage'],all(enriched[k]==v for k,v in s.items()))
        ck('stage_result.'+name+'.'+s['stage'],s['returncode']==0 and s['timed_out'] is False and s['object']==pin and s['foundation_sha256_after']==found['sha256'] and s['dependency_objects_unchanged'] is True)
        log=enriched['log_evidence']
        ck('no_new_log_recovery.'+name+'.'+s['stage'],log['receipt_body_exact'] is True and log['original_local_path']==log['exact_pinned_body_path'])
        logpin=save_exact(log['exact_pinned_body_path'],prefix+s['stage']+'.log',{'sha256':s['log_sha256']})
        rp=Path(s['cwd'])/(s['stage']+'.resource.json')
        resourcepin=save_exact(rp,prefix+s['stage']+'.resource.json',s['resource_evidence_binding'])
        ck('exact_measured_resource.'+name+'.'+s['stage'],read(rp)==s['resource_evidence']==RESOURCE)
        timing=s['timing']
        ck('saved_lifecycle_timing.'+name+'.'+s['stage'],timing['timeout_cleanup_begin'] is None and timing['timeout_cleanup_end'] is None and timing['child_user_cpu_delta_seconds']>=0 and timing['child_system_cpu_delta_seconds']>=0 and timing['combined_wall_charge_seconds']==s['seconds'])
        ev['stages'].append({'stage':s['stage'],'seconds':s['seconds'],'returncode':s['returncode'],'log':logpin,'resource':resourcepin})
        new_stages+=1
    for i,d in enumerate(row['dependency_manifest_candidates']):
        ev['dependency_evidence'].append(save_exact(d['path'],prefix+f'DEPENDENCY_EVIDENCE_{i:02d}'+Path(d['path']).suffix,d['identity']))
    for q in row.get('existing_qualifications',[]):
        qp=save_exact(q['path'],prefix+'qualification/'+Path(q['path']).name,q['identity'])
        ck('existing_qualification_whole.'+name+'.'+Path(q['path']).name,read(q['path'])==q['body'])
        ev['qualification_evidence'].append(qp)
    if 'data_only_postprocess_completion' in rec:
        completion=rec['data_only_postprocess_completion'];p=Path(row['receipt_path']).parent
        ck('existing_three_twelve_completion',name=='ThreeTwelveFutureFrame' and completion=={'history':'history/postprocess_count','expected_axiom_reports':2,'actual_axiom_reports':2,'additional_compile_replay_audit_processes':0,'same_object':pin,'source_audit_unchanged':True})
        history_files=[]
        for fn in ['history/postprocess_count/LEAN_VERIFICATION.json','history/postprocess_count/verify_three_stages.py','history/postprocess_count/OBSERVED_EXCEPTION.txt','complete_saved_report.py','verify_three_stages.py']:
            history_files.append(save_exact(p/fn,prefix+fn))
        initial=read(p/'history/postprocess_count/LEAN_VERIFICATION.json')
        ck('postprocess_initial_three_passes_preserved',initial['status']=='RUNNING' and initial['stages']==rec['stages'] and initial['object']==pin and initial['source']==rec['source'] and initial['audit']==rec['audit'])
        before=(p/'history/postprocess_count/verify_three_stages.py').read_text();after=(p/'verify_three_stages.py').read_text()
        ck('postprocess_count_only_inverse',before.count('assert len(groups)==4 and')==1 and before.replace('assert len(groups)==4 and','assert len(groups)==2 and')==after)
        logs=''.join((B/e['log']['file']).read_text() for e in ev['stages'] if e['stage']!='official_replay')
        groups=re.findall(r'depends on axioms: \[([^\]]*)\]',logs)
        ck('existing_two_axiom_reports',len(groups)==2 and 'sorryAx' not in logs and {a.strip() for g in groups for a in g.split(',') if a.strip()}==set(rec['axioms']))
        new_recoveries.append({'module':name,'classification':'EXISTING_DATA_ONLY_POSTPROCESS_COMPLETION_NOT_A_NEW_RECOVERY','saved_completion':completion,'historical_status':'RUNNING','current_status':rec['status'],'history':history_files,'completion_script_executed_now':False,'additional_native_processes_now':0})
    objects[rel]={'module':name,'path':row['object_path'],'binding':pin,'receipt':ev['receipt'],'original_standalone_threepass':True}
    evidence[name]=ev

ck('exact98_modules',len(objects)==98 and len(imports)==98 and len(evidence)==98)
ck('95_objects_unchanged',all(objects[k]==v for k,v in old['objects'].items()))
ck('95_import_maps_unchanged',all(imports[k]==v for k,v in old['imports'].items()))
ck('95_evidence_records_unchanged',all(evidence[k]==v for k,v in old['evidence'].items()))
ck('nine_new_saved_stages',new_stages==9)
known=dict(base)
for name in EXPECTED_NEW:
    rel=name+'.olean';known[rel]=objects[rel]['binding']
ck('combined176',len(known)==176)
ck('95_module_intersection',set(objects)&set(base)==set(old['objects']))
by_name={Path(rel).name:pin for rel,pin in known.items()}
ck('module_basename_mapping_unambiguous',len(by_name)==len(known))
for row in h['additional_objects']:
    name=row['module'];rec=row['saved_receipt']
    for dep in imports[name]:
        rel=dep.replace('.','/')+'.olean'
        ck('new_direct_import.'+name+'.'+dep,rel in known)
    ck('saved_dependency_count.'+name,len(rec['dependency_objects_before'])==rec['dependency_count'])
    for path,pin in rec['dependency_objects_before'].items():
        key=Path(path).name
        ck('new_saved_dependency_join.'+name+'.'+path,key in by_name and match(pin,by_name[key]))

result={
 'schema':1,'status':'PASS_EXACT_CHECKED_SUPPLIER_OBJECT_REUSE',
 'supplier_consumer':h['consumer'],'supplier_modules':['SeventeenOneU26OneReturn40SevenRows49'],
 'previous_checked_full_directory':str(O),'previous_checked_full_run':fp(O/'target_10/RUN.json'),
 'previous_checked_full_publication':PRIOR_PUBLICATION,
 'objects':objects,'supplier_count':98,'base_count':173,'overlap':sorted(set(objects)&set(base)),
 'combined_input_count':176,'imports':imports,'foundation':h['foundation'],'runtime':h['runtime'],
 'evidence':evidence,'checks':checks,'check_count':len(checks),'failed':0,
 'saved_successful_stages':294,'reused_saved_successful_stages':285,
 'current_handoff_saved_successful_stages':9,'new_saved_successful_stages':9,
 'previous_admission':prior_admission,'previous_full_run_evidence':prior_run,'previous_authority_evidence':prior_authority,
 'current_increment_handoff':handoff,
 'reused_prior_receipt_rows':[o['module'] for o in old['objects'].values()],
 'new_receipt_rows':EXPECTED_NEW,'accepted_base_rows':old['accepted_base_rows'],
 'previous_admission_checks_reexecuted':0,'previous_native_stage_reexecutions':0,
 'local_materialization_qualifications':old['local_materialization_qualifications'],
 'new_LF_qualifications':old['new_LF_qualifications'],
 'resource_materialization_qualifications':old['resource_materialization_qualifications'],
 'existing_report_recoveries':old['existing_report_recoveries'],
 'additional_existing_report_recoveries':new_recoveries,
 'current_increment_materialization_qualifications':h['local_materialization_qualifications'],
 'additional_LF_qualifications':[], 'additional_resource_recoveries':[],
 'materialization_scope':'All inherited qualification arrays remain literal prior149 values. new_LF_qualifications is an inherited historical field; this increment performs no LF or report recovery.',
 'inherited_evidence_aliases':{'count':len(reused_files),'files':reused_files,'whole_body_reverification_now':False,'basis':'Exact prior149 registry and authority, completed prior149 RUN, then same-inode hardlinks (EXDEV byte-copy fallback explicitly listed).'},
 'prior_authority_scope':{'retained_registry_records':95,'retained_stage_records':285,'old_checker_invocations':0,'old_native_invocations':0,'fresh_supplier_records':3,'fresh_saved_stage_joins':9},
 'native_reruns':0,'accepted_pool_change':0,'native_pool_admission_claim':False,'P196':'UNDECIDED'
}
text=json.dumps(result,indent=2)+'\n';out=B/'EXTRA_CHECKED_OBJECTS.json'
if out.exists(): assert out.read_text()==text,'existing registry differs'
else: out.write_text(text)
print(json.dumps({'status':result['status'],'registry':fp(out),'supplier_count':98,'retained_records':95,'reused_saved_stages':285,'new_saved_stages':9,'base_count':173,'combined_input_count':176,'overlap':len(result['overlap']),'checks':len(checks),'current_native_processes':0,'prior_checker_reexecutions':0,'old_evidence_aliases':len(reused_files),'new_resource_receipts':9,'resource_hash':'bce25225dc060f4e3975e17e88a52acb666671643dc9e571c5dbe20e726de85a','existing_three_twelve_completion_preserved':True}))
