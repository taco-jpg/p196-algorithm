from pathlib import Path
import json, hashlib, shutil, re

B=Path(__file__).resolve().parent
O=Path('/workspace/scratch/root468-original-uniform-entry-full145')
H=Path('/home/agent/audit-original-seventeen-uniform-nine-branches-consumer-publication-0001/TWO_EXIT_CHECKED_OBJECT_REUSE_WITH_NATIVE_RECEIPTS.json')
def read(p): return json.loads(Path(p).read_text())
def fp(p):
    d=Path(p).read_bytes()
    return {'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest(),'mode':'100644'}
def match(a,b): return all(a[k]==v for k,v in b.items())
checks=[]
def ck(name,value):
    checks.append({'check':name,'pass':bool(value)})
    assert value,name
def copy(src,rel,pin=None):
    src=Path(src); actual=fp(src)
    if pin is not None: ck('saved_body.'+rel,match(actual,pin))
    dst=B/rel;dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists(): ck('existing_copy.'+rel,dst.read_bytes()==src.read_bytes())
    else: shutil.copyfile(src,dst)
    ck('copied.'+rel,fp(dst)==actual)
    return {'file':rel,**actual}

ck('handoff_identity',fp(H)['bytes']==483368 and fp(H)['sha256']=='ffde16dbda9defb28a6c701d1f16546e650f8102d8838d5f8308220b0700c2b0')
h=read(H);ck('handoff_status',h['status']=='COMPLETE_RESTORE_ONLY_TWO_EXIT_OBJECT_NATIVE_RECEIPT_HANDOFF')
copy(H,'supplier_evidence/TWO_EXIT_REUSE_HANDOFF.json')
previous=read(O/'target_08/RUN.json');authority=read(O/'FIVE_LOCAL_AUTHORITY.json')
ck('previous_threepass',previous['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(previous['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in previous['stages']))
ck('previous_authority_binding',fp(O/'FIVE_LOCAL_AUTHORITY.json')==previous['authority'])
old=read(O/'EXTRA_CHECKED_OBJECTS.json')
ck('previous_admission_binding',fp(O/'EXTRA_CHECKED_OBJECTS.json')==authority['extra_checked_objects'])
ck('previous_admission_status',old['status']=='PASS_EXACT_CHECKED_SUPPLIER_OBJECT_REUSE' and old['failed']==0 and old['supplier_count']==15 and old['saved_successful_stages']==45)
prior_admission=copy(O/'EXTRA_CHECKED_OBJECTS.json','supplier_evidence/PREVIOUS_ENTRY_ADMISSION.json')
old_handoff=read(O/'supplier_evidence/COMPLETE_REUSE_HANDOFF.json')
ck('previous_handoff_binding',match(fp(O/'supplier_evidence/COMPLETE_REUSE_HANDOFF.json'),{k:v for k,v in h['previous_entry_handoff'].items() if k in ['bytes','sha256','git_blob_sha1']}))
old_rows={o['module']:o for o in old_handoff['objects']}
base=dict(previous['input_objects']);base[previous['module'].replace('.','/')+'.olean']=previous['object']
ck('base91',len(base)==91)
found={k:v for k,v in h['foundation'].items() if k!='path'};runtime={k:v for k,v in h['runtime'].items() if k!='root'}
ck('same_foundation_runtime',h['foundation']==old['foundation'] and h['runtime']==old['runtime'])
ck('accepted_foundation',match(found,base['P196/Foundations/LychrelDigitSums.olean']))
R=Path(h['runtime']['root'])
objects=dict(old['objects']);imports=dict(old['imports']);evidence=dict(old['evidence'])
reused=[];added=[];new_stages=0
for o in h['objects']:
    name=o['module'];rel=name.replace('.','/')+'.olean'
    if name in old_rows:
        ck('exact_prior_receipt_row.'+name,{k:o[k] for k in old_rows[name]}==old_rows[name])
        ck('added_reuse_provenance.'+name,set(o)-set(old_rows[name])=={'current_object_identity_rechecked','receipt_reuse_basis','supplier_keys'} and o['current_object_identity_rechecked']=={k:old_rows[name][k] for k in ['bytes','sha256','git_blob_sha1']} and o['receipt_reuse_basis']['file']==h['previous_entry_handoff']['path'] and o['receipt_reuse_basis']['module']==name and o['supplier_keys']==['nine','fourteen'])
        ck('prior_object_in_full145.'+name,match(objects[rel]['binding'],base[rel]))
        reused.append(name)
        continue
    ck('new_unique_module.'+name,rel not in objects and rel not in base)
    pin={k:o[k] for k in ['bytes','sha256','git_blob_sha1']};pin['mode']='100644'
    ck('object.'+name,fp(o['object_path'])==pin)
    ck('receipt_bytes.'+name,match(fp(o['receipt_path']),o['receipt_identity']))
    rec=read(o['receipt_path']);ck('receipt_body.'+name,rec==o['saved_receipt'])
    ck('receipt_status.'+name,rec['status'] in ['PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'] and rec['object']==pin)
    ck('receipt_basis.'+name,set(rec['axioms'])<={'Classical.choice','Quot.sound','propext'} and rec['foundation']==found and rec['runtime']==runtime)
    ck('three_stages.'+name,len(rec['stages'])==len(o['stages'])==3 and [s['stage'] for s in rec['stages']]==['compile','official_replay','imported_audit'])
    prefix='supplier_evidence/'+name+'/'
    ev={'receipt':copy(o['receipt_path'],prefix+'LEAN_VERIFICATION.json'),'stages':[]}
    for role in ['source','audit']:
        mat=o[role];src=Path(mat['exact_pinned_body_path'])
        ck('receipt_source_pin.'+name+'.'+role,mat['receipt_identity']==rec[role] and mat['receipt_body_exact'])
        ev[role]=copy(src,prefix+role+'.lean',rec[role])
        if role=='source': imports[name]=[t for line in re.findall(r'^import (.+)$',src.read_text(),re.M) for t in line.split()]
    for i,s in enumerate(rec['stages']):
        stage=o['stages'][i]
        ck('whole_saved_stage.'+name+'.'+str(i),all(stage[k]==v for k,v in s.items()))
        ck('stage.'+name+'.'+str(i),s['returncode']==0 and not s['timed_out'] and s['object']==pin and s['dependency_objects_unchanged'])
        if 'foundation_sha256_after' in s: ck('foundation_after.'+name+'.'+str(i),s['foundation_sha256_after']==found['sha256'])
        else: ck('foundation_runtime_after.'+name+'.'+str(i),s['foundation_unchanged'] and s['runtime_unchanged'])
        log=stage['log_evidence'];src=Path(log['exact_pinned_body_path'])
        ck('exact_log_materialization.'+name+'.'+str(i),log['receipt_body_exact'])
        log_pin=s.get('log_binding',{'sha256':s.get('log_sha256')})
        row={'stage':s['stage'],'seconds':s['seconds'],'returncode':s['returncode'],'log':copy(src,prefix+s['stage']+'.log',log_pin)}
        if 'resource_receipt_file' in s: row['resource']=copy(Path(s['cwd'])/s['resource_receipt_file'],prefix+s['resource_receipt_file'],s['resource_receipt'])
        ev['stages'].append(row);new_stages+=1
    for i,d in enumerate(o['dependency_manifest_candidates']):
        dpin={k:v for k,v in d.items() if k in ['bytes','sha256','git_blob_sha1','mode']}
        copy(d['path'],prefix+f'DEPENDENCY_EVIDENCE_{i:02d}'+Path(d['path']).suffix,dpin)
    objects[rel]={'module':name,'path':o['object_path'],'binding':pin,'receipt':ev['receipt'],'original_standalone_threepass':True}
    evidence[name]=ev;added.append(name)
ck('exact27union',len(objects)==27 and len(reused)==15 and len(added)==12 and set(x['module'] for x in objects.values())=={x['module'] for x in h['objects']})
ck('36additional_saved_stages',new_stages==36)
for name in added:
    for dep in imports[name]:
        rel=dep.replace('.','/')+'.olean'
        ck('new_import.'+name+'.'+dep,rel in objects or rel in base or (R/'lean4/lib/lean'/rel).is_file())
for s in h['suppliers']:
    d=s['dependency_manifest'];ck('supplier_dependency_map.'+s['module'],match(fp(d['path']),{k:d[k] for k in ['bytes','sha256','git_blob_sha1']}) and read(d['path'])==d['saved_map'])
    for path,sha in d['saved_map'].items():
        rel=Path(path).name;ck('supplier_dependency_join.'+s['module']+'.'+rel,rel in objects and objects[rel]['binding']['sha256']==sha)
combined=dict(base)
for rel,o in objects.items():
    if rel in combined: ck('inherited_union.'+rel,match(o['binding'],combined[rel]))
    else: combined[rel]=o['binding']
ck('combined103',len(combined)==103)
result={'schema':1,'status':'PASS_EXACT_CHECKED_SUPPLIER_OBJECT_REUSE','suppliers':h['suppliers'],'previous_checked_full_result':'c4cfdc038efa079c10de1dad0c9b0a9972194107','objects':objects,'supplier_count':27,'base_count':91,'overlap':sorted(set(objects)&set(base)),'combined_input_count':len(combined),'imports':imports,'foundation':h['foundation'],'runtime':h['runtime'],'evidence':evidence,'checks':checks,'check_count':len(checks),'failed':0,'saved_successful_stages':81,'new_saved_successful_stages':new_stages,'previous_admission':prior_admission,'reused_prior_receipt_rows':reused,'new_receipt_rows':added,'previous_admission_checks_reexecuted':0,'local_materialization_qualifications':h['local_materialization_qualifications'],'native_reruns':0,'accepted_pool_change':0,'native_pool_admission_claim':False,'P196':'UNDECIDED'}
(B/'EXTRA_CHECKED_OBJECTS.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'supplier_count':27,'base_inputs':91,'reused_rows':15,'new_rows':12,'saved_stages':81,'new_saved_stages':new_stages,'combined_inputs':len(combined),'checks':len(checks),'previous_admission_checks_reexecuted':0,'native_processes':0}))
