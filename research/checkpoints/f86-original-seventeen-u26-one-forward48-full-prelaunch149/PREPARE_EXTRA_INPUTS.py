from pathlib import Path
import json, hashlib, shutil, re

B=Path(__file__).resolve().parent
O=Path('/workspace/scratch/root468-original-uniform-two-exits-full147')
H=Path('/home/agent/audit-original-seventeen-u26-one-forward48-consumer-publication-0001/U26_ONE_FORWARD48_CHECKED_OBJECT_REUSE_WITH_NATIVE_RECEIPTS.json')
def read(p): return json.loads(Path(p).read_text())
def fp(p):
    d=Path(p).read_bytes()
    return {'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest(),'mode':'100644'}
def match(a,b): return all(a[k]==v for k,v in b.items())
checks=[]
def ck(name,value):
    checks.append({'check':name,'pass':bool(value)});assert value,name
def copy(src,rel,pin=None):
    src=Path(src);actual=fp(src)
    if pin is not None:ck('saved_body.'+rel,match(actual,pin))
    dst=B/rel;dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists():ck('existing_copy.'+rel,dst.read_bytes()==src.read_bytes())
    else:shutil.copyfile(src,dst)
    ck('copied.'+rel,fp(dst)==actual)
    return {'file':rel,**actual}

ck('handoff_identity',fp(H)['bytes']==2136794 and fp(H)['sha256']=='cfeef0d09080b922227e304695bdefde033e4e67fa4b83ec1a8f1ffa400da20f')
h=read(H);ck('handoff_status',h['status']=='COMPLETE_RESTORE_ONLY_U26_ONE_FORWARD48_OBJECT_NATIVE_RECEIPT_HANDOFF')
previous=read(O/'target_09/RUN.json');authority=read(O/'FIVE_LOCAL_AUTHORITY.json')
ck('previous_threepass',previous['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(previous['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in previous['stages']))
ck('previous_authority_binding',fp(O/'FIVE_LOCAL_AUTHORITY.json')==previous['authority'])
old=read(O/'EXTRA_CHECKED_OBJECTS.json')
ck('previous_admission_binding',fp(O/'EXTRA_CHECKED_OBJECTS.json')==authority['extra_checked_objects'])
ck('previous_admission_status',old['status']=='PASS_EXACT_CHECKED_SUPPLIER_OBJECT_REUSE' and old['failed']==0 and old['supplier_count']==27 and old['saved_successful_stages']==81)
copy(H,'supplier_evidence/U26_ONE_FORWARD48_REUSE_HANDOFF.json')
prior_admission=copy(O/'EXTRA_CHECKED_OBJECTS.json','supplier_evidence/PREVIOUS_TWO_EXIT_ADMISSION.json')
old_handoff=read(O/'supplier_evidence/TWO_EXIT_REUSE_HANDOFF.json')
ck('previous_handoff_binding',match(fp(O/'supplier_evidence/TWO_EXIT_REUSE_HANDOFF.json'),{k:v for k,v in h['previous_handoffs'][1].items() if k in ['bytes','sha256','git_blob_sha1']}))
old_rows={o['module']:o for o in old_handoff['objects']}
base=dict(previous['input_objects']);base[previous['module'].replace('.','/')+'.olean']=previous['object'];ck('base104',len(base)==104)
found={k:v for k,v in h['foundation'].items() if k!='path'};runtime={k:v for k,v in h['runtime'].items() if k!='root'}
ck('same_foundation_runtime',h['foundation']==old['foundation'] and h['runtime']==old['runtime'])
ck('accepted_foundation',match(found,base['P196/Foundations/LychrelDigitSums.olean']))
accepted_info=h['existing_accepted_base'];accepted=read(accepted_info['path'])
ck('accepted63_manifest',match(fp(accepted_info['path']),accepted_info['identity']) and fp(accepted_info['path'])==authority['pins'])
accepted_base_names=set(accepted_info['modules']);ck('exact_two_base_modules',accepted_base_names=={'P196.Foundations.LychrelDigitSums','P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut'})
copy(accepted_info['path'],'supplier_evidence/EXISTING_ACCEPTED63_AUTHORITY.json',accepted_info['identity'])
R=Path(h['runtime']['root']);objects=dict(old['objects']);imports=dict(old['imports']);evidence=dict(old['evidence'])
reused=[];added=[];base_rows=[];new_stages=0;new_lf=[];resource_qualifications=[]
for o in h['objects']:
    name=o['module'];rel=name.replace('.','/')+'.olean';pin={k:o[k] for k in ['bytes','sha256','git_blob_sha1']};pin['mode']='100644'
    if name in accepted_base_names:
        ck('accepted_base_identity.'+name,rel==o['accepted_object_key'] and match(pin,base[rel]) and o['saved_accepted_object']==accepted['accepted_objects'][rel])
        ck('accepted_base_current_alias.'+name,fp(o['object_path'])==pin)
        base_rows.append(name);continue
    if name in old_rows:
        ck('exact_prior_receipt_row.'+name,o==old_rows[name])
        ck('prior_object_in_full147.'+name,match(objects[rel]['binding'],base[rel]))
        reused.append(name);continue
    ck('new_unique_module.'+name,rel not in objects and rel not in base)
    ck('object.'+name,fp(o['object_path'])==pin)
    ck('receipt_bytes.'+name,match(fp(o['receipt_path']),o['receipt_identity']))
    rec=read(o['receipt_path']);ck('receipt_body.'+name,rec==o['saved_receipt'])
    ck('receipt_status.'+name,rec['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and rec['object']==pin)
    ck('receipt_basis.'+name,set(rec['axioms'])<={'Classical.choice','Quot.sound','propext'} and rec['foundation']==found and rec['runtime']==runtime)
    ck('three_stages.'+name,len(rec['stages'])==len(o['stages'])==3 and [s['stage'] for s in rec['stages']]==['compile','official_replay','imported_audit'])
    prefix='supplier_evidence/'+name+'/';ev={'receipt':copy(o['receipt_path'],prefix+'LEAN_VERIFICATION.json'),'stages':[]}
    for role in ['source','audit']:
        mat=o[role];src=Path(mat['exact_pinned_body_path'])
        ck('receipt_source_pin.'+name+'.'+role,mat['receipt_identity']==rec[role])
        ev[role]=copy(src,prefix+role+'.lean',rec[role])
        if not mat['receipt_body_exact']:
            ck('one_lf.'+name+'.'+role,Path(mat['original_local_path']).read_bytes()==src.read_bytes()+b'\n');new_lf.append({'module':name,'role':role})
        if role=='source':imports[name]=[t for line in re.findall(r'^import (.+)$',src.read_text(),re.M) for t in line.split()]
    for i,s in enumerate(rec['stages']):
        stage=o['stages'][i];ck('whole_saved_stage.'+name+'.'+str(i),all(stage[k]==v for k,v in s.items()))
        ck('stage.'+name+'.'+str(i),s['returncode']==0 and not s['timed_out'] and s['object']==pin and s['dependency_objects_unchanged'] and s['foundation_sha256_after']==found['sha256'])
        log=stage['log_evidence'];src=Path(log['exact_pinned_body_path'])
        row={'stage':s['stage'],'seconds':s['seconds'],'returncode':s['returncode'],'log':copy(src,prefix+s['stage']+'.log',{'sha256':s['log_sha256']})}
        if not log['receipt_body_exact']:
            ck('one_lf.'+name+'.log'+str(i),Path(log['original_local_path']).read_bytes()==src.read_bytes()+b'\n');new_lf.append({'module':name,'role':s['stage']+'_log'})
        if 'resource_evidence_binding' in s:
            rp=Path(s['cwd'])/(s['stage']+'.resource.json')
            current_resource=fp(rp);pinned_resource=rp
            if current_resource!=s['resource_evidence_binding']:
                raw=rp.read_bytes();ck('resource_terminal_lf.'+name+'.'+str(i),raw.endswith(b'\n'))
                pinned_resource=B/'pinned_resource_evidence'/name/(s['stage']+'.resource.json');pinned_resource.parent.mkdir(parents=True,exist_ok=True)
                if pinned_resource.exists():ck('existing_pinned_resource.'+name+'.'+str(i),pinned_resource.read_bytes()==raw[:-1])
                else:pinned_resource.write_bytes(raw[:-1])
                ck('exact_resource_recovery.'+name+'.'+str(i),fp(pinned_resource)==s['resource_evidence_binding'])
                resource_qualifications.append({'module':name,'stage':s['stage'],'original_local_path':str(rp),'original_binding':current_resource,'exact_pinned_path':str(pinned_resource),'recorded_binding':s['resource_evidence_binding'],'inverse':'original bytes equal pinned bytes plus one terminal LF','original_file_unchanged':True})
            row['resource']=copy(pinned_resource,prefix+s['stage']+'.resource.json',s['resource_evidence_binding']);ck('resource_body.'+name+'.'+str(i),read(rp)==read(pinned_resource)==s['resource_evidence'])
        ev['stages'].append(row);new_stages+=1
    for i,d in enumerate(o['dependency_manifest_candidates']):
        copy(d['path'],prefix+f'DEPENDENCY_EVIDENCE_{i:02d}'+Path(d['path']).suffix,{k:v for k,v in d.items() if k in ['bytes','sha256','git_blob_sha1','mode']})
    objects[rel]={'module':name,'path':o['object_path'],'binding':pin,'receipt':ev['receipt'],'original_standalone_threepass':True};evidence[name]=ev;added.append(name)
ck('exact95union',len(objects)==95 and len(reused)==16 and len(added)==68 and len(base_rows)==2 and set(x['module'] for x in objects.values())==set(old_rows)|({x['module'] for x in h['objects']}-accepted_base_names))
ck('204additional_saved_stages',new_stages==204);ck('five_additional_LF_qualifications',len(new_lf)==5)
for name in added:
    for dep in imports[name]:
        rel=dep.replace('.','/')+'.olean';ck('new_import.'+name+'.'+dep,rel in objects or rel in base or (R/'lean4/lib/lean'/rel).is_file())
d=h['dependency_manifest'];copy(d['path'],'supplier_evidence/FORWARD48_DEPENDENCY_MANIFEST.json',d['identity']);ck('supplier_dependency_manifest_body',read(d['path'])==d['saved_data'])
known=dict(base)
for rel,o in objects.items():known.setdefault(rel,o['binding'])
by_name={Path(rel).name:pin for rel,pin in known.items()};ck('unique_module_filenames',len(by_name)==len(known))
for path,sha in d['saved_data']['saved_pre_post_pinned_dependencies'].items():
    ck('supplier_dependency_join.'+path,Path(path).name in by_name and by_name[Path(path).name]['sha256']==sha)
for recovery in h['existing_report_recoveries']:
    prefix='supplier_evidence/'+recovery['module']+'/'
    copy(recovery['path'],prefix+'ORIGINAL_RUNNING_RECEIPT.json',recovery['identity'])
    complete=copy(recovery['complete_receipt'],prefix+'DATA_RECOVERY_COMPLETE_RECEIPT.json',recovery['complete_identity'])
    ck('existing_recovery_preserved.'+recovery['module'],recovery['status']=='RUNNING' and recovery['existing_data_only_recovery']['native_stages_repeated']==0 and complete['sha256']==evidence[recovery['module']]['receipt']['sha256'])
for rel,o in objects.items():
    if rel in base:ck('inherited_union.'+rel,match(o['binding'],base[rel]))
ck('combined172',len(known)==172)
result={'schema':1,'status':'PASS_EXACT_CHECKED_SUPPLIER_OBJECT_REUSE','supplier_consumer':h['consumer'],'supplier_modules':h['direct_supplier_modules'],'previous_checked_full_directory':str(O),'previous_checked_full_run':fp(O/'target_09/RUN.json'),'objects':objects,'supplier_count':95,'base_count':104,'overlap':sorted(set(objects)&set(base)),'combined_input_count':172,'imports':imports,'foundation':h['foundation'],'runtime':h['runtime'],'evidence':evidence,'checks':checks,'check_count':len(checks),'failed':0,'saved_successful_stages':285,'current_handoff_saved_successful_stages':252,'new_saved_successful_stages':204,'previous_admission':prior_admission,'reused_prior_receipt_rows':reused,'new_receipt_rows':added,'accepted_base_rows':base_rows,'previous_admission_checks_reexecuted':0,'local_materialization_qualifications':h['local_materialization_qualifications'],'new_LF_qualifications':new_lf,'resource_materialization_qualifications':resource_qualifications,'existing_report_recoveries':h['existing_report_recoveries'],'native_reruns':0,'accepted_pool_change':0,'native_pool_admission_claim':False,'P196':'UNDECIDED'}
(B/'EXTRA_CHECKED_OBJECTS.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'supplier_count':95,'base_inputs':104,'reused_rows':16,'new_rows':68,'accepted_base_rows':2,'saved_stages':285,'current_handoff_stages':252,'new_saved_stages':204,'combined_inputs':172,'checks':len(checks),'previous_admission_checks_reexecuted':0,'native_processes':0}))
