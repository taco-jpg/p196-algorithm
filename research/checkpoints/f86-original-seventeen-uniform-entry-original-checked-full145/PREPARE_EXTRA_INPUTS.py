from pathlib import Path
import json, hashlib, shutil, re
B=Path(__file__).resolve().parent
O=Path('/workspace/scratch/root468-one-forward26-full143')
H=Path('/home/agent/audit-original-seventeen-uniform-nine-entry-consumer-publication-0001/UNIFORM_ENTRY_CHECKED_OBJECT_REUSE_WITH_NATIVE_RECEIPTS.json')
def read(p): return json.loads(Path(p).read_text())
def fp(p):
    b=Path(p).read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
checks=[]
def ck(n,v): checks.append({'check':n,'pass':bool(v)});assert v,n
def match(a,b):return all(a[k]==v for k,v in b.items())
def copy(src,rel,pin=None):
    src=Path(src);f=fp(src)
    if pin is not None:ck('saved_body.'+rel,match(f,pin))
    dst=B/rel;dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists():ck('existing_copy.'+rel,dst.read_bytes()==src.read_bytes())
    else:shutil.copyfile(src,dst)
    ck('copied.'+rel,fp(dst)==f)
    return {'file':rel,**f}
ck('handoff',fp(H)['bytes']==240389 and fp(H)['sha256']=='3b27f89fa3c5c91c03b4b2747e8e99a117aa56175546154a61b10b25890407d0')
h=read(H);ck('handoff_status',h['status']=='FIFTEEN_EXACT_OBJECTS_WITH_ORIGINAL_THREE_STAGE_RECEIPTS')
copy(H,'supplier_evidence/COMPLETE_REUSE_HANDOFF.json')
p=read(O/'target_07/RUN.json');ck('previous_threepass',p['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(p['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in p['stages']))
base=dict(p['input_objects']);base[p['module'].replace('.','/')+'.olean']=p['object'];ck('base75',len(base)==75)
found={k:v for k,v in h['foundation'].items() if k!='path'};rt={k:v for k,v in h['runtime'].items() if k!='root'}
ck('foundation',fp(h['foundation']['path'])==found and match(found,base['P196/Foundations/LychrelDigitSums.olean']))
R=Path(h['runtime']['root']);ck('runtime_root',str(R)=='/workspace/scratch/p196-manager365-native-recovery/runtime36')
ck('compiler',fp(R/'lean4/bin/lean')==rt['compiler']);ck('checker',fp(R/'checker/.lake/build/bin/lean4checker')==rt['checker'])
objects={};imports={};evidence={};stage_count=0
for o in h['objects']:
    n=o['module'];rel=n.replace('.','/')+'.olean';pin={k:o[k] for k in ['bytes','sha256','git_blob_sha1']};pin['mode']='100644'
    ck('object.'+n,fp(o['object_path'])==pin);ck('receipt_bytes.'+n,match(fp(o['receipt_path']),o['receipt_identity']))
    rec=read(o['receipt_path']);ck('receipt_body.'+n,rec==o['saved_receipt'])
    ck('receipt_status.'+n,rec['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and rec['object']==pin)
    ck('receipt_basis.'+n,set(rec['axioms'])<={'Classical.choice','Quot.sound','propext'} and rec['foundation']==found and rec['runtime']==rt)
    ck('three_stages.'+n,len(rec['stages'])==len(o['stages'])==3)
    prefix='supplier_evidence/'+n+'/';ev={'receipt':copy(o['receipt_path'],prefix+'LEAN_VERIFICATION.json'),'stages':[]}
    for role in ['source','audit']:
        mat=o[role];src=Path(mat['exact_pinned_body_path'])
        ck('receipt_source_pin.'+n+'.'+role,mat['receipt_identity']==rec[role])
        ev[role]=copy(src,prefix+role+'.lean',rec[role])
        if not mat['receipt_body_exact']:ck('one_lf.'+n+'.'+role,Path(mat['original_local_path']).read_bytes()==src.read_bytes()+b'\n')
        if role=='source':imports[n]=[t for line in re.findall(r'^import (.+)$',src.read_text(),re.M) for t in line.split()]
    for i,s in enumerate(rec['stages']):
        e=o['stages'][i];ck('stage.'+n+'.'+str(i),e['stage']==s['stage'] and s['returncode']==0 and not s['timed_out'] and s['object']==pin and s['foundation_sha256_after']==found['sha256'])
        log=e['log_evidence'];src=Path(log['exact_pinned_body_path']);ck('log.'+n+'.'+str(i),fp(src)['sha256']==s['log_sha256'])
        if not log['receipt_body_exact']:ck('one_lf.'+n+'.log'+str(i),Path(log['original_local_path']).read_bytes()==src.read_bytes()+b'\n')
        ev['stages'].append({'stage':s['stage'],'seconds':s['seconds'],'returncode':s['returncode'],'log':copy(src,prefix+s['stage']+'.log')});stage_count+=1
    for i,d in enumerate(o['dependency_manifest_candidates']):copy(d['path'],prefix+f'DEPENDENCIES_{i:02d}.json',d['identity'])
    objects[rel]={'module':n,'path':o['object_path'],'binding':pin,'receipt':ev['receipt'],'original_standalone_threepass':True};evidence[n]=ev
ck('suppliers15',len(objects)==15);ck('stages45',stage_count==45)
for n,deps in imports.items():
    for dep in deps:
        rel=dep.replace('.','/')+'.olean';ck('import.'+n+'.'+dep,rel in objects or rel in base or (R/'lean4/lib/lean'/rel).is_file())
overlap=sorted(set(objects)&set(base))
for rel in overlap:ck('overlap.'+rel,match(objects[rel]['binding'],base[rel]))
combined=dict(base)
for rel,o in objects.items():combined.setdefault(rel,o['binding'])
ck('combined90',len(combined)==90)
result={'schema':1,'status':'PASS_EXACT_CHECKED_SUPPLIER_OBJECT_REUSE','supplier_commit':h['supplier_commit'],'supplier_root':h['supplier_root'],'previous_checked_full_result':'d1111ddeb2ad18af2407110837903d8f4da5bbd8','objects':objects,'supplier_count':len(objects),'base_count':len(base),'overlap':overlap,'combined_input_count':len(combined),'imports':imports,'foundation':h['foundation'],'runtime':h['runtime'],'evidence':evidence,'checks':checks,'check_count':len(checks),'failed':0,'saved_successful_stages':stage_count,'local_materialization_qualifications':h['local_materialization_qualifications'],'enrichment_history':h['enrichment_history'],'native_reruns':0,'accepted_pool_change':0,'native_pool_admission_claim':False,'P196':'UNDECIDED'}
(B/'EXTRA_CHECKED_OBJECTS.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'suppliers':len(objects),'saved_stages':stage_count,'base_inputs':len(base),'overlap':len(overlap),'combined_inputs':len(combined),'checks':len(checks),'native_processes':0}))
