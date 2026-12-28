from pathlib import Path
import copy, errno, hashlib, json, os, shutil

B = Path(__file__).resolve().parent
O = Path('/workspace/scratch/root468-original-u26-one-sevenrows49-full151')
H = Path('/home/agent/audit-two-checked-exit-supplier-increment-0001')
FIELDS = ('bytes', 'sha256', 'git_blob_sha1', 'mode')
checks = []
def read(p): return json.loads(Path(p).read_text())
def pin(x): return {k:x[k] for k in FIELDS}
def fp(p):
    b=Path(p).read_bytes()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def ck(n,v):
    checks.append(dict(check=n,pass_=bool(v)))
    assert v,n
def exact_copy(src,dst,expected=None):
    src,dst=Path(src),Path(dst)
    actual=fp(src)
    if expected is not None: ck('body.'+str(src),actual==pin(expected))
    dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists(): assert fp(dst)==actual,str(dst)
    else:
        try: os.link(src,dst)
        except OSError as e:
            if e.errno!=errno.EXDEV: raise
            shutil.copyfile(src,dst)
        assert fp(dst)==actual,str(dst)
    return dict(file=str(dst.relative_to(B)),**actual)

bindings=read(B/'INITIAL_WHOLE_BINDINGS.json')
for q in bindings: ck('fresh_whole_binding.'+q['key'],fp(q['local'])==q['binding'] and q['whole_remote_exact'])
h=read(H/'CHECKED_SUPPLIER_INCREMENT.json')
ck('handoff_admitted',h['status']=='RESTORE_ONLY_CHECKED_SUPPLIER_INCREMENT_COMPLETE' and h['failed']==0 and h['native_reruns']==0 and h['source_checker_reruns']==0)
old=read(O/'EXTRA_CHECKED_OBJECTS.json');run=read(O/'target_11/RUN.json');authority=read(O/'FIVE_LOCAL_AUTHORITY.json')
for key in ('registry','full_run','full_authority'):
    r=h['baseline'][key];ck('baseline.'+key,fp(r['path'])==r['identity'])
ck('old_registry_authorized',fp(O/'EXTRA_CHECKED_OBJECTS.json')==authority['extra_checked_objects'])
ck('full151_threepass',run['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(run['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in run['stages']))
ck('full151_authority',fp(O/'FIVE_LOCAL_AUTHORITY.json')==run['authority'])
ck('baseline98',len(old['objects'])==old['supplier_count']==98 and old['saved_successful_stages']==294 and old['failed']==0)
ck('literal_prior_rows',h['reused_prior_object_rows']==old['objects'] and h['reused_prior_import_rows']==old['imports'] and h['reused_prior_evidence_rows']==old['evidence'])
ck('exact_foundation_runtime',h['foundation']==old['foundation'] and h['runtime']==old['runtime'])
base=dict(run['input_objects']);base[run['module'].replace('.','/')+'.olean']=run['object']
ck('base177',len(base)==177)

# Preserve accepted evidence by exact same-inode aliases when possible. This
# materialization does not rerun the old admission checkers or native stages.
aliases=[]
for src in sorted((O/'supplier_evidence').rglob('*')):
    if not src.is_file(): continue
    assert not src.is_symlink(),str(src)
    dst=B/src.relative_to(O);dst.parent.mkdir(parents=True,exist_ok=True)
    method='hardlink'
    if dst.exists():
        if not os.path.samefile(src,dst):
            assert src.read_bytes()==dst.read_bytes();method='existing_exact_copy'
    else:
        try: os.link(src,dst)
        except OSError as e:
            if e.errno!=errno.EXDEV: raise
            shutil.copyfile(src,dst);assert src.read_bytes()==dst.read_bytes();method='EXDEV_exact_copy'
    if method=='hardlink': assert os.path.samefile(src,dst)
    aliases.append(dict(file=str(dst.relative_to(B)),bytes=src.stat().st_size,method=method))

manifest=read(H/'publication_packet/SAVED_LOCAL_EVIDENCE_MANIFEST.json')
ck('new_local_evidence566',manifest['count']==len(manifest['rows'])==566)
materialized={}
for row in manifest['rows']:
    src=H/row['path'];rel=Path(row['path']).relative_to('evidence')
    materialized[str(src)]=exact_copy(src,B/'supplier_evidence/two_exit_increment'/rel,row)
handoff=exact_copy(H/'CHECKED_SUPPLIER_INCREMENT.json',B/'supplier_evidence/TWO_EXIT_INCREMENT_HANDOFF.json',next(q['binding'] for q in bindings if q['key']=='successors_increment'))
evidence_manifest=exact_copy(H/'publication_packet/SAVED_LOCAL_EVIDENCE_MANIFEST.json',B/'supplier_evidence/TWO_EXIT_INCREMENT_EVIDENCE_MANIFEST.json')
def saved(ev):
    v=materialized[ev['saved_path']]
    ck('saved_evidence_reference.'+v['file'],pin(v)==pin(ev['identity']))
    return v

objects=copy.deepcopy(old['objects']);imports=copy.deepcopy(old['imports']);evidence=copy.deepcopy(old['evidence'])
new_names=[];new_stages=0;resources=0;without_resources=0;qualified=[]
for row in h['additional_objects']:
    name=row['module'];rel=name.replace('.','/')+'.olean';objpin=pin(row);rec=row['saved_receipt']
    ck('new_unique.'+name,rel not in objects and rel not in base)
    ck('new_object.'+name,fp(row['object_path'])==objpin)
    ck('saved_receipt.'+name,read(row['receipt_evidence']['saved_path'])==rec and rec['object']==objpin)
    ck('saved_axioms.'+name,set(rec['axioms'])<={'Classical.choice','Quot.sound','propext'})
    ck('selected_three_stages.'+name,len(row['stages'])==3 and [s['stage'] for s in row['stages']]==['compile','official_replay','imported_audit'] and all(s['returncode']==0 and not s['timed_out'] for s in row['stages']))
    ev=dict(receipt=saved(row['receipt_evidence']),source=saved(row['source']['evidence']),audit=saved(row['audit']['evidence']),stages=[],dependency_evidence=[],qualification_evidence=[])
    for s in row['stages']:
        entry=dict(stage=s['stage'],seconds=s['seconds'],returncode=s['returncode'],log=saved(s['log_evidence']))
        if s.get('resource_receipt_bound'):
            entry['resource']=saved(s['resource_evidence_saved']);resources+=1
        else:
            entry['historical_resource_qualification']=s['resource_qualification'];without_resources+=1
        if 'object' in s: ck('selected_stage_object.'+name+'.'+s['stage'],s['object']==objpin)
        else: ck('qualified_streaming_stage.'+name,name=='UpperTenSmallPhaseSuccessor' and s['stage']=='imported_audit' and s['all_input_object_source_audit_and_runtime_bindings_unchanged'])
        ev['stages'].append(entry);new_stages+=1
    for dep in row['dependency_manifest_candidates']:ev['dependency_evidence'].append(saved(dep))
    if row['existing_qualifications']:
        ev['existing_qualifications']=copy.deepcopy(row['existing_qualifications']);qualified.append(name)
        for q in row['existing_qualifications']:
            for qev in q.get('saved_evidence',[]):ev['qualification_evidence'].append(saved(qev))
    objects[rel]=dict(module=name,path=row['object_path'],binding=objpin,receipt=ev['receipt'],original_standalone_threepass=True)
    imports[name]=row['direct_imports'];evidence[name]=ev;new_names.append(name)

ck('exact49_new',len(new_names)==49 and len(set(new_names))==49)
ck('147_objects',len(objects)==len(imports)==len(evidence)==147)
ck('all98_rows_literal',all(objects[k]==v for k,v in old['objects'].items()) and all(imports[k]==v for k,v in old['imports'].items()) and all(evidence[k]==v for k,v in old['evidence'].items()))
ck('147_selected_stages',new_stages==147 and resources==81 and without_resources==66)
known=dict(base);known.update({rel:v['binding'] for rel,v in objects.items()})
ck('combined226',len(known)==226 and set(objects)&set(base)==set(old['objects']))
for row in h['additional_objects']:
    for imp in row['direct_imports']:ck('direct_import.'+row['module']+'.'+imp,imp.replace('.','/')+'.olean' in known)
    for dep in row['saved_dependency_join']['rows']:
        rel=dep['module'].replace('.','/')+'.olean'
        ck('current_dependency_identity.'+row['module']+'.'+rel,rel in known and known[rel]['sha256']==dep['sha256'])

result=copy.deepcopy(old)
result.update(dict(schema=1,status='PASS_EXACT_CHECKED_SUPPLIER_OBJECT_REUSE',supplier_consumer=h['consumer'],supplier_modules=['NormalSixteenUpperFourSuccessor','UpperTenLowerReturnInterior'],previous_checked_full_directory=str(O),previous_checked_full_run=fp(O/'target_11/RUN.json'),previous_checked_full_publication='e1ea9bbf6fcddac563b8033528b53dd92394d3ea',objects=objects,supplier_count=147,base_count=177,overlap=sorted(set(objects)&set(base)),combined_input_count=226,imports=imports,evidence=evidence,checks=checks,check_count=len(checks),failed=0,saved_successful_stages=441,reused_saved_successful_stages=294,current_handoff_saved_successful_stages=147,new_saved_successful_stages=147,current_increment_handoff=handoff,current_increment_evidence_manifest=evidence_manifest,reused_prior_receipt_rows=[v['module'] for v in old['objects'].values()],new_receipt_rows=new_names,previous_admission_checks_reexecuted=0,previous_native_stage_reexecutions=0,current_increment_qualifications=h['current_qualifications'],current_increment_qualified_modules=qualified,current_increment_qualification_text=h['qualifications'],new_LF_qualifications=old['new_LF_qualifications'],additional_LF_qualifications=[],additional_resource_recoveries=[],materialization_scope='All98 prior object/import/evidence rows and historical qualification fields are literal prior151 values. Fresh49 supplier evidence bodies and exact objects are restored from immutable handoff6fd565e6. Old source checkers and native stages were not rerun.',inherited_evidence_aliases=dict(count=len(aliases),files=aliases,whole_body_reverification_now=False),prior_authority_scope=dict(retained_registry_records=98,retained_stage_records=294,old_checker_invocations=0,old_native_invocations=0,fresh_supplier_records=49,fresh_saved_stage_joins=147),current_resource_scope=dict(separately_pinned=81,historical_no_separate_pin=66),native_reruns=0,accepted_pool_change=0,native_pool_admission_claim=False,P196='UNDECIDED'))
result['previous_admission']=materialized[str(H/'evidence/baseline/PREVIOUS_CHECKED_REGISTRY.json')]
result['previous_full_run_evidence']=materialized[str(H/'evidence/baseline/FULL151_RUN.json')]
result['previous_authority_evidence']=materialized[str(H/'evidence/baseline/FULL151_AUTHORITY.json')]
out=B/'EXTRA_CHECKED_OBJECTS.json';body=json.dumps(result,indent=2)+'\n'
assert not out.exists(),'Registry already exists; inspect instead of repeating.'
out.write_text(body)
print(json.dumps(dict(status=result['status'],registry=fp(out),supplier_count=147,base_count=177,combined_input_count=226,checks=len(checks),old_saved_stages=294,new_saved_stages=147,saved_stages=441,old_evidence_aliases=len(aliases),new_evidence_files=566,separately_pinned_resources=81,historical_no_separate_resource_pin=66,new_native_processes=0)))
