#!/usr/bin/env python3
"""Read only the original completed artifact; no mathematical program is invoked."""
import hashlib, json, pathlib, re, stat, zipfile
ROOT=pathlib.Path('/workspace/scratch/41adaf5a294f/post_v13_defect_delta/saved20282_binding')
OUT=ROOT/'result_artifact'
ZIP=OUT/'P196_Saved20282_First_Gate_51711968200.zip'
SHA='d5fe53f20358dd83b00abaa60c69ebe70a126ee8e3c0bc0bb34921364aff36a0'
PACKAGE='home/runner/work/p196-algorithm/p196-algorithm/reproduction/actual196_saved20282_41ada/'
WORK='workspace/scratch/41adaf5a294f/post_v13_defect_delta/'
def need(x,m):
    if not x: raise RuntimeError(m)
def sh(b):return hashlib.sha256(b).hexdigest()
def write(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():need(p.read_bytes()==b,'Prior output differs: '+str(p))
    else:p.write_bytes(b)
def dump(p,x):write(p,(json.dumps(x,indent=2,sort_keys=True)+'\n').encode())
need(ZIP.stat().st_size==9893220 and sh(ZIP.read_bytes())==SHA,'Original ZIP identity')
meta=json.loads((OUT/'artifact_metadata.json').read_bytes())
need(meta['id']==17820046109 and meta['size_in_bytes']==9893220 and meta['digest']=='sha256:'+SHA,'Original API metadata')
need(meta['workflow_run']['head_sha']=='89b580ee60a0edba0cf4f66d0bb48f3a79fee2a1','Original source')
run=json.loads((OUT/'run_metadata.completed.json').read_bytes())
need(run['id']==51711968200 and run['head_sha']==meta['workflow_run']['head_sha'] and run['run_attempt']==1 and run['status']=='completed' and run['conclusion']=='success','Original completed attempt')
jobs=json.loads((OUT/'job_metadata.completed.json').read_bytes())['jobs']
need(len(jobs)==1 and jobs[0]['id']==159858006504 and jobs[0]['status']=='completed' and jobs[0]['conclusion']=='success','Original completed job')
with zipfile.ZipFile(ZIP) as z:
    names=z.namelist();need(len(names)==len(set(names)),'Duplicate member')
    for i in z.infolist():
        p=pathlib.PurePosixPath(i.filename)
        need(not p.is_absolute() and '..' not in p.parts and '\\' not in i.filename and not stat.S_ISLNK(i.external_attr>>16),'Unsafe member')
    need(z.testzip() is None,'ZIP CRC')
    inventory=[{'path':i.filename,'bytes':i.file_size,'sha256':sh(z.read(i.filename))}for i in z.infolist()if not i.is_dir()]
    def raw(n):need(n in names,'Missing '+n);return z.read(n)
    def obj(n):return json.loads(raw(n))
    planraw=raw(PACKAGE+'gate_plan.json');plan=json.loads(planraw)
    need(sh(planraw)=='14b6e4554a2af7648219ef105c12eab67daaaa20204b506ab880a83403767fd3','Plan pin')
    need(planraw==(ROOT/'packet/gate_plan.json').read_bytes(),'Local frozen plan')
    for row in plan['files']:
        b=raw(PACKAGE+row['path']);need(len(b)==row['bytes'] and sh(b)==row['sha256'],'Package file '+row['path'])
    for name,h in [('run_gate.py','2a77b3c3989139de4526a06c905db5e90cdabc2db331440a05e3f367128b74b2'),('independent_review.json','6a53ea6938fa10444f26344a3eebcead81f64aabd1a02418ff5325df3dfc617c'),('dispatch.json','d4a208d9d3d508ec52463f0e3ec7ad446cab727f18cebb734a890be59559baac')]:
        need(sh(raw(PACKAGE+name))==h,'Bound execution input '+name)
    dispatch_raw=raw(PACKAGE+'dispatch.json')
    need(hashlib.sha1(b'blob '+str(len(dispatch_raw)).encode()+b'\0'+dispatch_raw).hexdigest()=='0d6d42f0ba5411125c24b0dd9b6374fd4a656caf','Immutable actual dispatch Git identity')
    pn=WORK+'saved20282_hosted_gate_result/receipt.json';primary=obj(pn)
    need(primary['status']=='PASS_TWO_NEW_MODULES_SIX_ENDPOINTS_ONE_ORIGINAL_BINDING','Primary PASS')
    need(primary['source_commit']==meta['workflow_run']['head_sha'] and primary['parent_commit']==plan['bootstrap_commit'],'Commit provenance')
    need(primary['github_run_id']=='51711968200' and primary['github_run_attempt']==1,'Original attempt')
    for k in ['old_proof_replays','old_import_builds','solver_calls','shape_census_runs','new_RUP_checks']:need(type(primary[k])is int and primary[k]==0,'Scope '+k)
    need(primary['modules']==2 and primary['endpoints']==6 and primary['new_application_specific_donor_transports']==1 and primary['new_application_specific_literal_proofs']==0 and primary['accepted_literal_reused'] is True and primary['logical_imports']==36 and primary['protected_accepted_inputs']==46 and primary['owned_saved_ids']==[20282] and primary['saved_local_instances']==1,'Exact new acceptance scope')
    need(primary['environment_part022_executed']is False and primary['full_saved_refutation']=='UNPROVED','Boundary')
    accepted=plan['accepted_imports'];need(len(accepted)==46 and len(plan['all_source_pins'])==38,'Full frozen closure')
    expected={m:v for m,v in accepted.items() if m in plan['all_source_pins']};need(len(expected)==36,'Exact logical accepted imports');module_results=[];all_eps=[]
    for row,complete in zip(plan['modules'],primary['completed_modules'],strict=True):
        m=row['module'];short=m.rsplit('.',1)[1];need(complete['module']==m,'Module order')
        source=raw(WORK+'local_lean/'+m.replace('.','/')+'.lean')
        binary=raw(WORK+'local_lean/'+m.replace('.','/')+'.olean')
        need(sh(source)==row['source']['sha256']==complete['source_sha256'],'Owned source')
        need(sh(binary)==complete['object_sha256'] and len(binary)>=64 and binary[:5]==b'olean','Owned object')
        need(source==raw(PACKAGE+row['source']['path']),'Installed frozen source')
        expected[m]={'source':sh(source),'object':sh(binary)}
        cn=complete['compile_receipt'].lstrip('/');on=complete['official_receipt'].lstrip('/')
        cb,ob=raw(cn),raw(on);cr,of=json.loads(cb),json.loads(ob)
        need(sh(cb)==complete['compile_receipt_sha256'] and sh(ob)==complete['official_receipt_sha256'],'Receipt digest')
        need(cr['status']=='COMPILER_SUCCESS' and cr['returncode']==0 and cr['module']==m,'First compile')
        need(cr['source_sha256']==sh(source) and cr['object_sha256']==sh(binary) and cr['object_bytes']==len(binary),'Compile exact bytes')
        need(cr['harness_sha256']==plan['compile_helper_sha256'] and cr['virtual_memory_limit_bytes']==8589934592 and cr['timeout_seconds']==1200,'Compile tool/limits')
        cd=cn.rsplit('/',1)[0]
        need(raw(cd+'/source.lean.snapshot')==source and raw(cd+'/module.olean')==binary,'Preserved compile products')
        need(sh(raw(cd+'/compiler.log'))==cr['compiler_log_sha256'],'Compile log')
        need(of['status']=='PASS' and of['module']==m and of['before']==of['after'],'Official same-object PASS')
        need(of['before'][m]==expected[m] and all(expected.get(k)==v for k,v in of['before'].items()),'Whole accepted closure binding')
        if short=='SavedRup20282Literal':need(of['before']=={plan['accepted_literal']['module']:accepted[plan['accepted_literal']['module']],m:expected[m]},'Exact two-module literal dependency closure')
        if short=='SavedRup20282Original':need(of['before']==expected,'Final complete 38-module closure')
        need(of['endpoints']==row['endpoints']==complete['endpoints'],'Exact endpoint list')
        need(of['source_recompile']is False and of['address_space_limit_bytes']==8589934592 and of['timeout_per_step']==1200,'Official limits')
        need(of['compiler_sha256']==plan['compiler_sha256'] and of['checker_sha256']==plan['checker_sha256'],'Official tools')
        need([s['stage']for s in of['steps']]==['official_kernel_replay','imported_axiom_audit'],'Both first stages')
        od=on.rsplit('/',1)[0]
        for step in of['steps']:
            need(step['returncode']==0 and sh(raw(od+'/'+step['stage']+'.log'))==step['log_sha256'],'Completed original log')
        need(raw(od+'/official_kernel_replay.log').decode().strip()=='replaying '+m,'Exact replay target')
        audit_source='import '+m+'\n'+'\n'.join('#print axioms '+e for e in row['endpoints'])+'\n'
        need(raw(od+'/AxiomAudit.lean').decode()==audit_source,'Fresh exact audit source')
        text=raw(od+'/imported_axiom_audit.log').decode();pos=0;audits={}
        pattern=re.compile(r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
        while pos<len(text):
            match=pattern.match(text,pos);need(match is not None,'Unexpected audit bytes')
            e,ax=match.groups();vals=[]if ax is None else[v.strip()for v in ax.split(',')if v.strip()]
            need(e not in audits and len(vals)==len(set(vals)) and set(vals)<={'propext','Classical.choice','Quot.sound'},'Audit axioms')
            audits[e]=vals;pos=match.end()
        need(list(audits)==row['endpoints'],'Ordered complete per-module audits')
        all_eps.extend(audits)
        mr=dict(complete,object_bytes=len(binary),closure_modules=len(of['before']),ordered_axioms=audits,compile_seconds=cr['wall_seconds'],official_steps=of['steps'])
        module_results.append(mr)
        for n in names:
            if n.startswith(cd+'/') or n.startswith(od+'/') or n in [WORK+'local_lean/'+m.replace('.','/')+'.lean',WORK+'local_lean/'+m.replace('.','/')+'.olean']:
                write(OUT/'verified_evidence'/n,raw(n))
    need(len(all_eps)==6 and len(set(all_eps))==6,'Six unique endpoints')
    need({m:v['source']for m,v in expected.items()}==plan['all_source_pins'],'All source pins')
    donor=obj(WORK+'saved20168_donor_restoration/receipt.json')
    need(primary['donor_restoration']==donor and donor['original_receipt_sha256']==plan['donor_receipt_sha256'] and donor['proof_calls']==0,'Reused donor')
    for row in donor['restored']:need(accepted[row['module']]=={'source':row['source'],'object':row['object']},'Accepted donor identity')
    prior=plan['accepted_pattern'];reused=primary['pattern_restoration']
    need(reused['status']=='READY_EXACT_ACCEPTED_PATTERN_NO_PROOF' and
         reused['module']==prior['module'] and reused['source_sha256']==prior['source_sha256'] and
         reused['object_sha256']==prior['object_sha256'] and
         reused['original_official_receipt_sha256']==prior['official_receipt_sha256'] and
         reused['original_run_id']==51680451827 and reused['original_artifact_id']==17806721867 and
         reused['accepted_closure_modules']==11 and
         all(type(reused[k])is int and reused[k]==0 for k in ['proof_calls','old_import_builds','old_official_replays']),
         'Exact accepted pattern restoration')
    expected_pattern=accepted[prior['module']]
    need(expected_pattern=={'source':prior['source_sha256'],'object':prior['object_sha256']},
         'Accepted pattern import identity')
    prior_literal = plan['accepted_literal']; reused_literal = primary['literal_restoration']
    need(reused_literal['status'] == 'READY_EXACT_ACCEPTED_LITERAL_NO_PROOF' and
         reused_literal['module'] == prior_literal['module'] and
         reused_literal['source_sha256'] == prior_literal['source_sha256'] and
         reused_literal['object_sha256'] == prior_literal['object_sha256'] and
         reused_literal['original_official_receipt_sha256'] == prior_literal['official_receipt_sha256'] and
         reused_literal['original_compile_receipt_sha256'] == '09640824614533da7a6e81fdb43fc81c39002baa191791e725cef127b87ce8fe' and
         reused_literal['original_primary_receipt_sha256'] == 'a5e49f6cbc538b78c5ce1030e802ca17dd512f546ac9be1a1321cf618493c253' and
         reused_literal['original_run_id'] == 51698913118 and
         reused_literal['original_artifact_id'] == 17814016772 and
         reused_literal['accepted_closure_modules'] == 1 and
         all(type(reused_literal[k]) is int and reused_literal[k] == 0
             for k in ['proof_calls', 'old_import_builds', 'old_official_replays']),
         'Exact accepted literal restoration without proof repetition')
    need(accepted[prior_literal['module']] == {'source': prior_literal['source_sha256'],
                                             'object': prior_literal['object_sha256']},
         'Accepted literal import identity')
    bootstrap=obj(WORK+'pattern24507_hosted_bootstrap/bootstrap_receipt.json')
    need(bootstrap['proof_invocations']==0 and bootstrap['old_official_replays']==0 and bootstrap['compiler_source_builds']==0,'Restoration only')
    write(OUT/'verified_evidence/primary_receipt.json',raw(pn))
    dump(OUT/'artifact_inventory.json',{'schema':'p196-original-artifact-inventory-v1','artifact_sha256':SHA,'members':inventory})
    readback={'schema':'p196-saved20282-original-artifact-readback-v1','status':'PASS_ORIGINAL_TWO_MODULE_SIX_ENDPOINT_ACCEPTANCE','run_id':51711968200,'job_id':159858006504,'attempt':1,'source_commit':primary['source_commit'],'parent_commit':primary['parent_commit'],'artifact_id':17820046109,'artifact_file':ZIP.name,'artifact_bytes':ZIP.stat().st_size,'artifact_sha256':SHA,'members':len(inventory),'expanded_bytes':sum(x['bytes']for x in inventory),'crc_pass':True,'primary_receipt_sha256':sh(raw(pn)),'plan_sha256':sh(planraw),'readback_program_sha256':sh(pathlib.Path(__file__).read_bytes()),'accepted_import_modules':46,'full_source_object_closure_modules':38,'logical_accepted_import_modules':36,'modules':module_results,'new_modules':2,'new_endpoint_audits':6,'new_saved_ids':[20282],'learned_index':819,'new_application_specific_literal_proofs':0,'new_application_specific_donor_transports':1,'accepted_literal_reused':True,'new_RUP_checks':0,'old_proof_replays':0,'old_import_builds':0,'solver_calls':0,'shape_census_runs':0,'full_saved_refutation':'UNPROVED','p196_status':'UNRESOLVED','review_actions':'Only original ZIP, metadata, frozen pins, receipts, bytes and logs were read. No proof or mathematical computation was repeated.'}
    dump(OUT/'readback.json',readback)
    print(json.dumps({'status':readback['status'],'readback_sha256':sh((OUT/'readback.json').read_bytes()),'primary_receipt_sha256':readback['primary_receipt_sha256'],'new_modules':2,'audits':6,'objects':{x['module']:x['object_sha256']for x in module_results},'artifact_sha256':SHA}))
