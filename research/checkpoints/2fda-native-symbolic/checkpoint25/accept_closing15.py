from pathlib import Path
import base64, hashlib, json, zlib

B=Path('/workspace/scratch/2fda1e9ac317')
D=B/'recovered_after_checkpoint16/native_closing15_attempt01'
T=B/'recovered_after_checkpoint16/orbit_closing15_terminal'
R=B/'restored_after_native05/root_checkpoint25'
H=lambda x:hashlib.sha256(x).hexdigest()
raw=(B/'recovered_after_checkpoint16/strict_increment_native_closing15.json').read_bytes()
assert len(raw)==65454186 and H(raw)=='eb9c7aaec557e65726be56b81e1340cafe30da48db0cc58eb62a787c3d11d11c'
increment=json.loads(raw)
pr=(T/'CLOSING15_PRIMARY_TERMINAL_BINDING.json').read_bytes()
sr=(B/'cap_analysis/reviews/CLOSING15_SECONDARY_TERMINAL_BINDING.json').read_bytes()
cr=(T/'CLOSING15_COMPLETE_PREFIX_PORTABLE.json').read_bytes()
assert H(pr)=='07a0f30671bd3729e117ee5e8cf52477adf2e67d7eb2aee1e5d9aba537d49829'
assert H(sr)=='03504d1a66dd41032680543a0afb956b6c085e708a4ad5e564c19cc1027ce9ac'
assert H(cr)=='82b9bdb2483769bf1e0cb0580800e3c4e4bd97791b0494480d625e398135e376'
primary=json.loads(pr);secondary=json.loads(sr);compact=json.loads(cr)
assert len(increment['files'])==345 and len(compact['files'])==20
table=[];original={}
for path,item in increment['files'].items():
    assert item['encoding']=='zlib-base64'
    data=zlib.decompress(base64.b64decode(item['body']))
    assert len(data)==item['bytes'] and H(data)==item['sha256']
    table.append({'path':path,'bytes':len(data),'sha256':H(data)})
    if path.startswith('output/') or path in compact['files']:original[path]=data
    if path in compact['files']:assert compact['files'][path]==item
assert sorted(table,key=lambda x:x['path'])==sorted(primary['member_hashes'],key=lambda x:x['path'])
assert sorted(table,key=lambda x:x['path'])==sorted(secondary['packet_members'],key=lambda x:x['path'])
masterraw=(D/'strict-object-verification.json').read_bytes();master=json.loads(masterraw)
assert H(masterraw)==primary['master_sha256']==secondary['master_sha256']
assert masterraw==original['output/strict-object-verification.json']
assert master['status']=='failed' and not master['existing_modules_recompiled'] and not master['existing_modules_replayed']
assert master['census_or_solver_invocations']==0
verified=increment['verified_modules']
assert len(verified)==1 and sum(len(v['endpoints']) for v in verified)==3
assert verified==primary['verified_modules']==compact['verified_modules']
assert [v['module'] for v in verified]==master['completed_targets']==increment['completed_targets']
plan=json.loads((D/'native_plan.json').read_bytes())
registry_raw=(B/'restored_after_native05/root_checkpoint24/ACCEPTED_PAIR_REGISTRY.json').read_bytes()
registry=json.loads(registry_raw)
assert registry['count']==len(registry['pairs'])==283
prior={(v['module'],v['source_sha256'],v['object_sha256']) for v in registry['pairs']}
assert len(prior)==283 and len(plan['modules'])==261
assert all((m,p['source_sha256'],p['object_sha256']) in prior for m,p in plan['modules'].items())
allowed={'propext','Classical.choice','Quot.sound'}
accepted=[]
for i,item in enumerate(verified):
    module=item['module'];assert not any(p[0]==module for p in prior)
    receipt_bytes=(D/f'target-{i}.json').read_bytes();receipt=json.loads(receipt_bytes)
    assert receipt==master['targets'][module] and receipt['status']=='passed' and receipt['stage']=='complete'
    assert receipt_bytes==original[f'output/target-{i}.json'] and H(receipt_bytes)==item['receipt_sha256']
    sourcepath=D/'payload/sources'/(module.replace('.','/')+'.lean')
    objectpath=D/'payload/lib'/(module.replace('.','/')+'.olean')
    source=sourcepath.read_bytes();obj=objectpath.read_bytes()
    assert source==original['output/payload/sources/'+module.replace('.','/')+'.lean']
    assert obj==original['output/payload/lib/'+module.replace('.','/')+'.olean']
    assert H(source)==item['source_sha256']==receipt['source_sha256']
    assert H(obj)==item['object_sha256']==receipt['object_sha256']
    assert receipt['axioms']==item['axioms'] and set(receipt['axioms'])==set(item['endpoints'])
    for a in receipt['axioms'].values():assert set(a)<=allowed
    for key in ('object_unchanged_after_replay','source_unchanged','object_unchanged','strict_object_and_replayed_object_identical'):assert receipt[key] is True
    for stage_name in ('build','replay','endpoint_audit'):
        stage=receipt[stage_name]
        assert stage['status']=='passed' and stage['exit_code']==0 and not stage['wall_timeout']
        assert stage['cpu_affinity']==[0] and stage['LEAN_NUM_THREADS']=='1'
        assert stage['cpu_limit_seconds']==1200 and stage['wall_limit_seconds']==1210
        assert stage['address_space_limit_bytes']==8589934592
        log_name=Path(stage['log']).name;log=(D/log_name).read_bytes()
        assert H(log)==stage['log_sha256'] and log==original['output/'+log_name]
    second=next(v for v in secondary['accepted'] if v['module']==module)
    for key in ('source_sha256','object_sha256','receipt_sha256','endpoints','axioms'):assert second[key]==item[key]
    files={}
    for kind,path,data in [('source',sourcepath,source),('object',objectpath,obj),('receipt',D/f'target-{i}.json',receipt_bytes)]:
        files[kind]={'local_path':str(path),'bytes':len(data),'sha256':H(data),'git_blob':hashlib.sha1(('blob '+str(len(data))+'\0').encode()+data).hexdigest()}
    accepted.append(dict(item,actual_files=files))
manifest=json.loads((D/'artifact_files.json').read_bytes())
assert sum(p.endswith('.olean') for p in manifest)==262 and len(manifest)==617
failed=plan['target_order'][1];failure=master['targets'][failed]
assert failure['status']=='failed' and failure['build']['exit_code']==-9 and not failure['build']['wall_timeout']
assert (D/'strict-build-1.log').read_bytes()==b'' and len(master['blocked_targets'])==5
assert not any('TenClosingProfile.olean' in p for p in manifest)
record={'schema':'p196.root.closing15.actual-prefix-acceptance.v1','status':'ACCEPTED_ONE_COMPLETE_STRICT_TARGET_ORIGINAL_BATCH_FAILED','scope':'Original eight-cell positive304*k returns. No decimal196 entry theorem or arbitrary-cap verdict.','full_increment':{'path':str(B/'recovered_after_checkpoint16/strict_increment_native_closing15.json'),'sha256':H(raw),'bytes':len(raw),'records':345,'durable_archive':'libfile_6c698d3ebb448191b00e4997647b334b','archive_version':0},'portable_subset':{'blob':'01463dc11b8a312df9e0627f283fc63e881778fb','sha256':H(cr),'bytes':len(cr),'records':20,'full_increment_replacement':False},'primary_binding':{'blob':'a553a270da89bc77cbea991c59e5c5efca0b1efe','sha256':H(pr),'bytes':len(pr)},'secondary_binding':{'blob':'08af69038ed7f89dc049bb0e7ba24011f90c0494','sha256':H(sr),'bytes':len(sr)},'root_checks':{'all345_records_match_both_reviews':True,'all20_portable_records_exact_subset':True,'all261_inputs_match_prior283_registry':True,'original_source_object_receipt_triple_matches':True,'all3_original_stages_and_logs_bound':True,'all3_imported_endpoint_axiom_sets_standard':True,'exact262_output_object_inventory':True,'no_proof_or_query_reexecution':True},'accepted':accepted,'failed_target':failed,'failed_exit_code':-9,'failed_log_empty':True,'failed_cause':'UNKNOWN','blocked_targets':master['blocked_targets'],'global_before':{'mathematical_modules':119,'audited_symbols':290,'immutable_pairs':283},'global_after':{'mathematical_modules':120,'audited_symbols':293,'immutable_pairs':284},'p196_status':'UNRESOLVED'}
new_pairs=registry['pairs']+[{'module':x['module'],'source_sha256':x['source_sha256'],'object_sha256':x['object_sha256'],'provenance':['closing15_actual_complete_strict_prefix']} for x in verified]
assert len({(x['module'],x['source_sha256'],x['object_sha256']) for x in new_pairs})==284
registry['pairs']=sorted(new_pairs,key=lambda x:(x['module'],x['source_sha256'],x['object_sha256']));registry['count']=284
for name,data in [('ACCEPTED_PAIR_REGISTRY.json',registry),('CLOSING15_ROOT_ACCEPTANCE.json',record)]:
    with (R/name).open('x') as f:json.dump(data,f,indent=2,sort_keys=True);f.write('\n')
data=(R/'CLOSING15_ROOT_ACCEPTANCE.json').read_bytes()
print(json.dumps({'status':record['status'],'global_after':record['global_after'],'sha256':H(data),'git_blob':hashlib.sha1(('blob '+str(len(data))+'\0').encode()+data).hexdigest(),'actual_files':accepted[0]['actual_files']}))
