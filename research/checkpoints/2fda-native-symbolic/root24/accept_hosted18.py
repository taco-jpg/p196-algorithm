from pathlib import Path
import base64, hashlib, json, zlib

B=Path('/workspace/scratch/2fda1e9ac317')
D=B/'recovered_after_checkpoint16/hosted18_terminal'
R=B/'restored_after_native05/root_checkpoint24'
H=lambda x:hashlib.sha256(x).hexdigest()
raw=(D/'strict_increment_hosted18.json').read_bytes()
assert len(raw)==131653816 and H(raw)=='9e67d810fd6af379e92c66175ed312394a35c959c5b997183aab741364a8ff1c'
increment=json.loads(raw)
pr=(D/'HOSTED18_PRIMARY_TERMINAL_BINDING.json').read_bytes()
sr=(B/'cap_analysis/reviews/HOSTED18_SECONDARY_TERMINAL_BINDING.json').read_bytes()
cr=(D/'HOSTED18_COMPLETE_PREFIX_PORTABLE.json').read_bytes()
assert H(pr)=='792e09693be50b604826199c3ca38cb70bf6d0ac8089822e654659803cd4cac7'
assert H(sr)=='924eeb19fa9973231b483a747c907fdd5842186addc7a9883e725a4a039e0306'
assert H(cr)=='1eba5537b933a295a514280de11f170db603af4b10d729c95805f8eb97e326fa'
primary=json.loads(pr);secondary=json.loads(sr);compact=json.loads(cr)
assert len(increment['files'])==424 and len(compact['files'])==75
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
master=json.loads((D/'report/gate/strict-object-verification.json').read_bytes())
assert original['output/strict-object-verification.json']==(D/'report/gate/strict-object-verification.json').read_bytes()
assert master['status']=='failed' and not master['existing_modules_recompiled'] and not master['existing_modules_replayed']
assert master['census_or_solver_invocations']==0
verified=increment['verified_modules']
assert len(verified)==6 and sum(len(v['endpoints']) for v in verified)==13
assert verified==primary['verified_modules']==compact['verified_modules']
assert [v['module'] for v in verified]==master['completed_targets']==increment['completed_targets']
plan=json.loads((D/'report/gate/native_plan.json').read_bytes())
registry_path=R/'ACCEPTED_PAIR_REGISTRY.json';registry_raw=registry_path.read_bytes();registry=json.loads(registry_raw)
assert registry['count']==len(registry['pairs'])==277
prior={(v['module'],v['source_sha256'],v['object_sha256']) for v in registry['pairs']}
assert len(prior)==277 and len(plan['modules'])==264
assert all((m,p['source_sha256'],p['object_sha256']) in prior for m,p in plan['modules'].items())
allowed={'propext','Classical.choice','Quot.sound'}
accepted=[]
for i,item in enumerate(verified):
    module=item['module'];assert not any(p[0]==module for p in prior)
    report_root=D/'report/new-proofs'/module.replace('.','_')
    receipt_bytes=(D/f'report/gate/target-{i}.json').read_bytes()
    receipt=json.loads(receipt_bytes)
    assert receipt==master['targets'][module] and receipt['status']=='passed' and receipt['stage']=='complete'
    assert receipt_bytes==original[f'output/target-{i}.json']==(report_root/'receipt.json').read_bytes()
    assert H(receipt_bytes)==item['receipt_sha256']
    source=(report_root/'source.lean').read_bytes();obj=(report_root/'object.olean').read_bytes()
    source_path='output/payload/sources/'+module.replace('.','/')+'.lean'
    object_path='output/payload/lib/'+module.replace('.','/')+'.olean'
    assert source==original[source_path] and obj==original[object_path]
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
        log_name=Path(stage['log']).name
        log=(D/'report/gate'/log_name).read_bytes()
        assert H(log)==stage['log_sha256'] and log==original['output/'+log_name]
    second=next(v for v in secondary['accepted'] if v['module']==module)
    for key in ('source_sha256','object_sha256','receipt_sha256','endpoints','axioms'):assert second[key]==item[key]
    files={}
    for kind,path,data in [('source',report_root/'source.lean',source),('object',report_root/'object.olean',obj),('receipt',report_root/'receipt.json',receipt_bytes)]:
        files[kind]={'local_path':str(path),'bytes':len(data),'sha256':H(data),'git_blob':hashlib.sha1(('blob '+str(len(data))+'\0').encode()+data).hexdigest()}
    accepted.append(dict(item,actual_files=files))
manifest=json.loads((D/'report/gate/artifact_files.json').read_bytes())
assert sum(p.endswith('.olean') for p in manifest)==270
assert len(manifest)==666
assert master['targets'][plan['target_order'][6]]['status']!='passed'
assert len(master['blocked_targets'])==14
assert not any('SeventeenRefinedPredecessors.olean' in p for p in manifest)
publication=json.loads((D/'HOSTED18_RECOVERED_PUBLICATION.json').read_bytes())
assert publication['status']=='PUBLISHED_EXACT_BRANCH_READBACK' and publication['commit']=='1f9e9952749b149b896653e2d0d5f0b1066cdb51'
recovery_manifest=json.loads((D/'recovery_publication/evidence_chunks/manifest.json').read_bytes())
assert recovery_manifest['raw_sha256']==H(raw) and recovery_manifest['raw_bytes']==len(raw)
record={'schema':'p196.root.hosted18.actual-prefix-acceptance.v1','status':'ACCEPTED_SIX_COMPLETE_STRICT_TARGETS_ORIGINAL_BATCH_FAILED','scope':'Original eight-cell positive304*k returns. No decimal196 entry theorem or arbitrary-cap verdict.','origin':{'run_id':51694970209,'attempt':1,'source_commit':'8fb0cfb5312ecea2128ecd54d71bb390dd1c848d','recovered_report_commit':publication['commit'],'original_git_push_failed':True},'full_increment':{'path':str(D/'strict_increment_hosted18.json'),'sha256':H(raw),'bytes':len(raw),'records':424,'public_representation':'16 ordered lossless gzip chunks plus reconstruction manifest and script'},'portable_subset':{'blob':'11742081121273fa6310883fbdf33f537132050d','sha256':H(cr),'bytes':len(cr),'records':75,'full_increment_replacement':False},'primary_binding':{'blob':'01610a6404f63439b69bc594cc353d59a2d0bd5c','sha256':H(pr),'bytes':len(pr)},'secondary_binding':{'blob':'a8837854757dc57d402e44c499f3349cfdfe7f59','sha256':H(sr),'bytes':len(sr)},'root_checks':{'all424_records_match_both_reviews':True,'all75_portable_records_exact_subset':True,'all264_inputs_match_prior277_registry':True,'all_six_original_source_object_receipt_triples_match':True,'all18_original_stages_and_logs_bound':True,'all13_imported_endpoint_axiom_sets_standard':True,'exact270_output_object_inventory':True,'public_recovered_manifest_bound':True,'no_proof_or_query_reexecution':True,'retired_zip_not_rehashed_by_root_merge':True},'accepted':accepted,'failed_target':plan['target_order'][6],'blocked_targets':master['blocked_targets'],'global_before':{'mathematical_modules':113,'audited_symbols':277,'immutable_pairs':277},'global_after':{'mathematical_modules':119,'audited_symbols':290,'immutable_pairs':283},'p196_status':'UNRESOLVED'}
new_pairs=registry['pairs']+[{'module':x['module'],'source_sha256':x['source_sha256'],'object_sha256':x['object_sha256'],'provenance':['hosted18_actual_complete_strict_prefix']} for x in verified]
assert len({(x['module'],x['source_sha256'],x['object_sha256']) for x in new_pairs})==283
with (R/'ACCEPTED_PAIR_REGISTRY_BEFORE_HOSTED18.json').open('x') as f:f.write(registry_raw.decode())
registry['pairs']=sorted(new_pairs,key=lambda x:(x['module'],x['source_sha256'],x['object_sha256']));registry['count']=283
registry_path.write_text(json.dumps(registry,indent=2,sort_keys=True)+'\n')
body=json.dumps(record,indent=2,sort_keys=True)+'\n'
with (R/'HOSTED18_ROOT_ACCEPTANCE.json').open('x') as f:f.write(body)
data=body.encode();print(json.dumps({'acceptance':record,'body':body,'sha256':H(data),'git_blob':hashlib.sha1(('blob '+str(len(data))+'\0').encode()+data).hexdigest()}))
