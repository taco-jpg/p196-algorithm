from pathlib import Path
import base64, hashlib, json, re, zlib
B=Path('/workspace/scratch/2fda1e9ac317');R=B/'restored_after_native05/root_checkpoint27'
D=B/'recovered_after_checkpoint16/native_closing17_attempt01'
C=B/'recovered_after_checkpoint16/construction_closing17/controls'
T=B/'cap_analysis/terminal_closing17'
H=lambda b:hashlib.sha256(b).hexdigest()
def j(p):return json.loads(Path(p).read_bytes())
def info(p):
    p=Path(p);b=p.read_bytes()
    return {'local_path':str(p),'bytes':len(b),'sha256':H(b),
        'git_blob':hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()}
raw=Path('/dev/shm/p196_closing17_artifact/strict_increment_native_closing17.json').read_bytes()
assert len(raw)==67507251 and H(raw)=='3996530e7ed2f44aa0f61e57136a2689603d72c9518cf45ca4467d9c4cdc78bb'
inc=json.loads(raw)
pr=(T/'CLOSING17_PRIMARY_TERMINAL_BINDING.json').read_bytes()
cr=(T/'CLOSING17_COMPLETE_PREFIX_PORTABLE.json').read_bytes()
assert H(pr)=='07924126be048ababcc5c066d5859d47dda8905967bcc393076c4d7be6895527'
assert H(cr)=='ce5d8f3ccb2406b5a435a356ac9d9c1f8955bfaafd155893f43697508204c188'
primary=json.loads(pr);compact=json.loads(cr)
assert len(inc['files'])==386 and len(compact['files'])==20
table=[]
for path,item in inc['files'].items():
    assert item['encoding']=='zlib-base64'
    data=zlib.decompress(base64.b64decode(item['body']))
    assert len(data)==item['bytes'] and H(data)==item['sha256']
    table.append({'path':path,'bytes':len(data),'sha256':H(data)})
    if path.startswith('controls/'):assert (C/path[9:]).read_bytes()==data
    if path.startswith('output/'):assert (D/path[7:]).read_bytes()==data
    if path in compact['files']:assert compact['files'][path]==item
assert sorted(table,key=lambda x:x['path'])==sorted(primary['packet_members'],key=lambda x:x['path'])
master=j(D/'strict-object-verification.json');plan=j(D/'native_plan.json')
assert H((D/'strict-object-verification.json').read_bytes())==primary['master_sha256']==inc['master_receipt_sha256']
assert master['status']=='failed' and not master['existing_modules_recompiled'] and not master['existing_modules_replayed']
assert master['census_or_solver_invocations']==0 and master['all_preflight_inputs_verified']
assert master['source_plan_sha256']==H((D/'native_plan.json').read_bytes())==inc['source_plan_sha256']
registry=j(B/'restored_after_native05/root_checkpoint26/ACCEPTED_PAIR_REGISTRY.json')
prior={(x['module'],x['source_sha256'],x['object_sha256']) for x in registry['pairs']}
assert registry['count']==len(prior)==286 and len(plan['modules'])==262
for name,p in plan['modules'].items():
    assert (name,p['source_sha256'],p['object_sha256']) in prior
    for kind in ('source','object'):
        path=D/'payload'/p[kind]
        assert path.is_file() and not path.stat().st_mode&0o222
        assert H(path.read_bytes())==p[kind+'_sha256']
verified=inc['verified_modules']
assert len(verified)==1 and sum(len(x['endpoints']) for x in verified)==3
assert verified==compact['verified_modules']
assert len(primary['accepted'])==1
for key in ('module','source_sha256','object_sha256','receipt_sha256','endpoints','axioms'):assert verified[0][key]==primary['accepted'][0][key]
assert [x['module'] for x in verified]==master['completed_targets']==inc['completed_targets']
allowed={'propext','Classical.choice','Quot.sound'};accepted=[]
for i,v in enumerate(verified):
    name=v['module'];receipt=j(D/f'target-{i}.json')
    assert receipt==master['targets'][name] and receipt['status']=='passed' and receipt['stage']=='complete'
    assert H((D/f'target-{i}.json').read_bytes())==v['receipt_sha256']
    assert receipt['source_sha256']==plan['targets'][name]['source_sha256']==v['source_sha256']
    assert receipt['object_sha256']==v['object_sha256'] and receipt['axioms']==v['axioms']
    assert set(receipt['axioms'])==set(v['endpoints'])
    for a in receipt['axioms'].values():assert set(a)<=allowed
    for flag in ('object_unchanged_after_replay','source_unchanged','object_unchanged','strict_object_and_replayed_object_identical'):
        assert receipt[flag] is True
    for key in ('build','replay','endpoint_audit'):
        stage=receipt[key]
        assert stage in master['actions'] and stage['status']=='passed' and stage['exit_code']==0 and not stage['wall_timeout']
        assert stage['cpu_affinity']==[0] and stage['LEAN_NUM_THREADS']=='1'
        assert stage['cpu_limit_seconds']==1200 and stage['wall_limit_seconds']==1210 and stage['address_space_limit_bytes']==8589934592
        log=(D/Path(stage['log']).name).read_bytes();assert H(log)==stage['log_sha256']
        if key in ('build','endpoint_audit'):
            parsed={n:[a.strip() for a in vals.split(',') if a.strip()] for n,vals in re.findall(r"'([^']+)' depends on axioms:\s*\[(.*?)\]",log.decode(),re.S)}
            assert parsed==v['axioms']
    assert not any(p[0]==name for p in prior)
    origin={'source':D/'payload'/plan['targets'][name]['source'],
        'object':D/'payload'/plan['targets'][name]['object'],'receipt':D/f'target-{i}.json'}
    files={}
    for kind,source in origin.items():
        data=source.read_bytes();assert H(data)==v[kind+'_sha256']
        dest=R/'closing17_verified_files'/name.replace('.','_')/({'source':'source.lean','object':'object.olean','receipt':'receipt.json'}[kind])
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open('xb') as f:f.write(data)
        dest.chmod(0o444);assert dest.read_bytes()==data
        files[kind]=info(dest)
    accepted.append(dict(v,actual_files=files))
manifest=j(D/'artifact_files.json');assert len(manifest)==631
for rel,wanted in manifest.items():assert H((D/rel).read_bytes())==wanted
objects={p.relative_to(D/'payload').as_posix() for p in (D/'payload/lib').rglob('*.olean')}
expected={v['object'] for v in plan['modules'].values()}|{plan['targets'][v['module']]['object'] for v in verified}
assert objects==expected and len(objects)==263
failure=master['targets'][plan['target_order'][1]]
assert failure['status']=='failed' and failure['build']['exit_code']==1 and not failure['build']['wall_timeout']
assert H((D/'strict-build-1.log').read_bytes())=='f8a9efedcd8a3910f7253a4a91706f8d5632496433b1eb629a8c67d4725e958e'
assert len(master['blocked_targets'])==4 and len(master['actions'])==4
record={'schema':'p196.root.closing17.actual-data-check.v1','status':'PASS_ONE_ORIGINAL_COMPLETE_TARGET_SECONDARY_BINDING_PENDING',
    'primary_blob':'fee9df58de77519bd024f9b649b90d9f6f58b2f6','primary_sha256':H(pr),
    'compact_blob':'2b94bbf89d523baeb84b7bb552cdb2c8cc69bb7a','compact_sha256':H(cr),
    'full_increment':{'sha256':H(raw),'bytes':len(raw),'records':386,'library_artifact':'libfile_b022c55ab7688191ae40c7788bfddf5a'},
    'root_checks':{'all386_increment_records_redecoded_and_matched':True,'all20_portable_records_exact_subset':True,
        'all262_input_pairs_match_prior286_registry':True,'all524_original_payload_files_rehashed':True,
        'all3_original_stages_and_axiom_logs_bound':True,'all631_actual_manifest_entries_rehashed':True,
        'exact263_object_inventory':True,'new_triples_copied_byte_exact_readonly_to_workspace':True,'proof_execution':False},
    'accepted_candidates':accepted,'failed_target':plan['target_order'][1],'blocked_targets':master['blocked_targets'],
    'delta':{'mathematical_modules':1,'audited_symbols':3,'immutable_pairs':1},'p196_status':'UNRESOLVED'}
with (R/'CLOSING17_ROOT_DATA_CHECKS.json').open('x') as f:json.dump(record,f,indent=2);f.write('\n')
print(json.dumps({'status':record['status'],'delta':record['delta'],'root_checks':record['root_checks']}))
