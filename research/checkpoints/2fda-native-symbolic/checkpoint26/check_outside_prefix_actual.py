from pathlib import Path
import base64, hashlib, json, re, zlib

B = Path('/workspace/scratch/2fda1e9ac317')
D = B/'recovered_after_checkpoint16/native_outside01_prefix_attempt01'
T = B/'recovered_after_checkpoint16/orbit_outside01_prefix_terminal'
C = B/'recovered_after_checkpoint16/root_outside01'
R = B/'restored_after_native05/root_checkpoint26'
H = lambda d: hashlib.sha256(d).hexdigest()
def load(path):
    return json.loads(Path(path).read_bytes())
def info(path):
    path=Path(path);data=path.read_bytes()
    return {'local_path':str(path),'bytes':len(data),'sha256':H(data),
            'git_blob':hashlib.sha1(('blob '+str(len(data))+'\0').encode()+data).hexdigest()}

primaryraw=(T/'OUTSIDE01_PREFIX_PRIMARY_TERMINAL_BINDING.json').read_bytes()
compactraw=(T/'OUTSIDE01_PREFIX_COMPLETE_EVIDENCE.json').read_bytes()
assert H(primaryraw)=='1571efca53bfd5c7cfb0ef11183a78f314c563815fc38810e3efd86042778cca'
assert H(compactraw)=='c8bac0fda57fa0049ba80f7c6b009e54b819a49b395a02486ee0593b2809a684'
primary=json.loads(primaryraw);compact=json.loads(compactraw)
assert len(compact['files'])==33
decoded={}
for rel,f in compact['files'].items():
    assert f['encoding']=='zlib-base64'
    raw=zlib.decompress(base64.b64decode(f['body']))
    assert H(raw)==f['sha256'] and len(raw)==f['bytes'];decoded[rel]=raw
    if rel.startswith('gate/'):path=D/rel[5:]
    elif rel.startswith('payload/'):path=D/rel
    elif rel.startswith('controls/'):path=C/rel[9:]
    elif rel.startswith('independent_reviews/'):path=B/'construction/reviews'/rel.split('/')[-1]
    elif rel.startswith('derived/'):path=T/rel.split('/')[-1]
    else:raise AssertionError(rel)
    assert path.read_bytes()==raw

master=load(D/'strict-object-verification.json')
plan=load(C/'plans/prefix.json')
registry=load(B/'restored_after_native05/root_checkpoint25/ACCEPTED_PAIR_REGISTRY.json')
assert master['status']=='passed' and len(master['actions'])==6
assert not master['existing_modules_recompiled'] and not master['existing_modules_replayed']
assert master['census_or_solver_invocations']==0
assert master['all_preflight_inputs_verified'] and master['all_input_bytes_unchanged']
assert master['strict_objects_and_replayed_objects_identical']
assert master['completed_targets']==plan['target_order']==[x['module'] for x in primary['completed_modules']]
assert master['source_plan_sha256']==H((C/'plans/prefix.json').read_bytes())
prior={(x['module'],x['source_sha256'],x['object_sha256']) for x in registry['pairs']}
assert registry['count']==len(prior)==284
assert {(m,p['source_sha256'],p['object_sha256']) for m,p in plan['modules'].items()}==prior
for name,p in plan['modules'].items():
    for kind in ('source','object'):
        original=Path(p[kind+'_input_path']);copy=D/'payload'/p[kind]
        assert original.samefile(copy) and not original.stat().st_mode&0o222
        assert H(original.read_bytes())==H(copy.read_bytes())==p[kind+'_sha256']

allowed={'propext','Classical.choice','Quot.sound'}
accepted=[]
for i,v in enumerate(primary['completed_modules']):
    m=v['module'];receipt=load(D/f'target-{i}.json')
    assert receipt==master['targets'][m] and receipt['status']=='passed' and receipt['stage']=='complete'
    assert receipt['source_sha256']==plan['targets'][m]['source_sha256']==v['source_sha256']
    assert receipt['object_sha256']==v['object_sha256']
    assert receipt['axioms']==v['axioms'] and set(v['endpoints'])==set(v['axioms'])
    for axioms in v['axioms'].values():assert set(axioms)<=allowed
    for key in ('object_unchanged_after_replay','source_unchanged','object_unchanged','strict_object_and_replayed_object_identical'):
        assert receipt[key] is True
    for key in ('build','replay','endpoint_audit'):
        action=receipt[key]
        assert action in master['actions'] and action['status']=='passed' and action['exit_code']==0 and not action['wall_timeout']
        assert action['cpu_affinity']==[0] and action['LEAN_NUM_THREADS']=='1'
        assert action['cpu_limit_seconds']==1200 and action['wall_limit_seconds']==1210 and action['address_space_limit_bytes']==8589934592
        log=D/Path(action['log']).name;raw=log.read_bytes();assert H(raw)==action['log_sha256']
        if key in ('build','endpoint_audit'):
            parsed={name:[a.strip() for a in vals.split(',') if a.strip()] for name,vals in re.findall(r"'([^']+)' depends on axioms:\s*\[(.*?)\]",raw.decode(),re.S)}
            assert parsed==v['axioms']
    files={kind:info(v[kind]['path']) for kind in ('source','object','receipt')}
    for kind in files:assert files[kind]['sha256']==v[kind+'_sha256']
    assert not any(x[0]==m for x in prior)
    accepted.append({'module':m,'source_sha256':v['source_sha256'],'object_sha256':v['object_sha256'],
        'receipt_sha256':v['receipt_sha256'],'endpoints':v['endpoints'],'axioms':v['axioms'],'actual_files':files})

manifest=load(D/'artifact_files.json');assert len(manifest)==589
for rel,wanted in manifest.items():assert H((D/rel).read_bytes())==wanted
objects={p.relative_to(D/'payload').as_posix() for p in (D/'payload/lib').rglob('*.olean')}
expected={v['object'] for v in plan['modules'].values()}|{v['object'] for v in plan['targets'].values()}
assert objects==expected and len(objects)==286
record={'schema':'p196.root.outside01.prefix.data-check.v1','status':'PASS_ORIGINAL_TWO_COMPLETE_TARGETS_SECONDARY_BINDING_PENDING',
    'primary_blob':'b24c5efc07a51eddc45438b1bc80c2e0f27bab78','primary_sha256':H(primaryraw),
    'compact_blob':'98a26f2d2957599499089aa3a91bc33618bade44','compact_sha256':H(compactraw),
    'root_checks':{'all33_compact_records_match_actual_files':True,'all589_original_manifest_entries_rehashed':True,
        'all284_input_pairs_match_prior_registry':True,'all568_readonly_input_files_rehashed':True,
        'all6_original_stages_and_logs_bound':True,'all5_imported_endpoint_axiom_sets_standard':True,
        'exact286_object_inventory':True,'proof_reexecution':False},
    'accepted_candidates':accepted,'delta':{'mathematical_modules':2,'audited_symbols':5,'immutable_pairs':2},
    'p196_status':'UNRESOLVED','scope':'Original eight-cell positive304*k returns; no decimal196 entry or arbitrary-cap verdict.'}
with (R/'OUTSIDE01_PREFIX_ROOT_DATA_CHECKS.json').open('x') as f:json.dump(record,f,indent=2);f.write('\n')
print(json.dumps({'status':record['status'],'candidates':[a['module'] for a in accepted],'checks':record['root_checks']}))
