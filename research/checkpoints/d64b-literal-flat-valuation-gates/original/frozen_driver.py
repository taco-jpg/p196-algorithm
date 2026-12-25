"""Search only the reviewed exact pair174 sibling, using the frozen original model.

The eight ownership assignments remain outside the local trail. All ordinary
model, carry, row, scope and proof guards come from the unchanged parent model.
No pending1730 theorem is used. A parent ownership gate is required to execute.
"""
from pathlib import Path
from collections import Counter
import argparse,gzip,hashlib,importlib.util,json,os,pickle,resource,signal,time,fcntl

ROOT=Path('/workspace/scratch/d64b00a14a2d')
HERE=ROOT/'head17/pair174_fork'
PREDICATE=[[62,1],[0,17],[61,5],[59,5],[58,10],[57,14],[56,9],[1,4]]
RUNTIME=ROOT/'head17/continue_head17_strong.py'
RUNTIME_SHA='7a93fdb442790098f38aaf83e8cb232968d642c83761ccae4e034ff8951fc64a'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def atomic_bytes(path,data):
    temp=path.with_suffix(path.suffix+'.next')
    with temp.open('wb') as stream:
        stream.write(data);stream.flush();os.fsync(stream.fileno())
    temp.replace(path)
    directory=os.open(path.parent,os.O_RDONLY|os.O_DIRECTORY)
    try:os.fsync(directory)
    finally:os.close(directory)

def write(path,obj):
    atomic_bytes(path,(json.dumps(obj,indent=2)+'\n').encode('utf-8'))

FROZEN_JOURNAL_SHA='8d31bc1efa172d66235fd79f29c55141dbbfd4fdc295a00097bfd62d0013f094'
FROZEN_JOURNAL=HERE/'continue_pair174_fresh_host_journal.py'
PREVIOUS_DRIVER=HERE/'continue_pair174_published_prefixes.py'
PREVIOUS_DRIVER_SHA='dbd330591186211d67b378031e4b60d1f40de79fc355e9039c16c022f3458b91'
PREVIOUS_BUNDLE_SHA='37f98ae4c2fb6753eac89d72429da09259526bace67daffdf90dbc33ae716d85'
PREVIOUS_REVIEW_SHA='c5c737cfabf54423537da95335a7504662c7af28a43c47edfac7df719c7df63f'
EMPTY_LEDGER_SHA='e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'

WHOLE_NEW_FOURTHS=(14,15,16,17,18)
IMMEDIATE_PREVIOUS_DRIVER=HERE/'continue_pair174_published_prefixes_v2.py'
IMMEDIATE_PREVIOUS_DRIVER_SHA='8e559b8f60e9245192ecfa0bad5c98192120c37be76b59d6f060ebcacdfda50d'
IMMEDIATE_PREVIOUS_BUNDLE_SHA='ee2d157c9b0b0e6eff549685dfa927bbee1a57d33289905ebba76d3a61bfae62'
IMMEDIATE_PREVIOUS_REVIEW_SHA='b90814ef2ddf92ad858e1438eb22b962d1344f9253469e26edb50d3d5a67e62e'

V3_DRIVER=HERE/'continue_pair174_published_prefixes_v3.py'
V3_DRIVER_SHA='da75b5b3ca447b5c3318f8727f74fdda8a65a44797ddff1de18ccc9a23ff233a'
V3_BUNDLE_SHA='5669b82554090ffd309328378cfe1adc776f46b939b4fb893b419b64e48a567b'
V3_REVIEW_SHA='df46d98b234f91362d31cee853fe79aaebae07e09886a3e28d7837c8c1ae13aa'
GUARD_HELPER=ROOT/'carry_invariant/published_prefix_driver_v4/published_prefix_guard.py'
GUARD_HELPER_SHA='01002729d82df1a8ca80b8dfa032638f89cd2b655cde9e8c334ef3b76c609df0'

def restore_published_skip_history(saved,source_hash,initial,current_bundle_sha,runner_sha,integration_sha):
    """Verify immutable old ledgers and describe the v3-to-v4 metadata upgrade."""
    history=saved['proved_prefix_skip_history']
    previous=saved['proved_prefix_skip_binding']
    assert sha(previous['bundle_path'])==previous['bundle_sha256']
    legacy=saved['proved_prefix_skip_v1_compatibility']
    assert legacy['status']=='EMPTY_V1_LEDGER_PRESERVED'
    assert legacy['previous_bundle_sha256']==PREVIOUS_BUNDLE_SHA
    assert legacy['previous_runner_sha256']==PREVIOUS_DRIVER_SHA
    assert legacy['previous_review_sha256']==PREVIOUS_REVIEW_SHA
    assert legacy['retained_v1_skip_count']==0
    assert current_bundle_sha not in (PREVIOUS_BUNDLE_SHA,V3_BUNDLE_SHA)
    if previous['bundle_sha256']==V3_BUNDLE_SHA:
        assert previous['runner_source_sha256']==V3_DRIVER_SHA
        assert previous['integration_review_sha256']==V3_REVIEW_SHA
        v3={'status':'V3_LEDGER_PRESERVED','previous_bundle_sha256':V3_BUNDLE_SHA,
            'previous_runner_sha256':V3_DRIVER_SHA,'previous_review_sha256':V3_REVIEW_SHA,
            'migration_input_state_sha256':source_hash,'migration_input_decisions':initial,
            'retained_v3_history_entries':sum(r['proof_bundle_sha256']==V3_BUNDLE_SHA for r in history),
            'retained_v3_skip_count':saved['proved_prefix_skip_count']}
    else:
        assert previous['bundle_sha256']==current_bundle_sha
        assert previous['runner_source_sha256']==runner_sha
        assert previous['integration_review_sha256']==integration_sha
        v3=saved['proved_prefix_skip_v3_compatibility']
    assert v3['status']=='V3_LEDGER_PRESERVED'
    assert v3['previous_bundle_sha256']==V3_BUNDLE_SHA
    assert v3['previous_runner_sha256']==V3_DRIVER_SHA
    assert v3['previous_review_sha256']==V3_REVIEW_SHA
    count=0;v3_count=0;seen=set()
    for run in history:
        ledger=Path(run['directory'])/'certified_prefix_skips.jsonl'
        raw=ledger.read_bytes()
        assert hashlib.sha256(raw).hexdigest()==run['ledger_sha256']
        binding=run['proof_bundle_sha256']
        assert binding in (PREVIOUS_BUNDLE_SHA,V3_BUNDLE_SHA,current_bundle_sha)
        if binding==PREVIOUS_BUNDLE_SHA:
            assert run['ledger_sha256']==EMPTY_LEDGER_SHA and raw==b''
        for line in raw.decode().splitlines():
            event=json.loads(line);count+=1
            assert event['skip_number']==count and event['original_queries']==0
            assert event['status']=='LEAN_CERTIFIED_BRANCH_SKIPPED'
            assert event['proof_bundle_sha256']==binding
            assert event['candidate_assignment_path'][:len(PREDICATE)]==PREDICATE
            key=json.dumps(event['candidate_assignment_path'],separators=(',',':'))
            assert key not in seen;seen.add(key)
            if binding==V3_BUNDLE_SHA:v3_count+=1
    assert count==saved['proved_prefix_skip_count']
    assert sum(r['proof_bundle_sha256']==PREVIOUS_BUNDLE_SHA for r in history)==legacy['retained_v1_history_entries']
    assert sum(r['proof_bundle_sha256']==V3_BUNDLE_SHA for r in history)==v3['retained_v3_history_entries']
    assert v3_count==v3['retained_v3_skip_count']
    return history,count,seen,legacy,v3

def load_multi_source_prefix_proof(item):
    n=item['prefix'][3]
    assert n in WHOLE_NEW_FOURTHS and item['prefix']==[17,4,13,n]
    ns=f'N228RootPrefix17413{n}';endpoint=f'{ns}.first228_no_prefix17413{n}'
    assert item['endpoint']==endpoint and item['arbitrary_finite_tail'] is True
    assert item['independent_original_roots']==[0,76,152]
    files=item['files'];source_files=item['module_sources']
    assert len(set(source_files.values()))==len(source_files)
    assert set(files)==set(source_files.values())|{'registry','gate','source_review','actual_review',
        'source_manifest','frozen_manifest','publication_receipt'}
    bodies={}
    for name,entry in files.items():
        raw=Path(entry['path']).read_bytes()
        assert len(raw)==entry['bytes'] and hashlib.sha256(raw).hexdigest()==entry['sha256']
        bodies[name]=raw
    gate=json.loads(bodies['gate']);manifest=json.loads(bodies['source_manifest'])
    assert gate['status']=='PASS_EXACT_REMOTE_CANONICAL_BUILD_REPLAY_AND_AXIOMS'
    assert gate['source_commit']==item['source_commit']
    assert gate['toolchain']=='leanprover/lean4:v4.19.0'
    assert gate['source_closure_manifest']['sha256']==files['source_manifest']['sha256']
    assert gate['fresh_official_replays']==item['expected_counts']['selected']
    assert gate['accepted_unchanged_official_replays']==0
    assert gate['endpoints_audited']==item['expected_counts']['audits']
    assert gate['closure_source_byte_bindings_checked']==item['expected_counts']['closure']
    assert len(source_files)==gate['fresh_official_replays']
    assert set(source_files)==set(gate['modules'])==set(manifest['new_modules'])
    assert len(manifest['modules'])==gate['closure_source_byte_bindings_checked']
    for module,key in source_files.items():
        assert files[key]['sha256']==gate['modules'][module]['source_sha256']==manifest['modules'][module]['sha256']
    registry=json.loads(bodies['registry'])
    assert set(registry)=={ns}
    entry=registry[ns]
    assert gate['projects'][ns]['registry']['sha256']==files['registry']['sha256']
    assert entry['endpoints']==gate['projects'][ns]['audit']['requested']
    assert entry['endpoint_modules']==gate['projects'][ns]['endpoint_modules']
    assert entry['endpoint_modules'][endpoint]==gate['endpoint_modules'][endpoint]==f'P196.{ns}.Basic'
    axioms=gate['projects'][ns]['audit']['observed_axioms'][endpoint]
    assert set(axioms)==set(item['endpoint_axioms'])
    assert set(axioms)<={'propext','Quot.sound','Classical.choice'}
    for name in ('source_review','actual_review'):
        assert json.loads(bodies[name])['status'].startswith('PASS')
    frozen=json.loads(bodies['frozen_manifest']);receipt=json.loads(bodies['publication_receipt'])
    assert frozen['source_commit']==item['source_commit']
    assert receipt['frozen_manifest']['sha256']==files['frozen_manifest']['sha256']
    if n in (14,18):
        assert frozen['schema']=='p196-frozen-whole-prefix-publication-v1'
        assert frozen['status']=='PASS_CHECKED_SOURCES_REMOTE_CANONICAL_AND_INDEPENDENT_ARTIFACT_REVIEW'
        assert frozen['prefix']==item['prefix'] and frozen['roots']==[0,76,152]
        assert frozen['endpoint']==endpoint
        rows=frozen['modules'];frozen_registry=next(iter(frozen['registry_fragments'].values()))
        assert len(frozen['registry_fragments'])==1
        fg=frozen['gate'];fs=frozen['reviews']['source'];fa=frozen['reviews']['actual_artifact']
        fm=frozen['source_closure_manifest']
        assert receipt['status']=='PASS_EXACT_FULL_SOURCE_AND_REGISTRY_READBACK'
        assert receipt['prefix']==item['prefix'] and receipt['roots']==[0,76,152]
        assert receipt['endpoint']==endpoint and receipt['source_commit']==item['source_commit']
        assert receipt['full_source_files']==len(source_files) and receipt['registry_files']==1
        rg=receipt['gate'];ra=receipt['independent_actual_review']
    elif n==15:
        assert frozen['schema']=='p196-remote-frozen-theorem-package-manifest-v1'
        assert frozen['status']=='PASS_CANONICAL_BUILD_FRESH_OFFICIAL_REPLAY_AXIOMS_AND_INDEPENDENT_ACTUAL_ARTIFACT_REVIEW'
        assert frozen['namespace']==ns and frozen['root_module']==f'P196.{ns}.Basic'
        assert frozen['endpoint']==endpoint
        rows=frozen['sources'];frozen_registry=frozen['registry']
        fg=frozen['canonical_gate'];fs=frozen['independent_semantic_review']
        fa=frozen['independent_actual_artifact_review'];fm=frozen['closure_manifest']
        assert receipt['status']=='PUBLISHED_EXACT_COMPLETE_SOURCE_AND_REGISTRY_READBACK'
        assert receipt['source_sha256']=={mod:files[key]['sha256'] for mod,key in source_files.items()}
        assert receipt['full_source_count']==len(source_files) and receipt['full_registry_count']==1
        assert receipt['exact_readback'] is True
        rg=receipt['canonical_gate'];ra=receipt['independent_actual_artifact_review']
    elif n in (16,17):
        assert frozen['schema']=='p196-remote-frozen-theorem-manifest-v1'
        assert frozen['status']=='FROZEN_FULLY_CHECKED_READY_FOR_PUBLICATION'
        rows=frozen['source_files'];frozen_registry=frozen['registry']
        fg=frozen['canonical_gate'];fs=frozen['independent_semantic_review']
        fa=frozen['independent_actual_artifact_review'];fm=frozen['source_closure_manifest']
        assert frozen['endpoint_modules'][endpoint]==f'P196.{ns}.Basic'
        assert receipt['status']=='PASS_EXACT_FULL_SOURCES_AND_REGISTRY_READBACK'
        assert receipt['source_files_sha256']=={mod:files[key]['sha256'] for mod,key in source_files.items()}
        assert receipt['registry_sha256']==files['registry']['sha256']
        rg=receipt['canonical_gate'];ra=receipt['independent_actual_review']
    else:
        raise AssertionError('Unrecognized whole-prefix publication schema')
    assert {row['module']:row['sha256'] for row in rows}=={mod:files[key]['sha256'] for mod,key in source_files.items()}
    assert len(rows)==len(source_files)
    assert frozen_registry['sha256']==files['registry']['sha256']
    assert fg['sha256']==rg['sha256']==files['gate']['sha256']
    assert fs['sha256']==files['source_review']['sha256']
    assert fa['sha256']==ra['sha256']==files['actual_review']['sha256']
    assert fm['sha256']==files['source_manifest']['sha256']
    return {'prefix':item['prefix'],'endpoint':endpoint,'source_commit':item['source_commit'],
        'gate_sha256':files['gate']['sha256'],'publication_receipt_sha256':files['publication_receipt']['sha256']}


def load_published_prefix_bundle(path,expected):
    assert sha(path)==expected
    bundle=json.loads(path.read_text())
    assert bundle['status']=='PASS_PUBLISHED_PREFIX_EXCLUSIONS'
    assert bundle['schema']=='p196-published-whole-prefix-skip-bundle-v3'
    previous=bundle['previous_version']
    assert set(previous)=={'driver','bundle','integration_review'}
    expected_old={'driver':PREVIOUS_DRIVER_SHA,'bundle':PREVIOUS_BUNDLE_SHA,'integration_review':PREVIOUS_REVIEW_SHA}
    previous_bodies={}
    for name,entry in previous.items():
        raw=Path(entry['path']).read_bytes()
        assert len(raw)==entry['bytes'] and hashlib.sha256(raw).hexdigest()==entry['sha256']==expected_old[name]
        previous_bodies[name]=raw
    assert Path(previous['driver']['path']).resolve()==PREVIOUS_DRIVER.resolve()
    old_bundle=json.loads(previous_bodies['bundle'])
    assert old_bundle['status']=='PASS_PUBLISHED_PREFIX_EXCLUSIONS'
    assert bundle['proofs'][:3]==old_bundle['proofs']
    immediate=bundle['immediate_previous_version']
    assert set(immediate)=={'driver','bundle','integration_review'}
    expected_immediate={'driver':IMMEDIATE_PREVIOUS_DRIVER_SHA,'bundle':IMMEDIATE_PREVIOUS_BUNDLE_SHA,
        'integration_review':IMMEDIATE_PREVIOUS_REVIEW_SHA}
    immediate_bodies={}
    for name,entry in immediate.items():
        raw=Path(entry['path']).read_bytes()
        assert len(raw)==entry['bytes'] and hashlib.sha256(raw).hexdigest()==entry['sha256']==expected_immediate[name]
        immediate_bodies[name]=raw
    assert Path(immediate['driver']['path']).resolve()==IMMEDIATE_PREVIOUS_DRIVER.resolve()
    immediate_bundle=json.loads(immediate_bodies['bundle'])
    assert immediate_bundle['schema']=='p196-published-whole-prefix-skip-bundle-v2'
    assert immediate_bundle['status']=='PASS_PUBLISHED_PREFIX_EXCLUSIONS'
    assert bundle['proofs'][:4]==immediate_bundle['proofs']
    immediate_review=json.loads(immediate_bodies['integration_review'])
    assert immediate_review['status'].startswith('PASS')
    assert immediate_review['runner_source_sha256']==IMMEDIATE_PREVIOUS_DRIVER_SHA
    assert immediate_review['prefix_skip_bundle_sha256']==IMMEDIATE_PREVIOUS_BUNDLE_SHA
    assert bundle['legacy_empty_ledger_sha256']==EMPTY_LEDGER_SHA
    old_review=json.loads(previous_bodies['integration_review'])
    assert old_review['status'].startswith('PASS') and old_review['runner_source_sha256']==PREVIOUS_DRIVER_SHA
    assert old_review['prefix_skip_bundle_sha256']==PREVIOUS_BUNDLE_SHA
    assert bundle['owner']=='/root' and bundle['predicate']==PREDICATE
    assert bundle['root_index']==0 and bundle['original_model_unchanged'] is True
    assert {tuple(p['prefix']) for p in bundle['proofs']}=={(17,4,13,n) for n in range(11,19)}|{(17,4,13,14,18)}
    assert len(bundle['proofs'])==9
    proofs={}
    for item in bundle['proofs']:
        if len(item['prefix'])==4 and item['prefix'][3] in WHOLE_NEW_FOURTHS:
            proofs[item['prefix'][3]]=load_multi_source_prefix_proof(item)
            continue
        n=item['prefix'][3];suffix='174131418' if n==14 else f'17413{n}'
        ns=f'N228RootPrefix{suffix}';endpoint=f'{ns}.first228_no_prefix{suffix}'
        assert item['endpoint']==endpoint and item['arbitrary_finite_tail'] is True
        assert item['independent_original_roots']==[0,76,152]
        files=item['files']
        assert set(files)=={'source','registry','gate','source_review','actual_review','frozen_manifest','publication_receipt'}
        bodies={}
        for name,entry in files.items():
            raw=Path(entry['path']).read_bytes()
            assert len(raw)==entry['bytes'] and hashlib.sha256(raw).hexdigest()==entry['sha256']
            bodies[name]=raw
        gate=json.loads(bodies['gate'])
        assert gate['status']=='PASS_EXACT_REMOTE_CANONICAL_BUILD_REPLAY_AND_AXIOMS'
        assert gate['source_commit']==item['source_commit']
        assert gate['fresh_official_replays']==1 and gate['accepted_unchanged_official_replays']==0
        assert gate['endpoints_audited']==4 and gate['toolchain']=='leanprover/lean4:v4.19.0'
        assert gate['modules'][f'P196.{ns}.Basic']['source_sha256']==files['source']['sha256']
        assert gate['projects'][ns]['registry']['sha256']==files['registry']['sha256']
        assert gate['endpoint_modules'][endpoint]==f'P196.{ns}.Basic'
        assert set(gate['projects'][ns]['audit']['observed_axioms'][endpoint])=={'propext','Quot.sound'}
        for name in ('source_review','actual_review'):
            assert json.loads(bodies[name])['status'].startswith('PASS')
        receipt=json.loads(bodies['publication_receipt'])
        if n==14:
            assert receipt['status']=='PASS_EXACT_FULL_SOURCE_AND_REGISTRY_READBACK'
            assert receipt['source_sha256']==files['source']['sha256']
            assert receipt['registry_sha256']==files['registry']['sha256']
            assert receipt['canonical_gate']['sha256']==files['gate']['sha256']
            assert receipt['independent_actual_review']['sha256']==files['actual_review']['sha256']
        else:
            assert receipt['status'] in ('PASS_EXACT_COMMENT_READBACK','PUBLISHED_EXACT_READBACK')
        assert receipt['frozen_manifest']['sha256']==files['frozen_manifest']['sha256']
        frozen=json.loads(bodies['frozen_manifest'])
        assert frozen['source']['sha256']==files['source']['sha256']
        assert frozen['registry']['sha256']==files['registry']['sha256']
        if n==14:
            assert frozen['schema']=='p196-remote-frozen-theorem-manifest-v1'
            assert frozen['module']==f'P196.{ns}.Basic' and frozen['endpoint']==endpoint
            assert frozen['source_commit']==item['source_commit']
            assert frozen['canonical_gate']['sha256']==files['gate']['sha256']
            assert frozen['independent_semantic_review']['sha256']==files['source_review']['sha256']
            assert frozen['independent_actual_artifact_review']['sha256']==files['actual_review']['sha256']
        else:
            assert frozen['independent_actual_review']['sha256']==files['actual_review']['sha256']
        if n==14:
            assert item['prefix']==[17,4,13,14,18]
        elif 'theorem_scope' in frozen:
            scope=frozen['theorem_scope']
            assert scope['root_prefix']==item['prefix'] and scope['arbitrary_finite_remaining_tail'] is True
            assert scope['independent_roots']==[0,76,152] and scope['extra_width_or_mass_assumptions'] is False
            assert frozen['raw_artifact_validation']['gate']['sha256']==files['gate']['sha256']
        else:
            scope=frozen['scope']
            assert scope['forbidden_prefix']==item['prefix'] and scope['arbitrary_tail'] is True
            assert scope['independent_original_roots']==[0,76,152] and scope['mass_entry_or_extra_width_assumption'] is False
            assert frozen['artifact_gate']['sha256']==files['gate']['sha256']
        proofs[n]={'prefix':item['prefix'],'endpoint':endpoint,'source_commit':item['source_commit'],
            'gate_sha256':files['gate']['sha256'],'publication_receipt_sha256':files['publication_receipt']['sha256']}
    assert set(proofs)==set(range(11,19))
    assert all(proofs[n]['prefix']==[17,4,13,n] for n in range(11,19))
    return bundle,proofs

def excluded_candidate_prefix(dom,root_vars,variable,value,proofs):
    masks=[(1<<value) if v==variable else dom[v] for v in root_vars[:4]]
    if masks[:3]!=[1<<17,1<<4,1<<13]:return None
    excluded=tuple(range(11,19));allowed=sum(1<<n for n in excluded)
    if masks[3]!=0 and not masks[3]&~allowed:
        return {'root0_prefix_masks':masks,'certificates':[proofs[n] for n in excluded if masks[3]&(1<<n)]}
    return None

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--fork-manifest-sha',required=True)
    ap.add_argument('--review',type=Path,required=True);ap.add_argument('--review-sha',required=True)
    ap.add_argument('--ownership-gate',type=Path,required=True);ap.add_argument('--ownership-gate-sha',required=True)
    ap.add_argument('--previous',type=Path);ap.add_argument('--state-sha')
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--seconds',type=float,default=120);ap.add_argument('--decisions',type=int,default=1000)
    ap.add_argument('--remote-prefix-gate-sha',required=True)
    ap.add_argument('--integration-review',type=Path,required=True);ap.add_argument('--integration-review-sha',required=True)
    ap.add_argument('--prefix-skip-bundle',type=Path,required=True);ap.add_argument('--prefix-skip-bundle-sha',required=True)
    args=ap.parse_args()
    assert args.previous is not None,'This driver only resumes an existing exact cursor'
    query_lock=(HERE/'FRESH_HOST_QUERY.lock').open('a+b')
    fcntl.flock(query_lock.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
    intent_path=HERE/'FRESH_HOST_QUERY_INTENT.json'
    if intent_path.exists():
        previous_intent=json.loads(intent_path.read_text())
        assert previous_intent['status']=='COMPLETED_RECORDED','Resolve the pending exact query before any resume'
    os.chdir(ROOT);os.sched_setaffinity(0,{5})
    resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(max(300,int(args.seconds*3)),)*2)
    started=time.monotonic();manifest_path=HERE/'manifest.json'
    assert sha(manifest_path)==args.fork_manifest_sha
    manifest=json.loads(manifest_path.read_text())
    assert manifest['status']=='PREPARED_EXACT_FORK_NO_PROPAGATION_OR_QUERY'
    assert manifest['owner']=='/root' and manifest['predicate']==PREDICATE
    assert manifest['pending1730_not_used'] and manifest['propagation_or_query_calls']==0
    assert sha(RUNTIME)==RUNTIME_SHA==manifest['runtime_sha256']
    assert sha(manifest['parent_cursor'])==manifest['parent_cursor_sha256']
    assert sha(manifest['parent_input_manifest'])==manifest['parent_input_manifest_sha256']
    assert sha(manifest['reservation'])==manifest['reservation_sha256']
    for path,h in manifest['verified_original_source_and_proof_files'].items():assert sha(path)==h
    assert sha(args.review)==args.review_sha and sha(args.ownership_gate)==args.ownership_gate_sha
    review=json.loads(args.review.read_text());ownership=json.loads(args.ownership_gate.read_text())
    assert review['status'].startswith('PASS')
    assert review['fork_manifest_sha256']==args.fork_manifest_sha
    assert review['runner_source_sha256']=='8bc0ed2c9a3b23b5268da5a90bbcf288fc53016cd3b563220307059e94640677'
    assert sha(args.integration_review)==args.integration_review_sha
    integration=json.loads(args.integration_review.read_text())
    assert integration['status'].startswith('PASS') and integration['runner_source_sha256']==sha(__file__)
    assert integration['base_runner_source_sha256']=='8bc0ed2c9a3b23b5268da5a90bbcf288fc53016cd3b563220307059e94640677'
    assert sha(FROZEN_JOURNAL)==FROZEN_JOURNAL_SHA
    assert sha(PREVIOUS_DRIVER)==PREVIOUS_DRIVER_SHA
    assert sha(IMMEDIATE_PREVIOUS_DRIVER)==IMMEDIATE_PREVIOUS_DRIVER_SHA
    assert sha(V3_DRIVER)==V3_DRIVER_SHA
    assert integration['immediate_parent_runner_sha256']==V3_DRIVER_SHA
    assert integration['frozen_journal_runner_sha256']==FROZEN_JOURNAL_SHA
    assert integration['prefix_skip_bundle_sha256']==args.prefix_skip_bundle_sha
    assert sha(GUARD_HELPER)==GUARD_HELPER_SHA==integration['guard_helper_sha256']
    guard_spec=importlib.util.spec_from_file_location('p196_published_prefix_guard_v4',GUARD_HELPER)
    guard=importlib.util.module_from_spec(guard_spec);guard_spec.loader.exec_module(guard)
    assert (guard.V3_DRIVER_SHA,guard.V3_BUNDLE_SHA,guard.V3_REVIEW_SHA)==(V3_DRIVER_SHA,V3_BUNDLE_SHA,V3_REVIEW_SHA)
    bundle,published_prefix_proofs=guard.load_bundle(args.prefix_skip_bundle,args.prefix_skip_bundle_sha,load_published_prefix_bundle)
    helper=ROOT/'carry_invariant/remote_prefix_domains.py'
    assert sha(helper)=='10ad9255f66a5090e86d65cc8d168aabbe894ebdba6549971d97d6c774812d8d'
    assert review['reservation_sha256']==manifest['reservation_sha256']
    assert review['rewind_and_owned_predicate_verified'] is True
    assert ownership['status'].startswith('PASS') and ownership['owner']=='/root'
    assert ownership['fork_manifest_sha256']==args.fork_manifest_sha
    assert ownership['reservation_sha256']==manifest['reservation_sha256']
    assert ownership['predicate']==PREDICATE
    assert ownership['no_concurrent_primary_query_overlaps_reserved_prefix'] is True
    assert ownership.get('primary_skip_verified') or (
        ownership.get('primary_queries_paused') and ownership.get('require_primary_skip_before_resume'))
    source=args.previous/'resume_state.pkl.gz' if args.previous else Path(manifest['snapshot'])
    source_hash=args.state_sha if args.previous else manifest['snapshot_sha256']
    assert source_hash and sha(source)==source_hash
    if args.previous:
        latest=json.loads((HERE/'CHECKPOINT.json').read_text())
        assert Path(latest['state_path']).resolve()==source.resolve() and latest['state_sha256']==source_hash
    saved=pickle.loads(gzip.decompress(source.read_bytes()))
    assert saved['owned_predicate']==PREDICATE and saved['parent_global_decisions']==3438
    assert saved['fixed_predicate_outside_local_trail']
    assert not saved.get('prefix1730_proof_binding')
    spec=importlib.util.spec_from_file_location('p196_pair174_frozen_runtime',RUNTIME)
    runtime=importlib.util.module_from_spec(spec);spec.loader.exec_module(runtime)
    os.sched_setaffinity(0,{5})
    partition=saved['scope_partition'];assert sha(partition['path'])==partition['sha256']
    ps=importlib.util.spec_from_file_location('p196_checked_remote_prefix_filter',helper)
    prefix=importlib.util.module_from_spec(ps);ps.loader.exec_module(prefix)
    class EnhancedCSP(prefix.RemotePrefixFilter,runtime.Head17CSP):pass
    c=EnhancedCSP(64,True,partition['path'],remote_prefix_gate_sha256=args.remote_prefix_gate_sha);os.sched_setaffinity(0,{5})
    migrations=[runtime.restore_joined_state(c,saved),runtime.restore_odd_row_state(c,saved),
        runtime.even.restore_even_row_state(c,saved),runtime.restore_root_pair_state(c,saved),
        runtime.restore_prefix84_state(c,saved),prefix.restore_remote_prefix_state(c,saved)]
    c.pending_charge_rows=set(saved['pending_charge_rows'])
    c.pending_joint_rows=set(saved['pending_joint_rows'])
    c.joint_row_allowed=list(saved['joint_row_allowed']);c.joint_root_mask=saved['joint_root_mask']
    assert (len(c.dom),len(c.cons),len(c.alive))==(74100,51756,51756)
    assert list(c.q[0])==list(range(64))
    published_prefix_proofs=guard.attach_remote_proofs(published_prefix_proofs,c.remote_prefix_binding,args.remote_prefix_gate_sha)
    assert all(c.dom[j]==1<<v for j,v in PREDICATE)
    history=saved['history_runs'];seen=set()
    for run in history:
        path=Path(run['directory'])/'branch_events.jsonl';assert sha(path)==run['branch_events_sha256']
        for line in path.read_text().splitlines():
            event=json.loads(line);assignment=event['assignment_path']
            assert assignment[:len(PREDICATE)]==PREDICATE
            key=json.dumps(assignment,separators=(',',':'));assert key not in seen;seen.add(key)
            assert event['decision']==len(seen)
    c.stats=Counter(saved['stats']);initial=c.stats['decisions'];assert initial==len(seen)
    skip_history,skip_count,seen_skips,legacy_compatibility,v3_compatibility=restore_published_skip_history(
        saved,source_hash,initial,args.prefix_skip_bundle_sha,sha(__file__),args.integration_review_sha)
    guard_binding={'helper_sha256':GUARD_HELPER_SHA,'bundle_sha256':args.prefix_skip_bundle_sha,
        'additional_proofs_sha256':bundle['additional_proofs']['sha256']}
    if saved['proved_prefix_skip_binding']['bundle_sha256']==args.prefix_skip_bundle_sha:
        assert saved['published_prefix_guard_binding']==guard_binding
    else:assert saved.get('published_prefix_guard_binding') is None
    initial_skip_count=skip_count
    stack=saved['stack'];mode=saved['mode'];assert mode in ('descend','advance')
    fresh=not saved['fork_initial_propagation_done']
    assert not fresh,'Initial propagation may never be repeated by this driver'
    if fresh:
        assert not args.previous and not stack and not c.trail and not seen
        assert c.joint_row_allowed==[511]*228 and c.joint_root_mask==511
        assert c.pending_joint_rows==c.pending_charge_rows==set(range(228))
        assert c.pending_odd_rows==set(c.odd_rows) and c.pending_even_rows==set(c.even_rows)
    else:assert args.previous
    out=args.out.resolve();out.mkdir(exist_ok=False)
    input_record={'status':'REVIEWED_EXACT_SIBLING_QUERY','owner':'/root','predicate':PREDICATE,
        'fork_manifest_sha256':args.fork_manifest_sha,'source_state':str(source),'source_state_sha256':source_hash,
        'review':str(args.review),'review_sha256':args.review_sha,
        'ownership_gate':str(args.ownership_gate),'ownership_gate_sha256':args.ownership_gate_sha,
        'runner_source_sha256':sha(__file__),'runtime_sha256':RUNTIME_SHA,
        'migrations':migrations,'original_source_and_proof_files':manifest['verified_original_source_and_proof_files'],
        'local_starting_decisions':initial,'parent_decisions_separate':3438,'new_model_variables_or_constraints':0,
        'fixed_predicate_outside_local_trail':True,'pending1730_not_used':True,
        'initial_propagation_repeated_on_resume':False,'save_after_each_original_decision':True,
        'remote_prefix_helper_sha256':sha(helper),'remote_prefix_gate_sha256':args.remote_prefix_gate_sha,
        'integration_review':str(args.integration_review),'integration_review_sha256':args.integration_review_sha,
        'remote_prefix_binding':c.remote_prefix_binding,
        'prefix_skip_bundle':str(args.prefix_skip_bundle),'prefix_skip_bundle_sha256':args.prefix_skip_bundle_sha,
        'frozen_journal_sha256':FROZEN_JOURNAL_SHA,'starting_certified_prefix_skips':initial_skip_count,
        'immediate_parent_runner_sha256':V3_DRIVER_SHA,'published_prefix_guard_binding':guard_binding,
        'v3_ledger_compatibility':v3_compatibility,
        'v1_empty_ledger_compatibility':legacy_compatibility}
    write(out/'input_manifest.json',input_record)
    (out/'runner_snapshot.py').write_bytes(Path(__file__).read_bytes())
    log=(out/'branch_events.jsonl').open('w');stopped=[False]
    skip_log=(out/'certified_prefix_skips.jsonl').open('w')
    for sig in (signal.SIGINT,signal.SIGTERM):signal.signal(sig,lambda *_:stopped.__setitem__(0,True))
    if fresh:
        claim=HERE/'FIRST_QUERY_CLAIM.json'
        with claim.open('x') as file:
            json.dump({'out':str(out),'snapshot_sha256':source_hash,'runner_source_sha256':sha(__file__),
                       'predicate':PREDICATE,'qualification':'An interrupted uncheckpointed first query must not be silently restarted.'},file)
        ok=c.propagate(c.adj[1]);c.stats['decisions']+=1
        key=json.dumps(PREDICATE,separators=(',',':'));assert key not in seen;seen.add(key)
        log.write(json.dumps({'decision':1,'depth':len(PREDICATE),'column':1,'value':4,
            'assignment_path':PREDICATE,'propagation_ok':ok,'failure':None if ok else c.failure})+'\n');log.flush()
        mode='descend' if ok else 'advance'
        write(out/'first_propagation.json',{'accepted':ok,'failure':None if ok else c.failure,
            'stats':dict(c.stats),'predicate':PREDICATE,'only_first_query_of_this_exact_region':True})

    def save(status):
        log.flush();os.fsync(log.fileno())
        skip_log.flush();os.fsync(skip_log.fileno())
        hist=history+[{'directory':str(out),'branch_events_sha256':sha(out/'branch_events.jsonl')}]
        state=dict(saved)
        state.update(dom=c.dom,alive=c.alive,trail=c.trail,stack=stack,mode=mode,
            stats=dict(c.stats),history_runs=hist,owner='/root',owned_predicate=PREDICATE,
            fork_initial_propagation_done=True,fork_manifest_sha256=args.fork_manifest_sha,
            parent_global_decisions=3438,fixed_predicate_outside_local_trail=True,
            pending_charge_rows=sorted(c.pending_charge_rows),pending_joint_rows=sorted(c.pending_joint_rows),
            joint_row_allowed=c.joint_row_allowed,joint_root_mask=c.joint_root_mask,
            pending_joined_constraints=sorted(c.pending_joined_constraints),
            pending_odd_rows=sorted(c.pending_odd_rows),pending_even_rows=sorted(c.pending_even_rows),
            joined_binding=c.joined_binding,odd_row_binding=c.odd_row_binding,even_row_binding=c.even_row_binding,
            root_pair_binding=c.root_pair_binding,prefix84_binding=c.prefix84_binding,remote_prefix_binding=c.remote_prefix_binding)
        state.update(proved_prefix_skip_history=skip_history+[{'directory':str(out),
                'ledger_sha256':sha(out/'certified_prefix_skips.jsonl'),'proof_bundle_sha256':args.prefix_skip_bundle_sha}],
            proved_prefix_skip_count=skip_count,proved_prefix_skip_v1_compatibility=legacy_compatibility,
            proved_prefix_skip_v3_compatibility=v3_compatibility,published_prefix_guard_binding=guard_binding,
            proved_prefix_skip_binding={'bundle_path':str(args.prefix_skip_bundle),'bundle_sha256':args.prefix_skip_bundle_sha,
                'runner_source_sha256':sha(__file__),'integration_review_sha256':args.integration_review_sha})
        target=out/'resume_state.pkl.gz'
        atomic_bytes(target,gzip.compress(pickle.dumps(state,protocol=5),compresslevel=4,mtime=0))
        result={'status':status,'owner':'/root','owned_predicate':PREDICATE,
            'starting_decisions':initial,'ending_decisions':c.stats['decisions'],
            'new_decisions':c.stats['decisions']-initial,'parent_decisions_not_added':3438,
            'unique_local_assignment_paths':len(seen),'duplicate_local_paths':0,
            'mode':mode,'stack_depth':len(stack),'state_path':str(target),'state_sha256':sha(target),
            'certified_prefix_skips':skip_count,'new_certified_prefix_skips':skip_count-initial_skip_count,
            'prefix_skip_bundle_sha256':args.prefix_skip_bundle_sha,
            'history_runs':hist,'stats':dict(c.stats),'last_failure':c.failure,
            'formal_exclusion':False,'original228_candidate':status=='EXACT_ORIGINAL_FIRST228_CANDIDATE',
            'Lean_witness':False,'seconds':time.monotonic()-started,
            'fork_manifest_sha256':args.fork_manifest_sha,'reservation_sha256':manifest['reservation_sha256']}
        write(out/'summary.json',result);write(HERE/'CHECKPOINT.json',result)
        return result

    last_stable=save('UNKNOWN_EXACT_RESERVED_PAIR174')
    fixed_columns={j for j,_ in PREDICATE}
    while True:
        if stopped[0]:status='UNKNOWN_INTERRUPTED_CHECKPOINTED';break
        if time.monotonic()-started>=args.seconds or c.stats['decisions']>=initial+args.decisions:
            status='UNKNOWN_BOUNDED_LIMIT';break
        assert all(c.dom[j]==1<<v for j,v in PREDICATE)
        if mode=='descend':
            choices=[(c.dom[v].bit_count(),min(j,63-j),j,v) for j,v in enumerate(c.q[0]) if c.dom[v].bit_count()>1]
            if not choices:
                rows=c.singleton_words();check=runtime.validate_words(rows)
                assert check['accepted'] and all(rows[0][j]==v for j,v in PREDICATE)
                for _,_,terms in c.excluded_scopes:assert not all(c.dom[v]&allowed for v,allowed in terms)
                write(out/'candidate_words.json',rows);write(out/'whole_word_validation.json',check)
                status='EXACT_ORIGINAL_FIRST228_CANDIDATE';break
            _,_,j,v=min(choices);assert j not in fixed_columns
            stack.append({'variable':v,'root_column':j,'values':list(runtime.values(c.dom[v])),
                'next_index':0,'trail_start':len(c.trail),'active':False});mode='advance'
        if mode=='advance':
            if not stack:status='EXHAUSTED_EXACT_OWNED_PAIR174_COMPUTED_ONLY';break
            frame=stack[-1]
            if frame['active']:c.undo(frame['trail_start']);frame['active']=False
            if frame['next_index']>=len(frame['values']):stack.pop();continue
            v,j=frame['variable'],frame['root_column'];assert j not in fixed_columns
            value=frame['values'][frame['next_index']];frame['next_index']+=1
            if not c.dom[v]&(1<<value):continue
            exclusion=guard.excluded_candidate_prefix(c.dom,c.q[0],v,value,published_prefix_proofs)
            if exclusion is not None:
                assert not frame['active'] and all(f['active'] for f in stack[:-1])
                candidate_path=PREDICATE+[[f['root_column'],f['assigned_value']] for f in stack[:-1]]+[[j,value]]
                skip_key=json.dumps(candidate_path,separators=(',',':'))
                assert skip_key not in seen_skips;seen_skips.add(skip_key);skip_count+=1
                event={'status':'LEAN_CERTIFIED_BRANCH_SKIPPED','skip_number':skip_count,
                    'owner':'/root','candidate_assignment_path':candidate_path,
                    'decision_counter_unchanged':c.stats['decisions'],'original_queries':0,'propagation_calls':0,
                    'proof_bundle_sha256':args.prefix_skip_bundle_sha,
                    'parent_stable_state_path':last_stable['state_path'],
                    'parent_stable_state_sha256':last_stable['state_sha256'],**exclusion}
                skip_log.write(json.dumps(event,separators=(',',':'))+'\n')
                last_stable=save('UNKNOWN_WITH_CERTIFIED_PREFIX_SKIP')
                continue
            frame['assigned_value']=value;frame['active']=True
            path=PREDICATE+[[f['root_column'],f['assigned_value']] for f in stack]
            key=json.dumps(path,separators=(',',':'));assert key not in seen;seen.add(key)
            c.trail.append(('d',v,c.dom[v]));c.dom[v]=1<<value
            c.pending_charge_rows.add(0);c.stats['decisions']+=1
            intent={'status':'PENDING','owner':'/root','decision':c.stats['decisions'],
                'assignment_path':path,'output_directory':str(out),
                'parent_state_path':last_stable['state_path'],
                'parent_state_sha256':last_stable['state_sha256'],
                'runner_source_sha256':sha(__file__),'source_state_sha256':source_hash}
            write(intent_path,intent);write(out/'query_intent.json',intent)
            ok=c.propagate(c.adj[v])
            log.write(json.dumps({'decision':c.stats['decisions'],'depth':len(path),'column':j,'value':value,
                'assignment_path':path,'propagation_ok':ok,'failure':None if ok else c.failure})+'\n');log.flush()
            mode='descend' if ok else 'advance'
            last_stable=save('UNKNOWN_RUNNING_STABLE_CHECKPOINT')
            completed=dict(intent,status='COMPLETED_RECORDED',propagation_ok=ok,
                state_path=last_stable['state_path'],state_sha256=last_stable['state_sha256'],
                history_event_sha256=sha(out/'branch_events.jsonl'))
            write(out/'query_intent.json',completed);write(intent_path,completed)
    result=save(status);log.close();skip_log.close()
    assert sha(source)==source_hash and sha(RUNTIME)==RUNTIME_SHA
    assert sha(FROZEN_JOURNAL)==FROZEN_JOURNAL_SHA and sha(args.prefix_skip_bundle)==args.prefix_skip_bundle_sha
    assert sha(PREVIOUS_DRIVER)==PREVIOUS_DRIVER_SHA
    assert sha(bundle['previous_version']['bundle']['path'])==PREVIOUS_BUNDLE_SHA
    assert sha(IMMEDIATE_PREVIOUS_DRIVER)==IMMEDIATE_PREVIOUS_DRIVER_SHA
    assert sha(bundle['immediate_previous_version']['bundle']['path'])==IMMEDIATE_PREVIOUS_BUNDLE_SHA
    assert sha(V3_DRIVER)==V3_DRIVER_SHA and sha(GUARD_HELPER)==GUARD_HELPER_SHA
    assert sha(bundle['v3_version']['bundle']['path'])==V3_BUNDLE_SHA
    for path,h in manifest['verified_original_source_and_proof_files'].items():assert sha(path)==h
    print(json.dumps({k:v for k,v in result.items() if k not in ['history_runs','stats','last_failure']},indent=2))

if __name__=='__main__':main()

