"""Read-only621 identity join to literal original124 metadata authority; no provider-byte or proof actions."""
from pathlib import Path,PurePosixPath
import json,sys,types
ORIGINAL_ROOT='/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-three-four-nine-two-older-native-recovery-v1'
TARGET='P196.Direct196Overflow.BSixTwoOneObstruction'
N349='P196.Direct196Overflow.BThreeFourNineReturn'
N1018='P196.Direct196Overflow.BTenEighteenZeroNineReturn'

ANCHORS=json.loads("{\"original_config\":{\"bytes\":42212,\"sha256\":\"ba23c77e6c53200fa1e1fcd3e3abfa97f36b6d6d1d46102b840f86768b62ee71\",\"blob\":\"a4b951e46bbd6270401a87c8d34af6883c4f6dac\"},\"original_manifest\":{\"bytes\":63574,\"sha256\":\"d9210726bfcf209a157fa6283a54c3471e3e72d9217a900de9b6fe8fa564e3e5\",\"blob\":\"b055816ca6242911f247561776c395cf76f10223\"},\"original_providers\":{\"bytes\":681161,\"sha256\":\"6e512a14a08a5fc1a5e355047d84935a0bebbcba87142ac8bce3c3a39a83d2a5\",\"blob\":\"1940b2fc5f8069d54b0e8fc255e816bbe6d35832\"},\"original_helper\":{\"bytes\":7519,\"sha256\":\"4ad50a9fada25e0215be1472f62924c7da9a2c429b6fbb0e645b1ff2d05886eb\",\"blob\":\"7ea02a6b424926d15bfcca98dee055c20faaed51\"},\"original_baseline_helper\":{\"bytes\":7259,\"sha256\":\"9e5a08bee81b2e6840a57f57307f9c6195449f0d100a75264c35dc6a295019dc\",\"blob\":\"34d64bc706fdd15e83ae575e452e30949262e59e\"},\"selected_plan\":{\"bytes\":190579,\"sha256\":\"0c29c43052f9cfdd545c2e6d911f99c73bf1feb1859c043ab43bd4e4bd52de15\",\"blob\":\"a35906f385d6004e8398e47aa7fe4c0cf9e558f4\"}}")

def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
    W,R=Path(W),Path(R);a=C['provider_authority']
    def check(v,m):
        need(bool(v),'621 retained124 authority: '+m)
        if not v:raise RuntimeError(m)
    def owned(root,rel):
        check(isinstance(rel,str) and bool(rel),'relative metadata path')
        q=PurePosixPath(rel)
        check(not q.is_absolute() and '..' not in q.parts and '\\' not in rel,'metadata path escape')
        p=Path(root);check(not p.is_symlink(),'root symlink')
        for part in q.parts:p=p/part;check(not p.is_symlink(),'metadata symlink')
        return p
    check(a['original_root']==ORIGINAL_ROOT,'exact original root')
    D=Path(a['original_root']);check(D.is_absolute() and D.is_dir(),'original root missing')
    locations={'original_config':'controls/config.json','original_manifest':'controls/manifest.json',
      'original_providers':'input/providers.json','original_helper':'controls/portable_authority.py',
      'original_baseline_helper':'controls/baseline120_authority.py'}
    original_bytes={}
    for key,rel in locations.items():
        row=a[key];p=owned(D,rel)
        check(row['path']==str(p) and normal(row)==normal(ANCHORS[key]),'fixed '+key)
        b=p.read_bytes();exact(b,ANCHORS[key]);original_bytes[rel]=b
    oldC=json.loads(original_bytes['controls/config.json'])
    oldP=json.loads(original_bytes['input/providers.json'])
    manifest=json.loads(original_bytes['controls/manifest.json'])
    check(manifest['schema']=='p196.three-four-nine-two-older-portable-frozen-controls.v1'
      and manifest['status']=='PREPARED_UNEXECUTED'
      and (manifest['provider_count'],manifest['target_count'],manifest['graph_count'])==(124,1,125),'original manifest scope')
    mf={x['relative_path']:x for x in manifest['files']}
    check(len(mf)==len(manifest['files'])==241 and 'controls/manifest.json' not in mf,'complete241 frozen rows')
    slot=a['original_reference_inventory']
    check(slot['relative_path']=='input/original124_reference.json','reference inventory location')
    b=owned(W,slot['relative_path']).read_bytes();exact(b,slot);reference=json.loads(b)
    check(reference['original_root']==ORIGINAL_ROOT and isinstance(reference['files'],list),'reference root/list')
    refs={x['relative_path']:normal(x) for x in reference['files']}
    expected={n:normal(x) for n,x in mf.items()};expected['controls/manifest.json']=normal(ANCHORS['original_manifest'])
    check(len(refs)==len(reference['files'])==242 and refs==expected,'whole manifest plus itself referenced literally')
    for rel in refs:owned(D,rel)
    for key,rel in locations.items():
        if rel in mf:check(normal(mf[rel])==normal(ANCHORS[key]),'frozen anchor '+rel)
    selected=a['selected_plan']
    check(selected['relative_path']=='input/source_plan.selected.json' and normal(selected)==normal(ANCHORS['selected_plan']),'selected621 plan')
    b=owned(W,selected['relative_path']).read_bytes();exact(b,ANCHORS['selected_plan']);plan=json.loads(b)
    check(plan['schema']=='p196.six-two-one.source-dependency-plan.v1' and plan['provider_count']==124 and plan['graph_count']==125
      and plan['native_actions']==plan['provider_replays']==plan['provider_rebuilds']==0,'literal source-only plan')
    check(P['providers']==plan['providers'] and len(P['providers'])==124 and set(P['providers'])==set(oldP['providers']),'selected124 rows/original124 set')
    whole_equal=0
    for n,row in P['providers'].items():
        old=oldP['providers'][n]
        check(normal(row['source'])==normal(old['source']),'source identity '+n)
        check(normal(row['object'])==normal(old['object']),'object identity '+n)
        check(row['imports']==old['imports'],'import identity '+n)
        whole_equal+=int(row==old)
    check(whole_equal==0,'differing whole metadata rows disclosed')
    for key in ('retained_acceptances','historical_boundaries','limits','runtime','allowed_axioms'):
        check(C[key]==oldC[key],'literal '+key)
    check(C['accepted_proof_replays']==oldC['accepted_proof_replays']==0,'no accepted replay')
    check(C['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),'current limits')
    check(C['runtime']==oldP['runtime'] and C['allowed_axioms']==oldP['allowed_axioms'],'runtime/axiom records')
    check(str(L)==oldC['runtime_paths']['compiler'] and str(K)==oldC['runtime_paths']['checker'],'runtime paths')
    # Only exact authority metadata is read. No staged provider source/object
    # is read, and no old common/native/controller module is imported.
    metadata={}
    def read_original(rel,wanted=None):
        check(not rel.startswith(('stage/sources/','stage/lib/')) and not rel.endswith('.olean'),'provider bytes excluded')
        check(rel in mf,'unfrozen authority metadata '+rel)
        b=owned(D,rel).read_bytes();exact(b,mf[rel])
        if wanted is not None:exact(b,wanted)
        metadata[rel]=b;return b
    for row in oldC['authority_inputs']:read_original(row['relative_path'],row)
    old_a=oldC['portable_recovery_authority'];b120=old_a['baseline120']
    for key in ('provider_result','runtime_report','runtime_manifest'):
        row=b120[key];read_original(row['relative_path'],row)
    read_original(old_a['scope_copy']['relative_path'],old_a['scope_copy'])
    for row in old_a['additional_historical_gates'].values():read_original(row['relative_path'],row)
    for e in oldC['retained_acceptances'].values():
        for row in e['files']:read_original(row['relative_path'],row)
    P120=json.loads(read_original('input/baseline120.json',b120['selection']))
    original84=json.loads(read_original('input/original84.json'))
    check(len(P120['providers'])==120 and len(original84['providers'])==84,'literal120/original84 inventories')
    # Resolve the unchanged helper's sole project import to the pinned literal
    # baseline module temporarily. Restore process import state afterwards.
    baseline=types.ModuleType('baseline120_authority')
    baseline.__file__=str(owned(D,'controls/baseline120_authority.py'))
    exec(compile(original_bytes['controls/baseline120_authority.py'],baseline.__file__,'exec'),baseline.__dict__)
    sentinel=object();prior=sys.modules.get('baseline120_authority',sentinel)
    previous_bytecode=sys.dont_write_bytecode;sys.dont_write_bytecode=True
    try:
        sys.modules['baseline120_authority']=baseline
        inherited=types.ModuleType('p196_621_literal_original124_authority')
        inherited.__file__=str(owned(D,'controls/portable_authority.py'))
        exec(compile(original_bytes['controls/portable_authority.py'],inherited.__file__,'exec'),inherited.__dict__)
        inherited.verify_portable_authority(oldC,oldP,P120,original84,D,R,L,K,exact,need,sha,pin)
    finally:
        if prior is sentinel:sys.modules.pop('baseline120_authority',None)
        else:sys.modules['baseline120_authority']=prior
        sys.dont_write_bytecode=previous_bytecode
    for rel,b in metadata.items():check(owned(D,rel).read_bytes()==b,'original metadata unchanged '+rel)
    for rel,b in original_bytes.items():check(owned(D,rel).read_bytes()==b,'original control unchanged '+rel)
    check(old_a['349_original_raw_records']=='LOST_NOT_RECONSTRUCTED' and old_a['349_new_mathematical_credit']==0,'349 lost-original history')
    check(oldC['retained_acceptances'][N349]['qualification']=='BYTE_IDENTICAL_POST_HOST_LOSS_FOUR_GATE_REPRODUCTION_NOT_A_NEW_ORIGINAL'
      and oldC['retained_acceptances'][N1018]['qualification']=='ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE','distinct native supplier qualifications')
    interruption=oldC['prior_interruption']
    check(interruption['old_terminal_audits']=='UNRECOVERED_UNKNOWN' and interruption['old_module_acceptance'] is False
      and interruption['retained_core']=='ORIGINAL_COMPLETED_FOUR_GATE_ACCEPTANCE','no completed-pair inference')
    check(C['historical_boundaries']['original_historical_gate_count']==3 and C['historical_boundaries']['historical_wall_seconds']==1210
      and C['historical_boundaries']['new_fourth_historical_gate_imputed'] is False
      and C['historical_boundaries']['canonical_adoption_imputed'] is False,'historical three-gate qualification')
    target=plan['target']
    check(target['module']==TARGET and len(C['targets'])==1 and C['targets'][0]['module']==TARGET,'single621 target')
    current=C['targets'][0]
    for kind in ('source','audit'):check(normal(current[kind])==normal(target[kind]),'target '+kind+' identity')
    check(current['imports']==target['imports'],'target imports')
    graph={n:row['imports'] for n,row in plan['providers'].items()};graph[TARGET]=target['imports']
    check(graph==plan['graph'] and len(graph)==125,'complete125 graph from imports')
    order=plan['topological_order'];seen=set()
    check(len(order)==125 and len(set(order))==125 and set(order)==set(graph),'complete topological set')
    for n in order:
        check(all(d in seen or d in ('Lean','Std') for d in graph[n]),'topological imports '+n);seen.add(n)
    check(order[-1]==TARGET and P['topological_order']==[n for n in order if n!=TARGET],'exact124 provider order')
    reached=set();roots=set()
    def visit(n):
        if n in ('Lean','Std'):roots.add(n);return
        if n in reached:return
        check(n in graph,'missing transitive import');reached.add(n)
        for dep in graph[n]:visit(dep)
    visit(TARGET)
    check(reached==set(graph) and roots=={'Lean','Std'} and plan['standard_runtime_roots']==['Lean','Std'],'minimal124/125 with only Lean/Std roots')
    return dict(status='EXACT124_IDENTITIES_JOINED_TO_LITERAL_ORIGINAL_AUTHORITY',provider_count=124,graph_count=125,
      complete_provider_identity_joins=124,whole_provider_metadata_rows_equal=0,
      unchanged_original_helper=normal(ANCHORS['original_helper']),unchanged_baseline_helper=normal(ANCHORS['original_baseline_helper']),
      original_metadata_root=ORIGINAL_ROOT,original_reference_entries=242,metadata_files_read=len(metadata),
      staged_provider_file_reads=0,original349_status='LOST_NOT_RECONSTRUCTED',
      original349_reproduction_promoted=False,original1018_individual_four_gate_acceptance_retained=True,
      interrupted_older_consumer_completion_imputed=False,old_common_or_runner_imported=False,
      native_actions=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
