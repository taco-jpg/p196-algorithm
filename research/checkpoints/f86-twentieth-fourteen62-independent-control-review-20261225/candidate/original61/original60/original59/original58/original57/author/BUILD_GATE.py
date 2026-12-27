#!/usr/bin/env python3
"""Pure DATA authoring; never import or execute project/control/native code."""
import copy, hashlib, json, re, shutil, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PACKET = ROOT / 'packet'
BASE = Path('/home/agent/cap_current56_original_review_0001/authority/active')
OLD = Path('/home/agent/cap_fifty56_fence2_0001')
CUSTODY = Path('/home/agent/root64-post173-recovery/current56-original-custody')
SRC = Path('/home/agent/audit_seventeenth_normalization_review_0001/current_packet')
REV = Path('/home/agent/audit_seventeenth_normalization_review_0001/final_packet')
SEED = json.loads((ROOT/'SEED_STATE.json').read_text())
SCOPE = SEED['scope']
FIRST = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport'
TARGET = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport'
PREFIX = 'r64-seventeenth-normalization'
SCHEMA = 'p196-r64-seventeenth-normalization-native-v1'
REQUIRED = 'PASS_SEVENTEENTH_NORMALIZATION57_SOURCE_CONTROL_REVIEW_INACTIVE'
ROWS = {}
GRAFTS = []
HISTORY = []

def jread(path):
    return json.loads(path.read_bytes())

def jbytes(obj):
    return (json.dumps(obj, indent=2, ensure_ascii=False)+'\n').encode()

def fp(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def put(name, raw, origin='current_author'):
    if isinstance(raw,str): raw=raw.encode()
    p=PACKET/name; p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw)
    ROWS[name]={'path':name,'mode':'100644',**fp(raw),'origin':origin}
    return ROWS[name]

def putj(name,obj): return put(name,jbytes(obj))

def graft(label, prefix, directory, tree, commit, repository_root):
    rows=[]
    for g in tree['tree']:
        if g['type']!='blob': continue
        local=directory/g['path']
        if label=='selected_original_custody' and not local.is_file():
            local=Path('/home/agent/cap_current56_original_review_0001/saved_metadata')/g['path']
        raw=local.read_bytes()
        p=fp(raw)
        assert g['mode']=='100644' and p['bytes']==g['size'] and p['git_blob_sha1']==g['sha'],(label,g['path'])
        row={'path':g['path'],'mode':g['mode'],**p}
        put(prefix+'/'+g['path'],raw,'exact_saved_Git_graft:'+label)
        rows.append(row)
    spec={'label':label,'prefix':prefix,'commit':commit,'root':repository_root,'packet_tree':tree['sha'],
          'file_count':len(rows),'rows':sorted(rows,key=lambda x:x['path'])}
    GRAFTS.append(spec)
    return spec

def apply_groups(text, groups, label):
    old=text
    for i,g in enumerate(groups):
        n=text.count(g['before']); assert n==g.get('count',1),(label,i,n)
        text=text.replace(g['before'],g['after'])
    inv=text
    for g in reversed(groups):
        assert inv.count(g['after'])==g.get('count',1),(label,'inverse',g.get('label'))
        inv=inv.replace(g['after'],g['before'])
    assert inv==old,(label,'whole inverse')
    return text

def build():
    PACKET.mkdir(exist_ok=True)
    basepins=jread(BASE/'gate_pins.json')
    basereview=jread(BASE/'INDEPENDENT_CONTROL_REVIEW.json')
    baserows=jread(OLD/'CURRENT_GIT_ROWS.json')
    actualtree=jread(Path('/home/agent/cap_current56_original_review_0001/git/active_packet.json'))
    actual={r['path']:r for r in actualtree['tree'] if r['type']=='blob'}
    assert len(actual)==len(baserows)==2813
    preserved=[]
    for r in baserows:
        name=r['path']; g=actual[name]; row=copy.deepcopy(r)
        local=BASE/name
        if local.is_file(): row={**row,**fp(local.read_bytes())}
        assert row['git_blob_sha1']==g['sha'] and row['bytes']==g['size'] and row['mode']==g['mode'],name
        assert name=='gate_pins.json' or basepins['files'][name]==row['sha256'],name
        spec={**row,'path':'original56/'+name,'origin':'exact_actual_b496_56_graft'}
        ROWS[spec['path']]=spec
        choices=[BASE/name,OLD/'packet'/name]
        for path in choices:
            if path.is_file() and fp(path.read_bytes())['sha256']==row['sha256']:
                put(spec['path'],path.read_bytes(),spec['origin']);break
        preserved.append(row)
    assert set(basepins['files'])==set(actual)-{'gate_pins.json'}
    putj('BASELINE56_PRESERVATION.json',{'schema':1,'head':SEED['baseline_active'],
       'packet_root':'research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-native-20261225',
       'packet_tree':actualtree['sha'],'file_count':2813,'mapping_prefix':'original56/',
       'rows':preserved,'actual_original_outcome':'FAILED_AFTER_FIRST_TARGET_SUCCESS',
       'native_reexecution_performed':False,'unchanged_body_reuse_not_fresh_read':True})
    source=graft('current_source','source_current',SRC,jread(ROOT/'git/source_packet.json'),SEED['repaired_source'],
       'research/checkpoints/f86-fourteen-three-nine-seventeenth-normalization-source-20261225')
    review=graft('current_source_review','source_review',REV,jread(ROOT/'git/review_packet.json'),SEED['genuine_source_review'],
       'research/checkpoints/f86-fourteen-three-nine-seventeenth-normalization-independent-source-review-20261225')
    admission=graft('accepted_prefix','accepted_prefix',ROOT/'authority/admission',jread(ROOT/'git/admission_packet.json'),SEED['accepted_prefix'],
       'research/checkpoints/f86-fourteen-three-fifteenth-root-native-acceptance-20261225')
    rootauth=graft('root_source_authentication','root_source_authentication',ROOT/'authority/root_auth',jread(ROOT/'git/root_auth_packet.json'),
       'da16889f64d0022064cb48f349cc389137dac967','research/checkpoints/f86-seventeenth-normalization-root-source-authentication-20261225')
    custodytree=jread(Path('/home/agent/cap_current56_original_review_0001/git/custody_packet.json'))
    custody=graft('selected_original_custody','accepted_custody',CUSTODY,custodytree,'b12865accda83f91cac2cdaa06e65a5f2dc1d9c2',
       'research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-original-intake-20261225')
    a=jread(PACKET/'accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json')
    sr=jread(PACKET/'source_review/INDEPENDENT_SOURCE_REVIEW.json')
    bindings=jread(PACKET/'source_review/INDEPENDENT_BINDINGS.json')
    assert a['branch_closure_count_after']==57 and a['accepted_modules']==a['accepted_endpoints']==1
    assert sr['candidate']==bindings['candidate'] and sr['candidate']['commit']==SEED['repaired_source']
    for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json']:
        put(n,(BASE/n).read_bytes(),'exact_actual_b496_helper')
    oldmanifest=jread(BASE/'accepted_imports.json'); manifest=copy.deepcopy(oldmanifest)
    admitted=a['targets'][0]; assert admitted['module']==FIRST
    record={'module':FIRST,'imports':admitted['source_imports'],
       'source':{**admitted['source'],'git_blob':admitted['source']['git_blob_sha1']},
       'object':{**admitted['object'],'git_blob':admitted['object']['git_blob_sha1']},
       'original_acceptance':{'cohort':'ROOT_ORIGINAL56_SUCCESSFUL_FIRST_ONLY_FAILED_AGGREGATE',
          'commit':SEED['accepted_prefix'],'sha256':ROWS['accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json']['sha256'],
          'receipt':{'kind':'repository_file','repository':'taco-jpg/p196-algorithm','commit':SEED['accepted_prefix'],
             'path':admission['root']+'/ROOT_NATIVE_ACCEPTANCE.json',
             **{k:ROWS['accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json'][k] for k in ['bytes','sha256']},
             'git_blob':ROWS['accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json']['git_blob_sha1']},
          'selected_target_index':0,'accepted_modules':1,'accepted_endpoints':1,'original_target_record':admitted,
          'source_control_authorities':a['source_control_authorities'],'original_run':a['original_run'],
          'original_selected_custody':a['original_selected_custody'],'stages':admitted['stages'],
          'full_public_type':admitted['complete_source_type'],'full_audit_type':admitted['complete_literal_audit_type'],
          'public_telescope':admitted['public_telescope'],'audit':admitted['audit'],'endpoint_axioms':admitted['endpoint_axioms'],
          'trace_sha256':None,'canonical_replay_key':None,'failed_next':a['failed_next'],
          'qualifications':a['qualifications'],'original_evidence_qualifications':a['original_evidence_qualifications']}}
    manifest['imports'].append(record);manifest['accepted_roots']=oldmanifest['accepted_roots']+[FIRST]
    manifest['purpose']='Restore exact admitted57 inputs including the successful first original56 target; compile only repaired Seventeenth.'
    manifest['authority']={**oldmanifest['authority'],'historical56_authority_unchanged':True,'current_extension':'three_fifteenth_extension_authority'}
    manifest['three_fifteenth_extension_authority']={'root_acceptance_commit':SEED['accepted_prefix'],
       'original_custody_commit':custody['commit'],'original56_manifest_sha256':fp((BASE/'accepted_imports.json').read_bytes())['sha256'],
       'original56_records_and_providers_unchanged':True,'current_new_source_compiled':False,'same_native_object_restored':True}
    putj('accepted_imports.json',manifest)
    putj('ONE_ACCEPTED_COMPONENT.json',{'schema':1,'root_acceptance_commit':SEED['accepted_prefix'],'accepted_record':record,
       'selected_original_prefix':'accepted_custody/original/r64-fourteen-three-fifteenth-seventeenth-native',
       'source_mode_semantics':'original_zip_mode is the original console projection permission 420, not a reconstructed ZIP type mode',
       'failed_aggregate_preserved':True,'native_reexecution':False})
    oldtarget=copy.deepcopy(basepins['targets'][1]); target=oldtarget
    target['label']='SeventeenthNormalization'
    for role in ['source','audit']:
        target[role+'_file']='source_current/'+sr[role]['file'];target[role+'_bytes']=sr[role]['bytes'];target[role+'_sha256']=sr[role]['sha256']
    endpoint=copy.deepcopy(jread(BASE/'ENDPOINTS.json')['endpoints'][1])
    endpoint['source_sha256']=target['source_sha256'];endpoint['audit_sha256']=target['audit_sha256']
    assert endpoint['literal_type']==sr['complete_source_type'] and endpoint['audit_literal_type']==sr['complete_literal_audit_type']
    sig=copy.deepcopy(basepins['source_authorities'][TARGET])
    sig.update(review_commit=SEED['genuine_source_review'],candidate_commit=SEED['repaired_source'],
       file='source_review/INDEPENDENT_SOURCE_REVIEW.json',bindings_file='source_review/INDEPENDENT_BINDINGS.json',
       source_file=target['source_file'],audit_file=target['audit_file'],public_telescope_schema=sr['public_telescope'],
       public_telescope_kind='string',review_source=sr['source'],review_audit=sr['audit'],
       check_count=sr['static_verification']['check_count'],review_import_fields={k:sr[k] for k in ['source_imports','audit_imports'] if k in sr})
    for field,filename in [('',sig['file']),('bindings_',sig['bindings_file'])]:
        for k in ['bytes','sha256','git_blob_sha1']:sig[field+k]=ROWS[filename][k]
    authorities={TARGET:sig}
    endpoints={'schema':1,'status':'EXACT_FULL17_14_FIVE_SINGLE_CURRENT_TYPE','endpoints':[endpoint],'new_scope':SCOPE,'native_acceptance':None}
    putj('ENDPOINTS.json',endpoints)
    putj('TARGET_CONTRACTS.json',{'schema':1,'status':'GENUINELY_SOURCE_REVIEWED_NOT_NATIVE_ACCEPTED','targets':[target]})
    graph={r['module']:r['imports'] for r in manifest['imports']};accepted_graph=copy.deepcopy(graph);graph[TARGET]=target['source_imports']
    edges=sum(x not in ['Std','Init'] for v in graph.values() for x in v);std=sum(x in ['Std','Init'] for v in graph.values() for x in v)
    assert (len(graph),edges,std)==(58,95,5)
    order=[];active=set();done=set()
    def visit(n):
        if n in ['Std','Init'] or n in done:return
        assert n in graph and n not in active,n
        active.add(n)
        for x in graph[n]:visit(x)
        active.remove(n);done.add(n);order.append(n)
    visit(TARGET);assert done==set(graph)
    closure={'schema':1,'status':'EXACT57_ACCEPTED_PLUS_REPAIRED_SEVENTEENTH_PENDING','accepted_inputs':57,'pending_inputs':0,
       'pending_admission_inputs':0,'new_modules':1,'endpoints':1,'native_stages':3,'total_nodes':58,'project_edges':95,'standard_edges':5,
       'accepted_graph':accepted_graph,'target_graph':{TARGET:target['source_imports']},'graph':graph,'topological_order':order,
       'current_dependency_admission':SEED['accepted_prefix'],'source_history_unchanged':True,'native_acceptance':None,'new_object':None}
    putj('EXACT_SOURCE_CLOSURE.json',closure)
    putj('DEPENDENCY_ADMISSION_RESOLUTION.json',{'schema':1,'root_prefix_acceptance_commit':SEED['accepted_prefix'],
       'historical_source_freeze_labels_unchanged':True,'source_reviews_are_not_native_admission':True,
       'current_new_source_order':[TARGET],'current_accepted_input_count':57,'failed_original_aggregate_preserved':True,
       'accepted_prefix_restore_only':FIRST,'current_source_review':SEED['genuine_source_review'],
       'current_root_source_authentication':'da16889f64d0022064cb48f349cc389137dac967','all_original_stages_rerun':False})
    putj('ACCEPTED57_HANDOFF.json',{'schema':1,'status':'EXACT57_ACCEPTED_RESTORE_ONLY_SINGLE_NEW_PENDING',
       'original56_head':SEED['baseline_active'],'original56_manifest_sha256':fp((BASE/'accepted_imports.json').read_bytes())['sha256'],
       'accepted57_manifest_sha256':ROWS['accepted_imports.json']['sha256'],'root_prefix_acceptance_commit':SEED['accepted_prefix'],
       'original56_records_and_providers_unchanged':True,'new_consumers_accepted':False,'new_scope':SCOPE,
       'accepted_prefix_restore_only':FIRST,'full_closure':{'nodes':58,'project_edges':95,'std_edges':5},
       'all_original_accepted_stages_restore_only':True,'old_source_compilations':0,'old_replays':0})
    putj('ACTUAL_NATIVE_CLAIM.json',{'task':SEED['task'],'source':'Exact complete Root-supplied renewal response; no session or credential',
       'snapshot_is_not_a_live_lease_claim':True})
    putj('CLAIM_HISTORY.json',{'schema':1,'earlier_issuance_partial':SEED['earlier_issuance_partial'],
       'earlier_full_task_response_available':False,'operative_complete_renewal':SEED['task'],
       'same_task_same_owner_same_fence':True,'root_live_recheck_before_activation':True})
    putj('SOURCE_CURRENT_BINDINGS.json',{'schema':1,'status':'ONE_GENUINE_SOURCE_REVIEW_NATIVE_PENDING',
       'source_authorities':authorities,'target_order':[TARGET],'native_acceptance':None,
       'historical_pending_labels_unchanged':True,'grafts':[source,review,rootauth],
       'graft_prefixes':[source['prefix'],review['prefix'],rootauth['prefix']]})
    code=['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original56/run_gate.py',
       'original56/original54/run_gate.py','original56/original54/original51/run_gate.py','original56/original54/original51/original50/run_gate.py']
    state={'scope':SCOPE,'target':target,'endpoint':endpoint,'source_authorities':authorities,'code_files':code,
       'graph':closure,'admitted_record':record,'grafts':GRAFTS,'baseline_rows':preserved,'baseline_pins':basepins,
       'baseline_review':basereview,'new_manifest':manifest}
    (ROOT/'BUILD_STATE.json').write_bytes(jbytes(state))
    (ROOT/'ROWS_DRAFT.json').write_bytes(jbytes(ROWS))
    print(json.dumps({'state':'BASE_DATA_PREPARED','rows':len(ROWS),'grafts':[(g['label'],g['file_count']) for g in GRAFTS],
       'source':fp((PACKET/target['source_file']).read_bytes()),'audit':fp((PACKET/target['audit_file']).read_bytes()),'graph':[58,95,5]}))

if __name__=='__main__':build()
